//! Rhai side of `seq!`: runs the method chain and turns its result into values.
//!
//! Elements of an `expr[..]`/`expr(..)`/`enum[..]` source start as *pending*
//! templates; markers (`~I`, `~[N]`, `~[<expr>]`) are resolved when an element
//! is *frozen*. Freezing happens at `.repeat(n)`, before any other (native)
//! method, and at the end — using the enumeration in effect over the current
//! positions (`0, 1, 2, ..` if none). Frozen elements carry their index;
//! `.enumerate(..)` re-indexes them by position, `.rev()`/`.repeat(n)` move or
//! copy them with their index.

use ::std::cell::{OnceCell, RefCell};
use ::std::ops::{Range, RangeInclusive};
use ::std::rc::Rc;

use ::proc_macro2::{Delimiter, Ident, Span, TokenStream, TokenTree};
use ::rhai::{
    Array, Dynamic, Engine, EvalAltResult, FLOAT, INT, ImmutableString, Map, NativeCallContext,
    Position, Scope,
};
use ::super_seq_macro_types::{
    Binding, Enumerate, IndexVal, Marker, MarkerEval, MarkerValue, Plan, SRC_VAR, ValueItem,
    has_top_level, rhai_text, split_top_level, substitute_markers,
};
use ::syn::{Error, Result};

type RResult<T> = ::std::result::Result<T, Box<EvalAltResult>>;

// ─────────────────────────────────────────────────────────────────────────────
// Marker evaluation
// ─────────────────────────────────────────────────────────────────────────────

/// Evaluates `~[<expr>]` markers. Holds the chain's engine once the chain ran;
/// otherwise a plain engine is created on first use.
#[derive(Default)]
pub struct Evaluator {
    engine: OnceCell<Engine>,
}

impl MarkerEval for Evaluator {
    fn eval(&self, expr: &str, var: &Ident, index: IndexVal, span: Span) -> Result<MarkerValue> {
        eval_marker(self.engine.get_or_init(Engine::new), expr, var, index, span)
    }
}

struct EngineEval<'a>(&'a Engine);

impl MarkerEval for EngineEval<'_> {
    fn eval(&self, expr: &str, var: &Ident, index: IndexVal, span: Span) -> Result<MarkerValue> {
        eval_marker(self.0, expr, var, index, span)
    }
}

fn eval_marker(
    engine: &Engine,
    expr: &str,
    var: &Ident,
    index: IndexVal,
    span: Span,
) -> Result<MarkerValue> {
    let value = INT::try_from(index.value).map_err(|_| {
        Error::new(span, format!("index {} exceeds rhai's integer range", index.value))
    })?;
    let mut scope = Scope::new();
    scope.push(var.to_string(), value);
    let out: Dynamic = engine
        .eval_with_scope(&mut scope, expr)
        .map_err(|e| Error::new(span, format!("`~[..]`: {e}")))?;
    let type_name = out.type_name();
    to_marker_value(out).ok_or_else(|| {
        Error::new(span, format!("`~[..]` evaluated to an unsupported `{type_name}`"))
    })
}

fn to_marker_value(d: Dynamic) -> Option<MarkerValue> {
    if let Ok(v) = d.as_int() {
        Some(MarkerValue::Int(v as i128))
    } else if let Ok(v) = d.as_bool() {
        Some(MarkerValue::Bool(v))
    } else if let Ok(v) = d.as_char() {
        Some(MarkerValue::Char(v))
    } else if let Ok(v) = d.as_float() {
        Some(MarkerValue::Float(v as f64))
    } else if d.is_string() {
        d.into_string().ok().map(MarkerValue::Str)
    } else {
        None
    }
}

// ─────────────────────────────────────────────────────────────────────────────
// Rhai types
// ─────────────────────────────────────────────────────────────────────────────

#[derive(Clone)]
enum Pending {
    /// Index into [`State::templates`].
    Template(usize),
    /// A value produced by rhai.
    Plain(Dynamic),
}

#[derive(Clone)]
enum Item {
    Pending(Pending),
    Frozen(Elem),
}

/// A sequence inside the chain; `indexer` indexes [`State::gens`].
#[derive(Clone)]
struct Seq {
    items: Vec<Item>,
    indexer: Option<usize>,
}

/// A frozen element: emitted text, the view rhai closures see, its index.
#[derive(Clone)]
struct Elem {
    text: Rc<str>,
    view: Dynamic,
    index: Option<IndexVal>,
}

/// A Rust expression rhai cannot evaluate; any use inside rhai fails.
#[derive(Clone)]
struct RustExpr(Rc<str>);

struct State {
    templates: Vec<TokenStream>,
    gens: Vec<Enumerate>,
    implicit: Enumerate,
    marker_var: Ident,
    bracket: bool,
    span: Span,
    /// First error with a precise span; reported instead of rhai's message.
    error: RefCell<Option<Error>>,
}

impl State {
    fn marker(&self) -> Marker<'_> {
        if self.bracket {
            Marker::Bracket(&self.marker_var)
        } else {
            Marker::Ident(&self.marker_var)
        }
    }

    fn fail(&self, error: Error) -> Box<EvalAltResult> {
        let message = error.to_string();
        let mut slot = self.error.borrow_mut();
        if slot.is_none() {
            *slot = Some(error);
        }
        Box::new(EvalAltResult::ErrorRuntime(message.into(), Position::NONE))
    }

    fn freeze(
        &self,
        engine: &Engine,
        pending: Pending,
        pos: usize,
        indexer: Option<usize>,
    ) -> Result<Elem> {
        let index = indexer.map(|g| self.gens[g].index(pos)).transpose()?;
        match pending {
            Pending::Template(id) => {
                let marker_index = match index {
                    Some(index) => index,
                    None => self.implicit.index(pos)?,
                };
                let tokens = substitute_markers(
                    self.templates[id].clone(),
                    self.marker(),
                    marker_index,
                    &EngineEval(engine),
                )?;
                Ok(Elem {
                    text: tokens.to_string().into(),
                    view: view_of(engine, tokens),
                    index,
                })
            }
            Pending::Plain(value) => Ok(Elem {
                text: value.to_string().into(),
                view: value,
                index,
            }),
        }
    }

    fn freeze_all(&self, engine: &Engine, seq: Seq) -> Result<Vec<Elem>> {
        let indexer = seq.indexer;
        seq.items
            .into_iter()
            .enumerate()
            .map(|(pos, item)| match item {
                Item::Frozen(elem) => Ok(elem),
                Item::Pending(pending) => self.freeze(engine, pending, pos, indexer),
            })
            .collect()
    }

    fn to_seq(&self, value: Dynamic) -> RResult<Seq> {
        if value.is::<Seq>() {
            return Ok(value.cast::<Seq>());
        }
        let plain = |values: Vec<Dynamic>| Seq {
            items: values
                .into_iter()
                .map(|d| {
                    if d.is::<Elem>() {
                        Item::Frozen(d.cast::<Elem>())
                    } else {
                        Item::Pending(Pending::Plain(d))
                    }
                })
                .collect(),
            indexer: None,
        };
        if value.is_array() {
            return Ok(plain(value.cast::<Array>()));
        }
        if let Some(mut r) = value.clone().try_cast::<Range<INT>>() {
            if r.start > r.end {
                r = r.end + 1..r.start + 1; // Reverse the range (as for a plain range result)
            }
            return Ok(plain(r.map(Dynamic::from_int).collect()));
        }
        if let Some(mut r) = value.clone().try_cast::<RangeInclusive<INT>>() {
            if r.start() > r.end() {
                r = *r.end()..=*r.start(); // Reverse the range (as for a plain range result)
            }
            return Ok(plain(r.map(Dynamic::from_int).collect()));
        }
        Err(self.fail(Error::new(
            self.span,
            format!("cannot use a `{}` as a sequence", value.type_name()),
        )))
    }
}

fn seq_enumerate(st: &State, value: Dynamic, id: INT) -> RResult<Seq> {
    let mut seq = st.to_seq(value)?;
    let id = id as usize;
    let indexer = &st.gens[id];
    for (pos, item) in seq.items.iter_mut().enumerate() {
        if let Item::Frozen(elem) = item {
            elem.index = Some(indexer.index(pos).map_err(|e| st.fail(e))?);
        }
    }
    seq.indexer = Some(id);
    Ok(seq)
}

fn seq_rev(st: &State, value: Dynamic) -> RResult<Seq> {
    let mut seq = st.to_seq(value)?;
    seq.items.reverse();
    Ok(seq)
}

fn seq_repeat(st: &State, engine: &Engine, value: Dynamic, count: INT) -> RResult<Seq> {
    let seq = st.to_seq(value)?;
    let count = usize::try_from(count).map_err(|_| {
        st.fail(Error::new(st.span, format!("`repeat` count must not be negative, got {count}")))
    })?;
    let len = seq.items.len();
    let items = seq.items.iter().cycle().take(len * count).cloned().collect();
    let repeated = Seq {
        items,
        indexer: seq.indexer,
    };
    let indexer = repeated.indexer;
    let elems = st.freeze_all(engine, repeated).map_err(|e| st.fail(e))?;
    Ok(Seq {
        items: elems.into_iter().map(Item::Frozen).collect(),
        indexer,
    })
}

fn seq_freeze(st: &State, engine: &Engine, value: Dynamic) -> RResult<Dynamic> {
    if !value.is::<Seq>() {
        return Ok(value);
    }
    let elems = st
        .freeze_all(engine, value.cast::<Seq>())
        .map_err(|e| st.fail(e))?;
    Ok(Dynamic::from_array(
        elems.into_iter().map(Dynamic::from).collect(),
    ))
}

/// What a closure parameter sees: `[index, view]` if enumerated, else the view.
fn seq_arg(st: &State, value: Dynamic) -> RResult<Dynamic> {
    if !value.is::<Elem>() {
        return Ok(value);
    }
    let elem = value.cast::<Elem>();
    match elem.index {
        None => Ok(elem.view),
        Some(index) => {
            let index = INT::try_from(index.value).map_err(|_| {
                st.fail(Error::new(
                    st.span,
                    format!("index {} exceeds rhai's integer range", index.value),
                ))
            })?;
            Ok(Dynamic::from_array(vec![Dynamic::from_int(index), elem.view]))
        }
    }
}

fn index_dynamic(value: &Dynamic, i: INT) -> RResult<Dynamic> {
    let array = value.read_lock::<Array>().ok_or_else(|| {
        Box::new(EvalAltResult::ErrorRuntime(
            format!("a `{}` cannot be indexed by number", value.type_name()).into(),
            Position::NONE,
        ))
    })?;
    usize::try_from(i)
        .ok()
        .and_then(|i| array.get(i).cloned())
        .ok_or_else(|| {
            Box::new(EvalAltResult::ErrorRuntime(
                format!("index {i} out of bounds").into(),
                Position::NONE,
            ))
        })
}

fn field_dynamic(value: &Dynamic, key: &str) -> RResult<Dynamic> {
    let map = value.read_lock::<Map>().ok_or_else(|| {
        Box::new(EvalAltResult::ErrorRuntime(
            format!("a `{}` has no field `{key}`", value.type_name()).into(),
            Position::NONE,
        ))
    })?;
    map.get(key).cloned().ok_or_else(|| {
        Box::new(EvalAltResult::ErrorRuntime(
            format!("no field `{key}`").into(),
            Position::NONE,
        ))
    })
}

fn build_engine(st: &Rc<State>) -> Engine {
    let mut engine = Engine::new();

    fn rhai_collect<T: IntoIterator<Item: Into<rhai::Dynamic>>>(inp: T) -> rhai::Array {
        inp.into_iter().map(|x| x.into()).collect()
    }
    engine.register_fn("collect", rhai_collect::<std::ops::Range<i64>>);
    engine.register_fn("collect", rhai_collect::<std::ops::RangeInclusive<i64>>);

    engine
        .register_type_with_name::<Seq>("Seq")
        .register_type_with_name::<Elem>("SeqElem")
        .register_type_with_name::<RustExpr>("RustExpr");

    engine.register_fn("to_string", |e: &mut Elem| e.text.to_string());
    engine.register_fn("to_debug", |e: &mut Elem| e.text.to_string());
    engine.register_fn("to_string", |e: &mut RustExpr| e.0.to_string());
    engine.register_fn("to_debug", |e: &mut RustExpr| e.0.to_string());

    let s = st.clone();
    engine.register_fn("__seq_enumerate", move |value: Dynamic, id: INT| {
        seq_enumerate(&s, value, id)
    });
    let s = st.clone();
    engine.register_fn("__seq_rev", move |value: Dynamic| seq_rev(&s, value));
    let s = st.clone();
    engine.register_fn(
        "__seq_repeat",
        move |ctx: NativeCallContext, value: Dynamic, count: INT| {
            seq_repeat(&s, ctx.engine(), value, count)
        },
    );
    let s = st.clone();
    engine.register_fn(
        "__seq_freeze",
        move |ctx: NativeCallContext, value: Dynamic| seq_freeze(&s, ctx.engine(), value),
    );
    let s = st.clone();
    engine.register_fn("__seq_arg", move |value: Dynamic| seq_arg(&s, value));

    // Direct indexing of an element that was not passed through a rewritten
    // closure parameter (e.g. a function pointer argument).
    let s = st.clone();
    engine.register_indexer_get(move |e: &mut Elem, i: INT| -> RResult<Dynamic> {
        index_dynamic(&seq_arg(&s, Dynamic::from(e.clone()))?, i)
    });
    engine.register_indexer_get(|e: &mut Elem, key: ImmutableString| -> RResult<Dynamic> {
        field_dynamic(&e.view, &key)
    });

    engine
}

// ─────────────────────────────────────────────────────────────────────────────
// Views: what rhai sees of a Rust value
// ─────────────────────────────────────────────────────────────────────────────

/// - struct literal `Path { a: x, .. }` → map
/// - `[a, b]` / `(a, b)` → array
/// - literal → int/float/string/char
/// - path (`A`, `Foo::Bar`) → string, `true`/`false` → bool
/// - anything else: evaluated as a rhai expression (suffixes stripped), or an
///   opaque `RustExpr` if rhai cannot.
fn view_of(engine: &Engine, tokens: TokenStream) -> Dynamic {
    let tts: Vec<TokenTree> = tokens.into_iter().collect();
    view_tts(engine, &tts)
}

fn view_tts(engine: &Engine, tts: &[TokenTree]) -> Dynamic {
    match tts {
        [TokenTree::Group(g)] if g.delimiter() == Delimiter::None => view_of(engine, g.stream()),
        [TokenTree::Group(g)] if g.delimiter() == Delimiter::Bracket => {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            if has_top_level(&inner, ';') {
                return eval_view(engine, tts);
            }
            Dynamic::from_array(
                split_top_level(&inner, ',')
                    .iter()
                    .map(|part| view_tts(engine, part))
                    .collect(),
            )
        }
        [TokenTree::Group(g)] if g.delimiter() == Delimiter::Parenthesis => {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            if has_top_level(&inner, ',') {
                Dynamic::from_array(
                    split_top_level(&inner, ',')
                        .iter()
                        .map(|part| view_tts(engine, part))
                        .collect(),
                )
            } else {
                view_tts(engine, &inner)
            }
        }
        [TokenTree::Literal(lit)] => literal_view(lit).unwrap_or_else(|| opaque(tts)),
        [path @ .., TokenTree::Group(g)]
            if g.delimiter() == Delimiter::Brace && is_path(path) =>
        {
            struct_view(engine, g.stream()).unwrap_or_else(|| opaque(tts))
        }
        _ if is_path(tts) => match path_text(tts).as_str() {
            "true" => Dynamic::from_bool(true),
            "false" => Dynamic::from_bool(false),
            text => Dynamic::from(ImmutableString::from(text)),
        },
        _ => eval_view(engine, tts),
    }
}

fn is_path(tts: &[TokenTree]) -> bool {
    !tts.is_empty()
        && tts.iter().all(|tt| match tt {
            TokenTree::Ident(_) => true,
            TokenTree::Punct(p) => p.as_char() == ':',
            _ => false,
        })
}

fn path_text(tts: &[TokenTree]) -> String {
    tts.iter().map(ToString::to_string).collect()
}

fn literal_view(lit: &::proc_macro2::Literal) -> Option<Dynamic> {
    Some(match ::syn::Lit::new(lit.clone()) {
        ::syn::Lit::Int(int) => Dynamic::from_int(int.base10_parse::<INT>().ok()?),
        ::syn::Lit::Float(float) => Dynamic::from_float(float.base10_parse::<FLOAT>().ok()?),
        ::syn::Lit::Str(s) => Dynamic::from(ImmutableString::from(s.value())),
        ::syn::Lit::Char(c) => Dynamic::from_char(c.value()),
        _ => return None,
    })
}

fn struct_view(engine: &Engine, fields: TokenStream) -> Option<Dynamic> {
    let tts: Vec<TokenTree> = fields.into_iter().collect();
    let mut map = Map::new();
    for field in split_top_level(&tts, ',') {
        let [TokenTree::Ident(name), TokenTree::Punct(colon), value @ ..] = field.as_slice() else {
            return None; // shorthand `name` or `..base`
        };
        if colon.as_char() != ':' || colon.spacing() != ::proc_macro2::Spacing::Alone {
            return None;
        }
        map.insert(name.to_string().into(), view_tts(engine, value));
    }
    Some(Dynamic::from_map(map))
}

fn eval_view(engine: &Engine, tts: &[TokenTree]) -> Dynamic {
    engine
        .eval_expression::<Dynamic>(&rhai_text(tts, true))
        .unwrap_or_else(|_| opaque(tts))
}

fn opaque(tts: &[TokenTree]) -> Dynamic {
    Dynamic::from(RustExpr(
        TokenStream::from_iter(tts.iter().cloned()).to_string().into(),
    ))
}

// ─────────────────────────────────────────────────────────────────────────────
// Entry
// ─────────────────────────────────────────────────────────────────────────────

/// Runs the planned script and returns one [`ValueItem`] per element.
pub fn run(
    binding: &Binding,
    plan: Plan,
    script_span: Span,
    eval: &Evaluator,
) -> Result<Vec<ValueItem>> {
    let marker = binding.marker();

    // A template list without a chain needs no rhai (except for `~[<expr>]`).
    if plan.plain_list {
        let implicit = binding.implicit();
        return plan
            .templates
            .unwrap_or_default()
            .into_iter()
            .enumerate()
            .map(|(k, template)| {
                let tokens = substitute_markers(template, marker, implicit.index(k)?, eval)?;
                Ok(ValueItem {
                    text: tokens.to_string(),
                    index: None,
                })
            })
            .collect();
    }

    let template_count = plan.templates.as_ref().map(Vec::len);
    let st = Rc::new(State {
        templates: plan.templates.unwrap_or_default(),
        gens: plan.gens,
        implicit: binding.implicit(),
        marker_var: marker.var().clone(),
        bracket: matches!(marker, Marker::Bracket(_)),
        span: script_span,
        error: RefCell::new(None),
    });
    let engine = build_engine(&st);

    let mut scope = Scope::new();
    if let Some(count) = template_count {
        scope.push(
            SRC_VAR,
            Seq {
                items: (0..count)
                    .map(|id| Item::Pending(Pending::Template(id)))
                    .collect(),
                indexer: None,
            },
        );
    }
    let output = engine.eval_with_scope::<Dynamic>(&mut scope, &plan.rhai);
    if let Some(error) = st.error.borrow_mut().take() {
        return Err(error);
    }
    let output = output.map_err(|e| Error::new(script_span, e.to_string()))?;

    let items = if output.is::<Seq>() {
        st.freeze_all(&engine, output.cast::<Seq>())?
            .into_iter()
            .map(|elem| ValueItem {
                text: elem.text.to_string(),
                index: elem.index,
            })
            .collect()
    } else if output.is_array() {
        output
            .cast::<Array>()
            .into_iter()
            .map(|d| {
                if d.is::<Elem>() {
                    let elem = d.cast::<Elem>();
                    ValueItem {
                        text: elem.text.to_string(),
                        index: elem.index,
                    }
                } else {
                    ValueItem {
                        text: d.to_string(),
                        index: None,
                    }
                }
            })
            .collect()
    } else {
        range_strings(output)
            .ok_or_else(|| Error::new(script_span, "Bad expression type"))?
            .into_iter()
            .map(|text| ValueItem { text, index: None })
            .collect()
    };

    // Reuse the chain's engine for `~[<expr>]` markers in the block.
    let _ = eval.engine.set(engine);
    Ok(items)
}

/// The plain range results of the original implementation.
fn range_strings(output: Dynamic) -> Option<Vec<String>> {
    Some(if let Some(mut r) = output.clone().try_cast::<std::ops::Range<i64>>() {
        if r.start > r.end {
            r = r.end + 1..r.start + 1; // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::RangeInclusive<i64>>() {
        if r.start() > r.end() {
            r = *r.end()..=*r.start(); // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::Range<i32>>() {
        if r.start > r.end {
            r = r.end + 1..r.start + 1; // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::RangeInclusive<i32>>() {
        if r.start() > r.end() {
            r = *r.end()..=*r.start(); // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::Range<i16>>() {
        if r.start > r.end {
            r = r.end + 1..r.start + 1; // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::RangeInclusive<i16>>() {
        if r.start() > r.end() {
            r = *r.end()..=*r.start(); // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::Range<i8>>() {
        if r.start > r.end {
            r = r.end + 1..r.start + 1; // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::RangeInclusive<i8>>() {
        if r.start() > r.end() {
            r = *r.end()..=*r.start(); // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::Range<u64>>() {
        if r.start > r.end {
            r = r.end + 1..r.start + 1; // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::RangeInclusive<u64>>() {
        if r.start() > r.end() {
            r = *r.end()..=*r.start(); // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::Range<u32>>() {
        if r.start > r.end {
            r = r.end + 1..r.start + 1; // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::RangeInclusive<u32>>() {
        if r.start() > r.end() {
            r = *r.end()..=*r.start(); // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::Range<u16>>() {
        if r.start > r.end {
            r = r.end + 1..r.start + 1; // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::RangeInclusive<u16>>() {
        if r.start() > r.end() {
            r = *r.end()..=*r.start(); // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::Range<u8>>() {
        if r.start > r.end {
            r = r.end + 1..r.start + 1; // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else if let Some(mut r) = output.clone().try_cast::<std::ops::RangeInclusive<u8>>() {
        if r.start() > r.end() {
            r = *r.end()..=*r.start(); // Reverse the range
        }
        r.map(|x| x.to_string()).collect()
    } else {
        return None;
    })
}
