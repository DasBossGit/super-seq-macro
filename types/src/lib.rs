use ::proc_macro2::{Delimiter, Group, Literal, Punct, Spacing};
use ::proc_macro2::{Ident, Span, TokenStream, TokenTree};
use ::std::borrow::Cow;
use ::std::fmt::Write as _;
use ::std::iter::{self, FromIterator};
use ::syn::{
    Error, Result, Token,
    parse::{Parse, ParseStream},
};

// ─────────────────────────────────────────────────────────────────────────────
// Input
// ─────────────────────────────────────────────────────────────────────────────

/// `<binding> in <script> { <block> }`
#[derive(Debug)]
#[repr(C)]
pub struct SeqInput {
    pub binding: Binding,
    pub script: TokenStream,
    pub block: TokenStream,
}

/// The loop variable(s).
///
/// Index markers (replaced by the element's index):
/// - `(I, N)`: `~I`, `~[<expr using I>]`
/// - `N`: `~[N]`, `~[<expr using N>]`
///
/// They work inside `expr[..]` / `expr(..)` / `enum[..]` values and in the
/// block. With an identifier in front (`Var~I`, `Var~[N + 1]`) the result is
/// pasted onto it.
#[derive(Debug)]
pub enum Binding {
    /// `N in ..` — `N` is the value, or the `(index, value)` tuple when the
    /// values are enumerated.
    Single(Ident),
    /// `(I, N) in ..` / `(I: <int>, N) in ..` — always enumerated; without an
    /// explicit `.enumerate(..)` the implicit one (start 0, step 1) applies.
    Pair {
        index: Ident,
        index_ty: Option<(IntTy, Span)>,
        value: Ident,
    },
}

impl Binding {
    /// The implicit `.enumerate()`: start 0, step 1, the annotated type (if any).
    pub fn implicit(&self) -> Enumerate {
        let (span, ty) = match self {
            Self::Single(var) => (var.span(), None),
            Self::Pair {
                index, index_ty, ..
            } => (index.span(), index_ty.map(|(ty, _)| ty)),
        };
        Enumerate {
            start: 0,
            step: 1,
            ty,
            span,
        }
    }

    /// The index marker of this binding.
    pub fn marker(&self) -> Marker<'_> {
        match self {
            Self::Single(var) => Marker::Bracket(var),
            Self::Pair { index, .. } => Marker::Ident(index),
        }
    }

    /// Merges the `(I: <int>, N)` annotation into an explicit `.enumerate(..)`
    /// and rejects an out-of-range start eagerly.
    fn annotate(&self, mut enumerate: Enumerate) -> Result<Enumerate> {
        if let Self::Pair {
            index_ty: Some((ty, ty_span)),
            ..
        } = self
        {
            match enumerate.ty {
                None => enumerate.ty = Some(*ty),
                Some(lit_ty) if lit_ty == *ty => {}
                Some(lit_ty) => {
                    return Err(Error::new(
                        *ty_span,
                        format!(
                            "index type `{}` conflicts with the `{}` suffix in `.enumerate(..)`",
                            ty.as_str(),
                            lit_ty.as_str()
                        ),
                    ));
                }
            }
        }
        enumerate.index(0)?;
        Ok(enumerate)
    }
}

impl Parse for Binding {
    fn parse(input: ParseStream) -> Result<Self> {
        if !input.peek(::syn::token::Paren) {
            return Ok(Self::Single(input.parse()?));
        }
        let content;
        ::syn::parenthesized!(content in input);
        let index: Ident = content.parse()?;
        let index_ty = if content.peek(Token![:]) {
            content.parse::<Token![:]>()?;
            let ty: Ident = content.parse()?;
            let parsed = IntTy::from_name(&ty.to_string()).ok_or_else(|| {
                Error::new(ty.span(), format!("expected an integer type, found `{ty}`"))
            })?;
            Some((parsed, ty.span()))
        } else {
            None
        };
        content.parse::<Token![,]>()?;
        let value: Ident = content.parse()?;
        if content.peek(Token![,]) {
            content.parse::<Token![,]>()?;
        }
        if !content.is_empty() {
            return Err(content.error("expected `(I, N)` or `(I: <int type>, N)`"));
        }
        if index == value {
            return Err(Error::new(
                value.span(),
                "index and value must have different names",
            ));
        }
        Ok(Self::Pair {
            index,
            index_ty,
            value,
        })
    }
}

impl Parse for SeqInput {
    fn parse(input: ParseStream) -> Result<Self> {
        let binding: Binding = input.parse()?;
        input.parse::<Token![in]>()?;
        let mut tokens = input.step(|cursor| {
            let mut cur = *cursor;
            let mut tokens = Vec::new();
            while let Some((tt, next)) = cur.token_tree() {
                tokens.push(tt);
                cur = next;
            }
            Ok((tokens, cur))
        })?;

        let block = match tokens.pop() {
            Some(TokenTree::Group(block)) => block,
            Some(other) => return Err(Error::new(other.span(), "Expected block")),
            None => return Err(Error::new(Span::call_site(), "Expected block")),
        };

        Ok(SeqInput {
            binding,
            script: TokenStream::from_iter(tokens),
            block: block.stream(),
        })
    }
}

// ─────────────────────────────────────────────────────────────────────────────
// Indices
// ─────────────────────────────────────────────────────────────────────────────

/// Resolved `.enumerate(..)` arguments: element `k` gets `start + k * step`.
#[derive(Debug, Clone, Copy)]
pub struct Enumerate {
    pub start: i128,
    /// Non-zero; `.rev()` is already applied (sign flipped).
    pub step: i128,
    /// Emitted literal suffix; `None` emits unsuffixed literals.
    pub ty: Option<IntTy>,
    /// Span used for diagnostics.
    pub span: Span,
}

/// Integer types accepted as literal suffix or `(I: <int>, N)` annotation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
}

impl IntTy {
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "i128" => Self::I128,
            "isize" => Self::Isize,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" => Self::U64,
            "u128" => Self::U128,
            "usize" => Self::Usize,
            _ => return None,
        })
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
            Self::Usize => "usize",
        }
    }

    /// Inclusive bounds checked at expansion time.
    ///
    /// - `isize`/`usize` use the 64-bit bounds: the proc macro runs on the host and
    ///   cannot know the target's pointer width. On narrower targets rustc's
    ///   `overflowing_literals` lint (deny-by-default) catches the rest.
    /// - `u128` is capped at `i128::MAX` (internal representation is `i128`).
    pub const fn bounds(self) -> (i128, i128) {
        match self {
            Self::I8 => (i8::MIN as i128, i8::MAX as i128),
            Self::I16 => (i16::MIN as i128, i16::MAX as i128),
            Self::I32 => (i32::MIN as i128, i32::MAX as i128),
            Self::I64 | Self::Isize => (i64::MIN as i128, i64::MAX as i128),
            Self::I128 => (i128::MIN, i128::MAX),
            Self::U8 => (0, u8::MAX as i128),
            Self::U16 => (0, u16::MAX as i128),
            Self::U32 => (0, u32::MAX as i128),
            Self::U64 | Self::Usize => (0, u64::MAX as i128),
            Self::U128 => (0, i128::MAX),
        }
    }
}

impl Enumerate {
    /// The implicit `.enumerate()` of a `(I, N)` binding without suffix.
    pub fn implicit(span: Span) -> Self {
        Self {
            start: 0,
            step: 1,
            ty: None,
            span,
        }
    }

    /// Index of element `k`, overflow- and range-checked.
    pub fn index(&self, k: usize) -> Result<IndexVal> {
        let value = i128::try_from(k)
            .ok()
            .and_then(|k| self.step.checked_mul(k))
            .and_then(|offset| self.start.checked_add(offset))
            .ok_or_else(|| {
                Error::new(self.span, format!("index of element #{k} overflows i128"))
            })?;
        if let Some(ty) = self.ty {
            let (lo, hi) = ty.bounds();
            if !(lo..=hi).contains(&value) {
                return Err(Error::new(
                    self.span,
                    format!(
                        "index {value} of element #{k} is out of range for `{}`",
                        ty.as_str()
                    ),
                ));
            }
        }
        Ok(IndexVal { value, ty: self.ty })
    }
}

/// A computed enumerate index.
#[derive(Debug, Clone, Copy)]
pub struct IndexVal {
    pub value: i128,
    pub ty: Option<IntTy>,
}

impl IndexVal {
    /// `20`, `20i64`, `- 20`, `- 20i64` (negative values are `-` + literal, exactly
    /// like the rhai path emits them).
    fn to_tokens(self, span: Span) -> TokenStream {
        let abs = self.value.unsigned_abs();
        let mut lit = match self.ty {
            None => Literal::u128_unsuffixed(abs),
            Some(ty) => {
                let text = format!("{abs}{}", ty.as_str());
                match text
                    .parse::<TokenStream>()
                    .ok()
                    .and_then(|ts| ts.into_iter().next())
                {
                    Some(TokenTree::Literal(lit)) => lit,
                    _ => unreachable!("`{text}` always lexes as one integer literal"),
                }
            }
        };
        lit.set_span(span);
        let lit = TokenTree::Literal(lit);
        if self.value < 0 {
            let mut minus = Punct::new('-', Spacing::Alone);
            minus.set_span(span);
            TokenStream::from_iter([TokenTree::Punct(minus), lit])
        } else {
            TokenStream::from(lit)
        }
    }

    /// Text pasted by `Prefix~I` / `Prefix~[N]`.
    fn ident_fragment(self, span: Span) -> Result<String> {
        if self.value < 0 {
            return Err(Error::new(
                span,
                format!(
                    "cannot paste the negative index `{}` into an identifier",
                    self.value
                ),
            ));
        }
        Ok(self.value.to_string())
    }
}

// ─────────────────────────────────────────────────────────────────────────────
// `.enumerate(..)` arguments
// ─────────────────────────────────────────────────────────────────────────────

#[derive(Default)]
struct ArgState {
    start: Option<(i128, Option<IntTy>)>,
    step: Option<(i128, Option<IntTy>)>,
    rev: bool,
}

/// ```text
/// args   := ε | chain
/// chain  := head ( '.' method )*
/// head   := int | '(' chain ')'
/// method := 'rev' '(' ')' | ('interleave' | 'step') '(' int ')'
/// int    := ['-'] INT_LITERAL            // suffix: i8..i128, isize, u8..u128, usize
/// ```
/// `-20.rev()` is read as `(-20).rev()`. `.rev()` toggles (like `Iterator::rev`),
/// so `.rev().rev()` is a no-op; the order of `.rev()` and `.interleave(..)` is
/// irrelevant.
fn parse_enumerate_args(args: TokenStream, span: Span) -> Result<Enumerate> {
    let tokens: Vec<TokenTree> = args.into_iter().collect();
    let mut st = ArgState::default();
    if !tokens.is_empty() {
        parse_chain(&tokens, span, &mut st)?;
    }
    let (start, start_ty) = st.start.unwrap_or((0, None));
    let (step, step_ty) = st.step.unwrap_or((1, None));
    let ty = match (start_ty, step_ty) {
        (Some(a), Some(b)) if a != b => {
            return Err(Error::new(
                span,
                format!(
                    "conflicting integer suffixes `{}` and `{}` in `.enumerate(..)`",
                    a.as_str(),
                    b.as_str()
                ),
            ));
        }
        (a, b) => a.or(b),
    };
    let step = if st.rev {
        step.checked_neg()
            .ok_or_else(|| Error::new(span, "reversed step overflows i128"))?
    } else {
        step
    };
    Ok(Enumerate {
        start,
        step,
        ty,
        span,
    })
}

fn parse_chain(tokens: &[TokenTree], span: Span, st: &mut ArgState) -> Result<()> {
    let mut i = match tokens.first() {
        // `(..)`, or an invisible group from a `macro_rules!` fragment.
        Some(TokenTree::Group(g))
            if matches!(g.delimiter(), Delimiter::Parenthesis | Delimiter::None) =>
        {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            if inner.is_empty() {
                return Err(Error::new(g.span(), "expected a start value"));
            }
            parse_chain(&inner, g.span(), st)?;
            1
        }
        _ => {
            let (value, ty, used) = parse_signed_int(tokens, span)?;
            st.start = Some((value, ty));
            used
        }
    };

    while i < tokens.len() {
        const EXPECTED: &str = "expected `.rev()`, `.interleave(n)` or `.step(n)`";
        let (
            Some(TokenTree::Punct(dot)),
            Some(TokenTree::Ident(method)),
            Some(TokenTree::Group(args)),
        ) = (tokens.get(i), tokens.get(i + 1), tokens.get(i + 2))
        else {
            return Err(Error::new(tokens[i].span(), EXPECTED));
        };
        if dot.as_char() != '.' || args.delimiter() != Delimiter::Parenthesis {
            return Err(Error::new(tokens[i].span(), EXPECTED));
        }
        match method.to_string().as_str() {
            "rev" => {
                if !args.stream().is_empty() {
                    return Err(Error::new(args.span(), "`rev` takes no arguments"));
                }
                st.rev = !st.rev;
            }
            name @ ("interleave" | "step") => {
                if st.step.is_some() {
                    return Err(Error::new(
                        method.span(),
                        format!("`{name}`: step specified more than once"),
                    ));
                }
                let inner: Vec<TokenTree> = args.stream().into_iter().collect();
                let (value, ty, used) = parse_signed_int(&inner, args.span())?;
                if used != inner.len() {
                    return Err(Error::new(
                        inner[used].span(),
                        "expected a single integer literal",
                    ));
                }
                if value == 0 {
                    return Err(Error::new(args.span(), "step must not be 0"));
                }
                st.step = Some((value, ty));
            }
            other => {
                return Err(Error::new(
                    method.span(),
                    format!(
                        "unknown `.enumerate(..)` modifier `{other}`; expected `rev`, `interleave` or `step`"
                    ),
                ));
            }
        }
        i += 3;
    }
    Ok(())
}

/// Parses `['-'] INT_LITERAL` (or an invisible group around it) from the front
/// of `tokens`. Returns `(value, suffix, tokens consumed)`.
fn parse_signed_int(tokens: &[TokenTree], span: Span) -> Result<(i128, Option<IntTy>, usize)> {
    let (neg, at) = match tokens.first() {
        Some(TokenTree::Punct(p)) if p.as_char() == '-' => (true, 1),
        _ => (false, 0),
    };
    match tokens.get(at) {
        Some(TokenTree::Literal(lit)) => {
            let (value, ty) = parse_int_lit(lit, neg)?;
            Ok((value, ty, at + 1))
        }
        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::None => {
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            let (value, ty, used) = parse_signed_int(&inner, g.span())?;
            if used != inner.len() {
                return Err(Error::new(g.span(), "expected a single integer literal"));
            }
            let value = if neg {
                value
                    .checked_neg()
                    .ok_or_else(|| Error::new(g.span(), "integer overflows i128"))?
            } else {
                value
            };
            Ok((value, ty, at + 1))
        }
        Some(tt) => Err(Error::new(tt.span(), "expected an integer literal")),
        None => Err(Error::new(span, "expected an integer literal")),
    }
}

fn parse_int_lit(lit: &Literal, neg: bool) -> Result<(i128, Option<IntTy>)> {
    let span = lit.span();
    let ::syn::Lit::Int(int) = ::syn::Lit::new(lit.clone()) else {
        return Err(Error::new(span, "expected an integer literal"));
    };
    let ty = match int.suffix() {
        "" => None,
        suffix => Some(IntTy::from_name(suffix).ok_or_else(|| {
            Error::new(span, format!("`{suffix}` is not an integer type suffix"))
        })?),
    };
    // A literal token may itself carry a sign when produced by another proc macro.
    let digits = int.base10_digits();
    let (neg, digits) = match digits.strip_prefix('-') {
        Some(digits) => (!neg, digits),
        None => (neg, digits),
    };
    let out_of_range = || Error::new(span, "integer literal exceeds the i128 range");
    let abs: u128 = digits.parse().map_err(|_| out_of_range())?;
    let value = match (neg, i128::try_from(abs)) {
        (false, Ok(v)) => v,
        (true, Ok(v)) => -v,
        (true, Err(_)) if abs == i128::MIN.unsigned_abs() => i128::MIN,
        _ => return Err(out_of_range()),
    };
    Ok((value, ty))
}

// ─────────────────────────────────────────────────────────────────────────────
// Script planning
// ─────────────────────────────────────────────────────────────────────────────

/// Rhai scope variable holding the `expr[..]` / `expr(..)` / `enum[..]` elements.
pub const SRC_VAR: &str = "__seq_src";

/// The script, prepared for evaluation.
///
/// `<source> (.method(args))*` — the trailing method chain is rewritten for
/// rhai:
/// - `.enumerate(..)` → `.__seq_enumerate(<id into gens>)`
/// - `.repeat(n)` → `.__seq_repeat(n)`, `.rev()` → `.__seq_rev()`
/// - any other method → `.__seq_freeze().method(..)`; closure arguments get
///   their first parameter rewritten (`|(i, x)| ..` destructures the
///   `(index, value)` pair).
#[derive(Debug)]
pub struct Plan {
    /// Element templates of an `expr[..]` / `expr(..)` / `enum[..]` source
    /// (bound to [`SRC_VAR`]); `None` for a rhai source.
    pub templates: Option<Vec<TokenStream>>,
    /// The rhai script.
    pub rhai: String,
    /// A template source without any method chain: rhai is not needed.
    pub plain_list: bool,
    /// Enumerations referenced by `__seq_enumerate(<id>)`.
    pub gens: Vec<Enumerate>,
}

#[derive(Clone, Copy, PartialEq)]
enum SourceKind {
    Enum,
    Expr,
}

pub fn plan_script(binding: &Binding, script: TokenStream) -> Result<Plan> {
    let tokens: Vec<TokenTree> = script.into_iter().collect();
    let marker = binding.marker();

    let (templates, rest) = match detect_source(&tokens)? {
        Some((templates, end)) => (Some(templates), &tokens[end..]),
        None => (None, &tokens[..]),
    };
    let (receiver, chain) = split_chain(rest);

    let mut rhai = String::new();
    if templates.is_some() {
        if let Some(first) = receiver.first() {
            return Err(Error::new(
                first.span(),
                "unexpected tokens after the value list; expected `.method(..)`",
            ));
        }
        rhai.push_str(SRC_VAR);
    } else {
        reject_markers(receiver, marker)?;
        let text = rhai_text(receiver, false);
        if !chain.is_empty() && !has_top_level(receiver, ';') {
            let _ = write!(rhai, "({text})");
        } else {
            rhai.push_str(&text);
        }
    }

    let mut gens = Vec::new();
    for (method, args) in &chain {
        let arg_tokens: Vec<TokenTree> = args.stream().into_iter().collect();
        match method.to_string().as_str() {
            "enumerate" => {
                let enumerate = parse_enumerate_args(args.stream(), method.span())?;
                let _ = write!(rhai, ".__seq_enumerate({})", gens.len());
                gens.push(binding.annotate(enumerate)?);
            }
            "repeat" => {
                if arg_tokens.is_empty() {
                    return Err(Error::new(args.span(), "`repeat` expects a count"));
                }
                reject_markers(&arg_tokens, marker)?;
                let _ = write!(rhai, ".__seq_repeat({})", rhai_text(&arg_tokens, false));
            }
            "rev" => {
                if !arg_tokens.is_empty() {
                    return Err(Error::new(args.span(), "`rev` takes no arguments"));
                }
                rhai.push_str(".__seq_rev()");
            }
            name => {
                reject_markers(&arg_tokens, marker)?;
                let _ = write!(
                    rhai,
                    ".__seq_freeze().{name}({})",
                    rewrite_args(&arg_tokens)
                );
            }
        }
    }

    Ok(Plan {
        plain_list: templates.is_some() && chain.is_empty(),
        templates,
        rhai,
        gens,
    })
}

/// `enum[..]`, `expr[..]`, `expr(..)` (and the `struct`/`block`/`val`/`value`
/// aliases of `expr`) at token 0 or 1, followed by a group. Returns the element
/// templates and the index after the group.
fn detect_source(tokens: &[TokenTree]) -> Result<Option<(Vec<TokenStream>, usize)>> {
    for pos in 0..tokens.len().min(2) {
        let TokenTree::Ident(keyword) = &tokens[pos] else {
            continue;
        };
        let kind = match keyword.to_string().to_lowercase().as_str() {
            "enum" => SourceKind::Enum,
            "expr" | "struct" | "block" | "val" | "value" => SourceKind::Expr,
            _ => continue,
        };
        let Some(TokenTree::Group(group)) = tokens.get(pos + 1) else {
            continue;
        };
        let templates = match (kind, group.delimiter()) {
            (SourceKind::Expr, Delimiter::Parenthesis) => {
                let inner: Vec<TokenTree> = group.stream().into_iter().collect();
                if has_top_level(&inner, ',') {
                    return Err(Error::new(
                        group.span(),
                        "`expr(..)` takes a single expression; use `expr[..]` for a list",
                    ));
                }
                vec![group.stream()]
            }
            (SourceKind::Expr, _) => split_expr_list(group.stream()),
            (SourceKind::Enum, _) => split_enum(group.stream()),
        };
        return Ok(Some((templates, pos + 2)));
    }
    Ok(None)
}

/// Splits the trailing `.ident(..)` calls off `tokens`. A `.` that is the second
/// half of `..`/`..=` ends the chain.
fn split_chain(tokens: &[TokenTree]) -> (&[TokenTree], Vec<(Ident, Group)>) {
    let mut end = tokens.len();
    let mut chain = Vec::new();
    while end >= 3 {
        let (TokenTree::Punct(dot), TokenTree::Ident(method), TokenTree::Group(args)) =
            (&tokens[end - 3], &tokens[end - 2], &tokens[end - 1])
        else {
            break;
        };
        if dot.as_char() != '.' || args.delimiter() != Delimiter::Parenthesis {
            break;
        }
        if end >= 4
            && matches!(&tokens[end - 4], TokenTree::Punct(p) if p.as_char() == '.' && p.spacing() == Spacing::Joint)
        {
            break;
        }
        chain.push((method.clone(), args.clone()));
        end -= 3;
    }
    chain.reverse();
    (&tokens[..end], chain)
}

/// Arguments of a native method: closures get `|__seq_e, ..| { let __a =
/// __seq_arg(__seq_e); let <param> = __a; <body> }`, where a `(a, b, ..)`
/// parameter destructures `__a`.
fn rewrite_args(tokens: &[TokenTree]) -> String {
    split_top_level(tokens, ',')
        .iter()
        .map(|arg| rewrite_closure(arg).unwrap_or_else(|| rhai_text(arg, false)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn rewrite_closure(arg: &[TokenTree]) -> Option<String> {
    let Some(TokenTree::Punct(open)) = arg.first() else {
        return None;
    };
    if open.as_char() != '|' || open.spacing() != Spacing::Alone {
        return None;
    }
    let close = 1 + arg[1..]
        .iter()
        .position(|tt| matches!(tt, TokenTree::Punct(p) if p.as_char() == '|'))?;
    let params = split_top_level(&arg[1..close], ',');
    let (first, others) = params.split_first()?;

    let binds = match first.as_slice() {
        [TokenTree::Ident(name)] => format!("let {name} = __a;"),
        [TokenTree::Group(group)] if group.delimiter() == Delimiter::Parenthesis => {
            let inner: Vec<TokenTree> = group.stream().into_iter().collect();
            let mut binds = String::new();
            for (i, part) in split_top_level(&inner, ',').iter().enumerate() {
                let [TokenTree::Ident(name)] = part.as_slice() else {
                    return None;
                };
                let _ = write!(binds, "let {name} = __a[{i}]; ");
            }
            binds
        }
        _ => return None,
    };
    let mut head = String::from("__seq_e");
    for other in others {
        head.push_str(", ");
        head.push_str(rhai_text(other, false).trim_end());
    }
    let body = rhai_text(&arg[close + 1..], false);
    Some(format!(
        "|{head}| {{ let __a = __seq_arg(__seq_e); {binds} {body} }}"
    ))
}

/// Index markers are resolved after the script ran, so rhai cannot see them.
fn reject_markers(tokens: &[TokenTree], marker: Marker<'_>) -> Result<()> {
    for (i, tt) in tokens.iter().enumerate() {
        match tt {
            TokenTree::Punct(p) if p.as_char() == '~' => {
                if tokens
                    .get(i + 1)
                    .and_then(|next| marker.hit(next))
                    .is_some()
                {
                    return Err(Error::new(
                        p.span(),
                        "index markers are not available in rhai code; use them inside `expr[..]`/`expr(..)`/`enum[..]` values or in the block",
                    ));
                }
            }
            TokenTree::Group(group) => {
                let inner: Vec<TokenTree> = group.stream().into_iter().collect();
                reject_markers(&inner, marker)?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// Splits at top-level `sep` puncts (separators dropped).
pub fn split_top_level(tokens: &[TokenTree], sep: char) -> Vec<Vec<TokenTree>> {
    let mut parts = vec![Vec::new()];
    for tt in tokens {
        match tt {
            TokenTree::Punct(p) if p.as_char() == sep => parts.push(Vec::new()),
            _ => parts.last_mut().unwrap().push(tt.clone()),
        }
    }
    if parts.last().is_some_and(Vec::is_empty) {
        parts.pop();
    }
    parts
}

pub fn has_top_level(tokens: &[TokenTree], ch: char) -> bool {
    tokens
        .iter()
        .any(|tt| matches!(tt, TokenTree::Punct(p) if p.as_char() == ch))
}

/// `expr[..]` elements: split at top-level `,`/`;`, empty elements skipped.
fn split_expr_list(stream: TokenStream) -> Vec<TokenStream> {
    let mut out = Vec::new();
    let mut current = TokenStream::new();
    for tt in stream {
        match &tt {
            TokenTree::Punct(p) if p.as_char() == ',' || p.as_char() == ';' => {
                if !current.is_empty() {
                    out.push(mem_take(&mut current));
                }
            }
            _ => current.extend(iter::once(tt)),
        }
    }
    if !current.is_empty() {
        out.push(current);
    }
    out
}

#[inline]
fn mem_take(ts: &mut TokenStream) -> TokenStream {
    ::std::mem::take(ts)
}

/// `enum[..]` elements: every token tree is an element (`,`/`;` optional),
/// except that `~ <tt>` attaches to the preceding element (`Var~I` → one
/// element) or, after a separator, starts its own (`~I`).
fn split_enum(stream: TokenStream) -> Vec<TokenStream> {
    let mut out: Vec<TokenStream> = Vec::new();
    let mut attach = false;
    let mut iter = stream.into_iter();
    while let Some(tt) = iter.next() {
        match &tt {
            TokenTree::Punct(p) if p.as_char() == ',' || p.as_char() == ';' => attach = false,
            TokenTree::Punct(p) if p.as_char() == '~' => {
                let mut parts = if attach {
                    out.pop().unwrap_or_default()
                } else {
                    TokenStream::new()
                };
                parts.extend(iter::once(tt));
                parts.extend(iter.next());
                out.push(parts);
                attach = true;
            }
            _ => {
                out.push(TokenStream::from(tt));
                attach = true;
            }
        }
    }
    out
}

// ─────────────────────────────────────────────────────────────────────────────
// Rhai text
// ─────────────────────────────────────────────────────────────────────────────

/// Renders tokens as rhai source. `&"..."&` becomes a backtick string;
/// `strip_suffixes` drops Rust literal suffixes (`5u8` → `5`).
pub fn rhai_text(tokens: &[TokenTree], strip_suffixes: bool) -> String {
    let mut out = String::new();
    write_rhai(tokens, strip_suffixes, &mut out);
    out
}

fn write_rhai(tokens: &[TokenTree], strip: bool, out: &mut String) {
    let mut i = 0;
    while i < tokens.len() {
        if let TokenTree::Group(group) = &tokens[i] {
            let (open, close) = match group.delimiter() {
                Delimiter::Parenthesis => ("(", ")"),
                Delimiter::Brace => ("{", "}"),
                Delimiter::Bracket => ("[", "]"),
                Delimiter::None => ("", ""),
            };
            out.push_str(open);
            out.push(' ');
            let inner: Vec<TokenTree> = group.stream().into_iter().collect();
            write_rhai(&inner, strip, out);
            out.push_str(close);
            out.push(' ');
            i += 1;
            continue;
        }
        if let Some(backtick) = tokens.get(i..i + 3).and_then(and_str) {
            out.push_str(&backtick);
            out.push(' ');
            i += 3;
            continue;
        }
        match &tokens[i] {
            TokenTree::Group(_) => unreachable!(),
            TokenTree::Ident(ident) => {
                let _ = write!(out, "{ident} ");
            }
            TokenTree::Punct(p) => {
                out.push(p.as_char());
                if p.spacing() == Spacing::Alone {
                    out.push(' ');
                }
            }
            TokenTree::Literal(lit) => {
                match strip.then(|| ::syn::Lit::new(lit.clone())) {
                    Some(::syn::Lit::Int(int)) => out.push_str(int.base10_digits()),
                    Some(::syn::Lit::Float(float)) => out.push_str(float.base10_digits()),
                    _ => {
                        let _ = write!(out, "{lit}");
                    }
                }
                out.push(' ');
            }
        }
        i += 1;
    }
}

/// `&"..."&` → `` `...` ``
fn and_str(tokens: &[TokenTree]) -> Option<String> {
    assert!(tokens.len() == 3);
    match &tokens[0] {
        TokenTree::Punct(punct) if punct.as_char() == '&' => {}
        _ => return None,
    }
    match &tokens[2] {
        TokenTree::Punct(punct) if punct.as_char() == '&' => {}
        _ => return None,
    }
    match &tokens[1] {
        TokenTree::Literal(lit) => {
            let content = lit.to_string();
            let mut chars = content.chars();
            match chars.next() {
                Some('"') => {}
                _ => return None,
            }
            match chars.next_back() {
                Some('"') => {}
                _ => return None,
            }
            Some(format!("`{}`", chars.as_str()))
        }
        _ => None,
    }
}

// ─────────────────────────────────────────────────────────────────────────────
// Legacy script classification (kept for API compatibility)
// ─────────────────────────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub enum SciptType {
    Rhai(String),
    Enum(Vec<TokenTree>),
    Expr(Vec<TokenTree>),
}
impl PartialEq for SciptType {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Rhai(s1), Self::Rhai(s2)) => s1 == s2,
            (Self::Enum(t1), Self::Enum(t2)) => {
                t1.len() == t2.len()
                    && t1.iter().zip(t2.iter()).all(|(a, b)| match (a, b) {
                        (TokenTree::Group(group_a), TokenTree::Group(group_b)) => {
                            group_a.delimiter() == group_b.delimiter()
                                && group_a.span().source_text() == group_b.span().source_text()
                        }
                        (TokenTree::Ident(ident_a), TokenTree::Ident(ident_b)) => {
                            ident_a == ident_b
                        }
                        (TokenTree::Punct(punct_a), TokenTree::Punct(punct_b)) => {
                            punct_a.as_char() == punct_b.as_char()
                                && punct_a.spacing() == punct_b.spacing()
                        }
                        (TokenTree::Literal(literal_a), TokenTree::Literal(literal_b)) => {
                            literal_a.to_string() == literal_b.to_string()
                        }
                        _ => false,
                    })
            }
            _ => false,
        }
    }
}
impl ToString for SciptType {
    fn to_string(&self) -> String {
        match self {
            Self::Rhai(s) => s.clone(),
            Self::Enum(t) => t
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(" "),
            Self::Expr(t) => t
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(" "),
        }
    }
}

/// Classifies a script without a method chain (no longer used by `seq!`
/// itself; see [`plan_script`]).
pub fn rewrite_script(script: TokenStream) -> SciptType {
    let tokens = Vec::from_iter(script);
    let as_trees = |templates: Vec<TokenStream>| {
        templates
            .into_iter()
            .map(|ts| {
                let mut iter = ts.clone().into_iter();
                match (iter.next(), iter.next()) {
                    (Some(tt), None) => tt,
                    _ => TokenTree::Group(Group::new(Delimiter::None, ts)),
                }
            })
            .collect()
    };
    match detect_source(&tokens) {
        Ok(Some((templates, _))) => {
            let is_enum = tokens[..2.min(tokens.len())]
                .iter()
                .any(|tt| matches!(tt, TokenTree::Ident(i) if i.to_string().eq_ignore_ascii_case("enum")));
            if is_enum {
                SciptType::Enum(as_trees(templates))
            } else {
                SciptType::Expr(as_trees(templates))
            }
        }
        _ => SciptType::Rhai(rhai_text(&tokens, false)),
    }
}

// ─────────────────────────────────────────────────────────────────────────────
// Index markers
// ─────────────────────────────────────────────────────────────────────────────

/// `~I` (pair binding) or `~[..]` (both bindings); the `~` is matched
/// separately.
///
/// Bracket grammar: `~[target]`, `~[target : fmt]`, `~[rules : target : fmt]`
/// - `target`: the index variable, a bound variable (block only), `@X` (the
///   value of `X`, block only) or a rhai expression with the index variable
///   bound.
/// - `fmt`: `[[fill]align][#][0][width][.precision][type]`, `type` one of
///   `x X o b` or a case conversion (`snake`, `upper_snake`, `pascal`,
///   `camel`, `lower`, `upper`).
/// - `rules`: `<from> => <to>, ..` text replacements applied to the formatted
///   result.
#[derive(Clone, Copy, Debug)]
pub enum Marker<'a> {
    Ident(&'a Ident),
    Bracket(&'a Ident),
}

enum MarkerHit {
    /// `~I` of a pair binding.
    Plain(Span),
    /// `~[..]`
    Bracket(TokenStream, Span),
}

impl<'a> Marker<'a> {
    /// The variable bound to the index inside `~[..]`.
    pub fn var(self) -> &'a Ident {
        match self {
            Self::Ident(var) | Self::Bracket(var) => var,
        }
    }

    /// Matches the token following a `~`.
    fn hit(self, tt: &TokenTree) -> Option<MarkerHit> {
        match tt {
            TokenTree::Ident(id) if matches!(self, Self::Ident(m) if id == m) => {
                Some(MarkerHit::Plain(id.span()))
            }
            TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket => {
                Some(MarkerHit::Bracket(g.stream(), g.span()))
            }
            _ => None,
        }
    }
}

/// Result of a `~[<expr>]` marker.
#[derive(Debug, Clone)]
pub enum MarkerValue {
    Int(i128),
    Bool(bool),
    Str(String),
    Char(char),
    Float(f64),
}

/// Evaluates the rhai text of a `~[<expr>]` marker with `var` bound to `index`.
pub trait MarkerEval {
    fn eval(&self, expr: &str, var: &Ident, index: IndexVal, span: Span) -> Result<MarkerValue>;
}

impl MarkerValue {
    /// Integers take the index's type (and its range check).
    fn to_tokens(self, ty: Option<IntTy>, span: Span) -> Result<TokenStream> {
        let tt = match self {
            Self::Int(value) => {
                check_range(value, ty, span)?;
                return Ok(IndexVal { value, ty }.to_tokens(span));
            }
            Self::Bool(b) => TokenTree::Ident(Ident::new(if b { "true" } else { "false" }, span)),
            Self::Str(s) => TokenTree::Literal(Literal::string(&s)),
            Self::Char(c) => TokenTree::Literal(Literal::character(c)),
            Self::Float(f) if f.is_finite() => {
                let mut lit = TokenTree::Literal(Literal::f64_unsuffixed(f.abs()));
                lit.set_span(span);
                if f.is_sign_negative() {
                    let mut minus = Punct::new('-', Spacing::Alone);
                    minus.set_span(span);
                    return Ok(TokenStream::from_iter([TokenTree::Punct(minus), lit]));
                }
                return Ok(TokenStream::from(lit));
            }
            Self::Float(f) => {
                return Err(Error::new(span, format!("`~[..]` evaluated to `{f}`")));
            }
        };
        let mut tt = tt;
        tt.set_span(span);
        Ok(TokenStream::from(tt))
    }
}

fn check_range(value: i128, ty: Option<IntTy>, span: Span) -> Result<()> {
    if let Some(ty) = ty {
        let (lo, hi) = ty.bounds();
        if !(lo..=hi).contains(&value) {
            return Err(Error::new(
                span,
                format!("{value} is out of range for `{}`", ty.as_str()),
            ));
        }
    }
    Ok(())
}

// ── `~[..]` parsing ──────────────────────────────────────────────────────────

struct BracketSpec {
    rules: Vec<(String, String)>,
    target: Vec<TokenTree>,
    fmt: Option<FmtSpec>,
    span: Span,
}

enum Target<'a> {
    /// `@X`
    Value(&'a Ident),
    /// `X`
    Ident(&'a Ident),
    /// anything else: a rhai expression
    Expr,
}

impl BracketSpec {
    fn parse(stream: TokenStream, span: Span) -> Result<Self> {
        let tts: Vec<TokenTree> = stream.into_iter().collect();
        let parts = split_colons(&tts);
        let (rules, target, fmt) = match parts.as_slice() {
            [target] => (Vec::new(), *target, None),
            [target, fmt] => (Vec::new(), *target, Some(FmtSpec::parse(fmt, span)?)),
            [rules, target, fmt] => (
                parse_rules(rules, span)?,
                *target,
                Some(FmtSpec::parse(fmt, span)?),
            ),
            _ => {
                return Err(Error::new(
                    span,
                    "expected `~[target]`, `~[target : fmt]` or `~[rules : target : fmt]`",
                ));
            }
        };
        if target.is_empty() {
            return Err(Error::new(span, "`~[..]` needs a target"));
        }
        Ok(Self {
            rules,
            target: target.to_vec(),
            fmt,
            span,
        })
    }

    fn target(&self) -> Target<'_> {
        match self.target.as_slice() {
            [TokenTree::Punct(at), TokenTree::Ident(var)] if at.as_char() == '@' => {
                Target::Value(var)
            }
            [TokenTree::Ident(var)] => Target::Ident(var),
            _ => Target::Expr,
        }
    }

    fn is_plain(&self) -> bool {
        self.fmt.is_none() && self.rules.is_empty()
    }
}

/// Splits at top-level `:` that are not part of `::`.
fn split_colons(tts: &[TokenTree]) -> Vec<&[TokenTree]> {
    let mut parts = Vec::new();
    let mut start = 0;
    let is_colon =
        |tt: Option<&TokenTree>| matches!(tt, Some(TokenTree::Punct(p)) if p.as_char() == ':');
    for (i, tt) in tts.iter().enumerate() {
        let TokenTree::Punct(p) = tt else { continue };
        if p.as_char() != ':' {
            continue;
        }
        // `:` followed by `.`/`#`/`>` without a space is `Joint` too, so only
        // the `::` pair is excluded.
        let path_sep = (p.spacing() == Spacing::Joint && is_colon(tts.get(i + 1)))
            || (i > 0
                && matches!(&tts[i - 1], TokenTree::Punct(q) if q.as_char() == ':' && q.spacing() == Spacing::Joint));
        if !path_sep {
            parts.push(&tts[start..i]);
            start = i + 1;
        }
    }
    parts.push(&tts[start..]);
    parts
}

/// Token text; a string literal contributes its value.
fn spec_text(tts: &[TokenTree]) -> String {
    tts.iter()
        .map(|tt| match tt {
            TokenTree::Literal(lit) => match ::syn::Lit::new(lit.clone()) {
                ::syn::Lit::Str(s) => s.value(),
                _ => lit.to_string(),
            },
            other => other.to_string(),
        })
        .collect()
}

/// `<from> => <to>, ..`
fn parse_rules(tts: &[TokenTree], span: Span) -> Result<Vec<(String, String)>> {
    let mut rules = Vec::new();
    for rule in split_top_level(tts, ',') {
        let arrow = rule.windows(2).position(|w| {
            matches!(
                w,
                [TokenTree::Punct(eq), TokenTree::Punct(gt)]
                    if eq.as_char() == '=' && eq.spacing() == Spacing::Joint && gt.as_char() == '>'
            )
        });
        let Some(arrow) = arrow else {
            return Err(Error::new(span, "expected a rule `<from> => <to>`"));
        };
        let from = spec_text(&rule[..arrow]);
        if from.is_empty() {
            return Err(Error::new(span, "a rule needs a non-empty `<from>`"));
        }
        rules.push((from, spec_text(&rule[arrow + 2..])));
    }
    Ok(rules)
}

#[derive(Clone, Copy, PartialEq)]
enum Align {
    Left,
    Center,
    Right,
}

#[derive(Clone, Copy, PartialEq)]
enum Case {
    Snake,
    UpperSnake,
    Pascal,
    Camel,
    Lower,
    Upper,
}

#[derive(Clone, Copy, PartialEq)]
enum FmtKind {
    Display,
    Hex,
    UpperHex,
    Octal,
    Binary,
    Case(Case),
}

/// `[[fill]align][#][0][width][.precision][type]`
#[derive(Clone)]
struct FmtSpec {
    fill: char,
    align: Option<Align>,
    alternate: bool,
    zero: bool,
    width: usize,
    precision: Option<usize>,
    kind: FmtKind,
}

impl FmtSpec {
    fn parse(tts: &[TokenTree], span: Span) -> Result<Self> {
        let text = spec_text(tts);
        let chars: Vec<char> = text.chars().collect();
        let as_align = |c: char| match c {
            '<' => Some(Align::Left),
            '^' => Some(Align::Center),
            '>' => Some(Align::Right),
            _ => None,
        };
        let mut spec = Self {
            fill: ' ',
            align: None,
            alternate: false,
            zero: false,
            width: 0,
            precision: None,
            kind: FmtKind::Display,
        };
        let mut i = 0;
        if let Some(align) = chars.get(1).copied().and_then(as_align) {
            spec.fill = chars[0];
            spec.align = Some(align);
            i = 2;
        } else if let Some(align) = chars.first().copied().and_then(as_align) {
            spec.align = Some(align);
            i = 1;
        }
        if chars.get(i) == Some(&'#') {
            spec.alternate = true;
            i += 1;
        }
        if chars.get(i) == Some(&'0') {
            spec.zero = true;
            i += 1;
        }
        let digits = |i: &mut usize| -> Option<usize> {
            let start = *i;
            while chars.get(*i).is_some_and(char::is_ascii_digit) {
                *i += 1;
            }
            (start < *i).then(|| chars[start..*i].iter().collect::<String>().parse().ok())?
        };
        spec.width = digits(&mut i).unwrap_or(0);
        if chars.get(i) == Some(&'.') {
            i += 1;
            spec.precision = Some(digits(&mut i).ok_or_else(|| {
                Error::new(span, format!("`{text}`: expected a precision after `.`"))
            })?);
        }
        let kind: String = chars[i..].iter().collect();
        spec.kind = match kind.as_str() {
            "" => FmtKind::Display,
            "x" => FmtKind::Hex,
            "X" => FmtKind::UpperHex,
            "o" => FmtKind::Octal,
            "b" => FmtKind::Binary,
            "snake" => FmtKind::Case(Case::Snake),
            "upper_snake" => FmtKind::Case(Case::UpperSnake),
            "pascal" => FmtKind::Case(Case::Pascal),
            "camel" => FmtKind::Case(Case::Camel),
            "lower" => FmtKind::Case(Case::Lower),
            "upper" => FmtKind::Case(Case::Upper),
            other => {
                return Err(Error::new(
                    span,
                    format!(
                        "`{text}`: unknown format type `{other}`; expected `x`, `X`, `o`, `b`, `snake`, `upper_snake`, `pascal`, `camel`, `lower` or `upper`"
                    ),
                ));
            }
        };
        Ok(spec)
    }
}

// ── values and formatting ────────────────────────────────────────────────────

/// A marker's value before output.
#[derive(Debug, Clone)]
enum FVal {
    Int(i128, Option<IntTy>),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
    /// Rust tokens of a bound value (block only).
    Text(String),
}

impl FVal {
    fn from_marker(value: MarkerValue, ty: Option<IntTy>, span: Span) -> Result<Self> {
        Ok(match value {
            MarkerValue::Int(v) => {
                check_range(v, ty, span)?;
                Self::Int(v, ty)
            }
            MarkerValue::Float(f) => Self::Float(f),
            MarkerValue::Bool(b) => Self::Bool(b),
            MarkerValue::Char(c) => Self::Char(c),
            MarkerValue::Str(s) => Self::Str(s),
        })
    }

    /// A value's tokens read as a number/string/char literal where possible.
    fn classify(self) -> Self {
        let Self::Text(text) = &self else { return self };
        let Ok(ts) = text.parse::<TokenStream>() else {
            return self;
        };
        let tts: Vec<TokenTree> = ts.into_iter().collect();
        let (neg, lit) = match tts.as_slice() {
            [TokenTree::Literal(lit)] => (false, lit),
            [TokenTree::Punct(minus), TokenTree::Literal(lit)] if minus.as_char() == '-' => {
                (true, lit)
            }
            _ => return self,
        };
        match ::syn::Lit::new(lit.clone()) {
            ::syn::Lit::Int(int) => match parse_int_lit(lit, neg) {
                Ok((v, _)) => Self::Int(v, IntTy::from_name(int.suffix())),
                Err(_) => self,
            },
            ::syn::Lit::Float(float) => match float.base10_parse::<f64>() {
                Ok(f) => Self::Float(if neg { -f } else { f }),
                Err(_) => self,
            },
            ::syn::Lit::Str(s) if !neg => Self::Str(s.value()),
            ::syn::Lit::Char(c) if !neg => Self::Char(c.value()),
            _ => self,
        }
    }

    /// Unformatted text (for pasting).
    fn plain_text(&self) -> String {
        match self {
            Self::Int(v, _) => v.to_string(),
            Self::Float(f) => f.to_string(),
            Self::Bool(b) => b.to_string(),
            Self::Char(c) => c.to_string(),
            Self::Str(s) | Self::Text(s) => s.clone(),
        }
    }

    fn format(self, spec: &FmtSpec, span: Span) -> Result<String> {
        let val = self.classify();
        let bad = |what: &str| Err(Error::new(span, format!("format: {what}")));
        let (sign, body, numeric) = match (&val, spec.kind) {
            (
                FVal::Int(v, _),
                FmtKind::Display
                | FmtKind::Hex
                | FmtKind::UpperHex
                | FmtKind::Octal
                | FmtKind::Binary,
            ) => {
                if spec.precision.is_some() {
                    return bad("precision is not allowed for integers");
                }
                let abs = v.unsigned_abs();
                let (prefix, digits) = match spec.kind {
                    FmtKind::Hex => ("0x", format!("{abs:x}")),
                    FmtKind::UpperHex => ("0x", format!("{abs:X}")),
                    FmtKind::Octal => ("0o", format!("{abs:o}")),
                    FmtKind::Binary => ("0b", format!("{abs:b}")),
                    _ => {
                        if spec.alternate {
                            return bad("`#` needs `x`, `X`, `o` or `b`");
                        }
                        ("", abs.to_string())
                    }
                };
                let prefix = if spec.alternate { prefix } else { "" };
                (
                    format!("{}{prefix}", if *v < 0 { "-" } else { "" }),
                    digits,
                    true,
                )
            }
            (FVal::Float(f), FmtKind::Display) => {
                if spec.alternate {
                    return bad("`#` needs `x`, `X`, `o` or `b`");
                }
                let body = match spec.precision {
                    Some(p) => format!("{:.*}", p, f.abs()),
                    None => f.abs().to_string(),
                };
                (
                    if f.is_sign_negative() { "-" } else { "" }.to_owned(),
                    body,
                    true,
                )
            }
            (_, FmtKind::Hex | FmtKind::UpperHex | FmtKind::Octal | FmtKind::Binary) => {
                return bad("`x`, `X`, `o` and `b` need an integer");
            }
            (_, kind) => {
                if spec.alternate {
                    return bad("`#` needs `x`, `X`, `o` or `b`");
                }
                if spec.zero {
                    return bad("`0` padding needs a number");
                }
                let mut text = val.plain_text();
                if let FmtKind::Case(case) = kind {
                    text = convert_case(&text, case);
                }
                if let Some(p) = spec.precision {
                    text = text.chars().take(p).collect();
                }
                (String::new(), text, false)
            }
        };

        let len = sign.chars().count() + body.chars().count();
        if spec.width <= len {
            return Ok(sign + body.as_str());
        }
        let pad = spec.width - len;
        if spec.zero && numeric {
            // sign-aware zero padding (std): sign/prefix, zeros, digits
            return Ok(format!("{sign}{}{body}", "0".repeat(pad)));
        }
        let fill = spec.fill.to_string();
        let align = spec
            .align
            .unwrap_or(if numeric { Align::Right } else { Align::Left });
        let (left, right) = match align {
            Align::Left => (0, pad),
            Align::Right => (pad, 0),
            Align::Center => (pad / 2, pad - pad / 2),
        };
        Ok(format!(
            "{}{sign}{body}{}",
            fill.repeat(left),
            fill.repeat(right)
        ))
    }
}

/// Converts every run of `[A-Za-z0-9_]` (other characters are kept, so
/// `Foo::BarBaz` → `foo::bar_baz`).
fn convert_case(text: &str, case: Case) -> String {
    let mut out = String::with_capacity(text.len());
    let mut run = String::new();
    for c in text.chars() {
        if c.is_alphanumeric() || c == '_' {
            run.push(c);
        } else {
            convert_run(&run, case, &mut out);
            run.clear();
            out.push(c);
        }
    }
    convert_run(&run, case, &mut out);
    out
}

fn convert_run(run: &str, case: Case, out: &mut String) {
    if run.is_empty() {
        return;
    }
    match case {
        Case::Lower => return out.push_str(&run.to_lowercase()),
        Case::Upper => return out.push_str(&run.to_uppercase()),
        _ => {}
    }
    // keep leading/trailing underscores
    let core = run.trim_matches('_');
    let lead = run.len() - run.trim_start_matches('_').len();
    let trail = run.len() - run.trim_end_matches('_').len();
    out.push_str(&run[..lead]);

    let mut words: Vec<String> = Vec::new();
    for piece in core.split('_').filter(|p| !p.is_empty()) {
        let chars: Vec<char> = piece.chars().collect();
        let mut start = 0;
        for i in 1..chars.len() {
            let (prev, cur) = (chars[i - 1], chars[i]);
            let next_lower = chars.get(i + 1).is_some_and(|n| n.is_lowercase());
            let boundary = (cur.is_uppercase() && (prev.is_lowercase() || prev.is_ascii_digit()))
                || (cur.is_uppercase() && prev.is_uppercase() && next_lower);
            if boundary {
                words.push(chars[start..i].iter().collect());
                start = i;
            }
        }
        words.push(chars[start..].iter().collect());
    }
    let capitalize = |w: &str| {
        let mut chars = w.chars();
        chars.next().map_or_else(String::new, |first| {
            first
                .to_uppercase()
                .chain(chars.flat_map(char::to_lowercase))
                .collect()
        })
    };
    let joined = match case {
        Case::Snake => words
            .iter()
            .map(|w| w.to_lowercase())
            .collect::<Vec<_>>()
            .join("_"),
        Case::UpperSnake => words
            .iter()
            .map(|w| w.to_uppercase())
            .collect::<Vec<_>>()
            .join("_"),
        Case::Pascal => words.iter().map(|w| capitalize(w)).collect(),
        Case::Camel => words
            .iter()
            .enumerate()
            .map(|(i, w)| {
                if i == 0 {
                    w.to_lowercase()
                } else {
                    capitalize(w)
                }
            })
            .collect(),
        Case::Lower | Case::Upper => unreachable!(),
    };
    out.push_str(&joined);
    out.push_str(&run[run.len() - trail..]);
}

fn apply_rules(mut text: String, rules: &[(String, String)]) -> String {
    for (from, to) in rules {
        text = text.replace(from.as_str(), to);
    }
    text
}

/// Output of a standalone marker.
fn standalone_tokens(val: FVal, spec: &BracketSpec) -> Result<TokenStream> {
    let span = spec.span;
    if spec.is_plain() {
        return match val {
            FVal::Int(v, ty) => MarkerValue::Int(v).to_tokens(ty, span),
            FVal::Float(f) => MarkerValue::Float(f).to_tokens(None, span),
            FVal::Bool(b) => MarkerValue::Bool(b).to_tokens(None, span),
            FVal::Char(c) => MarkerValue::Char(c).to_tokens(None, span),
            FVal::Str(s) => MarkerValue::Str(s).to_tokens(None, span),
            FVal::Text(t) => raw_tokens(&t, span),
        };
    }
    let suffix = match &val {
        FVal::Int(_, ty) => *ty,
        _ => None,
    };
    let fmt = spec.fmt.as_ref().expect("a non-plain spec has a fmt part");
    let text = apply_rules(val.format(fmt, span)?, &spec.rules);
    emit_text(&text, suffix, span)
}

/// Formatted text as tokens: a (negative) number literal — integers get
/// `suffix` —, an identifier, or else any Rust expression.
fn emit_text(text: &str, suffix: Option<IntTy>, span: Span) -> Result<TokenStream> {
    let invalid = || {
        Error::new(
            span,
            format!("`{text}` is neither a literal, an identifier nor an expression"),
        )
    };
    let ts: TokenStream = text.parse().map_err(|_| invalid())?;
    let mut tts: Vec<TokenTree> = ts.into_iter().collect();
    let literal_at = match tts.as_slice() {
        [TokenTree::Literal(_)] => Some(0),
        [TokenTree::Punct(minus), TokenTree::Literal(_)] if minus.as_char() == '-' => Some(1),
        _ => None,
    };
    if let (Some(at), Some(ty)) = (literal_at, suffix) {
        if let TokenTree::Literal(lit) = &tts[at] {
            if let ::syn::Lit::Int(int) = ::syn::Lit::new(lit.clone()) {
                if int.suffix().is_empty() {
                    let suffixed = format!("{lit}{}", ty.as_str());
                    if let Some(TokenTree::Literal(new)) = suffixed
                        .parse::<TokenStream>()
                        .ok()
                        .and_then(|ts| ts.into_iter().next())
                    {
                        tts[at] = TokenTree::Literal(new);
                    }
                }
            }
        }
    }
    let valid = literal_at.is_some()
        || matches!(tts.as_slice(), [TokenTree::Ident(_)])
        || ::syn::parse_str::<::syn::Expr>(text).is_ok();
    if !valid {
        return Err(invalid());
    }
    Ok(tts
        .into_iter()
        .map(|mut tt| {
            tt.set_span(span);
            tt
        })
        .collect())
}

/// Text pasted onto a prefix. Without a `.` rule a `.` becomes `_`; a `-`
/// left over is an error.
fn paste_text(val: FVal, spec: Option<&BracketSpec>, span: Span) -> Result<String> {
    let (text, rules): (String, &[(String, String)]) = match spec {
        Some(BracketSpec {
            fmt: Some(fmt),
            rules,
            ..
        }) => (val.format(fmt, span)?, rules),
        Some(spec) => (val.plain_text(), &spec.rules),
        None => (val.plain_text(), &[]),
    };
    let mut text = apply_rules(text, rules);
    if !rules.iter().any(|(from, _)| from == ".") {
        text = text.replace('.', "_");
    }
    if text.contains('-') {
        return Err(Error::new(
            span,
            format!(
                "cannot paste `{text}` into an identifier; replace the sign with a rule, e.g. `~[- => n : X :]`"
            ),
        ));
    }
    Ok(text)
}

// ── resolution ───────────────────────────────────────────────────────────────

/// Where a marker is resolved.
#[derive(Clone, Copy)]
enum Ctx<'a> {
    /// Inside an `expr`/`enum` value; only the index exists.
    Template(IndexVal),
    /// In the block.
    Block(&'a Frames, &'a [Subst]),
}

impl Ctx<'_> {
    fn index(self) -> IndexVal {
        match self {
            Self::Template(index) => index,
            Self::Block(_, row) => row_index(row),
        }
    }
}

fn resolve(
    spec: &BracketSpec,
    marker: Marker<'_>,
    ctx: Ctx<'_>,
    eval: &dyn MarkerEval,
) -> Result<FVal> {
    let index = ctx.index();
    let span = spec.span;
    let int = |index: IndexVal| FVal::Int(index.value, index.ty);
    match (spec.target(), ctx) {
        (Target::Ident(var), _) if var == marker.var() => Ok(int(index)),
        (Target::Ident(var), Ctx::Block(frames, row)) if lookup(&frames.vars, var).is_some() => {
            Ok(cell_value(&row[lookup(&frames.vars, var).unwrap()], false))
        }
        (Target::Value(var), Ctx::Block(frames, row)) => match lookup(&frames.vars, var) {
            Some(at) => Ok(cell_value(&row[at], true)),
            None => Err(Error::new(
                var.span(),
                format!("`@{var}`: not a bound variable"),
            )),
        },
        (Target::Value(_), Ctx::Template(_)) => Err(Error::new(
            span,
            "`@X` (the value) is only available in the block",
        )),
        (Target::Ident(_) | Target::Expr, _) => {
            let inlined: Vec<TokenTree> =
                inline_markers(spec.target.iter().cloned().collect(), marker)?
                    .into_iter()
                    .collect();
            let text = rhai_text(&inlined, true);
            FVal::from_marker(eval.eval(&text, marker.var(), index, span)?, index.ty, span)
        }
    }
}

/// `value`: the bound value rather than the single binding's index.
fn cell_value(cell: &Subst, value: bool) -> FVal {
    match cell {
        Subst::Index(index) => FVal::Int(index.value, index.ty),
        Subst::Raw(text) => FVal::Text(text.clone()),
        Subst::Single { value: text, .. } if value => FVal::Text(text.clone()),
        Subst::Single { index, .. } => FVal::Int(index.value, index.ty),
    }
}

/// Replaces nested markers inside a `~[<expr>]` by the variable (index) or a
/// parenthesized sub-expression.
fn inline_markers(stream: TokenStream, marker: Marker<'_>) -> Result<TokenStream> {
    let mut tokens = Vec::from_iter(stream);
    let mut i = 0;
    while i < tokens.len() {
        if let Some([TokenTree::Punct(tilde), target]) = tokens.get(i..i + 2) {
            if tilde.as_char() == '~' {
                let replacement = match marker.hit(target) {
                    Some(MarkerHit::Plain(span)) => {
                        let mut var = marker.var().clone();
                        var.set_span(span);
                        Some(TokenTree::Ident(var))
                    }
                    Some(MarkerHit::Bracket(stream, span)) => {
                        let spec = BracketSpec::parse(stream, span)?;
                        if !spec.is_plain() {
                            return Err(Error::new(
                                span,
                                "formats cannot be nested inside `~[..]`",
                            ));
                        }
                        match spec.target() {
                            Target::Value(_) => {
                                return Err(Error::new(span, "`@X` cannot be used inside `~[..]`"));
                            }
                            Target::Ident(var) if var == marker.var() => {
                                let mut var = var.clone();
                                var.set_span(span);
                                Some(TokenTree::Ident(var))
                            }
                            _ => {
                                let inner =
                                    inline_markers(spec.target.into_iter().collect(), marker)?;
                                let mut group = Group::new(Delimiter::Parenthesis, inner);
                                group.set_span(span);
                                Some(TokenTree::Group(group))
                            }
                        }
                    }
                    None => None,
                };
                if let Some(replacement) = replacement {
                    tokens.splice(i..i + 2, iter::once(replacement));
                    i += 1;
                    continue;
                }
            }
        }
        if let TokenTree::Group(group) = &mut tokens[i] {
            let span = group.span();
            *group = Group::new(group.delimiter(), inline_markers(group.stream(), marker)?);
            group.set_span(span);
        }
        i += 1;
    }
    Ok(TokenStream::from_iter(tokens))
}

/// Value and output of the marker `hit` (after a `~`) for pasting.
fn marker_paste(
    hit: MarkerHit,
    marker: Marker<'_>,
    ctx: Ctx<'_>,
    eval: &dyn MarkerEval,
) -> Result<String> {
    match hit {
        MarkerHit::Plain(span) => {
            let index = ctx.index();
            paste_text(FVal::Int(index.value, index.ty), None, span)
        }
        MarkerHit::Bracket(stream, span) => {
            let spec = BracketSpec::parse(stream, span)?;
            let val = resolve(&spec, marker, ctx, eval)?;
            paste_text(val, Some(&spec), span)
        }
    }
}

fn marker_standalone(
    hit: MarkerHit,
    marker: Marker<'_>,
    ctx: Ctx<'_>,
    eval: &dyn MarkerEval,
) -> Result<TokenStream> {
    match hit {
        MarkerHit::Plain(span) => Ok(ctx.index().to_tokens(span)),
        MarkerHit::Bracket(stream, span) => {
            let spec = BracketSpec::parse(stream, span)?;
            let val = resolve(&spec, marker, ctx, eval)?;
            standalone_tokens(val, &spec)
        }
    }
}

/// Replaces index markers inside one value template: standalone `~M` → value
/// tokens, `Prefix~M` → pasted identifier.
pub fn substitute_markers(
    body: TokenStream,
    marker: Marker<'_>,
    index: IndexVal,
    eval: &dyn MarkerEval,
) -> Result<TokenStream> {
    let ctx = Ctx::Template(index);
    let mut tokens = Vec::from_iter(body);

    let mut i = 0;
    while i < tokens.len() {
        if let Some([first, TokenTree::Punct(tilde), target]) = tokens.get(i..i + 3) {
            if tilde.as_char() == '~' {
                if let (Some(prefix), Some(hit)) = (prefix_ident(first), marker.hit(target)) {
                    let fragment = marker_paste(hit, marker, ctx, eval)?;
                    let ident = make_ident(&format!("{prefix}{fragment}"), prefix.span())?;
                    tokens.splice(i..i + 3, iter::once(TokenTree::Ident(ident)));
                    continue;
                }
            }
        }

        if let Some([TokenTree::Punct(tilde), target]) = tokens.get(i..i + 2) {
            if tilde.as_char() == '~' {
                if let Some(hit) = marker.hit(target) {
                    let new_tokens = marker_standalone(hit, marker, ctx, eval)?;
                    let before = tokens.len();
                    tokens.splice(i..i + 2, new_tokens);
                    i += tokens.len() + 2 - before;
                    continue;
                }
            }
        }

        if let TokenTree::Group(group) = &mut tokens[i] {
            let original_span = group.span();
            let content = substitute_markers(group.stream(), marker, index, eval)?;
            *group = Group::new(group.delimiter(), content);
            group.set_span(original_span);
        }

        i += 1;
    }

    Ok(TokenStream::from_iter(tokens))
}

// ─────────────────────────────────────────────────────────────────────────────
// Block substitution
// ─────────────────────────────────────────────────────────────────────────────

/// One element after the script ran: its value text and, if enumerated, its
/// index.
#[derive(Debug, Clone)]
pub struct ValueItem {
    pub text: String,
    pub index: Option<IndexVal>,
}

/// What a bound variable is replaced with in one iteration.
#[derive(Debug, Clone)]
pub enum Subst {
    /// `N` of a `(I, N)` binding: value text (re-lexed at every use).
    Raw(String),
    /// `I` of a `(I, N)` binding.
    Index(IndexVal),
    /// `N` of a single binding. `tuple` (values enumerated) makes `N` the
    /// `(index, value)` tuple; `~[N]` yields `index` either way.
    Single {
        index: IndexVal,
        value: String,
        tuple: bool,
    },
}

impl Subst {
    fn to_tokens(&self, span: Span) -> Result<TokenStream> {
        match self {
            Self::Raw(text)
            | Self::Single {
                value: text,
                tuple: false,
                ..
            } => raw_tokens(text, span),
            Self::Index(index) => Ok(index.to_tokens(span)),
            Self::Single {
                index,
                value,
                tuple: true,
            } => {
                let mut comma = Punct::new(',', Spacing::Alone);
                comma.set_span(span);
                let mut inner = index.to_tokens(span);
                inner.extend(iter::once(TokenTree::Punct(comma)));
                inner.extend(raw_tokens(value, span)?);
                let mut group = Group::new(Delimiter::Parenthesis, inner);
                group.set_span(span);
                Ok(TokenStream::from(TokenTree::Group(group)))
            }
        }
    }

    /// Text pasted by `Prefix~X`.
    fn ident_fragment(&self, span: Span) -> Result<Cow<'_, str>> {
        match self {
            Self::Raw(text)
            | Self::Single {
                value: text,
                tuple: false,
                ..
            } => Ok(Cow::Borrowed(text)),
            Self::Index(index) => index.ident_fragment(span).map(Cow::Owned),
            Self::Single { tuple: true, .. } => Err(Error::new(
                span,
                "cannot paste an `(index, value)` tuple into an identifier; use `~[N]` for the index or bind `(I, N)`",
            )),
        }
    }
}

/// Per-iteration substitution table: `vars.len()` cells per row, row-major.
/// `vars[0]` is the index variable of the marker (`I` of a pair, or `N`).
#[derive(Debug)]
pub struct Frames {
    vars: Vec<Ident>,
    cells: Vec<Subst>,
    bracket: bool,
}

impl Frames {
    #[inline]
    fn rows(&self) -> ::std::slice::ChunksExact<'_, Subst> {
        // `vars` holds 1 or 2 idents, never 0.
        self.cells.chunks_exact(self.vars.len())
    }

    #[inline]
    fn marker(&self) -> Marker<'_> {
        if self.bracket {
            Marker::Bracket(&self.vars[0])
        } else {
            Marker::Ident(&self.vars[0])
        }
    }
}

#[inline]
fn row_index(row: &[Subst]) -> IndexVal {
    match &row[0] {
        Subst::Index(index) | Subst::Single { index, .. } => *index,
        Subst::Raw(_) => unreachable!("cell 0 is the index (pair) or the single binding"),
    }
}

/// Builds the substitution table. Elements either all carry an index
/// (enumerated) or none does (implicit `.enumerate()` by position).
pub fn build_frames(binding: &Binding, items: Vec<ValueItem>) -> Result<Frames> {
    let implicit = binding.implicit();
    let enumerated = match (
        items.iter().any(|it| it.index.is_some()),
        items.iter().all(|it| it.index.is_some()),
    ) {
        (true, false) => {
            return Err(Error::new(
                implicit.span,
                "some values are enumerated and others are not (e.g. after `.map(..)` dropped the index)",
            ));
        }
        (any, _) => any,
    };
    let index_of = |k: usize, index: Option<IndexVal>| -> Result<IndexVal> {
        match index {
            None => implicit.index(k),
            Some(mut index) => {
                if index.ty.is_none() && implicit.ty.is_some() {
                    index.ty = implicit.ty;
                    check_range(index.value, index.ty, implicit.span)?;
                }
                Ok(index)
            }
        }
    };

    Ok(match binding {
        Binding::Single(var) => Frames {
            vars: vec![var.clone()],
            cells: items
                .into_iter()
                .enumerate()
                .map(|(k, item)| {
                    Ok(Subst::Single {
                        index: index_of(k, item.index)?,
                        value: item.text,
                        tuple: enumerated,
                    })
                })
                .collect::<Result<_>>()?,
            bracket: true,
        },
        Binding::Pair { index, value, .. } => {
            let mut cells = Vec::with_capacity(items.len() * 2);
            for (k, item) in items.into_iter().enumerate() {
                cells.push(Subst::Index(index_of(k, item.index)?));
                cells.push(Subst::Raw(item.text));
            }
            Frames {
                vars: vec![index.clone(), value.clone()],
                cells,
                bracket: false,
            }
        }
    })
}

pub fn repeat(frames: &Frames, body: &TokenStream, eval: &dyn MarkerEval) -> Result<TokenStream> {
    let mut repeated = TokenStream::new();
    for row in frames.rows() {
        repeated.extend(substitute_value(frames, row, body.clone(), eval)?);
    }
    Ok(repeated)
}

#[inline]
fn lookup(vars: &[Ident], ident: &Ident) -> Option<usize> {
    vars.iter().position(|v| v == ident)
}

/// `Ident` or a group holding exactly one `Ident`.
fn prefix_ident(tt: &TokenTree) -> Option<Ident> {
    match tt {
        TokenTree::Ident(ident) => Some(ident.clone()),
        TokenTree::Group(group) => single_ident(group.stream()),
        _ => None,
    }
}

/// `Prefix~X` / `Prefix~[..]` → pasted identifier.
///
/// `Prefix` may itself be a bound variable (`N~I`); it then contributes its own
/// fragment.
fn paste(
    window: &[TokenTree],
    frames: &Frames,
    row: &[Subst],
    eval: &dyn MarkerEval,
) -> Result<Option<Ident>> {
    let [first, TokenTree::Punct(tilde), target] = window else {
        return Ok(None);
    };
    if tilde.as_char() != '~' {
        return Ok(None);
    }
    let Some(prefix) = prefix_ident(first) else {
        return Ok(None);
    };
    let vars = &frames.vars;

    let fragment: Cow<'_, str> = if let TokenTree::Ident(ident) = target {
        match lookup(vars, ident) {
            Some(at) => row[at].ident_fragment(ident.span())?,
            None => return Ok(None),
        }
    } else if let Some(hit @ MarkerHit::Bracket(..)) = frames.marker().hit(target) {
        Cow::Owned(marker_paste(
            hit,
            frames.marker(),
            Ctx::Block(frames, row),
            eval,
        )?)
    } else {
        return Ok(None);
    };

    let mut text = match lookup(vars, &prefix) {
        Some(p) => row[p].ident_fragment(prefix.span())?.into_owned(),
        None => prefix.to_string(),
    };
    text.push_str(&fragment);
    make_ident(&text, prefix.span()).map(Some)
}

fn substitute_value(
    frames: &Frames,
    row: &[Subst],
    body: TokenStream,
    eval: &dyn MarkerEval,
) -> Result<TokenStream> {
    let mut tokens = Vec::from_iter(body);
    let vars = &frames.vars;

    let mut i = 0;
    while i < tokens.len() {
        // Paste onto a prefix. Not advancing `i` allows chains like `Foo~I~N`;
        // each paste removes two tokens, so this terminates.
        if let Some(window) = tokens.get(i..i + 3) {
            if let Some(ident) = paste(window, frames, row, eval)? {
                tokens.splice(i..i + 3, iter::once(TokenTree::Ident(ident)));
                continue;
            }
        }

        // Standalone `~[..]` marker.
        if let Some([TokenTree::Punct(tilde), target]) = tokens.get(i..i + 2) {
            if tilde.as_char() == '~' {
                if let Some(hit @ MarkerHit::Bracket(..)) = frames.marker().hit(target) {
                    let new_tokens =
                        marker_standalone(hit, frames.marker(), Ctx::Block(frames, row), eval)?;
                    let before = tokens.len();
                    tokens.splice(i..i + 2, new_tokens);
                    i += tokens.len() + 2 - before;
                    continue;
                }
            }
        }

        // Substitute a variable by itself, e.g. `N`.
        let hit = match &tokens[i] {
            TokenTree::Ident(ident) => lookup(vars, ident).map(|at| (at, ident.span())),
            _ => None,
        };
        if let Some((at, span)) = hit {
            let new_tokens = row[at].to_tokens(span)?;
            let before = tokens.len();
            tokens.splice(i..i + 1, new_tokens);
            // Skip the inserted tokens: substituted values are never re-scanned.
            i += tokens.len() + 1 - before;
            continue;
        }

        // Recursively substitute content nested in a group.
        if let TokenTree::Group(group) = &mut tokens[i] {
            let original_span = group.span();
            let content = substitute_value(frames, row, group.stream(), eval)?;
            *group = Group::new(group.delimiter(), content);
            group.set_span(original_span);
        }

        i += 1;
    }

    Ok(TokenStream::from_iter(tokens))
}

pub fn expand_repetitions(
    frames: &Frames,
    body: TokenStream,
    found_repetition: &mut bool,
    eval: &dyn MarkerEval,
) -> Result<TokenStream> {
    let mut tokens = Vec::from_iter(body);

    // Look for `#(...)*` or `#(...)#`.
    let mut i = 0;
    while i < tokens.len() {
        if let TokenTree::Group(group) = &mut tokens[i] {
            let content = expand_repetitions(frames, group.stream(), found_repetition, eval)?;
            let original_span = group.span();
            *group = Group::new(group.delimiter(), content);
            group.set_span(original_span);
            i += 1;
            continue;
        }
        if i + 3 > tokens.len() {
            i += 1;
            continue;
        }
        if let Some(template) = enter_repetition(&tokens[i..i + 3]) {
            *found_repetition = true;
            let mut repeated = Vec::new();
            for row in frames.rows() {
                repeated.extend(substitute_value(frames, row, template.clone(), eval)?);
            }
            let repeated_len = repeated.len();
            tokens.splice(i..i + 3, repeated);
            i += repeated_len;
            continue;
        }
        if let Some(template) = enter_single(&tokens[i..i + 3]) {
            *found_repetition = true;
            let before = tokens.len();
            tokens.splice(i..i + 3, template);
            // Skip the whole verbatim segment so nested `#(...)*` stay untouched.
            i += tokens.len() + 3 - before;
            continue;
        }
        // Normal token
        i += 1;
        continue;
    }

    Ok(TokenStream::from_iter(tokens))
}

fn raw_tokens(text: &str, span: Span) -> Result<TokenStream> {
    let ts = text
        .parse::<TokenStream>()
        .map_err(|e| Error::new(span, format!("`{text}` is not a valid token stream: {e}")))?;
    Ok(ts
        .into_iter()
        .map(|mut t| {
            t.set_span(span);
            t
        })
        .collect())
}

fn make_ident(text: &str, span: Span) -> Result<Ident> {
    let mut iter = text.parse::<TokenStream>().ok().into_iter().flatten();
    match (iter.next(), iter.next()) {
        (Some(TokenTree::Ident(mut ident)), None) => {
            ident.set_span(span);
            Ok(ident)
        }
        _ => Err(Error::new(
            span,
            format!("`{text}` is not a valid identifier"),
        )),
    }
}

fn single_ident(stream: TokenStream) -> Option<Ident> {
    let mut iter = stream.into_iter();
    match (iter.next(), iter.next()) {
        (Some(TokenTree::Ident(ident)), None) => Some(ident),
        _ => None,
    }
}

fn enter_repetition(tokens: &[TokenTree]) -> Option<TokenStream> {
    assert!(tokens.len() == 3);
    match &tokens[0] {
        TokenTree::Punct(punct) if punct.as_char() == '#' => {}
        _ => return None,
    }
    match &tokens[2] {
        TokenTree::Punct(punct) if punct.as_char() == '*' => {}
        _ => return None,
    }
    match &tokens[1] {
        TokenTree::Group(group) if group.delimiter() == Delimiter::Parenthesis => {
            Some(group.stream())
        }
        _ => None,
    }
}

fn enter_single(tokens: &[TokenTree]) -> Option<TokenStream> {
    assert!(tokens.len() == 3);
    match &tokens[0] {
        TokenTree::Punct(punct) if punct.as_char() == '#' => {}
        _ => return None,
    }
    match &tokens[2] {
        TokenTree::Punct(punct) if punct.as_char() == '#' => {}
        _ => return None,
    }
    match &tokens[1] {
        TokenTree::Group(group) if group.delimiter() == Delimiter::Parenthesis => {
            Some(group.stream())
        }
        _ => None,
    }
}
