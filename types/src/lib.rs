use ::proc_macro2::{Delimiter, Group, Spacing};
use ::proc_macro2::{Ident, Span, TokenStream, TokenTree};
use ::std::iter::{self, FromIterator};
use ::std::mem;
use ::syn::spanned::Spanned;
use ::syn::{
    Error, Result, Token,
    parse::{Parse, ParseStream},
};

#[derive(Debug)]
#[repr(C)]
pub struct SeqInput {
    pub ident: Ident,
    pub script: TokenStream,
    pub block: TokenStream,
}

impl Parse for SeqInput {
    fn parse(input: ParseStream) -> Result<Self> {
        let ident: Ident = input.parse()?;
        input.parse::<Token![in]>()?;
        let (script, block) = input.step(|cursor| {
            let mut cur = *cursor;
            let mut script = TokenStream::new();
            let mut block: Option<TokenTree> = None;

            while let Some((tt, next)) = cur.token_tree() {
                if let Some(ref mut block) = block {
                    let old_block = mem::replace(block, tt.clone());
                    script.extend(std::iter::once(old_block));
                } else {
                    block = Some(tt.clone());
                }
                cur = next;
            }
            Ok(((script, block), cur))
        })?;

        let Some(block) = block else {
            return Err(Error::new(Span::call_site(), "Expected block"));
        };
        let TokenTree::Group(block) = block else {
            return Err(Error::new(block.span(), "Expected block"));
        };

        Ok(SeqInput {
            ident,
            script,
            block: block.stream(),
        })
    }
}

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

impl SciptType {
    fn is_rhai(&self) -> bool {
        matches!(self, SciptType::Rhai(_))
    }
    fn push(&mut self, c: char) {
        match self {
            Self::Rhai(str) => str.push(c),
            Self::Enum(token_trees) => {
                let ts: TokenStream = c.to_string().parse().unwrap();
                token_trees.extend(ts.into_iter());
            }
            Self::Expr(token_trees) => {
                let ts: TokenStream = c.to_string().parse().unwrap();
                token_trees.extend(ts.into_iter());
            }
        }
    }
    fn push_str<A: AsRef<str>>(&mut self, s: A) {
        match self {
            Self::Rhai(str) => str.push_str(s.as_ref()),
            Self::Enum(token_trees) => {
                let ts: TokenStream = s.as_ref().parse().unwrap();
                token_trees.extend(ts.into_iter());
            }
            Self::Expr(token_trees) => {
                let ts: TokenStream = s.as_ref().parse().unwrap();
                token_trees.extend(ts.into_iter());
            }
        }
    }
    fn push_self(&mut self, other: &Self) {
        match (self, other) {
            (Self::Rhai(s1), Self::Rhai(s2)) => s1.push_str(s2),
            (Self::Enum(t1) | Self::Expr(t1), Self::Enum(t2) | Self::Expr(t2)) => {
                t1.extend(t2.iter().cloned())
            }
            (Self::Rhai(se), Self::Enum(token_trees) | Self::Expr(token_trees)) => {
                let mut s = String::new();
                for tt in token_trees {
                    s.push_str(&tt.to_string());
                    s.push(' ');
                }
                se.push_str(&s);
            }
            (Self::Enum(token_trees) | Self::Expr(token_trees), Self::Rhai(se)) => {
                let ts: TokenStream = se.parse().unwrap();
                token_trees.extend(ts.into_iter());
            }
        }
    }
}

pub fn rewrite_script(script: TokenStream) -> SciptType {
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

    // Look for `&"..."&`.
    let tokens = Vec::from_iter(script);

    let special = tokens
        .get(0..=1)
        .map(|t| {
            t.iter().enumerate().find_map(|(pos, tt)| {
                if let TokenTree::Ident(i) = tt {
                    match i.to_string().to_lowercase().as_str() {
                        "enum" => Some((pos, true)),
                        "expr" | "struct" | "block" | "val" | "value" => Some((pos, false)),
                        _ => None,
                    }
                } else {
                    None
                }
            })
        })
        .flatten();

    if let Some((pos, true)) = special {
        // This is expected to be only one TokenTree::Group after the "enum" ident.
        let variants = tokens.into_iter().skip(pos + 1).collect::<Vec<_>>();

        if variants.len() == 1 {
            if let TokenTree::Group(group) = variants.into_iter().next().unwrap() {
                let enum_variants = group.stream().into_iter().filter(
                |tt| !matches!(tt, TokenTree::Punct(p) if p.as_char() == ',' || p.as_char() == ';'),
            ).collect::<Vec<_>>();
                return SciptType::Enum(enum_variants);
            }
        }
        panic!("Bad enum syntax");
    }
    if let Some((pos, false)) = special {
        // This is expected to be only one TokenTree::Group after the "enum" ident.
        let variants = tokens.into_iter().skip(pos + 1).collect::<Vec<_>>();

        if variants.len() == 1 {
            if let TokenTree::Group(group) = variants.into_iter().next().unwrap() {
                let mut exprs = Vec::new();

                let mut stream = group.stream().into_iter();

                let mut c_tt: Option<TokenStream> = None;
                while let Some(tt) = stream.next() {
                    if let Some(ref mut stream) = c_tt {
                        if matches!(&tt, TokenTree::Punct(p) if p.as_char() == ',' || p.as_char() == ';')
                        {
                            exprs.push(TokenTree::Group(Group::new(
                                Delimiter::None,
                                std::mem::take(stream),
                            )));
                        } else {
                            stream.extend(::std::iter::once(tt));
                        }
                    } else {
                        c_tt = Some({
                            let mut ts = TokenStream::new();
                            ts.extend(::std::iter::once(tt));
                            ts
                        });
                    }
                }

                if let Some(ref mut stream) = c_tt {
                    if !stream.is_empty() {
                        exprs.push(TokenTree::Group(Group::new(
                            Delimiter::None,
                            std::mem::take(stream),
                        )));
                    }
                }

                return SciptType::Expr(exprs);
            }
        }
        panic!("Bad expr syntax");
    }

    let mut output: SciptType = SciptType::Rhai(String::new());
    let mut i = 0;
    while i < tokens.len() {
        if let TokenTree::Group(group) = &tokens[i] {
            match group.delimiter() {
                Delimiter::Parenthesis => {
                    output.push('(');
                }
                Delimiter::Brace => {
                    output.push('{');
                }
                Delimiter::Bracket => {
                    output.push('[');
                }
                Delimiter::None => {}
            }
            output.push(' ');
            output.push_self(&rewrite_script(group.stream()));
            match group.delimiter() {
                Delimiter::Parenthesis => {
                    output.push(')');
                }
                Delimiter::Brace => {
                    output.push('}');
                }
                Delimiter::Bracket => {
                    output.push(']');
                }
                Delimiter::None => {}
            }
            output.push(' ');
            i += 1;
            continue;
        }
        if i + 3 <= tokens.len() {
            if let Some(backtick_str) = and_str(&tokens[i..i + 3]) {
                output.push_str(&backtick_str);
                output.push(' ');
                i += 3;
                continue;
            }
        }

        match &tokens[i] {
            TokenTree::Group(_) => {
                unreachable!();
            }
            TokenTree::Ident(i) => {
                output.push_str(&i.to_string());
                output.push(' ');
            }
            TokenTree::Punct(p) => {
                output.push_str(&p.to_string());
                match p.spacing() {
                    Spacing::Alone => {
                        output.push(' ');
                    }
                    Spacing::Joint => {}
                }
            }
            TokenTree::Literal(l) => {
                output.push_str(&l.to_string());
                output.push(' ');
            }
        }
        i += 1;
    }
    output
}

pub fn repeat(var: &Ident, list: &[String], body: &TokenStream) -> TokenStream {
    let mut repeated = TokenStream::new();
    for value in list {
        repeated.extend(substitute_value(var, value, body.clone()));
    }
    repeated
}

fn substitute_value(var: &Ident, value: &str, body: TokenStream) -> TokenStream {
    let mut tokens = Vec::from_iter(body);

    let mut i = 0;
    while i < tokens.len() {
        // Substitute our variable by itself, e.g. `N`.
        let replace = match &tokens[i] {
            TokenTree::Ident(ident) => ident.to_string() == var.to_string(),
            _ => false,
        };
        if replace {
            let original_span = tokens[i].span();

            let new_tokens = value.parse::<TokenStream>().unwrap();

            tokens.splice(
                i..i + 1,
                new_tokens.into_iter().map(|mut t| {
                    t.set_span(original_span);
                    t
                }),
            );

            continue;
        }

        // Substitute our variable concatenated onto some prefix, `Prefix~N`.
        if i + 3 <= tokens.len() {
            let prefix = match &tokens[i..i + 3] {
                [first, TokenTree::Punct(tilde), TokenTree::Ident(ident)]
                    if tilde.as_char() == '~' && ident.to_string() == var.to_string() =>
                {
                    match first {
                        TokenTree::Ident(ident) => Some(ident.clone()),
                        TokenTree::Group(group) => {
                            let mut iter = group.stream().into_iter().fuse();
                            match (iter.next(), iter.next()) {
                                (Some(TokenTree::Ident(ident)), None) => Some(ident),
                                _ => None,
                            }
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(prefix) = prefix {
                let concat = format!("{}{}", prefix, value);
                let ident = Ident::new(&concat, prefix.span());
                tokens.splice(i..i + 3, iter::once(TokenTree::Ident(ident)));
                i += 1;
                continue;
            }
        }

        // Recursively substitute content nested in a group.
        if let TokenTree::Group(group) = &mut tokens[i] {
            let original_span = group.span();
            let content = substitute_value(var, value, group.stream());
            *group = Group::new(group.delimiter(), content);
            group.set_span(original_span);
        }

        i += 1;
    }

    TokenStream::from_iter(tokens)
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

pub fn expand_repetitions(
    var: &Ident,
    range: &[String],
    body: TokenStream,
    found_repetition: &mut bool,
) -> TokenStream {
    let mut tokens = Vec::from_iter(body);

    // Look for `#(...)*` or `#(...)#`.
    let mut i = 0;
    while i < tokens.len() {
        if let TokenTree::Group(group) = &mut tokens[i] {
            let content = expand_repetitions(var, range, group.stream(), found_repetition);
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
            for value in range {
                repeated.extend(substitute_value(var, &value, template.clone()));
            }
            let repeated_len = repeated.len();
            tokens.splice(i..i + 3, repeated);
            i += repeated_len;
            continue;
        }
        if let Some(template) = enter_single(&tokens[i..i + 3]) {
            tokens.splice(i..i + 3, template);
            *found_repetition = true;
            i += 1;
            continue;
        }
        // Normal token
        i += 1;
        continue;
    }

    TokenStream::from_iter(tokens)
}
