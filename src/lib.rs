//! [![github]](https://github.com/ervanalb/super-seq-macro)&ensp;[![crates-io]](https://crates.io/crates/super-seq-macro)&ensp;[![docs-rs]](https://docs.rs/super-seq-macro)
//!
//! [github]: https://img.shields.io/badge/github-8da0cb?style=for-the-badge&labelColor=555555&logo=github
//! [crates-io]: https://img.shields.io/badge/crates.io-fc8d62?style=for-the-badge&labelColor=555555&logo=rust
//! [docs-rs]: https://img.shields.io/badge/docs.rs-66c2a5?style=for-the-badge&labelColor=555555&logo=docs.rs
//!
//! <br>
//!
//! # For-loops over any iterable in a macro
//!
//! This crate provides a `seq!` macro to repeat a fragment of source code and
//! substitute into each repetition a value of your choosing,
//! drawn from an iterable [RHAI](https://rhai.rs/) expression.
//!
//! This is mostly compatible with the [seq-macro](https://github.com/dtolnay/seq-macro) crate.
//!
//! ```
//! use super_seq_macro::seq;
//!
//! fn main() {
//!     let tuple = (1000, 100, 10);
//!     let mut sum = 0;
//!
//!     // Expands to:
//!     //
//!     //     sum += tuple.0;
//!     //     sum += tuple.1;
//!     //     sum += tuple.2;
//!     //
//!     // This cannot be written using an ordinary for-loop because elements of
//!     // a tuple can only be accessed by their integer literal index, not by a
//!     // variable.
//!     seq!(N in 0..=2 {
//!         sum += tuple.N;
//!     });
//!
//!     assert_eq!(sum, 1110);
//! }
//! ```
//!
//! - If the input tokens contain a section surrounded by `#(` ... `)*` then
//!   only that part is repeated.
//!
//! - The numeric counter can be pasted onto the end of some prefix to form
//!   sequential identifiers.
//!
//! ```
//! use super_seq_macro::seq;
//!
//! seq!(N in 64..=127 {
//!     #[derive(Debug)]
//!     enum Demo {
//!         // Expands to Variant64, Variant65, ...
//!         #(
//!             Variant~N,
//!         )*
//!     }
//! });
//!
//! fn main() {
//!     assert_eq!("Variant99", format!("{:?}", Demo::Variant99));
//! }
//! ```
//!
//! - RHAI provides functional tools like `.filter()` and `.map()` on arrays.
//!
//! ```
//! use super_seq_macro::seq;
//!
//! seq!(A in 0..3 {#(
//!     const WITHOUT_~A: [u32; 2] = seq!(B in (0..3).collect().filter(|x| x != A) {
//!         [ #( B, )* ]
//!     });
//! )*});
//!
//! assert_eq!(WITHOUT_0, [1, 2]);
//! assert_eq!(WITHOUT_1, [0, 2]);
//! assert_eq!(WITHOUT_2, [0, 1]);
//! ```
//!
//! - Since the backtick character is not available, the syntax `&"..."&` is provided for string
//!   interpolation.
//!
//! ```
//! use super_seq_macro::seq;
//!
//! seq!(P in (0x000..0x00F).collect()
//!     .map(|x| x.to_hex().to_upper()) // Convert to uppercase hex
//!     .map(|x| "000".sub_string(&"${x}"&.len()) + &"${x}"&) // Pad on the left with zeros
//!     {
//!     // expands to structs Pin000, ..., Pin009, Pin00A, ..., Pin00F
//!     struct Pin~P;
//! });
//! ```
//!
//! - If the input tokens contain a section surrounded by `#(` ... `)#` then
//!   that part is taken verbatim and not repeated.
//!   Markers such as`#(`...`)*` within that segment are ignored
//!   (this can be useful for nesting `seq!` invocations.)
//!
//! - The source may be followed by a method chain that runs in rhai, for every
//!   mode (rhai, `enum[..]`, `expr[..]`, and `expr(<single expr>)`):
//!   - `.enumerate(..)` enumerates the values. Bind index and value as `(I, N)`,
//!     or bind a single ident to get the `(index, value)` tuple. `(I, N)`
//!     without it behaves like `.enumerate()`.
//!   - `.repeat(n)` repeats the whole list (`A, B, A, B`), `.rev()` reverses it.
//!   - Any other rhai array method (`filter`, `map`, `retain`, `sort`, ..)
//!     works too. Closures see `expr`/`enum` values as rhai data (struct
//!     literals as maps, arrays/tuples as arrays, literals as numbers/strings,
//!     paths as strings); enumerated elements are `(index, value)` pairs, which
//!     `|(i, x)| ..` destructures. The emitted code keeps the original tokens.
//!
//!   | `.enumerate(..)` argument     | indices                 |
//!   |-------------------------------|-------------------------|
//!   | *(empty)*                     | `0, 1, 2, ..`           |
//!   | `-20`                         | `-20, -19, -18, ..`     |
//!   | `(20).rev()`                  | `20, 19, 18, ..`        |
//!   | `(20).interleave(5)`          | `20, 25, 30, ..`        |
//!   | `(-20).interleave(5).rev()`   | `-20, -25, -30, ..`     |
//!
//!   `step` is an alias of `interleave`; `-20.rev()` reads as `(-20).rev()`.
//!   Indices are unsuffixed literals unless a suffix (`20i64`, `.step(5i64)`) or
//!   an annotation (`(I: i64, N)`) names the type; all named types must agree and
//!   every index is range-checked.
//!
//!   Indices are positional: an element gets the index of its position when it
//!   is *frozen* — at `.repeat(n)`, before any other rhai method, or at the end.
//!   Frozen elements keep their index (`filter` survivors, `repeat` copies); a
//!   later `.enumerate(..)` re-indexes them by position.
//!
//! ```
//! use super_seq_macro::seq;
//!
//! #[derive(Debug, PartialEq)]
//! struct Foo {
//!     bar: u8,
//! }
//!
//! seq!((I, N) in expr[Foo { bar: 0 }, Foo { bar: 1 }].enumerate((20).interleave(5)) {
//!     #( const FOO_~I: (i32, Foo) = (I, N); )*
//! });
//!
//! assert_eq!(FOO_20, (20, Foo { bar: 0 }));
//! assert_eq!(FOO_25, (25, Foo { bar: 1 }));
//! ```
//!
//! - Index markers inside `expr`/`enum` values and in the block: `~I` for a
//!   `(I, N)` binding, `~[N]` for a single binding `N`, and `~[<rhai expr>]`
//!   (e.g. `~[N + 20]`, nested markers allowed) for both. A value's marker is
//!   resolved when the element is frozen. An identifier in front pastes:
//!   `enum[Var~I]` → `Var0`, `S~[N + 1]` → `S1`. Not available inside rhai code.
//!
//! ```
//! use super_seq_macro::seq;
//!
//! struct Foo {
//!     bar: i32,
//! }
//!
//! seq!(N in expr[Foo { bar: ~[N] }, Foo { bar: ~[N] + 2 }]
//!     .enumerate((-20).step(5).rev())
//!     .filter(|(index, foo)| index != foo.bar)
//! {
//!     let (index, foo) = N; // only the second element survives
//!     assert_eq!((index, foo.bar), (-25, -23));
//! });
//!
//! seq!(N in expr(Foo { bar: ~[N - 1] }).enumerate((-20).step(5).rev()).repeat(3) {
//!     let (index, foo) = N; // -20/-21, -25/-26, -30/-31
//!     assert_eq!(foo.bar, index - 1);
//! });
//! ```
//!
//! - Formats: `~[target : fmt]` and `~[rules : target : fmt]`.
//!   - `target`: the index variable, an expression, a bound variable (block;
//!     for `(I, N)`, `N` is the value) or `@X`, the value of `X` (block; for a
//!     single binding `~[N]` is the index, `~[@N]` its value).
//!   - `fmt`: `[[fill]align][#][0][width][.precision][type]` as in `std::fmt`,
//!     with `type` one of `x X o b` or a case conversion: `snake`,
//!     `upper_snake`, `pascal`, `camel`, `lower`, `upper` (applied per
//!     identifier, so `Foo::BarBaz` → `foo::bar_baz`). Negative numbers in
//!     `x o b` are written as sign and magnitude (`-0x1f`), not two's complement.
//!   - `rules`: `<from> => <to>, ..` text replacements on the result, e.g.
//!     `~[- => n : I : 03]` turns -7 into `n07`.
//!   - Pasted (`Var~[I: 03]` → `Var007`): a `.` becomes `_` unless a rule
//!     handles it; a remaining `-` is an error.
//!   - Standalone: a number literal (integers keep the index type's suffix),
//!     else an identifier, else any Rust expression (`~[I: #x]` → `0x1f`,
//!     `~[@N: snake]` → `foo_bar`).
//!
//! ```
//! use super_seq_macro::seq;
//!
//! seq!((I, N) in enum[FooBar, HttpServer].enumerate(7) {
//!     // `~["_"]` pastes a literal `_` between two markers
//!     #( fn get_~[N: snake]~["_"]~[I: 03]() -> u32 { ~[I: #x] } )*
//! });
//!
//! assert_eq!(get_foo_bar_007(), 0x7);
//! assert_eq!(get_http_server_008(), 0x8);
//! ```

#![doc(html_root_url = "https://docs.rs/seq-macro/0.3.5")]
#![allow(
    clippy::cast_lossless,
    clippy::cast_possible_truncation,
    clippy::derive_partial_eq_without_eq,
    clippy::into_iter_without_iter,
    clippy::let_underscore_untyped,
    clippy::needless_doctest_main,
    clippy::single_match_else,
    clippy::wildcard_imports
)]

mod pipeline;

use ::proc_macro2::TokenStream;
use ::super_seq_macro_types::{SeqInput, build_frames, expand_repetitions, plan_script, repeat};
use ::syn::spanned::Spanned;
use ::syn::{Error, Result, parse_macro_input};

#[proc_macro]
pub fn seq(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let input = parse_macro_input!(input as SeqInput);

    let output = seq_impl(input).unwrap_or_else(Error::into_compile_error);
    proc_macro::TokenStream::from(output)
}

fn seq_impl(
    SeqInput {
        binding,
        script,
        block,
    }: SeqInput,
) -> Result<TokenStream> {
    let script_span = script.span();

    // `<source> .method(..)*`: the chain runs in rhai (see `pipeline`); a bare
    // `expr[..]`/`enum[..]` list skips rhai entirely.
    let plan = plan_script(&binding, script)?;
    let eval = pipeline::Evaluator::default();
    let items = pipeline::run(&binding, plan, script_span, &eval)?;

    let frames = build_frames(&binding, items)?;
    let mut found_repetition = false;
    let expanded = expand_repetitions(&frames, block.clone(), &mut found_repetition, &eval)?;
    if found_repetition {
        Ok(expanded)
    } else {
        // If no `#(...)*`, repeat the entire body.
        repeat(&frames, &block, &eval)
    }
}

#[cfg(test)]
mod test {
    use crate::seq_impl;
    use proc_macro2::TokenStream;
    use quote::quote;
    use super_seq_macro_types::{SciptType, SeqInput, rewrite_script};

    fn expand(inp: TokenStream) -> String {
        seq_impl(syn::parse2(inp).unwrap()).unwrap().to_string()
    }

    /// For inputs with `#(..)*` / `#(..)#`, which `quote!` would interpret itself.
    fn ts(src: &str) -> TokenStream {
        src.parse().unwrap()
    }

    /// `true` if parsing or expansion fails.
    fn fails(inp: TokenStream) -> bool {
        syn::parse2::<SeqInput>(inp).map_or(true, |input| seq_impl(input).is_err())
    }

    /// Indices produced by `.enumerate(#args)` over three elements.
    fn indices(args: TokenStream) -> String {
        expand(quote! { (I, N) in enum[A, B, C].enumerate(#args) { I, } })
    }

    #[test]
    fn test_string_rewrite() {
        let inp = quote! {
            let a = (
                $"${x}"$
            );
        };

        let result = rewrite_script(inp);
        assert_eq!(result, SciptType::Rhai("let a = ( `${x}` ) ; ".to_string()));
    }

    #[test]
    fn test_range() {
        let inp = quote! {
            A in 0..3 {
                println("{}", A);
            }
        };

        let result = seq_impl(syn::parse2(inp).unwrap()).unwrap();
        assert_eq!(
            result.to_string(),
            "println (\"{}\" , 0) ; println (\"{}\" , 1) ; println (\"{}\" , 2) ;"
        );
    }
    #[test]
    fn test_range_neg() {
        let inp = quote! {
            A in -3..-1 {
                println("{}", A);
            }
        };
        let result = seq_impl(syn::parse2(inp).unwrap()).unwrap();
        assert_eq!(
            result.to_string(),
            "println (\"{}\" , - 3) ; println (\"{}\" , - 2) ;"
        );
    }
    #[test]
    fn test_range_ops() {
        let inp = quote! {
            A in 3+1..=1+5 {
                println("{}", A);
            }
        };
        let result = seq_impl(syn::parse2(inp).unwrap()).unwrap();
        assert_eq!(
            result.to_string(),
            "println (\"{}\" , 4) ; println (\"{}\" , 5) ; println (\"{}\" , 6) ;"
        );
    }

    #[test]
    fn test_int_array() {
        let inp = quote! {
            A in [0,1,2] {
                println("{}", A);
            }
        };

        let result = seq_impl(syn::parse2(inp).unwrap()).unwrap();
        assert_eq!(
            result.to_string(),
            "println (\"{}\" , 0) ; println (\"{}\" , 1) ; println (\"{}\" , 2) ;"
        );
    }
    #[test]
    fn test_int_array_neg() {
        let inp = quote! {
            A in [-0,-1,-2] {
                println("{}", A);
            }
        };

        let result = seq_impl(syn::parse2(inp).unwrap()).unwrap();
        assert_eq!(
            result.to_string(),
            "println (\"{}\" , 0) ; println (\"{}\" , - 1) ; println (\"{}\" , - 2) ;"
        );
    }
    #[test]
    fn test_enum_variant_array_neg() {
        let inp = quote! {
            N in enum[A, B, C] {
                let _ = E::N;
            }
        };

        let result = seq_impl(syn::parse2(inp).unwrap());

        if let Ok(result) = result {
            println!("{}", result.to_string());
        }

        /* assert_eq!(
            result.to_string(),
            "println (\"{}\" , 0) ; println (\"{}\" , - 1) ; println (\"{}\" , - 2) ;"
        ); */
    }

    #[test]
    fn test_str_array() {
        let inp = quote! {
            A in (0..3).collect().map(|x| &"${x}"&) {
                println("{}", A);
            }
        };

        let result = seq_impl(syn::parse2(inp).unwrap()).unwrap();
        assert_eq!(
            result.to_string(),
            "println (\"{}\" , 0) ; println (\"{}\" , 1) ; println (\"{}\" , 2) ;"
        );
    }

    #[test]
    fn test_expr_array() {
        let inp = quote! {
            N in [Test { a: true, b: [0i32; 16] }] {
                let _ = N ;
            }
        };

        let result = seq_impl(syn::parse2(inp).unwrap());

        if let Ok(result) = result {
            println!("{}", result.to_string());
        } else {
            println!("Error: {:?}", result.err());
        }

        /* assert_eq!(
            result.to_string(),
            "println (\"{}\" , 0) ; println (\"{}\" , - 1) ; println (\"{}\" , - 2) ;"
        ); */
    }

    #[test]
    fn enumerate_expr_pair() {
        assert_eq!(
            expand(quote! {
                (I, N) in expr[Foo { bar: 0, baz: ["a", "b"] }, Foo { bar: 1, baz: ["c", "d"]}].enumerate() {
                    let foo = N;
                    let index = I;
                }
            }),
            quote! {
                let foo = Foo { bar: 0, baz: ["a", "b"] }; let index = 0;
                let foo = Foo { bar: 1, baz: ["c", "d"] }; let index = 1;
            }
            .to_string()
        );
    }

    #[test]
    fn enumerate_modifiers() {
        assert_eq!(indices(quote!()), quote!(0, 1, 2,).to_string());
        assert_eq!(indices(quote!(-20)), quote!(-20, -19, -18,).to_string());
        assert_eq!(indices(quote!(20)), quote!(20, 21, 22,).to_string());
        assert_eq!(indices(quote!((20).rev())), quote!(20, 19, 18,).to_string());
        assert_eq!(
            indices(quote!((-20).rev())),
            quote!(-20, -21, -22,).to_string()
        );
        assert_eq!(
            indices(quote!((20).interleave(5))),
            quote!(20, 25, 30,).to_string()
        );
        let rev_step = quote!(-20, -25, -30,).to_string();
        assert_eq!(indices(quote!((-20).interleave(5).rev())), rev_step);
        assert_eq!(indices(quote!((-20).rev().interleave(5))), rev_step);
        assert_eq!(indices(quote!(-20.step(5).rev())), rev_step);
        assert_eq!(indices(quote!(((-20).rev()).step(5))), rev_step);
        assert_eq!(
            indices(quote!((0).step(-5))),
            quote!(0, -5, -10,).to_string()
        );
        assert_eq!(
            indices(quote!((0).rev().rev())),
            quote!(0, 1, 2,).to_string()
        );
    }

    #[test]
    fn enumerate_typed() {
        assert_eq!(
            indices(quote!(20i64)),
            quote!(20i64, 21i64, 22i64,).to_string()
        );
        assert_eq!(
            indices(quote!((-1).step(2i8))),
            quote!(-1i8, 1i8, 3i8,).to_string()
        );
        assert_eq!(
            expand(quote! { (I: u8, N) in enum[A, B] { I, } }),
            quote!(0u8, 1u8,).to_string()
        );
        assert_eq!(
            expand(quote! { (I: i64, N) in enum[A, B].enumerate(-3i64) { I, } }),
            quote!(-3i64, -2i64,).to_string()
        );
    }

    #[test]
    fn enumerate_single_tuple() {
        assert_eq!(
            expand(quote! { X in enum[A, B].enumerate(5) { X, } }),
            quote!((5, A), (6, B),).to_string()
        );
    }

    #[test]
    fn enumerate_pair_implicit() {
        assert_eq!(
            expand(quote! { (I, N) in enum[A, B] { (I, N), } }),
            quote!((0, A), (1, B),).to_string()
        );
    }

    #[test]
    fn enumerate_rhai() {
        assert_eq!(
            expand(quote! { (I, N) in (0..3).enumerate(10) { [I, N], } }),
            quote!([10, 0], [11, 1], [12, 2],).to_string()
        );
        assert_eq!(
            expand(quote! { N in 0..2 { N, } }),
            quote!(0, 1,).to_string()
        );
    }

    #[test]
    fn enumerate_paste() {
        assert_eq!(
            expand(ts(
                "(I, N) in enum[A, B].enumerate(3) { #( struct S~I; struct N~I; struct S~N~I; )* }"
            )),
            quote! { struct S3; struct A3; struct SA3; struct S4; struct B4; struct SB4; }
                .to_string()
        );
    }

    #[test]
    fn verbatim_segment_untouched() {
        assert_eq!(
            expand(ts("N in enum[A, B] { #( x(#( N )*) )# #( N, )* }")),
            ts("x(#( N )*) A, B,").to_string()
        );
    }

    #[test]
    fn enumerate_errors() {
        // out of range for the annotated / suffixed type
        assert!(fails(quote! { (I: u8, N) in enum[A].enumerate(-1) { I } }));
        assert!(fails(
            quote! { (I, N) in enum[A, B].enumerate(255u8) { I } }
        ));
        // conflicting types
        assert!(fails(
            quote! { (I, N) in enum[A].enumerate(1i32.step(2i64)) { I } }
        ));
        assert!(fails(
            quote! { (I: i64, N) in enum[A].enumerate(1i32) { I } }
        ));
        // bad modifiers
        assert!(fails(
            quote! { (I, N) in enum[A].enumerate((0).step(0)) { I } }
        ));
        assert!(fails(
            quote! { (I, N) in enum[A].enumerate((0).step(1).step(2)) { I } }
        ));
        assert!(fails(
            quote! { (I, N) in enum[A].enumerate((0).foo()) { I } }
        ));
        assert!(fails(quote! { (I, N) in enum[A].enumerate(1.5) { I } }));
        assert!(fails(quote! { (I: f32, N) in enum[A] { I } }));
        assert!(fails(quote! { (N, N) in enum[A] { N } }));
        // pasting
        assert!(fails(
            quote! { (I, N) in enum[A].enumerate(-1) { struct S~I; } }
        ));
        assert!(fails(quote! { X in enum[A].enumerate() { struct S~X; } }));
    }

    #[test]
    fn markers_in_values() {
        // single binding, explicit enumerate: own index per element
        assert_eq!(
            expand(quote! {
                N in expr[Foo { bar: ~[N], baz: ["a", "b"] }, Foo { bar: ~[N], baz: ["c", "d"]}]
                    .enumerate((-20).interleave(5).rev())
                {
                    let (index, foo) = N;
                }
            }),
            quote! {
                let (index, foo) = (-20, Foo { bar: -20, baz: ["a", "b"] });
                let (index, foo) = (-25, Foo { bar: -25, baz: ["c", "d"] });
            }
            .to_string()
        );
        // single binding, implicit enumerate: `N` stays the plain value
        assert_eq!(
            expand(quote! { N in expr[Foo { bar: ~[N] }, Foo { bar: ~[N] }] { N, } }),
            quote!(Foo { bar: 0 }, Foo { bar: 1 },).to_string()
        );
        // pair binding: `~I`, typed
        assert_eq!(
            expand(quote! { (I: i64, N) in expr[[~I; 2], ~I * 2].enumerate(-3) { N, } }),
            quote!([-3i64; 2], -2i64 * 2,).to_string()
        );
        // enum mode: paste and standalone; separator-less lists still split per token
        assert_eq!(
            expand(quote! { (I, N) in enum[Var~I, Other~I].enumerate(3) { N, } }),
            quote!(Var3, Other4,).to_string()
        );
        assert_eq!(
            expand(quote! { N in enum[A B C] { N, } }),
            quote!(A, B, C,).to_string()
        );
    }

    #[test]
    fn marker_in_block() {
        assert_eq!(
            expand(quote! { N in enum[A, B] { (~[N], N), } }),
            quote!((0, A), (1, B),).to_string()
        );
        assert_eq!(
            expand(quote! { N in enum[A, B].enumerate(5) { ~[N], } }),
            quote!(5, 6,).to_string()
        );
        assert_eq!(
            expand(quote! { N in enum[A, B] { struct S~[N]; } }),
            quote!(
                struct S0;
                struct S1;
            )
            .to_string()
        );
    }

    #[test]
    fn marker_errors() {
        // rhai scripts run before indices exist
        assert!(fails(quote! { (I, N) in [~I, 2] { N } }));
        assert!(fails(quote! { N in [1, ~[N]] { N } }));
        // `~[N]` belongs to single bindings
        assert!(fails(quote! { (I, N) in enum[A] { ~[N] } }));
        // negative paste inside values
        assert!(fails(quote! { (I, N) in enum[Var~I].enumerate(-1) { N } }));
    }

    #[test]
    fn chain_user_examples() {
        // filter after enumerate: markers frozen with the enumerate indices
        assert_eq!(
            expand(quote! {
                N in expr[Foo { bar: ~[N] }, Foo { bar: ~[N]+2 }]
                    .enumerate((-20).interleave(5).rev())
                    .filter(|(index, foo)| index != foo.bar)
                {
                    let (index, foo) = N;
                }
            }),
            quote! { let (index, foo) = (-25, Foo { bar: -25 + 2 }); }.to_string()
        );
        // repeat before enumerate: markers see 0, 1, 2
        assert_eq!(
            expand(quote! {
                N in expr(Foo { bar: ~[N] }).repeat(3).enumerate((-20).interleave(5).rev()) { N, }
            }),
            quote!(
                (-20, Foo { bar: 0 }),
                (-25, Foo { bar: 1 }),
                (-30, Foo { bar: 2 }),
            )
            .to_string()
        );
        // repeat after enumerate: the sequence continues
        assert_eq!(
            expand(quote! {
                N in expr(Foo { bar: ~[N-1] }).enumerate((-20).interleave(5).rev()).repeat(3) { N, }
            }),
            quote!(
                (-20, Foo { bar: -21 }),
                (-25, Foo { bar: -26 }),
                (-30, Foo { bar: -31 }),
            )
            .to_string()
        );
    }

    #[test]
    fn marker_expressions() {
        assert_eq!(
            expand(quote! {
                N in expr(~[N + { if ~[N] % 2 == 0 { 1 } else { 2 } }]).repeat(3) { N, }
            }),
            quote!(1, 3, 3,).to_string()
        );
        assert_eq!(
            expand(quote! { (I: i64, N) in enum[A, B] { let _ = ~[I * 10]; struct S~[I + 1]; } }),
            quote! { let _ = 0i64; struct S1; let _ = 10i64; struct S2; }.to_string()
        );
    }

    #[test]
    fn chain_semantics() {
        // rhai source, pair binding, filter keeps indices
        assert_eq!(
            expand(
                quote! { (I, N) in (0..10).enumerate().filter(|(i, x)| x % 3 == 0) { (I, N), } }
            ),
            quote!((0, 0), (3, 3), (6, 6), (9, 9),).to_string()
        );
        // value-level rev is positional
        assert_eq!(
            expand(quote! { (I, N) in enum[A, B, C].enumerate().rev() { (I, N), } }),
            quote!((0, C), (1, B), (2, A),).to_string()
        );
        // repeat order and frozen copies
        assert_eq!(
            expand(quote! { N in expr[A, B].repeat(2) { N, } }),
            quote!(A, B, A, B,).to_string()
        );
        assert_eq!(
            expand(
                quote! { (I, N) in enum[A, B].enumerate(10).filter(|(i, x)| true).repeat(2) { I, } }
            ),
            quote!(10, 11, 10, 11,).to_string()
        );
        // closures see struct fields
        assert_eq!(
            expand(quote! { N in expr[Foo { a: 1 }, Foo { a: 2 }].filter(|f| f.a > 1) { N, } }),
            quote!(Foo { a: 2 },).to_string()
        );
    }

    #[test]
    fn chain_errors() {
        assert!(fails(quote! { N in expr(a, b) { N } }));
        assert!(fails(quote! { N in enum[A].repeat(-1) { N } }));
        assert!(fails(quote! { N in enum[A].rev(1) { N } }));
        assert!(fails(quote! { N in enum[A].repeat() { N } }));
        // rhai cannot read `Foo::new()`
        assert!(fails(
            quote! { N in expr[Foo::new()].filter(|f| f.a > 1) { N } }
        ));
        // markers are not available inside rhai closures
        assert!(fails(quote! { N in enum[A].filter(|x| ~[N] > 0) { N } }));
    }

    #[test]
    fn formats() {
        // paste: zero padding, fill, rules, float precision
        assert_eq!(
            expand(quote! { (I, N) in enum[A, B].enumerate(7) { struct S~[I: 03]; } }),
            quote! { struct S007; struct S008; }.to_string()
        );
        assert_eq!(
            expand(quote! { (I, N) in enum[A].enumerate(12) { struct S~[I: _>4]; } }),
            quote! { struct S__12; }.to_string()
        );
        assert_eq!(
            expand(quote! { (I, N) in enum[A].enumerate(-7) { struct S~[- => n : I : 03]; } }),
            quote! { struct Sn07; }.to_string()
        );
        assert_eq!(
            expand(quote! { N in enum[A] { struct S~[N + 1.5 : .2]; } }),
            quote! { struct S1_50; }.to_string()
        );
        // value in templates
        assert_eq!(
            expand(quote! { (I, N) in enum[Var~[I:02x]].enumerate(10) { N, } }),
            quote!(Var0a,).to_string()
        );
        // standalone: int literals (with the index type), floats, identifiers
        assert_eq!(
            expand(ts("(I, N) in enum[A].enumerate(31) { let _ = ~[I: #x]; }")),
            quote! { let _ = 0x1f; }.to_string()
        );
        assert_eq!(
            expand(ts(
                "(I: u8, N) in enum[A].enumerate(31) { let _ = ~[I:#X]; }"
            )),
            quote! { let _ = 0x1Fu8; }.to_string()
        );
        assert_eq!(
            expand(quote! { N in enum[A, B] { let _ = ~[N * 10 : 03]; } }),
            quote! { let _ = 000; let _ = 010; }.to_string()
        );
        assert_eq!(
            expand(quote! { N in enum[A] { let _ = ~[N + 1.5 : .2]; } }),
            quote! { let _ = 1.50; }.to_string()
        );
        // case conversion of values
        assert_eq!(
            expand(quote! { (I, N) in enum[FooBar, HTTPServer] { fn get_~[N: snake]() {} } }),
            quote! { fn get_foo_bar() {} fn get_http_server() {} }.to_string()
        );
        assert_eq!(
            expand(quote! { N in enum[FooBar] { let _ = ~[@N: upper_snake]; } }),
            quote! { let _ = FOO_BAR; }.to_string()
        );
        assert_eq!(
            expand(
                quote! { (I, N) in enum[foo_bar] { type T = ~[N: pascal]; let _ = ~[N: camel]; } }
            ),
            quote! { type T = FooBar; let _ = fooBar; }.to_string()
        );
    }

    #[test]
    fn format_errors() {
        assert!(fails(quote! { (I, N) in enum[A] { struct S~[I: q]; } }));
        assert!(fails(quote! { (I, N) in enum[A] { struct S~[I: .2]; } }));
        assert!(fails(quote! { (I, N) in enum[A] { struct S~[N: x]; } }));
        assert!(fails(
            quote! { (I, N) in enum[A].enumerate(-1) { struct S~[I: 03]; } }
        ));
        assert!(fails(quote! { N in expr[~[@N]] { N } }));
        assert!(fails(quote! { N in enum[A] { let _ = ~[a : b : c : d]; } }));
    }
}
