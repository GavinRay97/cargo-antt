//! Attribute shorthands that expand to `#[cfg_attr(antt, antt::<name>(...))]`.
//!
//! Normal Cargo builds erase the resulting `cfg(antt)` attributes completely.
//! Under `cargo antt`, Charon sees the exact same `#[antt::*]` tool attributes
//! that zero-dependency crates can write directly.

extern crate proc_macro;

use proc_macro::{Delimiter, Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};

fn emit(name: &str, attr: TokenStream, item: TokenStream) -> TokenStream {
    let span = Span::call_site();
    let mut inner = TokenStream::new();
    inner.extend([
        TokenTree::Ident(Ident::new("antt", span)),
        TokenTree::Punct(Punct::new(',', Spacing::Alone)),
        TokenTree::Ident(Ident::new("antt", span)),
        TokenTree::Punct(Punct::new(':', Spacing::Joint)),
        TokenTree::Punct(Punct::new(':', Spacing::Alone)),
        TokenTree::Ident(Ident::new(name, span)),
    ]);
    if !attr.is_empty() {
        inner.extend([TokenTree::Group(Group::new(Delimiter::Parenthesis, attr))]);
    }

    let mut out = TokenStream::new();
    out.extend([
        TokenTree::Punct(Punct::new('#', Spacing::Alone)),
        TokenTree::Group(Group::new(
            Delimiter::Bracket,
            [
                TokenTree::Ident(Ident::new("cfg_attr", span)),
                TokenTree::Group(Group::new(Delimiter::Parenthesis, inner)),
            ]
            .into_iter()
            .collect(),
        )),
    ]);
    out.extend(item);
    out
}

macro_rules! antt_attrs {
    ($($name:ident),* $(,)?) => {
        $(
            #[proc_macro_attribute]
            pub fn $name(attr: TokenStream, item: TokenStream) -> TokenStream {
                emit(stringify!($name), attr, item)
            }
        )*
    };
}

antt_attrs!(
    verify, requires, ensures, proof, fuel, invariant, linear, key, produces, consumes, transfers
);
