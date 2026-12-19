#[spec]
fn request(q: rust::Request) -> Request {
    match q {
        rust::Request::Closed(x, y) => Closed(x, y),
        rust::Request::Open(x) => Opened(x),
        rust::Request::Suffix(x) => Suffix(x),
    }
}

#[spec]
fn read_view(r: Option<rust::Span>) -> Option<Span> {
    match r {
        None => None,
        Some(rust::Span(n, a, count)) => Some((n, a, a + count)),
    }
}

#[spec]
fn exact(n: Nat, a: Nat, b: Nat) -> Out<Option<rust::Span>> {
    good(if a < b {
        Some(rust::Span(n, a, b - a))
    } else {
        None
    })
}

#[proof]
#[requires(bound, b <= n)]
#[ensures(exec::Span::new(n, a, b) == exact(n, a, b))]
fn construct(n: Nat, a: Nat, b: Nat) {}

#[spec]
fn ValidSpan(r: Option<rust::Span>) -> Prop {
    valid_option(inv_RSpan, r)
}

#[proof]
#[requires(bound, n <= u64::MAX)]
#[ensures(post(exec::Request::resolve(q, n),
    |r, es| ValidSpan(r) && read_view(r) == plan(n, request(q))))]
fn to_plan(q: rust::Request, n: Nat) {}
