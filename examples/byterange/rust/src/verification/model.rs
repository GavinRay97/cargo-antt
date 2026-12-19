// The model uses unbounded naturals. Requested describes membership directly,
// independently of how the implementation computes the exclusive endpoint.
enum Request {
    Closed(Nat, Nat),
    Opened(Nat),
    Suffix(Nat),
}

#[spec]
fn Requested(n: Nat, q: Request, i: Nat) -> Prop {
    match q {
        Closed(a, b) => i < n && a <= i && i <= b,
        Opened(a) => i < n && a <= i,
        Suffix(k) => i < n && n <= i + k,
    }
}

#[spec]
fn Fits(n: Nat, a: Nat, b: Nat) -> Prop {
    a < b && b <= n
}

// File size, first byte, exclusive endpoint.
type Span = (Nat, Nat, Nat);

#[spec]
fn Certificate(n: Nat, q: Request, result: Option<Span>) -> Prop {
    match result {
        None => forall(|i: Nat| implies(Requested(n, q, i), False)),
        Some(s) => {
            s.0 == n
                && Fits(n, s.1, s.2)
                && forall(|i: Nat| iff(s.1 <= i && i < s.2, Requested(n, q, i)))
        }
    }
}

#[spec]
fn interval(n: Nat, a: Nat, b: Nat) -> Option<Span> {
    if a < b { Some((n, a, b)) } else { None }
}

#[spec]
fn plan(n: Nat, q: Request) -> Option<Span> {
    match q {
        Closed(a, b) => interval(n, a, min(n, b + 1)),
        Opened(a) => interval(n, a, n),
        Suffix(k) => interval(n, n - k, n),
    }
}

#[proof]
#[requires(bound, b <= n)]
#[requires(exact, forall(|i: Nat| iff(a <= i && i < b, Requested(n, q, i))))]
#[ensures(Certificate(n, q, interval(n, a, b)))]
fn interval_correct(n: Nat, q: Request, a: Nat, b: Nat) {
    grind()
}

#[proof]
#[ensures(Certificate(n, q, plan(n, q)))]
fn plan_correct(n: Nat, q: Request) {
    match q {
        Closed(a, b) => interval_correct(n, Closed(a, b), a, min(n, b + 1), omega(), |i| grind()),
        Opened(a) => interval_correct(n, Opened(a), a, n, omega(), |i| grind()),
        Suffix(k) => interval_correct(n, Suffix(k), n - k, n, omega(), |i| grind()),
    }
}
