// A sequence lemma independent of the applications. The right argument of
// append is empty, so induction on the left argument supplies the missing fact.
#[proof]
#[induct(xs)]
#[ensures(concat(xs, []) == xs)]
fn append_empty(xs: Seq<Nat>) {}

#[proof]
#[induct(i, xs)]
#[ensures(get_elem(xs, i) == get_elem(drop(i, xs), 0))]
fn lookup_suffix(i: Nat, xs: Seq<Nat>) {}
