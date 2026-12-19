// These views use real fields from the translated implementation.
// Both resource endpoints project the same ID and attempt.
#[spec]
fn rank(a: rust::Attempt) -> Nat {
    match a {
        rust::Attempt::First => 1,
        rust::Attempt::Second => 2,
        rust::Attempt::Third => 3,
    }
}

#[spec]
fn job(j: rust::Job) -> Job {
    (j.id, rank(j.attempt))
}

#[spec]
fn key(j: Job) -> Seq<Nat> {
    [j.0, j.1]
}

#[spec]
fn payload(d: rust::Delivery) -> Seq<Nat> {
    match d {
        rust::Delivery(None) => [],
        rust::Delivery(Some((b, t))) => key(job(t.job)),
    }
}
