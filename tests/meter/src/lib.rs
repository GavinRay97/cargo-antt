use antt_macros::{consumes, ensures, invariant, key, linear, produces, requires, transfers, verify};

#[verify]
#[requires(a < u64::MAX)]
#[ensures(result == a + 1)]
pub fn increment(a: u64) -> u64 {
    a + 1
}

#[invariant(value.used <= value.capacity)]
pub struct Meter {
    pub used: u64,
    pub capacity: u64,
}

#[verify]
#[requires(m.used < m.capacity)]
#[ensures(result.used == old(m).used + 1)]
pub fn charge(m: &mut Meter) {
    m.used += 1;
}

#[linear]
#[key([ value.amount ])]
#[invariant(value.amount <= 100)]
pub struct Permit {
    amount: u64,
}

#[verify]
#[produces]
#[requires(amount <= 100)]
#[ensures((result.amount == amount) && (events == [ Acquire([ amount ]) ]))]
pub fn issue(amount: u64) -> Permit {
    Permit { amount }
}

#[verify]
#[consumes]
#[ensures((result == permit.amount) && (events == [ Release([ permit.amount ]) ]))]
pub fn redeem(permit: Permit) -> u64 {
    permit.amount
}

#[verify]
#[requires(amount <= 100)]
#[ensures((result == amount) && (events == [ Acquire([ amount ]), Release([ amount ]) ]))]
pub fn process(amount: u64) -> u64 {
    let token = issue(amount);
    let moved = forward(token);
    redeem(moved)
}

#[verify]
#[transfers]
#[ensures((result == token) && (events == []))]
pub fn forward(token: Permit) -> Permit {
    token
}
