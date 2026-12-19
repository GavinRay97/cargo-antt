#[cfg_attr(
    antt,
    antt::verify,
    antt::requires(a < u64::MAX),
    antt::ensures(result == a + 1)
)]
pub fn increment(a: u64) -> u64 {
    a + 1
}

#[cfg_attr(antt, antt::invariant(value.used <= value.capacity))]
pub struct Meter {
    pub used: u64,
    pub capacity: u64,
}

#[cfg_attr(
    antt,
    antt::verify,
    antt::requires(m.used < m.capacity),
    antt::ensures(result.used == old(m).used + 1)
)]
pub fn charge(m: &mut Meter) {
    m.used += 1;
}

#[cfg_attr(
    antt,
    antt::linear,
    antt::key([ value.amount ]),
    antt::invariant(value.amount <= 100)
)]
pub struct Permit {
    amount: u64,
}

#[cfg_attr(
    antt,
    antt::verify,
    antt::produces,
    antt::requires(amount <= 100),
    antt::ensures((result.amount == amount) && (events == [ Acquire([ amount ]) ]))
)]
pub fn issue(amount: u64) -> Permit {
    Permit { amount }
}

#[cfg_attr(
    antt,
    antt::verify,
    antt::consumes,
    antt::ensures((result == permit.amount) && (events == [ Release([ permit.amount ]) ]))
)]
pub fn redeem(permit: Permit) -> u64 {
    permit.amount
}

#[cfg_attr(
    antt,
    antt::verify,
    antt::requires(amount <= 100),
    antt::ensures((result == amount) && (events == [ Acquire([ amount ]), Release([ amount ]) ]))
)]
pub fn process(amount: u64) -> u64 {
    let token = issue(amount);
    let moved = forward(token);
    redeem(moved)
}

#[cfg_attr(
    antt,
    antt::verify,
    antt::transfers,
    antt::ensures((result == token) && (events == []))
)]
pub fn forward(token: Permit) -> Permit {
    token
}
