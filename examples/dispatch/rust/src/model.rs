// Mathematical specification. The executable uses the same enum for the three legal attempts.
verus! {

// Only a non-idle Work produces one of these three receipts.
pub closed spec fn charge(r: Receipt) -> nat {
    match r {
        Receipt::Delivered(_, _) | Receipt::Retry(_, _) | Receipt::Parked(_) => 1,
        _ => 0,
    }
}

pub closed spec fn charges(rs: Seq<Receipt>) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 { 0 } else { charges(rs.drop_last()) + charge(rs.last()) }
}

proof fn charges_push(rs: Seq<Receipt>, r: Receipt)
    ensures charges(rs.push(r)) == charges(rs) + charge(r),
{
    assert(rs.push(r).drop_last() =~= rs);
}

pub struct State {
    ready: Seq<Job>,
    dead: Seq<u64>,
    done: Seq<u64>,
}

pub closed spec fn state(b: &Broker) -> State {
    let ready = match b.returned {
        Some(head) => seq![head] + b.ready@,
        None => b.ready@,
    };
    State { ready, dead: b.dead@, done: b.done@ }
}

pub closed spec fn empty() -> State {
    State { ready: Seq::empty(), dead: Seq::empty(), done: Seq::empty() }
}

spec fn number(a: Attempt) -> int {
    match a {
        Attempt::First => 1,
        Attempt::Second => 2,
        Attempt::Third => 3,
    }
}

spec fn enqueue(s: State, id: u64) -> State {
    State { ready: s.ready.push(Job { id, attempt: Attempt::First }), ..s }
}

spec fn claim(s: State) -> (State, Option<Job>) {
    if s.ready.len() == 0 { (s, None) }
    else { (State { ready: s.ready[1..], ..s }, Some(s.ready[0])) }
}

spec fn settlement(s: State, j: Job, ok: bool) -> (State, Receipt) {
    let id = j.id;
    let n = number(j.attempt) as u8;
    if ok {
        (State { done: s.done.push(id), ..s }, Receipt::Delivered(id, n))
    } else if n < 3 {
        let attempt = if n == 1 { Attempt::Second } else { Attempt::Third };
        (State { ready: s.ready.push(Job { id, attempt }), ..s }, Receipt::Retry(id, n))
    } else {
        (State { dead: s.dead.push(id), ..s }, Receipt::Parked(id))
    }
}

pub closed spec fn step(s: State, cmd: Command) -> (State, Receipt) {
    match cmd {
        Command::Submit(id) => (enqueue(s, id), Receipt::Queued(id)),
        Command::Work(ok) => {
            let (rest, head) = claim(s);
            match head {
                None => (rest, Receipt::Idle),
                Some(j) => settlement(rest, j, ok),
            }
        },
        Command::Replay => if s.dead.len() == 0 { (s, Receipt::NoDead) }
            else {
                let id = s.dead[0];
                (enqueue(State { dead: s.dead[1..], ..s }, id), Receipt::Restored(id))
            },
    }
}

// Evaluate the first n commands, keeping the entire history in order.
pub closed spec fn trace(s: State, cs: Seq<Command>, n: nat) -> (State, Seq<Receipt>)
    decreases n,
{
    if n == 0 { (s, Seq::empty()) }
    else {
        let (prev, history) = trace(s, cs, (n - 1) as nat);
        let (next, r) = step(prev, cs[n - 1]);
        (next, history.push(r))
    }
}

// This theorem only depends on the pure transition relation. Count occurrences,
// not distinct IDs. Removing the head unfolds tally; appending uses induction.
spec fn tally<T>(xs: Seq<T>, key: spec_fn(T) -> u64, id: u64) -> int
    decreases xs.len(),
{
    if xs.len() == 0 { 0 }
    else { hit(key(xs[0]), id) + tally(xs[1..], key, id) }
}

spec fn hit(x: u64, id: u64) -> int {
    if x == id { 1 } else { 0 }
}

proof fn tally_push<T>(xs: Seq<T>, x: T, key: spec_fn(T) -> u64, id: u64)
    ensures tally(xs.push(x), key, id) == tally(xs, key, id) + hit(key(x), id),
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(xs.push(x)[1..] =~= xs[1..].push(x));
        tally_push(xs[1..], x, key, id);
    } else {
        assert(xs.push(x)[1..] =~= xs);
    }
}

pub closed spec fn count(s: State, id: u64) -> int {
    tally(s.ready, |j: Job| j.id, id)
        + tally(s.dead, |x: u64| x, id)
        + tally(s.done, |x: u64| x, id)
}

spec fn added(cmd: Command, id: u64) -> int {
    match cmd {
        Command::Submit(x) => hit(x, id),
        _ => 0,
    }
}

pub closed spec fn submissions(cs: Seq<Command>, n: nat, id: u64) -> int
    decreases n,
{
    if n == 0 { 0 }
    else { submissions(cs, (n - 1) as nat, id) + added(cs[n - 1], id) }
}

proof fn step_count(s: State, cmd: Command, id: u64)
    ensures count(step(s, cmd).0, id) == count(s, id) + added(cmd, id),
{
    match cmd {
        Command::Submit(x) => {
            tally_push(s.ready, Job { id: x, attempt: Attempt::First }, |j: Job| j.id, id);
        },
        Command::Replay => if s.dead.len() > 0 {
            let j = Job { id: s.dead[0], attempt: Attempt::First };
            tally_push(s.ready, j, |j: Job| j.id, id);
        },
        Command::Work(ok) => if s.ready.len() > 0 {
            let j = s.ready[0];
            if ok {
                tally_push(s.done, j.id, |x: u64| x, id);
            } else if number(j.attempt) < 3 {
                let attempt = if number(j.attempt) == 1 { Attempt::Second } else { Attempt::Third };
                tally_push(s.ready[1..], Job { id: j.id, attempt }, |j: Job| j.id, id);
            } else {
                tally_push(s.dead, j.id, |x: u64| x, id);
            }
        },
    }
}

proof fn trace_count(s: State, cs: Seq<Command>, n: nat, id: u64)
    requires n <= cs.len(),
    ensures count(trace(s, cs, n).0, id) == count(s, id) + submissions(cs, n, id),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        trace_count(s, cs, k, id);
        step_count(trace(s, cs, k).0, cs[n - 1], id);
    }
}

} // verus!
