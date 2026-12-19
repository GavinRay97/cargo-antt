// FIFO entries are occurrences, not unique IDs. Each job records the next attempt.
type Job = (Nat, Nat);

#[spec]
fn WithinBudget(attempt: Nat) -> Prop {
    1 <= attempt && attempt <= 3
}

type State = (Seq<Job>, Seq<Nat>, Seq<Nat>);

enum Command {
    Submit(Nat),
    Work(bool),
    Replay,
}

enum Receipt {
    Queued(Nat),
    Delivered(Nat, Nat),
    Retry(Nat, Nat),
    Parked(Nat),
    Restored(Nat),
    Idle,
    NoDead,
}

#[spec]
fn settle(s: State, j: Job, ok: bool) -> (State, Receipt) {
    match ok {
        true => ((s.0, s.1, concat(s.2, [j.0])), Delivered(j.0, j.1)),
        false => {
            if j.1 < 3 {
                ((concat(s.0, [(j.0, j.1 + 1)]), s.1, s.2), Retry(j.0, j.1))
            } else {
                ((s.0, concat(s.1, [j.0]), s.2), Parked(j.0))
            }
        }
    }
}

#[spec]
fn dispatch(s: State, ok: bool, next: Option<Job>) -> (State, Receipt) {
    match next {
        None => (s, Idle),
        Some(j) => settle(s, j, ok),
    }
}

#[spec]
fn restore(s: State, next: Option<Nat>) -> (State, Receipt) {
    match next {
        None => (s, NoDead),
        Some(id) => ((concat(s.0, [(id, 1)]), s.1, s.2), Restored(id)),
    }
}

#[spec]
fn step(s: State, c: Command) -> (State, Receipt) {
    match c {
        Submit(id) => ((concat(s.0, [(id, 1)]), s.1, s.2), Queued(id)),
        Work(ok) => dispatch((drop(1, s.0), s.1, s.2), ok, get_elem(s.0, 0)),
        Replay => restore((s.0, drop(1, s.1), s.2), get_elem(s.1, 0)),
    }
}

#[spec]
fn run(s: State, history: Seq<Receipt>, commands: Seq<Command>) -> (State, Seq<Receipt>) {
    match commands {
        [] => (s, history),
        Cons(c, cs) => run(step(s, c).0, concat(history, [step(s, c).1]), cs),
    }
}

// Count one arbitrary ID across all three queues, including duplicates.
#[spec]
fn hit(id: Nat, x: Nat) -> Nat {
    if id == x { 1 } else { 0 }
}

#[spec]
fn waiting(id: Nat, jobs: Seq<Job>) -> Nat {
    match jobs {
        [] => 0,
        Cons(j, js) => hit(id, j.0) + waiting(id, js),
    }
}

#[spec]
fn occurrences(id: Nat, ids: Seq<Nat>) -> Nat {
    match ids {
        [] => 0,
        Cons(x, xs) => hit(id, x) + occurrences(id, xs),
    }
}

#[spec]
fn count(id: Nat, s: State) -> Nat {
    waiting(id, s.0) + occurrences(id, s.1) + occurrences(id, s.2)
}

#[spec]
fn added(id: Nat, c: Command) -> Nat {
    match c {
        Submit(x) => hit(id, x),
        Work(_) => 0,
        Replay => 0,
    }
}

#[spec]
fn submissions(id: Nat, commands: Seq<Command>) -> Nat {
    match commands {
        [] => 0,
        Cons(c, cs) => added(id, c) + submissions(id, cs),
    }
}

#[proof]
#[ensures(waiting(id, concat(js, [j])) == waiting(id, js) + hit(id, j.0))]
fn waiting_snoc(id: Nat, js: Seq<Job>, j: Job) {
    match js {
        [] => omega(),
        Cons(x, xs) => omega(waiting_snoc(id, xs, j)),
    }
}

#[proof]
#[ensures(occurrences(id, concat(xs, [x])) == occurrences(id, xs) + hit(id, x))]
fn occurrences_snoc(id: Nat, xs: Seq<Nat>, x: Nat) {
    match xs {
        [] => omega(),
        Cons(y, ys) => omega(occurrences_snoc(id, ys, x)),
    }
}

#[proof]
#[ensures(count(id, step(s, c).0) == count(id, s) + added(id, c))]
fn step_count(id: Nat, s: State, c: Command) {
    match (s, c) {
        ((r, d, a), Submit(x)) => omega(waiting_snoc(id, r, (x, 1))),
        (([], d, a), Work(ok)) => omega(),
        ((Cons(j, js), d, a), Work(true)) => omega(occurrences_snoc(id, a, j.0)),
        ((Cons(j, js), d, a), Work(false)) => grind(
            waiting_snoc(id, js, (j.0, j.1 + 1)),
            occurrences_snoc(id, d, j.0),
        ),
        ((r, [], a), Replay) => omega(),
        ((r, Cons(x, xs), a), Replay) => omega(waiting_snoc(id, r, (x, 1))),
    }
}

#[spec]
fn Conserves(before: State, cs: Seq<Command>, after: State) -> Prop {
    forall(|id: Nat| count(id, after) == count(id, before) + submissions(id, cs))
}

#[proof]
#[ensures(Conserves(s, cs, run(s, history, cs).0))]
#[introduce(id)]
fn run_count(s: State, history: Seq<Receipt>, cs: Seq<Command>) {
    match cs {
        [] => omega(),
        Cons(c, cs) => omega(
            step_count(id, s, c),
            run_count(step(s, c).0, concat(history, [step(s, c).1]), cs, id),
        ),
    }
}
