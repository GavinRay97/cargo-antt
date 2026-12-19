// All IDs (including the counted ID) range independently over the full u64 domain.
use super::{Attempt::*, Broker, Command::*, Job, Receipt::*};
use super::{Command, oracle::Model};

fn command() -> Command {
    match kani::any::<u8>() {
        0 => Submit(kani::any()),
        1 => Replay,
        _ => Work(kani::any()),
    }
}

// Preallocate space for the largest possible result to limit allocator branching.
fn reserved_broker() -> Broker {
    Broker {
        ready: std::collections::VecDeque::with_capacity(4),
        dead: std::collections::VecDeque::with_capacity(4),
        done: Vec::with_capacity(4),
        ..Broker::new()
    }
}

fn attempt() -> super::Attempt {
    match kani::any::<u8>() {
        0 => First,
        1 => Second,
        _ => Third,
    }
}

// The three transition harnesses use lengths (0,0,0), (1,1,1) and (2,2,2).
fn broker(size: usize) -> Broker {
    let mut q = reserved_broker();
    for _ in 0..size {
        q.ready.push_back(Job {
            id: kani::any(),
            attempt: attempt(),
        });
        q.dead.push_back(kani::any());
        q.done.push(kani::any());
    }
    q
}

fn count(q: &Broker, id: u64) -> usize {
    let mut n = 0;
    for i in 0..q.ready.len() {
        n += (q.ready[i].id == id) as usize;
    }
    for i in 0..q.dead.len() {
        n += (q.dead[i] == id) as usize;
    }
    for i in 0..q.done.len() {
        n += (q.done[i] == id) as usize;
    }
    n
}

fn transition(size: usize) {
    let mut q = broker(size);
    let cmd = command();
    let id = kani::any();
    let before = count(&q, id);
    let mut model = Model::<4>::snapshot(&q);
    let expected = model.step(cmd);
    assert_eq!(q.apply(cmd), expected);
    model.check(&q);
    assert_eq!(
        count(&q, id),
        before + matches!(cmd, Submit(x) if x == id) as usize
    );
}

#[kani::proof]
#[kani::unwind(4)]
fn empty() {
    transition(0);
}

#[kani::proof]
#[kani::unwind(4)]
fn singleton() {
    transition(1);
}

#[kani::proof]
#[kani::unwind(4)]
fn with_tails() {
    transition(2);
}

// Exercise rollback and settlement through the public claim API. The first job
// may be on any attempt. The waiting job is a fresh submission.
fn pair(a: u64, b: u64, n: super::Attempt) -> Broker {
    let mut q = Broker::default();
    q.ready.push_back(Job { id: a, attempt: n });
    q.ready.push_back(Job {
        id: b,
        attempt: First,
    });
    q
}

#[kani::proof]
#[kani::unwind(4)]
fn rollback() {
    let (a, b) = kani::any();
    let n = attempt();
    let mut q = pair(a, b, n);
    drop(q.claim().unwrap());
    assert!(q.returned.is_some());
    let head = q.returned.as_ref().unwrap();
    assert_eq!(head.id, a);
    assert_eq!(head.attempt, n);
    assert_eq!(q.ready.len(), 1);
    assert_eq!(q.ready[0].id, b);
    assert_eq!(q.ready[0].attempt, First);
    assert!(q.dead.is_empty() && q.done.is_empty());
}

#[kani::proof]
#[kani::unwind(4)]
fn settle_guard() {
    let (a, b) = kani::any();
    let n = attempt();
    let mut q = pair(a, b, n);
    let ok = kani::any();
    let r = q.claim().unwrap().settle(ok);
    assert!(q.returned.is_none());
    assert_eq!(q.ready[0].id, b);
    assert_eq!(q.ready[0].attempt, First);
    if ok {
        assert_eq!(r, Delivered(a, n.number()));
        assert_eq!(q.ready.len(), 1);
        assert!(q.dead.is_empty());
        assert_eq!(q.done.len(), 1);
        assert_eq!(q.done[0], a);
    } else if n == Third {
        assert_eq!(r, Parked(a));
        assert_eq!(q.ready.len(), 1);
        assert_eq!(q.dead.len(), 1);
        assert_eq!(q.dead[0], a);
        assert!(q.done.is_empty());
    } else {
        assert_eq!(r, Retry(a, n.number()));
        assert_eq!(q.ready.len(), 2);
        assert_eq!(q.ready[1].id, a);
        assert_eq!(q.ready[1].attempt.number(), n.number() + 1);
        assert!(q.dead.is_empty() && q.done.is_empty());
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn retry_fifo() {
    let (a, b) = kani::any();
    let mut q = Broker::default();
    assert_eq!(q.apply(Submit(a)), Queued(a));
    assert_eq!(q.apply(Submit(b)), Queued(b));
    assert_eq!(q.apply(Work(false)), Retry(a, 1));
    assert_eq!(q.apply(Work(true)), Delivered(b, 1));
    assert_eq!(q.apply(Work(true)), Delivered(a, 2));
    assert_eq!(q.apply(Work(true)), Idle);
}

#[kani::proof]
#[kani::unwind(10)]
fn exhaust_and_replay() {
    let (a, b) = kani::any();
    let mut q = Broker::default();
    let rs = q.run(&[
        Submit(a),
        Work(false),
        Work(false),
        Work(false),
        Submit(b),
        Replay,
        Work(true),
        Work(true),
    ]);
    assert_eq!(
        rs,
        [
            Queued(a),
            Retry(a, 1),
            Retry(a, 2),
            Parked(a),
            Queued(b),
            Restored(a),
            Delivered(b, 1),
            Delivered(a, 1)
        ]
    );
    assert!(q.ready.is_empty() && q.dead.is_empty());
    assert_eq!(q.done.len(), 2);
    assert_eq!(q.done[0], b);
    assert_eq!(q.done[1], a);
}

#[kani::proof]
#[kani::unwind(3)]
fn batch() {
    let mut q = reserved_broker();
    let cs = [command(), command()];
    let n = kani::any::<usize>();
    kani::assume(n <= cs.len());
    let mut model = Model::<4>::snapshot(&q);
    let rs = q.run(&cs[..n]);
    assert_eq!(rs.len(), n);
    let id = kani::any();
    let mut submitted = 0;
    for i in 0..n {
        assert_eq!(rs[i], model.step(cs[i]));
        submitted += matches!(cs[i], Submit(x) if x == id) as usize;
    }
    model.check(&q);
    assert_eq!(count(&q, id), submitted);
}
