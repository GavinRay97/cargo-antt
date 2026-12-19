//! In-memory FIFO delivery and replay for a single webhook worker.
use std::collections::VecDeque;
use vstd::prelude::*;

mod delivery;
use delivery::Book;

#[cfg(not(verus_keep_ghost))]
mod api;
pub use delivery::Delivery;
#[cfg(kani)]
mod kani_proofs;
#[cfg(any(test, kani))]
mod oracle;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
include!("model.rs");

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Command {
    Submit(u64),
    Work(bool),
    Replay,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Receipt {
    Queued(u64),
    Delivered(u64, u8),
    Retry(u64, u8),
    Parked(u64),
    Restored(u64),
    Idle,
    NoDead,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Attempt {
    First,
    Second,
    Third,
}

impl Attempt {
    fn number(self) -> (n: u8)
        ensures n == number(self), 1 <= n <= 3,
    {
        match self {
            Self::First => 1,
            Self::Second => 2,
            Self::Third => 3,
        }
    }

    fn next(self) -> (out: Option<Self>)
        ensures match out {
            Some(a) => number(a) == number(self) + 1,
            None => number(self) == 3,
        },
    {
        match self {
            Self::First => Some(Self::Second),
            Self::Second => Some(Self::Third),
            Self::Third => None,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Job {
    id: u64,
    attempt: Attempt,
}

pub struct Broker {
    // A dropped guard can restore one head without calling an allocator.
    returned: Option<Job>,
    ready: VecDeque<Job>,
    dead: VecDeque<u64>,
    done: Vec<u64>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    #[cfg(not(antt))]
    book: Tracked<Book>,
}

impl Broker {
    #[cfg_attr(antt,
        antt::verify,
        antt::ensures(view(result) == ([], [], []))
    )]
    pub fn new() -> (out: Broker)
        ensures state(&out) == empty(), out.balanced(), out.settlements() == 0,
    {
        let tracked book = Book::new();
        Broker {
            returned: None, ready: VecDeque::new(), dead: VecDeque::new(), done: Vec::new(),
            #[cfg(not(antt))]
            book: Tracked(book),
        }
    }

    pub closed spec fn has_work(&self) -> bool { state(self).ready.len() > 0 }
    pub closed spec fn balanced(&self) -> bool { self.book@.closed() }
    pub closed spec fn settlements(&self) -> nat { self.book@.serial() }
    pub closed spec fn identity(&self) -> vstd::resource::Loc { self.book@.id() }

    fn work(&mut self, ok: bool) -> (out: Receipt)
        requires old(self).balanced(),
        ensures
            final(self).balanced(),
            final(self).identity() == old(self).identity(),
            final(self).settlements() == old(self).settlements() + if old(self).has_work() { 1nat } else { 0nat },
            (state(final(self)), out) == step(state(old(self)), Command::Work(ok)),
    {
        match self.claim() {
            None => Receipt::Idle,
            Some(delivery) => delivery.settle(ok),
        }
    }

    fn enqueue(&mut self, id: u64)
        ensures state(final(self)) == enqueue(state(old(self)), id),
                final(self).book@ == old(self).book@,
    {
        let ghost before = state(self);
        let job = Job { id, attempt: Attempt::First };
        self.ready.push_back(job);
        proof { assert(state(self).ready =~= before.ready.push(job)); }
    }

    #[cfg_attr(antt,
        antt::verify,
        antt::ensures(Transition(self, command, result, events)),
        antt::proof(step_law(self, command))
    )]
    pub fn apply(&mut self, command: Command) -> (out: Receipt)
        requires old(self).balanced(),
        ensures
            final(self).balanced(),
            final(self).identity() == old(self).identity(),
            final(self).settlements() == old(self).settlements() + charge(out),
            (state(final(self)), out) == step(state(old(self)), command),
    {
        match command {
            Command::Submit(id) => {
                self.enqueue(id);
                Receipt::Queued(id)
            }
            Command::Work(ok) => self.work(ok),
            Command::Replay => match self.dead.pop_front() {
                Some(id) => {
                    self.enqueue(id);
                    Receipt::Restored(id)
                }
                None => Receipt::NoDead,
            },
        }
    }

    #[cfg_attr(antt,
        antt::verify,
        antt::fuel(Succ(commands.len())),
        antt::requires(commands.len() <= usize::MAX),
        antt::ensures(BatchLaw(self, commands, result, events)),
        antt::proof(batch_law(self, commands, h2))
    )]
    pub fn run(&mut self, commands: &[Command]) -> (out: Vec<Receipt>)
        requires old(self).balanced(),
        ensures
            final(self).balanced(),
            final(self).identity() == old(self).identity(),
            final(self).settlements() == old(self).settlements() + charges(out@),
            (state(final(self)), out@) == trace(state(old(self)), commands@, commands@.len()),
            forall|id: u64| #[trigger] count(state(final(self)), id) == count(state(old(self)), id)
                + submissions(commands@, commands@.len(), id),
    {
        let mut receipts = Vec::new();
        let mut i = 0;
        while i < commands.len()
            invariant
                i <= commands.len(),
                self.balanced(),
                self.identity() == old(self).identity(),
                self.settlements() == old(self).settlements() + charges(receipts@),
                (state(self), receipts@) == trace(state(old(self)), commands@, i as nat),
            decreases commands.len() - i,
        {
            let r = self.apply(commands[i]);
            proof { charges_push(receipts@, r); }
            receipts.push(r);
            i += 1;
        }
        proof {
            assert forall|id: u64| #[trigger] count(state(self), id) == count(state(old(self)), id)
                + submissions(commands@, commands@.len(), id) by {
                trace_count(state(old(self)), commands@, commands@.len(), id);
            }
        }
        receipts
    }
}
} // verus!
