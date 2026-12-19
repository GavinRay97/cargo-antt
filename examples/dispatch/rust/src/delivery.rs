// Only this module can mint a claim or certify a settlement. The ordinary
// runtime fields of Ticket and Completion are just Job and Receipt.
use super::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};

verus! {

#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(super) tracked struct Book {
    authority: GhostVarAuth<nat>,
    available: Option<GhostVar<nat>>,
}

#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
tracked struct Claim {
    key: GhostVar<nat>,
    ghost job: Job,
}

#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(super) tracked struct Settled {
    claim: Claim,
    ghost outcome: bool,
    ghost receipt: Receipt,
}

#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(super) struct Ticket {
    job: Job,
    #[cfg(not(antt))]
    token: Tracked<Claim>,
}

#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(super) struct Completion {
    pub(super) receipt: Receipt,
    #[cfg(not(antt))]
    pub(super) proof_of_settlement: Tracked<Settled>,
}

impl Book {
    pub(super) proof fn new() -> (tracked b: Self)
        ensures b.closed(), b.serial() == 0,
    {
        let tracked (authority, key) = GhostVarAuth::<nat>::new(0);
        Book { authority, available: Some(key) }
    }

    pub(super) closed spec fn id(self) -> Loc { self.authority.id() }
    pub(super) closed spec fn serial(self) -> nat { self.authority@ }

    pub(super) closed spec fn closed(self) -> bool {
        match self.available {
            Some(key) => key.id() == self.id() && key@ == self.serial(),
            None => false,
        }
    }

    // Only a matching, consumed settlement witness can restore the missing
    // half and advance the unbounded, broker-local sequence number.
    pub(super) proof fn close(tracked &mut self, tracked done: Settled,
                              job: Job, ok: bool, receipt: Receipt)
        requires done.matches(*old(self), job, ok, receipt),
        ensures
            final(self).closed(),
            final(self).id() == old(self).id(),
            final(self).serial() == old(self).serial() + 1,
    {
        let tracked mut key = done.claim.key;
        self.authority.update(&mut key, self.serial() + 1);
        self.available = Some(key);
    }
}

impl Claim {
    spec fn valid(self, b: Book, j: Job) -> bool {
        b.available.is_none() && self.key.id() == b.id()
            && self.key@ == b.serial() && self.job == j
    }
}

impl Settled {
    pub(super) closed spec fn matches(self, b: Book, j: Job, ok: bool, r: Receipt) -> bool {
        self.claim.valid(b, j) && self.outcome == ok && self.receipt == r
    }
}

impl Ticket {
    pub(super) closed spec fn value(&self) -> Job { self.job }

    pub(super) closed spec fn valid(&self, b: Book, j: Job) -> bool {
        self.job == j && self.token@.valid(b, j)
    }
}

impl Broker {
    // The Some arm transfers a tracked key, erased before Clippy sees the match.
    #[allow(clippy::manual_map)]
    pub(super) fn take_head(&mut self) -> (out: Option<Ticket>)
        requires old(self).book@.closed(),
        ensures
            final(self).book@.id() == old(self).book@.id(),
            final(self).book@.serial() == old(self).book@.serial(),
            state(final(self)) == claim(state(old(self))).0,
            final(self).returned.is_none(),
            match out {
                None => claim(state(old(self))).1.is_none() && final(self).book@.closed(),
                Some(d) => match claim(state(old(self))).1 {
                    Some(j) => d.value() == j && d.valid(final(self).book@, j) && !final(self).book@.closed(),
                    None => false,
                },
            },
    {
        let ghost before = state(self);
        let next = match self.returned.take() {
            Some(job) => Some(job),
            None => self.ready.pop_front(),
        };
        match next {
            None => None,
            Some(job) => {
                proof { assert(state(self).ready =~= before.ready[1..]); }
                let tracked key = self.book.borrow_mut().available.tracked_take();
                let tracked token = Claim { key, job };
                Some(Ticket { job, #[cfg(not(antt))] token: Tracked(token) })
            }
        }
    }

    pub(super) fn settle(&mut self, delivery: Ticket, ok: bool) -> (out: Completion)
        requires delivery.valid(old(self).book@, delivery.value()),
        ensures
            final(self).book@ == old(self).book@,
            (state(final(self)), out.receipt) == settlement(state(old(self)), delivery.value(), ok),
            out.proof_of_settlement@.matches(final(self).book@, delivery.value(), ok, out.receipt),
    {
        let ghost before = state(self);
        let mut job = delivery.job;
        let (id, attempt) = (job.id, job.attempt.number());
        let receipt = if ok {
            self.done.push(id);
            Receipt::Delivered(id, attempt)
        } else if let Some(next) = job.attempt.next() {
            job.attempt = next;
            self.ready.push_back(job);
            proof { assert(state(self).ready =~= before.ready.push(job)); }
            Receipt::Retry(id, attempt)
        } else {
            self.dead.push_back(id);
            Receipt::Parked(id)
        };
        let tracked done = Settled { claim: delivery.token.get(), outcome: ok, receipt };
        Completion { receipt, #[cfg(not(antt))] proof_of_settlement: Tracked(done) }
    }
}

/// Exclusive claim on a job already removed from the ready queue.
/// A verified caller that promises a balanced broker and one more settlement
/// must consume this guard with `settle`. Dropping it restores the job at runtime
/// but does not count as settlement.
#[must_use = "settle the claimed delivery"]
#[cfg_attr(antt, antt::linear, antt::key(payload(value)))]
pub struct Delivery<'a> {
    live: Option<(&'a mut Broker, Ticket)>,
}

impl Broker {
    /// A settled claim cannot be reused.
    ///
    /// ```compile_fail,E0382
    /// use dispatch::{Broker, Command};
    /// let mut broker = Broker::default();
    /// broker.apply(Command::Submit(42));
    /// let delivery = broker.claim().unwrap();
    /// delivery.settle(true);
    /// delivery.settle(false);
    /// ```
    ///
    /// Another command cannot change the broker under a live claim.
    ///
    /// ```compile_fail,E0499
    /// use dispatch::{Broker, Command};
    /// let mut broker = Broker::default();
    /// broker.apply(Command::Submit(42));
    /// let delivery = broker.claim().unwrap();
    /// broker.apply(Command::Replay);
    /// delivery.settle(true);
    /// ```
    #[cfg_attr(antt,
        antt::verify,
        antt::produces,
        antt::ensures(ClaimLaw(self, result, events))
    )]
    pub fn claim(&mut self) -> (out: Option<Delivery<'_>>)
        requires old(self).balanced(),
        ensures match out {
            None => !old(self).has_work()
                && state(final(self)) == state(old(self))
                && final(self).identity() == old(self).identity()
                && final(self).settlements() == old(self).settlements()
                && final(self).balanced(),
            Some(d) => old(self).has_work() && d.valid()
                && d.origin() == state(old(self))
                && d.handle().settlements() == old(self).settlements()
                && d.handle().identity() == old(self).identity()
                && *final(self) == *final(d.handle()),
        },
    {
        let ghost before = state(self);
        match self.take_head() {
            None => None,
            Some(ticket) => {
                proof {
                    assert(seq![ticket.value()] + state(self).ready =~= before.ready);
                }
                Some(Delivery { live: Some((self, ticket)) })
            }
        }
    }
}

impl<'a> Delivery<'a> {
    pub closed spec fn handle(self) -> &'a mut Broker { self.live.unwrap().0 }

    pub closed spec fn valid(self) -> bool {
        match self.live {
            Some((b, t)) => t.valid(b.book@, t.value()) && !b.balanced() && b.returned.is_none(),
            None => false,
        }
    }

    pub closed spec fn origin(self) -> State {
        let rest = state(self.handle());
        State { ready: seq![self.live.unwrap().1.value()] + rest.ready, ..rest }
    }

    #[cfg_attr(antt,
        antt::verify,
        antt::consumes,
        antt::requires(Live(self)),
        antt::ensures(Settlement(self, ok, result, events))
    )]
    pub fn settle(mut self, ok: bool) -> (r: Receipt)
        requires self.valid(),
        ensures
            final(self.handle()).balanced(),
            final(self.handle()).identity() == old(self.handle()).identity(),
            final(self.handle()).settlements() == old(self.handle()).settlements() + 1,
            (state(final(self.handle())), r) == step(self.origin(), Command::Work(ok)),
    {
        let ghost before = self.origin();
        let (broker, ticket) = self.live.take().unwrap();
        proof {
            assert(before.ready[1..] =~= state(broker).ready);
        }
        let done = broker.settle(ticket, ok);
        proof {
            let tracked witness = done.proof_of_settlement.get();
            broker.book.borrow_mut().close(witness, before.ready[0], ok, done.receipt);
        }
        done.receipt
    }
}

impl Broker {
    // A live delivery has sole access, and take_head cleared this slot.
    // No allocation or call into VecDeque is needed during unwinding.
    fn restore(&mut self, job: &Job)
        ensures
            final(self).returned == Some(*job),
            final(self).ready@ == old(self).ready@,
            final(self).dead@ == old(self).dead@,
            final(self).done@ == old(self).done@,
            final(self).book@ == old(self).book@,
            old(self).returned.is_none() ==>
                state(final(self)).ready == seq![*job] + state(old(self)).ready,
        opens_invariants none
        no_unwind
    {
        self.returned = Some(Job { id: job.id, attempt: job.attempt });
    }
}

impl Drop for Delivery<'_> {
    #[cfg_attr(antt,
        antt::verify,
        antt::ensures(Dropped(self, result, events))
    )]
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        if let Some((broker, ticket)) = &mut self.live {
            broker.restore(&ticket.job);
        }
    }
}

} // verus!
