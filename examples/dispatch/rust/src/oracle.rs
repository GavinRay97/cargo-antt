// Shared by Kani and Proptest. Keep an append-only history of arrivals at each
// queue, advancing a cursor on removal. N bounds total arrivals, including retries.
use super::{Broker, Command, Command::*, Receipt, Receipt::*};

struct History<T, const N: usize> {
    entries: [T; N],
    head: usize,
    end: usize,
}

impl<T: Copy + Default, const N: usize> Default for History<T, N> {
    fn default() -> Self {
        Self {
            entries: [T::default(); N],
            head: 0,
            end: 0,
        }
    }
}

impl<T: Copy, const N: usize> History<T, N> {
    fn push(&mut self, item: T) {
        self.entries[self.end] = item;
        self.end += 1;
    }

    fn pop(&mut self) -> Option<T> {
        if self.head == self.end {
            return None;
        }
        let item = self.entries[self.head];
        self.head += 1;
        Some(item)
    }

    fn len(&self) -> usize {
        self.end - self.head
    }

    fn at(&self, i: usize) -> T {
        self.entries[self.head + i]
    }
}

#[derive(Default)]
pub(super) struct Model<const N: usize> {
    ready: History<(u64, u8), N>,
    dead: History<u64, N>,
    done: History<u64, N>,
}

impl<const N: usize> Model<N> {
    #[cfg(kani)]
    pub(super) fn snapshot(q: &Broker) -> Self {
        let mut m = Self::default();
        for i in 0..q.ready.len() {
            let j = &q.ready[i];
            m.ready.push((j.id, j.attempt.number()));
        }
        for i in 0..q.dead.len() {
            m.dead.push(q.dead[i]);
        }
        for i in 0..q.done.len() {
            m.done.push(q.done[i]);
        }
        m
    }

    pub(super) fn step(&mut self, cmd: Command) -> Receipt {
        match cmd {
            Submit(id) => {
                self.ready.push((id, 1));
                Queued(id)
            }
            Replay => match self.dead.pop() {
                None => NoDead,
                Some(id) => {
                    self.ready.push((id, 1));
                    Restored(id)
                }
            },
            Work(ok) => match self.ready.pop() {
                None => Idle,
                Some((id, n)) if ok => {
                    self.done.push(id);
                    Delivered(id, n)
                }
                Some((id, 3)) => {
                    self.dead.push(id);
                    Parked(id)
                }
                Some((id, n)) => {
                    self.ready.push((id, n + 1));
                    Retry(id, n)
                }
            },
        }
    }

    pub(super) fn check(&self, q: &Broker) {
        assert!(q.returned.is_none()); // The oracle only runs fully settled commands.
        assert_eq!(q.ready.len(), self.ready.len());
        for i in 0..self.ready.len() {
            assert_eq!(
                (q.ready[i].id, q.ready[i].attempt.number()),
                self.ready.at(i)
            );
        }
        assert_eq!(q.dead.len(), self.dead.len());
        for i in 0..self.dead.len() {
            assert_eq!(q.dead[i], self.dead.at(i));
        }
        assert_eq!(q.done.len(), self.done.len());
        for i in 0..self.done.len() {
            assert_eq!(q.done[i], self.done.at(i));
        }
    }
}
