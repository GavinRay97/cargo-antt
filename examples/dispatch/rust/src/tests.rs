use super::{Broker, Command::*, Receipt::*};
use proptest::prelude::*;

#[test]
fn retry_yields_to_other_work() {
    let mut q = Broker::default();
    let events = q.run(&[Submit(7), Submit(9), Work(false), Work(true)]);
    assert_eq!(events, [Queued(7), Queued(9), Retry(7, 1), Delivered(9, 1)]);
    assert_eq!(q.ready().collect::<Vec<_>>(), [(7, 2)]);
    assert_eq!(q.done(), [9]);
}

#[test]
fn replay_resets_budget_and_preserves_fifo() {
    let mut q = Broker::default();
    for id in [7, 9] {
        assert_eq!(
            q.run(&[Submit(id), Work(false), Work(false), Work(false)]),
            [Queued(id), Retry(id, 1), Retry(id, 2), Parked(id)]
        );
    }
    assert_eq!(
        q.run(&[Work(true), Submit(4), Replay, Work(true), Work(true)]),
        [
            Idle,
            Queued(4),
            Restored(7),
            Delivered(4, 1),
            Delivered(7, 1)
        ]
    );
    assert_eq!(q.dead().collect::<Vec<_>>(), [9]);
}

#[test]
fn an_abandoned_claim_returns_to_the_head_without_spending_an_attempt() {
    let mut q = Broker::new();
    q.run(&[Submit(7), Work(false), Submit(8)]);
    for _ in 0..2 {
        drop(q.claim().unwrap());
        assert_eq!(q.ready().collect::<Vec<_>>(), [(7, 2), (8, 1)]);
    }
    assert_eq!(q.apply(Submit(9)), Queued(9));
    assert_eq!(q.claim().unwrap().settle(false), Retry(7, 2));
    assert_eq!(q.ready().collect::<Vec<_>>(), [(8, 1), (9, 1), (7, 3)]);
}

#[test]
fn unwind_before_settlement_restores_the_claim() {
    let mut q = Broker::new();
    q.apply(Submit(42));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _delivery = q.claim().unwrap();
        panic!("worker interrupted");
    }));
    assert!(result.is_err());
    assert_eq!(q.apply(Work(true)), Delivered(42, 1));
    assert!(q.claim().is_none());
}

#[test]
fn identical_submissions_and_retries_are_separate_claims() {
    let mut q = Broker::new();
    assert!(q.claim().is_none());
    q.run(&[Submit(7), Submit(7)]);
    assert_eq!(q.claim().unwrap().settle(false), Retry(7, 1));
    assert_eq!(q.claim().unwrap().settle(true), Delivered(7, 1));
    assert_eq!(q.apply(Work(true)), Delivered(7, 2));
    assert_eq!(q.done(), [7, 7]);
    assert!(q.claim().is_none());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]
    #[test]
    fn ordered_batch(commands in prop::collection::vec(
        prop_oneof![
            2 => any::<u64>().prop_map(Submit),
            2 => (0_u64..4).prop_map(Submit),
            3 => Just(Work(true)),
            7 => Just(Work(false)),
            2 => Just(Replay),
        ], 0..128,
    )) {
        let mut q = Broker::default();
        let mut model = super::oracle::Model::<128>::default();
        let expected: Vec<_> = commands.iter().map(|&cmd| model.step(cmd)).collect();
        prop_assert_eq!(q.run(&commands), expected);
        model.check(&q);
    }

    #[test]
    fn every_prefix_accounts_for_each_submission(words in prop::collection::vec(0_u8..16, 0..128)) {
        let mut q = Broker::default();
        let mut expected = [0_u32; 4];
        for word in words {
            let command = match word {
                0..=3 => { expected[word as usize] += 1; Submit(word as u64) }
                4..=6 => Work(true),
                7..=13 => Work(false),
                _ => Replay,
            };
            q.apply(command);
            let mut seen = [0_u32; 4];
            for id in q.ready().map(|j| j.0).chain(q.dead()).chain(q.done().iter().copied()) {
                seen[id as usize] += 1;
            }
            prop_assert_eq!(seen, expected);
        }
    }
}
