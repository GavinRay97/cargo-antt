//! Convert one HTTP-style byte range into a nonempty file read.
use std::num::NonZeroU64;

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Request {
    Closed(u64, u64),
    Open(u64),
    Suffix(u64),
}

pub fn decimal(s: &str) -> Option<u64> {
    // Integer parsing alone would also accept a leading plus sign.
    if s.starts_with('+') {
        return None;
    }
    s.parse().ok()
}

impl Request {
    pub fn parse(s: &str) -> Option<Self> {
        let (left, right) = s.strip_prefix("bytes=")?.split_once('-')?;
        if left.is_empty() {
            return Some(Self::Suffix(decimal(right)?));
        }
        let first = decimal(left)?;
        if right.is_empty() {
            return Some(Self::Open(first));
        }
        let last = decimal(right)?;
        (first <= last).then_some(Self::Closed(first, last))
    }

    /// None means no byte was selected, including on an empty file.
    #[cfg_attr(antt,
        antt::verify,
        antt::ensures(Certificate(size, request(self), read_view(result)))
    )]
    pub fn resolve(self, size: u64) -> Option<Span> {
        let (first, stop) = match self {
            Self::Closed(first, last) => (first, size.min(last.saturating_add(1))),
            Self::Open(first) => (first, size),
            Self::Suffix(n) => (size.saturating_sub(n), size),
        };
        Span::new(size, first, stop)
    }
}

/// The private constructor keeps the read within the original file.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
#[cfg_attr(antt, antt::invariant(value.count > 0 && value.first + value.count <= value.size))]
pub struct Span {
    size: u64,
    first: u64,
    count: NonZeroU64,
}

impl Span {
    fn new(size: u64, first: u64, stop: u64) -> Option<Self> {
        if stop > size {
            return None;
        }
        let count = NonZeroU64::new(stop.checked_sub(first)?)?;
        Some(Self { size, first, count })
    }

    pub fn size(self) -> u64 {
        self.size
    }
    pub fn first(self) -> u64 {
        self.first
    }
    pub fn count(self) -> NonZeroU64 {
        self.count
    }
    #[cfg_attr(antt,
        antt::verify,
        antt::ensures(result + 1 == self.first + self.count)
    )]
    pub fn last(self) -> u64 {
        self.first + (self.count.get() - 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn membership_on_small_files() {
        for size in 0..=16 {
            for a in 0..=18 {
                for request in [Request::Open(a), Request::Suffix(a)]
                    .into_iter()
                    .chain((0..=18).map(|b| Request::Closed(a, b)))
                {
                    let selected: Vec<_> = (0..size)
                        .filter(|&i| match request {
                            Request::Closed(lo, hi) => lo <= i && i <= hi,
                            Request::Open(lo) => lo <= i,
                            Request::Suffix(n) => size - i <= n,
                        })
                        .collect();
                    let actual: Vec<_> = request
                        .resolve(size)
                        .into_iter()
                        .flat_map(|s| s.first()..=s.last())
                        .collect();
                    assert_eq!(actual, selected, "{size}, {request:?}");
                }
            }
        }
    }

    #[test]
    fn construction_rejects_empty_reversed_and_past_end() {
        assert_eq!(Span::new(5, 3, 3), None);
        assert_eq!(Span::new(5, 4, 3), None);
        assert_eq!(Span::new(5, 3, 6), None);
    }

    #[test]
    fn inclusive_endpoint_at_machine_limit() {
        let n = u64::MAX;
        let span = Request::Closed(n - 1, n).resolve(n).unwrap();
        assert_eq!(
            (span.first(), span.last(), span.count().get()),
            (n - 1, n - 1, 1)
        );
        assert_eq!(Request::Open(n).resolve(n), None);
        assert_eq!(Request::Closed(0, n).resolve(n).unwrap().count().get(), n);
    }

    fn number() -> impl Strategy<Value = u64> {
        prop_oneof![1 => Just(0), 1 => Just(1), 1 => Just(u64::MAX-1), 1 => Just(u64::MAX), 4 => any::<u64>()]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4096))]
        #[test]
        fn agrees_with_wide_arithmetic(size in number(), a in number(), b in number()) {
            let n = u128::from(size);
            let (lo, hi) = (u128::from(a), u128::from(b));
            for (request, start, end) in [
                (Request::Closed(a, b), lo, (hi + 1).min(n)),
                (Request::Open(a), lo, n),
                (Request::Suffix(a), n - n.min(lo), n),
            ] {
                let actual = request.resolve(size).map(|s| (
                    s.size(), u128::from(s.first()), u128::from(s.last()) + 1,
                    u128::from(s.count().get()),
                ));
                let expected = (start < end).then(|| (size, start, end, end - start));
                prop_assert_eq!(actual, expected);
            }
        }
    }
}
