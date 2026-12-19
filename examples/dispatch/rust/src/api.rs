use super::*;

impl Default for Broker {
    fn default() -> Self {
        Self::new()
    }
}

impl Command {
    pub fn parse(word: &str) -> Option<Self> {
        match word {
            "ok" => Some(Self::Work(true)),
            "fail" => Some(Self::Work(false)),
            "replay" => Some(Self::Replay),
            _ => {
                let number = word.strip_prefix("put:")?;
                if number.starts_with('+') {
                    return None;
                }
                Some(Self::Submit(number.parse().ok()?))
            }
        }
    }
}

impl Broker {
    pub fn ready(&self) -> impl Iterator<Item = (u64, u8)> + '_ {
        self.returned
            .iter()
            .chain(self.ready.iter())
            .map(|j| (j.id, j.attempt.number()))
    }

    pub fn dead(&self) -> impl Iterator<Item = u64> + '_ {
        self.dead.iter().copied()
    }

    pub fn done(&self) -> &[u64] {
        &self.done
    }
}

// The erased protocol has no observable runtime fields.
impl std::fmt::Debug for Broker {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Broker")
            .field("ready", &self.ready().collect::<Vec<_>>())
            .field("dead", &self.dead)
            .field("done", &self.done)
            .finish()
    }
}

impl PartialEq for Broker {
    fn eq(&self, other: &Self) -> bool {
        self.ready().eq(other.ready()) && self.dead == other.dead && self.done == other.done
    }
}

impl Eq for Broker {}
