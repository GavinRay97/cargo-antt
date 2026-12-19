//! Proof search is term generation only. There is no success flag or trusted
//! result here. AnTT checks each case with the same signature as a manual proof.
use super::*;

impl Context {
    pub(super) fn automatic(&self, facts: &[String]) -> String {
        // Try the small context first. Keep user-supplied local facts in both
        // attempts. A hint can be expensive on unrelated goals.
        let solve = |extra: &[String]| {
            let all = facts.iter().chain(extra).cloned().collect::<Vec<_>>();
            if all.is_empty() {
                "grind".into()
            } else {
                format!("grind ({})", all.join(", "))
            }
        };
        let local = solve(&[]);
        if self.hints.is_empty() {
            local
        } else {
            format!("first_of ({local}, {})", solve(&self.hints))
        }
    }

    /// Simultaneously peel one constructor from each selected input. Examples
    /// include a single list or a natural index paired with the indexed list.
    /// Only the final clause recurses. The earlier clauses stop at the first
    /// empty input, so k inputs need k+1 clauses instead of 2^k.
    pub(super) fn induction(
        &self,
        attr: &Attribute,
        f: &ItemFn,
        name: &str,
        vars: &[String],
    ) -> Result<Vec<String>> {
        let targets = attr
            .parse_args_with(syn::punctuated::Punctuated::<Ident, Token![,]>::parse_terminated)?;
        if targets.is_empty() {
            reject!(attr, "expected at least one induction parameter")
        }
        if vars.len() != f.sig.inputs.len() {
            reject!(
                attr,
                "dependent hypotheses or introduced binders require explicit induction"
            )
        }
        let mut clause = vars.to_vec();
        let mut recur = vars.to_vec();
        let mut lines = Vec::new();
        let mut counter = 0;
        let mut fresh = || loop {
            counter += 1;
            let x = format!("autoArg{counter}");
            if !vars.contains(&x) {
                break x;
            }
        };
        for target in targets {
            let n = ident(&target)?;
            let Some(i) = vars.iter().position(|v| *v == n) else {
                reject!(target, "unknown induction parameter")
            };
            if clause[i] != n {
                reject!(target, "repeated induction parameter")
            }
            let FnArg::Typed(arg) = &f.sig.inputs[i] else {
                reject!(target, "expected named argument")
            };
            let tail = fresh();
            let (base, step) = match self.ty(&arg.ty)?.as_str() {
                "ℕ" => ("zero", format!("(suc {tail})")),
                ty if ty.starts_with("(List ") => ("[]", format!("({} ∷ {tail})", fresh())),
                _ => reject!(target, "induction supports Nat and Seq<T>"),
            };
            clause[i] = base.into();
            lines.push(format!(
                "{name} {} = {}",
                clause.join(" "),
                self.automatic(&[])
            ));
            clause[i] = step;
            recur[i] = tail;
        }
        let ih = app(name, recur);
        lines.push(format!(
            "{name} {} = {}",
            clause.join(" "),
            self.automatic(&[ih])
        ));
        Ok(lines)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lower(source: &str) -> Result<String> {
        let mut ctx = Context {
            fields: json!({}),
            executable: json!({}),
            variants: Default::default(),
            hints: Vec::new(),
        };
        Ok(ctx.module(syn::parse_file(source)?)?.0)
    }

    #[test]
    fn hints_are_forward_only_and_local_facts_stay_local() {
        let code = lower(
            "
          #[proof] #[hint] #[ensures(x == x)] fn same(x: Nat) {}
          #[proof] #[using(same(x))] #[ensures(x == x)] fn local(x: Nat) {}
          #[proof] #[ensures(x == x)] fn later(x: Nat) {}
        ",
        )
        .unwrap();
        assert!(code.contains("same x = grind\n"));
        assert!(code.contains("local x = first_of (grind ((same x)), grind ((same x), same))"));
        assert!(code.contains("later x = first_of (grind, grind (same))"));
    }

    #[test]
    fn simultaneous_induction_preserves_argument_order_and_freshness() {
        let code = lower(
            "
        #[proof] #[induct(i, xs)] #[ensures(i == i)]
        fn both(xs: Seq<Nat>, autoArg1: Nat, i: Nat) {}
        ",
        )
        .unwrap();
        let cases: Vec<_> = code.lines().filter(|s| s.starts_with("both ")).collect();
        assert_eq!(cases.len(), 3);
        assert_eq!(cases[0], "both xs autoArg1 zero = grind");
        assert_eq!(cases[1], "both [] autoArg1 (suc autoArg2) = grind");
        assert!(cases[2].ends_with("grind ((both autoArg3 autoArg1 autoArg2))"));
    }

    #[test]
    fn unsupported_strategies_fail_closed() {
        for case in [
            "#[proof] #[induct(t)] #[ensures(x == x)] fn p(x: Nat) {}",
            "#[proof] #[induct(x,x)] #[ensures(x == x)] fn p(x: Nat) {}",
            "#[proof] #[induct(x)] #[ensures(x == x)] fn p(x: bool) {}",
            "#[proof] #[induct(x)] #[requires(h, x < 3)] #[ensures(x == x)] fn p(x: Nat) {}",
            "#[proof] #[using(x)] #[ensures(x == x)] fn p(x: Nat) { refl() }",
            "#[spec] #[hint] fn p(x: Nat) -> Nat { x }",
            "#[spec] fn missing(x: Nat) -> Nat {}",
        ] {
            assert!(lower(case).is_err(), "{case}");
        }
    }
}
