//! Compile verification-only Rust syntax. No escape to unchecked target text.
//! Type checking, coverage, structural recursion and proof checking are delegated
//! to AnTT. The driver supplies only resolved executable names and field indices.
use serde_json::{Value, json};
use std::io;
use syn::{spanned::Spanned, *};

mod auto;
mod items;
macro_rules! reject {
    ($node:expr, $msg:expr) => {
        return Err(Error::new($node.span(), $msg))
    };
}
pub(crate) use reject;

struct Context {
    hints: Vec<String>,
    fields: Value,
    executable: Value,
    variants: std::collections::HashMap<String, String>,
}
fn ident(s: &Ident) -> Result<String> {
    let s0 = s.to_string();
    if !s0.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') || s0.starts_with('_') {
        reject!(s, "use an ASCII identifier starting with a letter");
    }
    Ok(s0.replace('_', "-"))
}
fn app(f: &str, args: Vec<String>) -> String {
    if args.is_empty() {
        f.to_owned()
    } else {
        format!("({f} {})", args.join(" "))
    }
}
fn tuple(args: Vec<String>) -> String {
    format!("({})", args.join(", "))
}
fn names(path: &Path) -> Result<Vec<String>> {
    if path.leading_colon.is_some() {
        reject!(path, "absolute path in logic")
    }
    path.segments
        .iter()
        .map(|s| {
            if !s.arguments.is_none() {
                reject!(s, "unexpected generic arguments")
            }
            ident(&s.ident)
        })
        .collect()
}

impl Context {
    fn path(&self, p: &Path, constructor: bool) -> Result<String> {
        let ns = names(p)?;
        Ok(match ns.as_slice() {
            [n] => match n.as_str() {
                "None" => "none".into(),
                "Some" => "some".into(),
                "Succ" => "suc".into(),
                "Zero" => "zero".into(),
                "Success" => "success".into(),
                "Bad" => "bad".into(),
                "Acquire" => "acquire".into(),
                "Release" => "release".into(),
                "get-elem" => "get_elem?".into(),
                "False" => "⊥".into(),
                _ => self.variants.get(n).unwrap_or(n).clone(),
            },
            [t, m] if m == "MAX" => match t.as_str() {
                "u64" | "usize" => u64::MAX.to_string(),
                "u32" => u32::MAX.to_string(),
                "u16" => u16::MAX.to_string(),
                "u8" => u8::MAX.to_string(),
                _ => reject!(p, "unsupported MAX type"),
            },
            [r, t] if r == "rust" => format!("R{t}{}", if constructor { "-mk" } else { "" }),
            [r, t, v] if r == "rust" => format!("R{t}-{v}"),
            [r, rest @ ..] if r == "exec" => {
                let Some(target) = self.executable[rest.join("-")].as_str() else {
                    reject!(p, "unknown or ambiguous executable declaration")
                };
                target.to_owned()
            }
            _ => reject!(
                p,
                "expected a logical name, rust::Type or exec::Type::method"
            ),
        })
    }
    fn pat(&self, p: &Pat) -> Result<String> {
        Ok(match p {
            Pat::Ident(x) if x.by_ref.is_none() && x.mutability.is_none() && x.subpat.is_none() => {
                self.path(&Path::from(x.ident.clone()), true)?
            }
            Pat::Path(x) if x.qself.is_none() => self.path(&x.path, true)?,
            Pat::Lit(x) => literal(x)?,
            Pat::Slice(x) if x.elems.is_empty() => "[]".into(),
            Pat::Wild(_) => "_".into(),
            Pat::Tuple(x) => tuple(x.elems.iter().map(|p| self.pat(p)).collect::<Result<_>>()?),
            Pat::TupleStruct(x) if x.qself.is_none() => {
                let name = self.path(&x.path, true)?;
                let args = x
                    .elems
                    .iter()
                    .map(|p| self.pat(p))
                    .collect::<Result<Vec<_>>>()?;
                if name == "Cons" && args.len() == 2 {
                    format!("({} ∷ {})", args[0], args[1])
                } else {
                    app(&name, args)
                }
            }
            _ => reject!(p, "unsupported logical pattern"),
        })
    }
    fn block(&self, b: &Block) -> Result<String> {
        let Some((Stmt::Expr(last, None), lets)) = b.stmts.split_last() else {
            reject!(b, "expected a final expression")
        };
        let mut body = self.expr(last)?;
        for stmt in lets.iter().rev() {
            let Stmt::Local(l) = stmt else {
                reject!(stmt, "only immutable let bindings may precede the result")
            };
            let Some(init) = &l.init else {
                reject!(l, "missing initializer")
            };
            if init.diverge.is_some() || !l.attrs.is_empty() {
                reject!(l, "unsupported let binding")
            }
            let n = binder(&l.pat)?;
            body = format!("(let {n} = {} in {body})", self.expr(&init.expr)?);
        }
        Ok(body)
    }
    fn call(&self, c: &ExprCall) -> Result<String> {
        let Expr::Path(f) = &*c.func else {
            reject!(c, "expected a named function")
        };
        if f.qself.is_some() {
            reject!(c, "qualified self in logic")
        }
        let name = self.path(&f.path, true)?;
        if matches!(name.as_str(), "forall" | "exists") {
            let Some(Expr::Closure(l)) = c.args.first() else {
                reject!(c, "expected a typed closure")
            };
            if c.args.len() != 1 || l.inputs.is_empty() {
                reject!(c, "expected a single typed closure")
            }
            closure(l)?;
            let mut body = self.expr(&l.body)?;
            let op = if name == "forall" { "→" } else { "×" };
            for p in l.inputs.iter().rev() {
                let Pat::Type(t) = p else {
                    reject!(p, "expected name: Type")
                };
                body = format!("(({} : {}) {op} {body})", binder(&t.pat)?, self.ty(&t.ty)?);
            }
            return Ok(body);
        }
        let a = c
            .args
            .iter()
            .map(|x| self.expr(x))
            .collect::<Result<Vec<_>>>()?;
        Ok(match (name.as_str(), a.as_slice()) {
            ("old", [x]) => {
                var_input(&c.args[0])?;
                x.clone()
            }
            ("grind" | "omega", []) => name,
            ("grind" | "omega", _) => format!("({name} ({}))", a.join(", ")),
            ("rewrite", [facts @ .., term]) if !facts.is_empty() => {
                format!("(rw ({}) {term})", facts.join(", "))
            }
            ("implies", [x, y]) => format!("({x} → {y})"),
            ("iff", [x, y]) => format!("({x} ↔ {y})"),
            ("trans", [x, y]) => format!("({x} ∙ {y})"),
            ("cons", [x, y]) => format!("({x} ∷ {y})"),
            ("concat", [x, y]) => format!("({x} ++ {y})"),
            _ => app(&name, a),
        })
    }
    fn expr(&self, e: &Expr) -> Result<String> {
        Ok(match e {
            Expr::Path(p) if p.qself.is_none() => self.path(&p.path, false)?,
            Expr::Lit(x) => literal(x)?,
            Expr::Call(c) => self.call(c)?,
            Expr::Tuple(t) => tuple(
                t.elems
                    .iter()
                    .map(|x| self.expr(x))
                    .collect::<Result<_>>()?,
            ),
            Expr::Array(a) => {
                let xs = a
                    .elems
                    .iter()
                    .map(|x| self.expr(x))
                    .collect::<Result<Vec<_>>>()?;
                if xs.is_empty() {
                    "[]".into()
                } else {
                    format!("[ {} ]", xs.join(", "))
                }
            }
            Expr::Field(f) => {
                let x = self.expr(&f.base)?;
                match &f.member {
                    Member::Unnamed(i) => format!("{x}.{}", i.index),
                    Member::Named(n) => {
                        let Some(selector) = self.fields[n.to_string()].as_str() else {
                            reject!(n, "unknown or ambiguous record field")
                        };
                        app(selector, vec![x])
                    }
                }
            }
            Expr::MethodCall(m)
                if m.args.is_empty() && m.turbofish.is_none() && m.method == "len" =>
            {
                app("length", vec![self.expr(&m.receiver)?])
            }
            Expr::Paren(x) => self.expr(&x.expr)?,
            Expr::Block(b) if b.label.is_none() => self.block(&b.block)?,
            Expr::Binary(b) if matches!(b.op, BinOp::And(_)) => {
                // Rust parses && left-associatively. AnTT uses a flat product.
                let mut parts = vec![];
                let mut left = e;
                while let Expr::Binary(bin) = left {
                    if !matches!(bin.op, BinOp::And(_)) {
                        break;
                    }
                    parts.push(self.expr(&bin.right)?);
                    left = &bin.left;
                }
                parts.push(self.expr(left)?);
                parts.reverse();
                format!("({})", parts.join(" × "))
            }
            Expr::Binary(b) => {
                let (x, y) = (self.expr(&b.left)?, self.expr(&b.right)?);
                let op = match b.op {
                    BinOp::Eq(_) => "≡",
                    BinOp::Le(_) => "≤",
                    BinOp::Lt(_) => "<",
                    BinOp::Add(_) => "+",
                    BinOp::Sub(_) => "-",
                    BinOp::Ge(_) => return Ok(format!("({y} ≤ {x})")),
                    BinOp::Gt(_) => return Ok(format!("({y} < {x})")),
                    _ => reject!(b.op, "unsupported logical operator"),
                };
                format!("({x} {op} {y})")
            }
            Expr::Closure(l) => {
                closure(l)?;
                let xs = l.inputs.iter().map(binder).collect::<Result<Vec<_>>>()?;
                format!("(λ {}. {})", xs.join(" "), self.expr(&l.body)?)
            }
            Expr::If(i) => {
                let Some((_, other)) = &i.else_branch else {
                    reject!(i, "if requires else")
                };
                let cond = if let Expr::Binary(b) = &*i.cond {
                    let f = match b.op {
                        BinOp::Lt(_) => "ltb",
                        BinOp::Le(_) => "leb",
                        BinOp::Eq(_) => "eqb",
                        _ => reject!(b, "unsupported Boolean comparison"),
                    };
                    app(f, vec![self.expr(&b.left)?, self.expr(&b.right)?])
                } else {
                    self.expr(&i.cond)?
                };
                app(
                    "cond",
                    vec![cond, self.block(&i.then_branch)?, self.expr(other)?],
                )
            }
            _ => reject!(e, "unsupported Rust proof expression"),
        })
    }
}
fn var_input(e: &Expr) -> Result<()> {
    match e {
        Expr::Path(p)
            if p.path
                .get_ident()
                .is_some_and(|id| id != "result" && id != "events") =>
        {
            Ok(())
        }
        _ => reject!(e, "old requires an input name"),
    }
}
fn literal(l: &ExprLit) -> Result<String> {
    match &l.lit {
        Lit::Int(n) if n.suffix().is_empty() => Ok(n.base10_digits().into()),
        Lit::Bool(b) => Ok(b.value.to_string()),
        _ => reject!(
            l,
            "expected an unsuffixed natural or bool, not a string or embedded target code"
        ),
    }
}
fn binder(p: &Pat) -> Result<String> {
    match p {
        Pat::Ident(x) if x.by_ref.is_none() && x.mutability.is_none() && x.subpat.is_none() => {
            ident(&x.ident)
        }
        _ => reject!(p, "expected an immutable name"),
    }
}
fn closure(l: &ExprClosure) -> Result<()> {
    if l.asyncness.is_some()
        || l.movability.is_some()
        || l.capture.is_some()
        || l.constness.is_some()
        || l.lifetimes.is_some()
        || !matches!(l.output, ReturnType::Default)
    {
        reject!(l, "unsupported closure qualifier")
    }
    Ok(())
}

fn main() {
    let mut input: Value = serde_json::from_reader(io::stdin()).expect("driver request");
    let mut ctx = Context {
        fields: input["fields"].take(),
        executable: input["executable"].take(),
        variants: Default::default(),
        hints: Vec::new(),
    };
    let mut source = String::new();
    let mut run = || -> Result<Value> {
        let mut output = json!({});
        for stage in ["model", "views", "proofs"] {
            source = format!("src/verification/{stage}.rs");
            let code = input[stage].as_str().unwrap();
            let (decls, exports) = ctx.module(syn::parse_file(code)?)?;
            output[stage] = json!(decls.replace("-- Rust line ", &format!("-- {source}:")));
            if stage == "model" {
                output["exports"] = json!(exports);
            }
        }
        for group in ["fn", "types"] {
            let mut table = input[group].take();
            for (id, attrs) in table.as_object_mut().unwrap() {
                for (key, value) in attrs.as_object_mut().unwrap() {
                    if let Some(s) = value.as_str() {
                        source = format!("#[antt::{key}] on {group} {id}");
                        *value = json!(ctx.expr(&syn::parse_str::<Expr>(s)?)?);
                    }
                }
            }
            if group == "fn" {
                for attrs in table.as_object_mut().unwrap().values_mut() {
                    if attrs.get("proof").is_none() {
                        attrs["proof"] = json!(ctx.automatic(&[]));
                    }
                }
            }
            output[group] = table;
        }
        Ok(output)
    };
    match run() {
        Ok(v) => println!("{v}"),
        Err(e) => {
            let p = e.span().start();
            eprintln!("{source}:{}:{}: {e}", p.line, p.column + 1);
            std::process::exit(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn context() -> Context {
        Context {
            fields: json!({"used":"RBuffer-f1", "ambiguous":null}),
            executable: json!({"Buffer-take-one":"r-Buffer-take_one"}),
            variants: Default::default(),
            hints: Vec::new(),
        }
    }

    #[test]
    fn projections_and_extracted_functions() {
        let ctx = context();
        let e = syn::parse_quote!(exec::Buffer::take_one(old(b).used) == result);
        assert_eq!(
            ctx.expr(&e).unwrap(),
            "((r-Buffer-take_one (RBuffer-f1 b)) ≡ result)"
        );
    }

    #[test]
    fn proposition_and_decision_are_distinct() {
        let ctx = context();
        assert_eq!(ctx.expr(&syn::parse_quote!(x < y)).unwrap(), "(x < y)");
        assert_eq!(
            ctx.expr(&syn::parse_quote!(if x < y { x } else { y }))
                .unwrap(),
            "(cond (ltb x y) x y)"
        );
        assert_eq!(
            ctx.expr(&syn::parse_quote!(forall(|x: Nat| exists(|y: Nat| x < y))))
                .unwrap(),
            "((x : ℕ) → ((y : ℕ) × (x < y)))"
        );
    }

    #[test]
    fn rejects_unmodeled_expressions() {
        for code in [
            "\"refl\"",
            "panic!()",
            "b.ambiguous",
            "old(result)",
            "exec::missing(b)",
            "x as u64",
            "forall(|x| x == x)",
        ] {
            assert!(
                context().expr(&syn::parse_str(code).unwrap()).is_err(),
                "{code}"
            );
        }
    }

    #[test]
    fn rejects_ignored_hypotheses_and_guards() {
        for code in [
            "#[proof] #[assume(x)] #[ensures(x == x)] fn p(x: Nat) { refl() }",
            "#[spec] fn f(x: Nat) -> Nat { match x { y if y > 0 => y, _ => 0 } }",
            "#[proof] fn missing_goal() { refl() }",
            "#[proof] #[ensures(x == x)] fn p(x: Nat) { assert!(false); refl() }",
        ] {
            assert!(
                context().module(syn::parse_file(code).unwrap()).is_err(),
                "{code}"
            );
        }
    }
}
