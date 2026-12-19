//! Top-level clauses are generated only from matches on distinct parameters.
//! Each pattern goes into the corresponding argument slot, retaining the other
//! variables. This is important for dependent hypotheses in recursive proofs.
use super::*;
use syn::punctuated::Punctuated;

fn allowed(attrs: &[Attribute], keys: &[&str]) -> Result<()> {
    for attr in attrs {
        if !keys.iter().any(|k| attr.path().is_ident(k)) {
            reject!(attr, "unknown verification attribute")
        }
    }
    Ok(())
}
fn one<'a>(attrs: &'a [Attribute], key: &str) -> Result<Option<&'a Attribute>> {
    let mut it = attrs.iter().filter(|a| a.path().is_ident(key));
    let a = it.next();
    if let Some(dup) = it.next() {
        reject!(dup, "duplicate attribute")
    }
    Ok(a)
}
fn attr_args(a: &Attribute) -> Result<Vec<Expr>> {
    Ok(
        a.parse_args_with(Punctuated::<Expr, Token![,]>::parse_terminated)?
            .into_iter()
            .collect(),
    )
}
fn var(e: &Expr) -> Result<String> {
    if let Expr::Path(p) = e
        && let Some(n) = p.path.get_ident()
    {
        return ident(n);
    }
    reject!(e, "expected an argument name")
}

impl Context {
    pub(super) fn ty(&self, t: &Type) -> Result<String> {
        Ok(match t {
            Type::Path(p) if p.qself.is_none() => {
                if p.path.segments.len() > 1 {
                    return self.path(&p.path, false);
                }
                let seg = &p.path.segments[0];
                let mut args = vec![];
                match &seg.arguments {
                    PathArguments::None => {}
                    PathArguments::AngleBracketed(a) => {
                        for arg in &a.args {
                            let GenericArgument::Type(inner) = arg else {
                                reject!(arg, "expected type parameter")
                            };
                            args.push(self.ty(inner)?);
                        }
                    }
                    _ => reject!(seg, "unsupported type arguments"),
                }
                let id = ident(&seg.ident)?;
                app(
                    match id.as_str() {
                        "Nat" => "ℕ",
                        "bool" => "Bool",
                        "Prop" => "Type 0",
                        "Seq" => "List",
                        _ => &id,
                    },
                    args,
                )
            }
            Type::Tuple(t) => format!(
                "({})",
                t.elems
                    .iter()
                    .map(|t| self.ty(t))
                    .collect::<Result<Vec<_>>>()?
                    .join(" × ")
            ),
            Type::BareFn(f)
                if f.unsafety.is_none()
                    && f.abi.is_none()
                    && f.variadic.is_none()
                    && f.lifetimes.is_none() =>
            {
                let ReturnType::Type(_, out) = &f.output else {
                    reject!(f, "missing return type")
                };
                let mut ts = f
                    .inputs
                    .iter()
                    .map(|t| self.ty(&t.ty))
                    .collect::<Result<Vec<_>>>()?;
                ts.push(self.ty(out)?);
                format!("({})", ts.join(" → "))
            }
            _ => reject!(t, "unsupported mathematical type"),
        })
    }
    fn function(&self, f: &ItemFn, name: &str) -> Result<Vec<String>> {
        allowed(
            &f.attrs,
            &[
                "spec",
                "proof",
                "requires",
                "ensures",
                "introduce",
                "hint",
                "using",
                "induct",
            ],
        )?;
        let s = &f.sig;
        if s.asyncness.is_some()
            || s.unsafety.is_some()
            || s.abi.is_some()
            || s.constness.is_some()
            || s.variadic.is_some()
            || !s.generics.params.is_empty()
            || s.generics.where_clause.is_some()
        {
            reject!(s, "expected a monomorphic function")
        }
        let proof = one(&f.attrs, "proof")?;
        let spec = one(&f.attrs, "spec")?;
        if proof.is_some() == spec.is_some() {
            reject!(s, "expected exactly one of #[spec] and #[proof]")
        }
        (proof.or(spec).unwrap()).meta.require_path_only()?;
        let mut vars = vec![];
        let mut args = vec![];
        for arg in &s.inputs {
            let FnArg::Typed(p) = arg else {
                reject!(arg, "expected named argument")
            };
            allowed(&p.attrs, &[])?;
            let n = binder(&p.pat)?;
            let t = self.ty(&p.ty)?;
            args.push(if proof.is_some() {
                format!("({n} : {t})")
            } else {
                t
            });
            vars.push(n);
        }
        let mut assumptions = vec![];
        for a in f.attrs.iter().filter(|a| a.path().is_ident("requires")) {
            let xs = attr_args(a)?;
            let [x, h] = xs.as_slice() else {
                reject!(a, "use #[requires(name, proposition)]")
            };
            let n = var(x)?;
            args.push(format!("({n} : {})", self.expr(h)?));
            assumptions.push(n);
        }
        let goal = one(&f.attrs, "ensures")?;
        let signature = if proof.is_some() {
            if !matches!(s.output, ReturnType::Default) {
                reject!(s, "proof result is given by ensures")
            }
            let goal = goal.ok_or_else(|| Error::new(s.span(), "missing proof goal"))?;
            let ty = self.expr(&goal.parse_args::<Expr>()?)?;
            let arrow = if args.is_empty() { "" } else { " → " };
            format!("pub {name} : {}{arrow}{ty}", args.join(" "))
        } else {
            if goal.is_some() || !assumptions.is_empty() {
                reject!(s, "put hypotheses and goals on proof functions")
            }
            let ReturnType::Type(_, out) = &s.output else {
                reject!(s, "spec requires a return type")
            };
            args.push(self.ty(out)?);
            format!("abbrev pub {name} : {}", args.join(" → "))
        };
        vars.extend(assumptions);
        // Introduce binders of a quantified conclusion after its hypotheses.
        if let Some(a) = one(&f.attrs, "introduce")? {
            if proof.is_none() {
                reject!(a, "only proofs may introduce binders")
            }
            for x in attr_args(a)? {
                vars.push(var(&x)?)
            }
        }
        for i in 0..vars.len() {
            if vars[..i].contains(&vars[i]) {
                reject!(s, "duplicate argument or hypothesis")
            }
        }
        let mut lines = vec![signature];
        let using = one(&f.attrs, "using")?;
        let induct = one(&f.attrs, "induct")?;
        if proof.is_some() && f.block.stmts.is_empty() {
            if let Some(induct) = induct {
                if using.is_some() {
                    reject!(induct, "use a registered hint with induction")
                }
                lines.extend(self.induction(induct, f, name, &vars)?);
            } else {
                let mut facts = Vec::new();
                if let Some(attr) = using {
                    for e in attr_args(attr)? {
                        facts.push(self.expr(&e)?)
                    }
                    if facts.is_empty() {
                        reject!(attr, "provide at least one local fact")
                    }
                }
                lines.push(format!(
                    "{name} {} = {}",
                    vars.join(" "),
                    self.automatic(&facts)
                ));
            }
            return Ok(lines);
        }
        if let Some(attr) = using.or(induct) {
            reject!(attr, "automatic strategies require an empty proof body")
        }
        if let [Stmt::Expr(Expr::Match(m), None)] = f.block.stmts.as_slice() {
            allowed(&m.attrs, &[])?;
            let keys = match &*m.expr {
                Expr::Tuple(t) => t.elems.iter().map(var).collect::<Result<Vec<_>>>()?,
                e => vec![var(e)?],
            };
            let mut idx = vec![];
            for key in keys {
                let Some(i) = vars.iter().position(|v| *v == key) else {
                    reject!(m.expr, "match must split function parameters")
                };
                if idx.contains(&i) {
                    reject!(m.expr, "repeated argument in match")
                }
                idx.push(i);
            }
            for arm in &m.arms {
                allowed(&arm.attrs, &[])?;
                if arm.guard.is_some() {
                    reject!(arm, "match guards are unsupported")
                }
                let pats = match &arm.pat {
                    Pat::Tuple(t) if idx.len() > 1 => t.elems.iter().collect::<Vec<_>>(),
                    p => vec![p],
                };
                if pats.len() != idx.len() {
                    reject!(arm, "match arity mismatch")
                }
                let mut clause = vars.clone();
                for (i, p) in idx.iter().zip(pats) {
                    clause[*i] = self.pat(p)?
                }
                lines.push(format!(
                    "{name} {} = {}",
                    clause.join(" "),
                    self.expr(&arm.body)?
                ))
            }
        } else {
            lines.push(format!(
                "{name} {} = {}",
                vars.join(" "),
                self.block(&f.block)?
            ));
        }
        Ok(lines)
    }

    fn datatype(
        &mut self,
        d: &ItemEnum,
        name: &str,
        exports: &mut Vec<String>,
    ) -> Result<Vec<String>> {
        allowed(&d.attrs, &["indexed"])?;
        if !d.generics.params.is_empty() || d.generics.where_clause.is_some() {
            reject!(d, "unsupported generic enum")
        }
        let indexed = one(&d.attrs, "indexed")?;
        let mut ty = vec![];
        if let Some(a) = indexed {
            for t in a.parse_args_with(Punctuated::<Type, Token![,]>::parse_terminated)? {
                ty.push(self.ty(&t)?)
            }
        }
        ty.push("Type 0".into());
        let mut lines = vec![format!("pub data {name} : {} where", ty.join(" → "))];
        for v in &d.variants {
            if v.discriminant.is_some() {
                reject!(v, "explicit discriminant")
            }
            let variant = ident(&v.ident)?;
            let ctor = variant
                .chars()
                .enumerate()
                .map(|(i, c)| {
                    if i > 0 && c.is_ascii_uppercase() {
                        format!("-{}", c.to_ascii_lowercase())
                    } else {
                        c.to_ascii_lowercase().to_string()
                    }
                })
                .collect::<String>();
            if self.variants.insert(variant, ctor.clone()).is_some() {
                reject!(v, "ambiguous constructor")
            }
            exports.push(ctor.clone());
            let mut args = vec![];
            let mut implicit = vec![];
            for field in &v.fields {
                allowed(&field.attrs, &[])?;
                let t = self.ty(&field.ty)?;
                if let Some(n) = &field.ident {
                    if indexed.is_none() {
                        reject!(field, "use tuple variants for ordinary enums")
                    }
                    implicit.push(format!("{{{} : {t}}}", ident(n)?));
                } else {
                    args.push(t)
                }
            }
            if !implicit.is_empty() {
                args.push(implicit.join(" "))
            }
            if indexed.is_some() {
                allowed(&v.attrs, &["requires", "returns"])?;
                for a in v.attrs.iter().filter(|a| a.path().is_ident("requires")) {
                    args.push(self.expr(&a.parse_args()?)?)
                }
                let out = one(&v.attrs, "returns")?
                    .ok_or_else(|| Error::new(v.span(), "missing constructor result"))?;
                args.push(self.expr(&out.parse_args()?)?);
            } else {
                allowed(&v.attrs, &[])?;
                args.push(name.to_owned())
            }
            lines.push(format!("  {ctor} : {}", args.join(" → ")))
        }
        Ok(lines)
    }
    pub(super) fn module(&mut self, file: File) -> Result<(String, Vec<String>)> {
        allowed(&file.attrs, &[])?;
        let mut exports = vec![];
        let mut code = vec![];
        for item in &file.items {
            let n = match item {
                Item::Type(t) => &t.ident,
                Item::Fn(f) => &f.sig.ident,
                Item::Enum(d) => &d.ident,
                _ => reject!(item, "expected a type alias, enum, spec or proof"),
            };
            let name = ident(n)?;
            exports.push(name.clone());
            code.push(format!("-- Rust line {}", n.span().start().line));
            match item {
                Item::Fn(f) => {
                    code.extend(self.function(f, &name)?);
                    // Register only after emitting the whole theorem. Later
                    // references remain subject to AnTT's dependency checks.
                    if let Some(attr) = one(&f.attrs, "hint")? {
                        attr.meta.require_path_only()?;
                        if one(&f.attrs, "proof")?.is_none() {
                            reject!(attr, "only a proof can be a hint")
                        }
                        self.hints.push(name);
                    }
                }
                Item::Enum(d) => code.extend(self.datatype(d, &name, &mut exports)?),
                Item::Type(t) => {
                    allowed(&t.attrs, &[])?;
                    if !t.generics.params.is_empty() || t.generics.where_clause.is_some() {
                        reject!(t, "unsupported generic alias")
                    }
                    code.push(format!(
                        "abbrev pub {name} : Type 0\n{name} = {}",
                        self.ty(&t.ty)?
                    ));
                }
                _ => unreachable!(),
            }
            code.push(String::new());
        }
        Ok((code.join("\n"), exports))
    }
}
