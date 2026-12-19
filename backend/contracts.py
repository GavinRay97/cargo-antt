"""Emit dependent contract types. Extract Rust contracts and emit checked theorem signatures."""

from emitter import app, limit, need, width


def attributes(table, *, datatype=False):
    result = {}
    for raw in table:
        item = raw.get("Ok")
        if not item:
            continue
        attrs = {}
        for row in item["item_meta"]["attr_info"]["attributes"]:
            meta = row.get("Unknown", {}) if isinstance(row, dict) else {}
            if not meta.get("path", "").startswith("antt::"):
                continue
            key = meta["path"][6:]
            allowed = (
                {"linear", "invariant", "key"}
                if datatype
                else {
                    "verify",
                    "requires",
                    "ensures",
                    "proof",
                    "produces",
                    "consumes",
                    "transfers",
                    "fuel",
                }
            )
            need(key in allowed, f"unknown or misplaced attribute {key}")
            need(key not in attrs, f"repeated attribute {key}")
            text = meta.get("args")
            if key in {"requires", "ensures", "proof", "fuel", "invariant", "key"}:
                need(isinstance(text, str) and text.strip(), f"expected Rust expression for {key}")
                attrs[key] = text
            else:
                need(not text, f"{key} does not take arguments")
                attrs[key] = True
        if attrs:
            result[str(item["def_id"])] = attrs
    return result


def invariants(emitter, types):
    lines = []
    for key, attrs in types.items():
        if "invariant" not in attrs:
            continue
        name = emitter.typename(key)
        fields = emitter.types[key][2]
        bounds = (
            [f"({name}-f{i} value ≤ {limit(t)})" for i, (_, t) in enumerate(fields[1]) if width(t)]
            if fields[0] == "struct"
            else []
        )
        invariant = " × ".join([*bounds, "(" + attrs["invariant"] + ")"])
        lines += [
            f"abbrev pub inv-{name} : {name} → Type 0",
            f"inv-{name} value = {invariant}",
            f"abbrev pub Valid-{name} : Type 0",
            f"Valid-{name} = (value : {name}) × inv-{name} value",
        ]
    return "\n".join(lines)


def contracts(emitter, types):
    def guard(t, x):
        if width(t):
            return f"({x} ≤ {limit(t)})"
        if isinstance(t, list):
            k = t[0]
            if "invariant" in types.get(k, {}):
                return f"(inv-{emitter.typename(k)} {x})"
            if (
                k in emitter.types
                and emitter.types[k][0] == "core::option::Option"
                and isinstance(t[1], list)
                and "invariant" in types.get(t[1][0], {})
            ):
                return f"(valid-option inv-{emitter.typename(t[1][0])} {x})"
        return None

    lines = []
    for k, attrs in emitter.attrs.items():
        need("verify" in attrs, "function contracts also require #[antt::verify]")
        f = emitter.funcs.get(k)
        need(f and f["body"] and f["local"], f"missing functional body for annotated function {k}")
        name = emitter.names[k]
        need("ensures" in attrs, f"{name}: expected #[antt::ensures(...)]")
        need(f["out"][0] == "result", f"{name}: expected Out")
        pats = f["body"][0]
        names = [pat[1] if pat[0] == "bind" and pat[1] else f"arg{i}" for i, pat in enumerate(pats)]
        need(len(names) == len(set(names)), f"{name}: ambiguous arguments")
        args = [f"({x} : {emitter.type(t)})" for x, t in zip(names, f["args"])]
        hypotheses = [guard(t, x) for t, x in zip(f["args"], names)]
        if "requires" in attrs:
            hypotheses.append("(" + attrs["requires"] + ")")
        hyps = [f"h{i}" for i, g in enumerate(hypotheses) if g]
        args.extend(f"({x} : {g})" for x, g in zip(hyps, filter(None, hypotheses)))
        actual = names.copy()
        if k in emitter.fuel:
            need("fuel" in attrs, "loops require an explicit fuel expression")
            actual.insert(0, "(" + attrs["fuel"] + ")")
        clause = attrs["ensures"]
        result_guard = guard(f["out"][1], "result")
        if result_guard:
            clause = f"{result_guard} × ({clause})"
        goal = f"post {app(name, actual)} (λ result events. {clause})"
        fn = "contract-" + name
        sig = " ".join(args) + (" → " if args else "") + goal
        proof = attrs.get("proof", "grind")
        lines += [f"pub {fn} : {sig}", " ".join([fn, *names, *hyps, "=", proof])]
    need(lines, "no verified entry points")
    return "\n".join(lines)
