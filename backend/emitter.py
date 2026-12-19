"""Lower the typed Aeneas Pure calculus to total AnTT definitions."""

import re
from pathlib import Path


class Unsupported(Exception):
    pass


def need(test, message):
    if not test:
        raise Unsupported(message)


def clean(name):
    return re.sub(r"[^a-zA-Z0-9_]", "", name)


def app(fn, args):
    return fn if not args else "(" + " ".join([fn, *args]) + ")"


def tupled(xs):
    need(xs, "empty tuple")
    return "(" + ", ".join(xs) + ")" if len(xs) > 1 else xs[0]


def width(t):
    if isinstance(t, str) and (m := re.fullmatch(r"u(8|16|32|64|size)", t)):
        return 64 if m[1] == "size" else int(m[1])


def limit(t):
    need(width(t), f"not a supported unsigned type {t}")
    return str((1 << width(t)) - 1)


def function_name(f):
    path = f["name"]
    owner = re.search(r"\{(?:impl .* for )?([^<}]+)", path)
    prefix = clean(owner[1].split("::")[-1]) + "-" if owner else ""
    suffix = f["id"].partition(".")[2]
    return "r-" + prefix + clean(path.split("::")[-1]) + (f"-{suffix}" if suffix else "")


class Emitter:
    def __init__(self, pure, attrs=None):
        self.attrs = attrs or {}
        self.types = pure["types"]
        self.funcs = {f["id"]: f for f in pure["functions"]}
        self.names = {k: function_name(f) for k, f in self.funcs.items() if f["local"]}
        need(len(set(self.names.values())) == len(self.names), "ambiguous generated function name")
        self.lines = [Path(__file__).with_name("Base.antt").read_text()]
        self.seen, self.active, self.fuel = set(), set(), set()
        self.counter = 0

    def fresh(self, prefix="x"):
        self.counter += 1
        return prefix + str(self.counter)

    def typename(self, k):
        return "R" + clean(self.types[k][0].split("::")[-1])

    def type(self, t):
        if width(t):
            return "ℕ"
        if t == "bool":
            return "Bool"
        need(isinstance(t, list), f"unsupported scalar {t}")
        k, *args = t
        if t == ["never"]:
            return "UnitR"
        if k == "tuple":
            return "(" + " × ".join(map(self.type, args)) + ")" if args else "UnitR"
        if k == "arrow":
            return f"({self.type(args[0])} → {self.type(args[1])})"
        if k in ("result", "slice", "loop_result"):
            return app(
                {"result": "Out", "slice": "List", "loop_result": "Flow"}[k],
                list(map(self.type, args)),
            )
        need(k in self.types, f"unsupported type {t}")
        name, local, _ = self.types[k]
        if local:
            need(not args, "generic local ADTs are unsupported")
            return self.typename(k)
        if name == "core::option::Option":
            return app("Option", [self.type(args[0])])
        if name in ("alloc::vec::Vec", "alloc::collections::vec_deque::VecDeque"):
            return app("List", [self.type(args[0])])
        if name == "core::num::nonzero::NonZero" and width(args[0]):
            return "ℕ"
        if name == "core::ops::control_flow::ControlFlow" and args[0][1] == ["never"]:
            return app("Flow", [self.type(args[1]), "(Option UnitR)"])
        raise Unsupported(f"unmodeled Rust type {name}")

    def ctor(self, k, v):
        if k == "result":
            return ["good", "bad"][v]
        if k == "loop_result":
            return ["again", "finish"][v]
        if k == "tuple":
            return "unitR"
        name, local, kind = self.types[k]
        if name == "core::option::Option":
            return ["none", "some"][v]
        if name == "core::ops::control_flow::ControlFlow":
            return ["again", "finish"][v]
        need(local, f"external constructor {name}")
        return self.typename(k) + ("-mk" if v is None else "-" + kind[1][v][0])

    def datatype(self, k):
        name, local, kind = self.types[k]
        if not local or k in self.seen:
            return
        need(kind[0] in ("struct", "enum"), f"opaque local type {name}")
        vs = kind[1] if kind[0] == "enum" else [(None, kind[1])]

        def visit(t):
            if isinstance(t, list):
                if t[0] in self.types and t[0] != k:
                    self.datatype(t[0])
                for a in t[1:]:
                    visit(a)

        for _, fs in vs:
            for _, t in fs:
                visit(t)
        ty = self.type([k])
        self.lines.append(f"pub data {ty} : Type 0 where")
        for i, (tag, fs) in enumerate(vs):
            ctor = self.ctor(k, i if tag else None)
            sig = " → ".join([*(self.type(t) for _, t in fs), ty])
            self.lines.append(f"  {ctor} : {sig}")
        if kind[0] == "struct":
            vs = [f"x{i}" for i in range(len(kind[1]))]
            for i, (_, t) in enumerate(kind[1]):
                getter = f"{ty}-f{i}"
                self.lines.append(
                    f"abbrev pub {getter} : {ty} → {self.type(t)}\n{getter} {app(ctor, vs)} = {vs[i]}"
                )
        self.seen.add(k)

    def external(self, f, args, t):
        path = f["name"]
        op = path.split("::")[-1]
        if path.startswith(("alloc::collections::vec_deque::{", "alloc::vec::{")):
            if op == "new":
                return "[]" if self.type(t).startswith("(List ") else "(good [])"
            if op == "pop_front":
                return app("front", args)
            if op in ("push", "push_back"):
                return app("append", args)
            if op == "push_front":
                return f"(good ({args[1]} ∷ {args[0]}))"
        if path == "core::slice::{[T]}::len":
            return app("length", args)
        if path.startswith("core::option::{core::option::Option<"):
            if op == "take":
                need(
                    t[0] == "tuple" and len(t) in (3, 4) and t[1] == t[2],
                    "unsupported Option::take output",
                )
                if len(t) == 4:
                    need(
                        t[3] == ["arrow", t[1], ["arrow", t[1], t[1]]],
                        "unsupported take continuation",
                    )
                return app("takeLoan" if len(t) == 4 else "takeOpt", args)
            if op == "unwrap":
                return app(
                    "unwrapPair"
                    if t[1][0] == "tuple" and len(t[1]) == 3 and t[1][2][0] == "arrow"
                    else "unSome",
                    args,
                )
        if (
            path.startswith("core::option::{impl core::ops::try_trait::")
            and " for core::option::Option<" in path
        ):
            if op == "branch":
                return app("tryOpt", args)
            if op == "from_residual":
                return "(good none)"
        if path.startswith("core::num::nonzero::{core::num::nonzero::NonZero<"):
            if op == "new":
                return app("nonzero", args)
            if op == "get":
                return app("good", args)
        if re.fullmatch(r"core::cmp::impls::\{impl core::cmp::Ord for u\d+\}::min", path):
            return app("min", args)
        if re.match(r"core::num::\{u(8|16|32|64|size)\}::", path):
            if op == "saturating_add":
                return f"(min {limit(t)} ({args[0]} + {args[1]}))"
            if op == "saturating_sub":
                return f"({args[0]} - {args[1]})"
            if op == "checked_sub":
                return app("checked-sub", args)
        raise Unsupported("no model for external call " + path)

    @staticmethod
    def operator(op, args, t):
        if op == ["not"] and len(args) == 1:
            return f"(cond {args[0]} false true)"
        need(len(args) == 2 and len(op) >= 2 and width(op[1]), f"unsupported operation {op}")
        a, b = args
        if op[0] in ("add", "sub") and op[2:] == ["panic"]:
            need(t == ["result", op[1]], f"unexpected arithmetic output {t}")
            if op[0] == "add":
                return app("add-checked", [limit(op[1]), a, b])
            return app("sub-checked", [a, b])
        comparisons = {"lt": "ltb", "le": "leb", "gt": "ltb", "ge": "leb", "eq": "eqb"}
        if len(op) == 2 and op[0] in comparisons:
            return app(comparisons[op[0]], [b, a] if op[0] in ("gt", "ge") else [a, b])
        raise Unsupported(f"no model for {op}")

    def children(self, t, v):
        if t[0] == "tuple":
            return t[1:]
        k = t[0]
        name, _local, kind = self.types[k]
        if name == "core::option::Option":
            return [] if v == 0 else [t[1]]
        if name == "core::ops::control_flow::ControlFlow":
            return [t[2] if v == 0 else t[1]]
        fs = kind[1] if v is None else kind[1][v][1]
        return [f[1] for f in fs]

    def pattern(self, p, t, bound):
        if p[0] in ("bind", "ignore"):
            x = self.fresh()
            if p[0] == "bind":
                bound.append((x, t))
            return x
        need(p[0] == "pattern" and p[1] == t, f"unsupported pattern {p} vs {t}")
        k, v = t[0], p[2]
        parts = [self.pattern(a, b, bound) for a, b in zip(p[3], self.children(t, v), strict=True)]
        return tupled(parts) if k == "tuple" and parts else app(self.ctor(k, v), parts)

    def expr(self, node, env, expected=None):
        t, e = node
        # Pure applications are curried. The outer type is the instantiated
        # result, which determines the model for borrowed library operations.
        args = []
        while e[0] == "app":
            args.insert(0, self.expr(e[2], env))
            node = e[1]
            e = node[1]
        tag, *data = e
        if tag == "call":
            key = data[0]
            f = self.funcs[key]
            if not f["local"]:
                return self.external(f, args, t)
            self.function(key)
            if key in self.fuel:
                self.fuel.add(self.current)
                args.insert(0, "fuelR")
            return app(self.names[key], args)
        if tag == "var":
            return app(env[data[0]][data[1]][0], args)
        if tag == "ctor":
            k, v = data
            if k == "tuple" and args:
                return tupled(args)
            return app(self.ctor(k, v), args)
        if tag == "proj":
            k, i = data
            if k == "tuple":
                return f"{args[0]}.{i}"
            return app(self.typename(k) + f"-f{i}", args)
        if tag in ("binary", "unary"):
            return self.operator(data[0], args, t)
        if tag == "builtin":
            fn = {
                "to_result": "good",
                "return": "good",
                "slice_index": "indexOf",
            }.get(data[0])
            need(fn, f"unknown primitive {e}")
            return app(fn, args)
        if tag == "loop":
            self.fuel.add(self.current)
            return app("repeat", ["fuelR", *args])
        need(not args, "unexpected higher-order application " + str(e)[:80])
        if tag == "lit":
            if data[0] in ("true", "false"):
                return data[0]
            m = re.fullmatch(r"(\d+)u(8|16|32|64|size)", data[0])
            need(m, f"unsupported literal {e}")
            return m[1]
        if tag == "meta":
            return self.expr(data[0], env)
        if tag == "if":
            return app("cond", [self.expr(x, env) for x in data])
        if tag == "record":
            k, base, changes = data
            values = {i: self.expr(v, env) for i, v in changes}
            base = self.expr(base, env) if base else None
            fields = []
            for i in range(len(self.types[k][2][1])):
                need(base or i in values, "missing field")
                fields.append(values.get(i, app(self.typename(k) + f"-f{i}", [base or ""])))
            return app(self.ctor(k, None), fields)
        if tag in ("match", "let", "lambda"):
            if tag == "match":
                arg, branches = data
                ty = arg[0]
                output = expected or t
            elif tag == "let":
                monadic, pat, arg, body = data
                ty = pat[1] if pat[0] == "pattern" else (arg[0][1] if monadic else arg[0])
                branches = [(pat, body)]
                output = expected or t
            else:
                pat, body = data
                ty, output = t[1:]
                branches = [(pat, body)]
            # Lift each binder into a typed helper. This preserves nested ADT
            # patterns, sharing, and the de Bruijn group of ignored binders.
            fn = self.fresh("aux")
            scope = [pair for group in env for pair in group]
            # Include fuel for nested functions in the transitive loop closure.
            if self.current in self.fuel:
                scope = [("fuelR", "NAT"), *scope]
            saved = [x for x, _ in scope]
            types = ["ℕ" if a == "NAT" else self.type(a) for _, a in scope]
            sig = " → ".join([*types, self.type(ty), self.type(output)])
            lines = [f"abbrev {fn} : {sig}"]
            for pat, body in branches:
                bound = []
                lhs = self.pattern(pat, ty, bound)
                rhs = self.expr(body, [bound] + env)
                lines.append(" ".join([fn, *saved, lhs, "=", rhs]))
            self.lines.extend(lines)
            cont = app(fn, saved)
            if tag == "lambda":
                return cont
            argument = self.expr(
                arg, env, (["result", ty] if monadic else ty) if tag == "let" else None
            )
            if tag == "let" and monadic:
                return app("chain", [argument, cont])
            return app(cont, [argument])
        raise Unsupported(f"unknown expression {e}")

    def function(self, key):
        if key in self.seen_fn:
            return
        f = self.funcs[key]
        need(f["body"], "opaque local definition " + f["name"])
        if "{impl core::ops::drop::Drop for " in f["name"]:
            need("verify" in self.attrs.get(key, {}), "custom Drop requires an explicit contract")
        need(key not in self.active, "recursive functions need a termination rule")
        self.active.add(key)
        previous = self.current
        self.current = key
        pats, body = f["body"]

        # Compute the need for fuel before emitting nested binders.
        def scan(x):
            if not isinstance(x, list) or not x:
                return
            if x[0] == "loop":
                self.fuel.add(key)
            if x[0] == "call" and x[1] in self.names:
                self.function(x[1])
                if x[1] in self.fuel:
                    self.fuel.add(key)
            for y in x:
                scan(y)

        scan(body)
        group = []
        lhs = [self.pattern(p, t, group) for p, t in zip(pats, f["args"], strict=True)]
        signature = list(map(self.type, [*f["args"], f["out"]]))
        if key in self.fuel:
            lhs.insert(0, "fuelR")
            signature.insert(0, "ℕ")
        exp = self.expr(body, [group])
        attrs = self.attrs.get(key, {})
        if "produces" in attrs:
            out = f["out"][1]
            pos = "x.0" if out[0] == "tuple" else "x"
            val = out[1] if out[0] == "tuple" else out
            maybe = self.types[val[0]][0] == "core::option::Option"
            key_fn = "key-" + self.typename(val[1][0] if maybe else val[0])
            event = f"onSome {key_fn} {pos}" if maybe else f"[ acquire ({key_fn} {pos}) ]"
            exp = f"(recordEvent {exp} (λ x. {event}))"
        if "consumes" in attrs:
            key_fn = "key-" + self.typename(f["args"][0][0])
            exp = f"(recordEvent {exp} (λ x. [ release ({key_fn} {lhs[0]}) ]))"
        name = self.names[key]
        self.lines += [
            "",
            f"-- {f['name']}",
            f"abbrev pub {name} : " + " → ".join(signature),
            " ".join([name, *lhs, "=", exp]),
        ]
        self.current = previous
        self.seen_fn.add(key)
        self.active.remove(key)

    def emit(self, types, views):
        self.seen_fn = set()
        self.current = None
        for k in self.types:
            self.datatype(k)
        self.lines.append(views)
        for k, attrs in types.items():
            need("key" not in attrs or "linear" in attrs, "key requires a linear type")
            if "linear" in attrs:
                ty = self.typename(k)
                expr = attrs.get("key", "[]")
                self.lines += [f"abbrev pub key-{ty} : {ty} → List ℕ", f"key-{ty} value = {expr}"]
        for k in self.names:
            self.function(k)
        return "\n".join(self.lines) + "\n"
