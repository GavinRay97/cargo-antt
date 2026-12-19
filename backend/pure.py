"""Decode the pinned, experimental Aeneas Pure export before lowering it."""

import json
import re

from emitter import Unsupported, need, width


def unique(pairs):
    result = dict(pairs)
    need(len(result) == len(pairs), "duplicate JSON key in Pure export")
    return result


def natural(value):
    return type(value) is int and value >= 0


def index(items, kind):
    table = {}
    need(isinstance(items, list), f"expected Pure {kind} array")
    for item in items:
        key = item["id"]
        pattern = r"[0-9]+" + (r"(?:\.(?:body|loop)[0-9]+)?" if kind == "functions" else "")
        need(re.fullmatch(pattern, key), f"invalid Pure ID {key}")
        need(key not in table, f"duplicate Pure ID {key}")
        need(type(item["local"]) is bool and isinstance(item["name"], str), "invalid declaration")
        file, start, end = item["span"]
        need(
            isinstance(file, str)
            and all(len(p) == 2 and all(map(natural, p)) for p in (start, end)),
            "invalid Pure span",
        )
        params = item["params"]
        need(len(params) == 3 and all(map(natural, params)), "invalid Pure parameter counts")
        need(not item["local"] or params == [0, 0, 0], "generic local declarations are unsupported")
        table[key] = item
    return table


def decode(doc, roots, annotated_types=()):
    need(
        doc["format"] == "aeneas.pure" and type(doc["version"]) is int and doc["version"] == 1,
        "expected aeneas.pure version 1",
    )
    need(doc["backend"] == "Lean", "expected Lean normalization")
    types = index(doc["types"], "types")
    functions = index(doc["functions"], "functions")
    for ids, table in ((roots, functions), (annotated_types, types)):
        for key in ids:
            need(key in table and table[key]["local"], f"missing local declaration {key}")

    def ty(t):
        if width(t) or t == "bool":
            return
        need(isinstance(t, list) and t, f"invalid Pure type {t}")
        name, *args = t
        arity = {
            "tuple": len(args),
            "result": 1,
            "slice": 1,
            "loop_result": 2,
            "arrow": 2,
            "never": 0,
        }.get(name)
        if name in types:
            arity = types[name]["params"][0]
        need(arity == len(args), f"unsupported or malformed Pure type {t}")
        for arg in args:
            ty(arg)

    def pattern(p):
        if p[0] == "pattern":
            _, t, variant, fields = p
            ty(t)
            need(variant is None or natural(variant), "invalid variant")
            for field in fields:
                pattern(field)
        else:
            need(
                p == ["ignore"] or (len(p) == 2 and p[0] in ("bind", "constant")),
                f"unsupported Pure pattern {p}",
            )

    def expr(node):
        t, e = node
        ty(t)
        tag, *args = e
        sizes = {
            "var": 2,
            "lit": 1,
            "app": 2,
            "lambda": 2,
            "let": 4,
            "record": 3,
            "if": 3,
            "match": 2,
            "meta": 1,
            "call": 3,
            "builtin": 1,
            "binary": 1,
            "unary": 1,
            "ctor": 2,
            "proj": 2,
            "loop": 0,
        }
        need(sizes.get(tag) == len(args), f"unsupported or malformed Pure expression {tag}")
        if tag == "var":
            need(all(map(natural, args)), "invalid Pure variable")
        elif tag == "call":
            key, params, traits = args
            need(key in functions, f"missing Pure callee {key}")
            callee = functions[key]
            need([len(params), 0, len(traits)] == callee["params"], "wrong Pure call arity")
            for param in params:
                ty(param)
            if traits:
                # The only trusted model with a trait bound is NonZero's sealed inner type.
                need(
                    not callee["local"]
                    and callee["name"].startswith("core::num::nonzero::{")
                    and len(traits) == 1
                    and len(params) == 2
                    and width(params[0]),
                    "unsupported trait call",
                )
                impl, impl_id, impl_args, trait_id, trait_args = traits[0]
                need(
                    impl == "impl"
                    and impl_id.isdecimal()
                    and trait_id.isdecimal()
                    and impl_args == []
                    and trait_args == params
                    and len(params[1]) == 1
                    and types[params[1][0]]["name"]
                    == f"core::num::niche_types::NonZero{params[0].upper()}Inner",
                    "unsupported NonZero implementation",
                )
        elif tag in ("app", "if", "meta"):
            for child in args:
                expr(child)
        elif tag in ("let", "lambda"):
            if tag == "let":
                need(type(args[0]) is bool, "invalid monadic flag")
                expr(args[2])
            pattern(args[1 if tag == "let" else 0])
            expr(args[-1])
        elif tag == "match":
            expr(args[0])
            for pat, branch in args[1]:
                pattern(pat)
                expr(branch)
        elif tag == "record":
            if args[1] is not None:
                expr(args[1])
            for i, value in args[2]:
                need(natural(i), "invalid field index")
                expr(value)

    for item in types.values():
        if item["local"]:
            tag, data = item["kind"]
            need(tag in ("struct", "enum"), f"unsupported Pure declaration {tag}")
            for _, fields in [("", data)] if tag == "struct" else data:
                for _, t in fields:
                    ty(t)
    for f in functions.values():
        if f["local"]:
            need(f["body"] is not None, f"opaque local function {f['name']}")
            inputs, body = f["body"]
            need(len(inputs) == len(f["args"]) and body[0] == f["out"], "invalid Pure signature")
            for pat, t in zip(inputs, f["args"]):
                pattern(pat)
                ty(t)
            expr(body)
    return {
        "types": {k: [d["name"], d["local"], d["kind"]] for k, d in types.items()},
        "functions": list(functions.values()),
    }


def read_pure(path, roots, annotated_types=()):
    try:
        return decode(
            json.loads(path.read_text(), object_pairs_hook=unique), roots, annotated_types
        )
    except (AttributeError, IndexError, KeyError, TypeError, ValueError) as exc:
        raise Unsupported(f"malformed Pure export: {exc}") from exc
