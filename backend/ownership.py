"""Path-sensitive obligations over Charon LLBC, before borrow erasure."""

from emitter import Unsupported, need


def untag(obj):
    if isinstance(obj, list):
        return list(map(untag, obj))
    if not isinstance(obj, dict):
        return obj
    if "Untagged" in obj:
        return untag(obj["Untagged"])
    return {
        k: untag(v)
        for k, v in obj.items()
        if k not in ("on_unwind", "comments_before", "comments_after")
    }


def local(p):
    while "Projection" in p["kind"]:
        p = p["kind"]["Projection"][0]
    return p["kind"].get("Local")


def operands(x):
    if isinstance(x, list):
        for y in x:
            yield from operands(y)
    if isinstance(x, dict):
        if "Move" in x:
            yield "move", x["Move"]
        elif "Copy" in x:
            yield "copy", x["Copy"][0]
        else:
            for y in x.values():
                yield from operands(y)


def check_ownership(llbc, fn, types):
    linear = {int(k) for k, a in types.items() if "linear" in a}
    producers = {int(k) for k, a in fn.items() if "produces" in a}
    consumers = {int(k) for k, a in fn.items() if "consumes" in a}
    transfers = {int(k) for k, a in fn.items() if "transfers" in a}
    roles = producers | consumers | transfers
    need(len(roles) == len(producers) + len(consumers) + len(transfers), "conflicting linear roles")
    need(bool(linear) == bool(roles), "missing linear type or endpoints")
    if not linear:
        return
    options = set()
    for decl in llbc["type_decls"]:
        if "Ok" not in decl:
            continue
        item = untag(decl["Ok"])
        if not item["item_meta"]["is_local"] and item["item_meta"]["name"]["elem"].get("Ident") == [
            "Option",
            0,
        ]:
            options.add(item["def_id"])

    def kind(t):
        adt = t.get("Adt")
        if not adt:
            return None
        if adt["id"] in linear:
            return "owned"
        if any(kind(arg) for arg in adt["generics"]["types"]):
            need(
                adt["id"] in options and kind(adt["generics"]["types"][0]) == "owned",
                "unsupported linear container",
            )
            return "maybe"
        return None

    # A field hidden in a non-generic struct would be invisible to kind().
    # Only top-level resources and Option<Resource> are supported.
    for row in llbc["type_decls"]:
        decl = row.get("Ok")
        if not decl or not decl["item_meta"]["is_local"]:
            continue
        shape = untag(decl["kind"])
        if not isinstance(shape, dict):
            continue
        fields = shape.get("Struct", []) + [
            field for v in shape.get("Enum", []) for field in v["fields"]
        ]
        need(not any(kind(field["ty"]) for field in fields), "nested linear fields are unsupported")
    checked = set()

    def check_body(row):
        f = row.get("Ok")
        if not f or not f["item_meta"]["is_local"] or "Structured" not in f["body"]:
            return
        b = untag(f["body"]["Structured"])
        info = b["locals"]
        slots = {v["index"]: kind(v["ty"]) for v in info["locals"]}
        fid = f["def_id"]
        if not any(slots.values()) and fid not in roles:
            return
        checked.add(fid)
        name = untag(f["item_meta"]["name"])["elem"].get("Ident", ["generated"])[0]

        def check(ok, msg):
            need(ok, f"linear ownership in {name}: {msg}")

        inputs = {i for i in range(1, info["arg_count"] + 1) if slots[i]}
        if fid in transfers:
            ts = info["locals"]
            check(
                inputs == {1} and slots[1] == slots[0] == "owned" and ts[1]["ty"] == ts[0]["ty"],
                "transfer must take and return the same linear type",
            )
        if fid in consumers:
            check(
                inputs == {1} and slots[1] == "owned" and not slots[0],
                "consumer must take one owned first argument",
            )
            # Endpoints are authorized sinks. Require a checked behavioral
            # contract for the endpoint body as well as the caller-side move.
            check("ensures" in fn[str(fid)], "missing endpoint postcondition")
            inputs.clear()
        if fid in producers:
            check(slots[0] and not inputs, "producer must return a linear value")

        def walk(block, state):
            states = [state]
            for stmt in block["statements"]:
                k = stmt["kind"]
                line = stmt["span"]["data"]["beg"]["line"]
                follow = []
                for owned in states:
                    live = owned.copy()
                    if k == "Return":
                        check(not live - {0}, f"live value at return, line {line}")
                        check(0 not in live or fid in producers | transfers, "unexpected escape")
                        check(slots[0] != "owned" or 0 in live, "missing owned return")
                        continue
                    if isinstance(k, str):
                        check(k == "Nop", f"unsupported {k}")
                    elif "Switch" in k:
                        sw = k["Switch"]
                        scrut = sw["data"]["scrutinee"]
                        idx = local(scrut["Discriminant"]) if "Discriminant" in scrut else None
                        for i, branch in enumerate(sw["branches"]):
                            part = live.copy()
                            if idx in live and slots[idx] == "maybe":
                                tags = {
                                    val["kind"]["Discriminant"][1]
                                    for val, dest in sw["data"]["branches"]
                                    if dest == i
                                }
                                if sw["data"]["fallback"] == i:
                                    tags |= {0, 1} - {
                                        val["kind"]["Discriminant"][1]
                                        for val, _ in sw["data"]["branches"]
                                    }
                                if tags == {0}:
                                    part.remove(idx)
                            follow.extend(walk(branch, part))
                        continue
                    elif "Drop" in k or "StorageDead" in k:
                        d = local(k["Drop"]["place"]) if "Drop" in k else k["StorageDead"]
                        check(d not in live, f"abandoned resource at line {line}")
                    elif "Borrowck" in k:
                        pass
                    elif "StorageLive" in k:
                        check(k["StorageLive"] not in live, "live slot reused")
                    elif "Assign" in k or "Call" in k:
                        call = k.get("Call")
                        dest, value = (call["dest"], call["call"]) if call else k["Assign"]
                        d = local(dest)
                        if "Ref" in value:
                            check(
                                local(value["Ref"]["place"]) not in live,
                                "unsupported borrow of a live resource",
                            )
                        sources = []
                        for how, p in operands(value):
                            i = local(p)
                            if i in live:
                                check(
                                    how == "move" and kind(p["ty"]),
                                    "cannot copy or partially extract a resource",
                                )
                                live.remove(i)
                                sources.append(i)
                            elif kind(p["ty"]):
                                check(False, f"reused linear value at line {line}")
                        check(d not in live, "overwrite of a live resource")
                        if call:
                            callee = value["func"].get("Regular", {}).get("kind", {}).get("Fun")
                            check(
                                fid not in transfers or callee not in producers | consumers,
                                "transfer cannot replace a resource",
                            )
                            if sources:
                                check(
                                    callee in consumers | transfers and len(sources) == 1,
                                    f"unverified handoff, drop or forget at line {line}",
                                )
                            if slots.get(d):
                                check(
                                    callee in producers or (callee in transfers and sources),
                                    f"unknown producer at line {line}",
                                )
                                live.add(d)
                        elif slots.get(d):
                            check("Local" in dest["kind"], "unsupported aggregate update")
                            agg = value.get("Aggregate", [{}])[0].get("Adt")
                            if len(sources) == 1:
                                live.add(d)
                            elif agg and slots[d] == "maybe" and agg[1] == 0:
                                pass
                            else:
                                check(
                                    fid in producers
                                    and agg
                                    and slots[d] == "owned"
                                    and not sources,
                                    f"unauthorized resource construction at line {line}",
                                )
                                live.add(d)
                        else:
                            check(not sources, f"resource escapes at line {line}")
                    else:
                        raise Unsupported(f"linear ownership: unsupported statement {list(k)}")
                    follow.append(live)
                states = follow
            return states

        check(not walk(b["body"], inputs), "missing return")

    for row in llbc["fun_decls"]:
        check_body(row)
    need(roles <= checked, "missing linear endpoint bodies")
    print(f"LLBC: {len(checked)} bodies with linear resources checked")
