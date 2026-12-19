// A structural view of the real queue. The slot returned by a dropped guard
// precedes the entire VecDeque. A claim must remove that head immediately.
#[proof]
#[ensures(WithinBudget(rank(a)) && exec::Attempt::number(a) == good(rank(a)))]
fn budget(a: rust::Attempt) {}

#[spec]
fn jobs(xs: Seq<rust::Job>) -> Seq<Job> {
    match xs {
        [] => [],
        Cons(x, xs) => cons(job(x), jobs(xs)),
    }
}

#[proof]
#[ensures(jobs(concat(xs, [x])) == concat(jobs(xs), [job(x)]))]
#[hint]
#[induct(xs)]
fn jobs_snoc(xs: Seq<rust::Job>, x: rust::Job) {}

#[spec]
fn prepend(head: Option<rust::Job>, xs: Seq<Job>) -> Seq<Job> {
    match head {
        None => xs,
        Some(j) => cons(job(j), xs),
    }
}

#[spec]
fn view(b: rust::Broker) -> State {
    (prepend(b.returned, jobs(b.ready)), b.dead, b.done)
}

#[spec]
fn cmd(c: rust::Command) -> Command {
    match c {
        rust::Command::Submit(x) => Submit(x),
        rust::Command::Work(ok) => Work(ok),
        rust::Command::Replay => Replay,
    }
}

#[spec]
fn receipt(r: rust::Receipt) -> Receipt {
    match r {
        rust::Receipt::Queued(x) => Queued(x),
        rust::Receipt::Delivered(x, a) => Delivered(x, a),
        rust::Receipt::Retry(x, a) => Retry(x, a),
        rust::Receipt::Parked(x) => Parked(x),
        rust::Receipt::Restored(x) => Restored(x),
        rust::Receipt::Idle => Idle,
        rust::Receipt::NoDead => NoDead,
    }
}

#[spec]
fn guard(b: rust::Broker, j: rust::Job) -> rust::Delivery {
    rust::Delivery(Some((b, rust::Ticket(j))))
}

// The second component of a translated claim is the function that propagates
// updates back into the original broker when the exclusive borrow ends.
type Claim = (
    Option<rust::Delivery>,
    fn(Option<rust::Delivery>) -> rust::Broker,
);

#[spec]
fn ClaimLaw(b: rust::Broker, r: Claim, es: Seq<Action>) -> Prop {
    match r {
        (None, back) => view(b).0 == [] && back(None) == b && es == [],
        (Some(rust::Delivery(None)), back) => False,
        (Some(rust::Delivery(Some((rest, t)))), back) => {
            view(b) == (cons(job(t.job), view(rest).0), view(rest).1, view(rest).2)
                && rest.returned == None
                && es == [Acquire(key(job(t.job)))]
                && forall(|updated: rust::Broker| back(Some(guard(updated, t.job))) == updated)
        }
    }
}

#[spec]
fn Live(d: rust::Delivery) -> Prop {
    match d {
        rust::Delivery(None) => False,
        rust::Delivery(Some((b, t))) => b.returned == None,
    }
}

#[spec]
fn Settlement(
    d: rust::Delivery,
    ok: bool,
    result: (rust::Receipt, rust::Delivery),
    es: Seq<Action>,
) -> Prop {
    match (d, ok, result, es) {
        (rust::Delivery(Some((b, t))), ok, (r, rust::Delivery(Some((updated, t1)))), es) => {
            (view(updated), receipt(r)) == settle(view(b), job(t.job), ok)
                && t1 == t
                && es == [Release(key(job(t.job)))]
        }
        (_, _, _, _) => False,
    }
}

// Rollback is a separate protocol. A verified worker cannot use it as settlement.
#[proof]
#[ensures(post(exec::Delivery::drop(guard(b,j)), |out, es|
    out.0 == guard(rust::Broker(Some(j),b.ready,b.dead,b.done),j)))]
fn rollback(b: rust::Broker, j: rust::Job) {}

type DropResult = (rust::Delivery, fn(rust::Delivery) -> rust::Delivery);

#[spec]
fn Dropped(d: rust::Delivery, result: DropResult, es: Seq<Action>) -> Prop {
    match d {
        rust::Delivery(None) => result.0 == rust::Delivery(None) && es == [],
        rust::Delivery(Some((b, t))) => {
            result.0 == guard(rust::Broker(Some(t.job), b.ready, b.dead, b.done), t.job) && es == []
        }
    }
}

#[spec]
fn marks(s: State, c: Command) -> Seq<Action> {
    match (s, c) {
        (s, Submit(x)) => [],
        (s, Replay) => [],
        ((Cons(j, js), d, a), Work(ok)) => [Acquire(key(j)), Release(key(j))],
        (_, _) => [],
    }
}

#[spec]
fn wanted(s: State, c: Command) -> (State, Receipt, Seq<Action>) {
    (step(s, c).0, step(s, c).1, marks(s, c))
}

#[spec]
fn Transition(
    b: rust::Broker,
    c: rust::Command,
    r: (rust::Receipt, rust::Broker),
    es: Seq<Action>,
) -> Prop {
    (view(r.1), receipt(r.0), es) == wanted(view(b), cmd(c))
}

// Both physical representations of the head must have the same FIFO behavior.
#[proof]
#[ensures(post(exec::Broker::apply(b, c), Transition(b, c)))]
fn step_law(b: rust::Broker, c: rust::Command) {}

// Relate the index used by the Rust loop to the suffix used by the model.
#[proof]
#[ensures(get_elem(cs,i) == get_elem(drop(i,cs),0))]
#[induct(i, cs)]
fn at_drop(i: Nat, cs: Seq<rust::Command>) {}

type Applied = (rust::Receipt, rust::Broker);
type Batch = (Seq<rust::Receipt>, rust::Broker);

#[proof]
#[requires(lt, ltb(i,all.len()) == true)]
#[requires(at, get_elem(all,i) == Some(c))]
#[requires(safe, leb(i+1, usize::MAX) == true)]
#[requires(ok, exec::Broker::apply(b,c) == Success(r,es))]
#[ensures(exec::Broker::run_body0(all,b,h,i)
    == before(es,good(again((r.1,concat(h,[r.0]),i+1)))))]
fn body_step(
    all: Seq<rust::Command>,
    b: rust::Broker,
    h: Seq<rust::Receipt>,
    i: Nat,
    c: rust::Command,
    r: Applied,
    es: Seq<Action>,
) {
}

#[proof]
#[requires(done, ltb(i,all.len()) == false)]
#[ensures(exec::Broker::run_loop0(1,b,all,h,i) == good((h,b)))]
fn loop_end(all: Seq<rust::Command>, b: rust::Broker, h: Seq<rust::Receipt>, i: Nat) {}

#[proof]
#[ensures(concat(es,[]) == es)]
#[induct(es)]
fn nil_right(es: Seq<Action>) {}

#[proof]
#[requires(p, exec::Broker::run_body0(all,b,h,i)
    == before(es,good(again((r.1,concat(h,[r.0]),i+1)))))]
#[ensures(exec::Broker::run_loop0(Succ(fuel),b,all,h,i)
    == before(es,exec::Broker::run_loop0(fuel,r.1,all,concat(h,[r.0]),i+1)))]
#[using(nil_right)]
fn loop_step(
    all: Seq<rust::Command>,
    b: rust::Broker,
    h: Seq<rust::Receipt>,
    i: Nat,
    fuel: Nat,
    r: Applied,
    es: Seq<Action>,
) {
}

#[spec]
fn commands(xs: Seq<rust::Command>) -> Seq<Command> {
    match xs {
        [] => [],
        Cons(x, xs) => cons(cmd(x), commands(xs)),
    }
}

#[spec]
fn receipts(xs: Seq<rust::Receipt>) -> Seq<Receipt> {
    match xs {
        [] => [],
        Cons(x, xs) => cons(receipt(x), receipts(xs)),
    }
}

#[proof]
#[ensures(receipts(concat(xs,[x])) == concat(receipts(xs),[receipt(x)]))]
#[induct(xs)]
fn receipts_snoc(xs: Seq<rust::Receipt>, x: rust::Receipt) {}

#[spec]
fn audit(s: State, cs: Seq<Command>) -> Seq<Action> {
    match cs {
        [] => [],
        Cons(c, cs) => concat(marks(s, c), audit(step(s, c).0, cs)),
    }
}

// A new logical serial for each occurrence, even for identical payloads.
type Trace = Seq<(Nat, Action)>;

#[spec]
fn numbered(k: Nat, es: Seq<Action>) -> Trace {
    match es {
        [] => [],
        Cons(Acquire(x), es) => cons((k, Acquire(x)), numbered(k, es)),
        Cons(Release(x), es) => cons((k, Release(x)), numbered(Succ(k), es)),
    }
}

// Only an empty trace or a matching pair followed by a valid tail has evidence.
#[indexed(Nat, Trace)]
enum Paired {
    #[returns(Paired(k,[]))]
    Empty { k: Nat },
    #[requires(Paired(Succ(k), es))]
    #[returns(Paired(k,cons((k,Acquire(x)),cons((k,Release(x)),es))))]
    NextPair { k: Nat, x: Seq<Nat>, es: Trace },
}

#[spec]
fn Linear(es: Seq<Action>) -> Prop {
    forall(|k: Nat| Paired(k, numbered(k, es)))
}

#[proof]
#[requires(p, Linear(es))]
#[ensures(Linear(concat(marks(s, c), es)))]
#[using(NextPair)]
fn paired_step(s: State, c: Command, es: Seq<Action>) {}

#[proof]
#[ensures(Linear(audit(s, cs)))]
fn paired(s: State, cs: Seq<Command>) {
    match cs {
        [] => |k| Empty,
        Cons(c, cs) => paired_step(s, c, audit(step(s, c).0, cs), paired(step(s, c).0, cs)),
    }
}

type Summary = (State, Seq<Receipt>, Seq<Action>);

#[spec]
fn expected(s: State, h: Seq<Receipt>, cs: Seq<Command>) -> Summary {
    (run(s, h, cs).0, run(s, h, cs).1, audit(s, cs))
}

#[spec]
fn advance(h: Seq<Receipt>, cs: Seq<Command>, x: (State, Receipt, Seq<Action>)) -> Summary {
    (
        run(x.0, concat(h, [x.1]), cs).0,
        run(x.0, concat(h, [x.1]), cs).1,
        concat(x.2, audit(x.0, cs)),
    )
}

#[spec]
fn Exact(want: Summary, r: Batch, es: Seq<Action>) -> Prop {
    (view(r.1), receipts(r.0), es) == want
}

#[proof]
#[requires(ih,post(out,Exact(expected(s,concat(h,[x]),cs))))]
#[requires(p,advance(h,cs,(s,x,es)) == want)]
#[ensures(post(before(es, out), Exact(want)))]
fn compose(
    es: Seq<Action>,
    out: Out<Batch>,
    s: State,
    x: Receipt,
    h: Seq<Receipt>,
    cs: Seq<Command>,
    want: Summary,
) {
}

#[proof]
#[requires(p, post(o, Transition(b, c)))]
#[ensures(exists(|r: Applied, es: Seq<Action>| o == Success(r,es) && Transition(b,c,r,es)))]
fn witness(b: rust::Broker, c: rust::Command, o: Out<Applied>) {}

#[proof]
#[requires(bound,all.len() <= usize::MAX)]
#[requires(suffix,drop(i,all) == cons(c,cs))]
#[ensures(ltb(i,all.len()) == true && leb(i+1,usize::MAX) == true)]
#[using(length_drop)]
fn index_live(all: Seq<rust::Command>, i: Nat, c: rust::Command, cs: Seq<rust::Command>) {}

#[proof]
#[requires(suffix,drop(i,all) == [])]
#[ensures(ltb(i,all.len()) == false)]
#[using(length_drop)]
fn index_done(all: Seq<rust::Command>, i: Nat) {}

// Induction on remaining commands. Every nonempty suffix justifies an index,
// a successful state transition, one appended receipt, and the next iteration.
#[proof]
#[requires(bound,all.len() <= usize::MAX)]
#[requires(suffix,drop(i,all) == todo)]
#[ensures(post(exec::Broker::run_loop0(Succ(todo.len()),b,all,h,i),
    Exact(expected(view(b),receipts(h),commands(todo)))))]
fn loop_law(
    todo: Seq<rust::Command>,
    all: Seq<rust::Command>,
    b: rust::Broker,
    h: Seq<rust::Receipt>,
    i: Nat,
) {
    match todo {
        [] => rewrite(loop_end(all, b, h, i, index_done(all, i, suffix)), refl()),
        Cons(c, cs) => {
            let w = witness(b, c, exec::Broker::apply(b, c), step_law(b, c));
            let r = w.0;
            let es = w.1.0;
            let limits = index_live(all, i, c, cs, bound, suffix);
            let at = trans(at_drop(i, all), ap(|l| get_elem(l, 0), suffix));
            let body = body_step(all, b, h, i, c, r, es, limits.0, at, limits.1, w.1.1.0);
            let next = trans(sym(drop_drop(1, i, all)), ap(drop(1), suffix));
            let ih = loop_law(cs, all, r.1, concat(h, [r.0]), i + 1, bound, next);
            rewrite(
                loop_step(all, b, h, i, Succ(cs.len()), r, es, body),
                compose(
                    es,
                    exec::Broker::run_loop0(Succ(cs.len()), r.1, all, concat(h, [r.0]), i + 1),
                    view(r.1),
                    receipt(r.0),
                    receipts(h),
                    commands(cs),
                    expected(view(b), receipts(h), commands(cons(c, cs))),
                    rewrite(sym(receipts_snoc(h, r.0)), ih),
                    ap(advance(receipts(h), commands(cs)), w.1.1.1),
                ),
            )
        }
    }
}

#[spec]
fn BatchLaw(b: rust::Broker, cs: Seq<rust::Command>, r: Batch, es: Seq<Action>) -> Prop {
    Exact(expected(view(b), [], commands(cs)), r, es)
        && Conserves(view(b), commands(cs), view(r.1))
        && Linear(es)
}

#[proof]
#[requires(bound,cs.len() <= usize::MAX)]
#[ensures(post(exec::Broker::run(Succ(cs.len()),b,cs),BatchLaw(b,cs)))]
#[using(
    loop_law(cs, cs, b, [], 0, bound, refl()),
    paired(view(b), commands(cs)),
    run_count(view(b), [], commands(cs))
)]
fn batch_law(b: rust::Broker, cs: Seq<rust::Command>) {}
