# How do I know if `Relaxed` is enough?

*A CS 1715 final project on weak memory in Lean*

When I first learned about atomics in Rust, the part of `flag.store(1, Ordering::Release)` that confused me was the second argument. How was I supposed to know which ordering to put there?

I had to make that choice in my CS 1680 networks final project. Suppose someone pointed at one of my stores and asked, "What would go wrong if you changed this to `Relaxed`?" I wasn't sure how to show them. And if I thought `Relaxed` was already enough, what would count as a proof?

For CS 1715, I wanted to answer that question for a program small enough that I could follow the whole argument. In one model I step through the program in Lean. In the other I draw a graph showing which write each load reads from. The [main theorem](WeakMemory/Correspondence.lean) says they agree on the possible outcomes of every program in my little language.

## Four instructions

Here is the [message-passing program](WeakMemory/Language.lean#L38) I kept coming back to. Both shared locations start at zero. Each column runs from top to bottom.

| Writer | Reader |
| --- | --- |
| Store 42 in `data` | Load `flag` into `r1` |
| Store 1 in `flag` | Load `data` into `r2` |

All four accesses are atomic. I keep both accesses to `data` relaxed and vary only the orderings on `flag`.

**Can the reader see `flag = 1` and still get `data = 0`?**

My first instinct was to draw an interleaving. To get 1, the flag load has to come after the flag store. By then the writer has already stored 42. The reader still has its data load left. Where could it possibly get a zero?

I was assuming that each load reads the last write to its location in the interleaving. That's what sequential consistency (SC) gives me. Under that assumption my proof works word for word if I erase every ordering annotation. That bothered me. I was trying to justify a choice between orderings, and my argument didn't use the choice at all.

## What I changed in the small-step semantics

In Lecture 9, `parStep` picks a thread, steps it once, and puts the remaining code back in the list. I kept that part. I gave each thread a fixed list of loads and constant stores. Whatever a load returned, I knew which instruction came next in that thread.

In [Machine.lean](WeakMemory/Machine.lean), a thread can propose a step labeled "read 0 from `data`". Memory has to accept that same label. I can now try different memory rules without touching the thread semantics. Under SC the read succeeds exactly when the current value of `data` is 0.

The [view machine](WeakMemory/Views.lean) keeps old writes around. I number the writes to each location separately so I can tell two stores apart even if they write the same value. The initial write of 0 to `data` has timestamp 0, and the write of 42 has timestamp 1. A thread's *view* gives a lower bound on the timestamp it may read at each location. So when thread `i` tries to read message `m` at location `x`, one of the premises of [`VStep.read`](WeakMemory/Views.lean#L36) is

```lean
S.views i x ≤ m.ts
```

There's my missing zero. Even after the writer finishes both stores, the reader's view of `data` might still be 0. The initial message is still there, and `0 ≤ 0`.

Now suppose the writer uses `Release` on the flag. The flag message carries the writer's view, including `data ↦ 1`. If the reader uses `Acquire` and reads that message, it takes the maximum of the two views at each location. Its lower bound for `data` becomes 1. Reading the old zero would require `1 ≤ 0`.

If the store is relaxed, the flag message leaves out the information about `data`. If the load is relaxed, the reader ignores that information even when the message carries it. I found the two mixed cases more helpful than the all-relaxed case. They let me see what each side contributes.

| Flag store | Flag load | Can the reader get `(1, 0)`? |
| --- | --- | --- |
| Release | Acquire | No |
| Relaxed | Acquire | Yes |
| Release | Relaxed | Yes |
| Relaxed | Relaxed | Yes |

## Why do I still get `(1, 0)`?

If I were debugging this, I'd probably try to get the threads to switch at just the wrong moment. In [`relaxed_witness`](WeakMemory/MessagePassing.lean#L114) the same schedule works for all three "yes" rows. The writer finishes both stores. Then the reader reads the new flag and the old data.

The "no" row took more thought. I need to rule out `(1, 0)` at the end of *every* run. My first choice for an invariant would be exactly what I want to prove, `r1 = 1 → r2 = 42`. Here's what happens if I try it on that same schedule with release and acquire.

| After this step | `r1` | `r2` | Reader's view of `data` |
| --- | --- | --- | --- |
| Writer finishes both stores | 0 | 0 | 0 |
| Reader loads the flag | 1 | 0 | 1 |
| Reader loads the data | 1 | 42 | 1 |

There it is in the middle row. It's so easy for me to read "`r2` is zero" as "the reader loaded zero." But `r2` started at zero. Nobody has touched it yet.

Fine, what if I add "when the reader has finished" to my invariant? Now it's true. Try using it as the induction hypothesis for the last step, though. I'm in the middle row, the reader still has one instruction left, and my hypothesis tells me nothing.

It helped to work backwards from the data load. I need the message it picks to contain 42. The [writer invariant](WeakMemory/Safety.lean#L15) tells me which messages can be in memory. For `data`, [any message with `1 ≤ m.ts` contains 42](WeakMemory/Safety.lean#L46). I called the reader's view `v` and filled in the part I already had from the read rule.

```text
1 ≤ v "data" ≤ m.ts
    ^^^^^^^^^^^^^^^  the read rule gives me this part
```

That leaves `1 ≤ v "data"`. I know how to prove that when the flag load reads 1, since [the release store carries the data timestamp](WeakMemory/Safety.lean#L36) and the acquire load picks it up. So [`Reader.flag`](WeakMemory/Safety.lean#L26) saves `r1 = 1 → 1 ≤ v "data"` for the next step. Only [`Reader.done`](WeakMemory/Safety.lean#L28) makes a claim about `r2`.

I'd probably skim past [`le_trans`](WeakMemory/Safety.lean#L113) if I were reading someone else's proof. Here, figuring out which two inequalities to put together was how I found the invariant.

Induction on the run gives me the "no" row, and [`WM.staleData_iff`](WeakMemory/Safety.lean#L136) combines it with the three counterexamples.

## Why I wanted a second model

Could I explain the same result without mentioning a single timestamp? Here's the [graph](WeakMemory/Graphs.lean#L93) I'd draw if someone claimed they saw `(1, 0)` with release and acquire.

```text
store data = 42  --- program order --->  store flag = 1 (Release)
       ^                                        |
       |                                        |
   from-read                             synchronizes with
       |                                        |
       |                                        v
load data = 0    <--- program order ---  load flag = 1 (Acquire)
```

Start at the top left. The acquire load reads from the release store, so the two threads synchronize. Following the arrows around to the bottom left tells me the store of 42 *happens before* the load of `data`.

The arrow I had to think about was the one pointing up. The load claims it read the initial zero. The write of 42 came after that initial write in the order of writes to `data`. That's what the from-read arrow records. It closes a cycle that coherence forbids.

Relax either flag operation and the reader can still read 1. The reads-from edge is still there, but it no longer counts as synchronization. I lose the right side of the happens-before path.

## What the main theorem says

My favorite thing about [`WM.correspondence`](WeakMemory/Correspondence.lean) is that the proof fits on five lines, provided you don't open either lemma.

```lean
theorem correspondence (P : Program) (o : Outcome) :
    ViewAllowed P o ↔ GraphAllowed P o := by
  constructor
  · exact soundness P o
  · exact completeness P o
```

For any program `P`, the view machine can produce the final registers `o` if and only if a consistent execution graph can produce them. Both sides require every thread to finish. That middle row with `(1, 0)` is exactly why I care about the word *final*.

I made one choice that helped a lot with the proof. Each [candidate graph](WeakMemory/Execution.lean#L64) comes with an explicit ordering of its events. Program order, reads-from and the order of writes at each location all point forward in that ordering. That's enough to [prove both acyclicity conditions](WeakMemory/Execution.lean#L159) in my graph model. It also gives me a schedule to replay, since the machine always appends new writes. A load can still pick *any* earlier write to its location at this stage. Coherence is what rules out a choice that's too old.

For [soundness](WeakMemory/Record.lean#L260), I induct on the run and record the thread's view after each step. Views only grow along happens-before paths. In the diagram, the view of `data` would have to go backwards, from 1 to 0.

### Getting stuck on a single inequality

I found [completeness](WeakMemory/Replay.lean#L119) harder to follow. I keep the whole graph fixed and do induction on how much of it I've replayed. At a load, the graph tells me which write to pick. I've already replayed that write, so its message is in memory. I have the right location and the right value. I'd expect to be done with the load.

[This line](WeakMemory/Replay.lean#L152) asks me to prove `s.views i x ≤ m.ts` again. My hypothesis says the graph is coherent. My goal is an inequality between two natural numbers. How do I even use that hypothesis? The definition of coherence never mentions a view.

I went back to the middle row of the table. How does the reader already have a 1 for `data` when it hasn't even loaded `data` yet? I can trace that 1 back through the flag to the writer's store of 42. Now I have an event I can point to in the graph.

Can I always explain the bound with a write that happens before the load? I thought so until I considered [two reads of the same location](WeakMemory/Views.lean#L93). Suppose another thread stores 1 in `x`, and I load `x` twice. Everything is relaxed. My first load reads 1, so my second load can't go back to the initial zero. But the store doesn't synchronize with either load. What does happen before my second load? My first load does, by program order.

That's why [`Explained`](WeakMemory/Replay.lean#L12) lets me point to a read as well as a write. For each nonzero bound it gives me an event at that location with a timestamp at least as large. The event is either the current one or one that happens before it. If the graph picked a write older than that bound, [`read_bound`](WeakMemory/Execution.lean#L199) shows how to get a cycle forbidden by coherence. That gives me the inequality I need to take the step.

One payoff is that I get [the same four rows for graphs](WeakMemory/Correspondence.lean#L26) by rewriting with the correspondence result. I don't have to build a graph for each row.

## Back to Rust

So where could I use `Relaxed` in this example? I could leave both accesses to `data` relaxed. But if I relaxed either access to `flag`, I could get the new flag with the old data.

I haven't verified my CS 1680 code. In this model, only `x`, `y`, `data`, and `flag` get an initial write of 0. I left out fences, read-modify-write operations, release sequences, and non-atomic accesses. The theorem establishes agreement between these two models. How closely they capture Rust is a separate question.

What I'd do differently now is write down the two observations I'm trying to rule out together. In this example, reading the old flag is fine. Even reading the old data is fine. It's reading the new flag *and then* the old data that breaks the argument. That's a much more useful starting point for me than staring at `Ordering::Relaxed` and wondering if it looks right.

## Running the project

The project pins Lean and Mathlib to v4.33.0. With Elan installed, run the following in the project directory. The first command fetches the Mathlib cache for a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) prints the theorem types and axiom dependencies. Look for `some [42]` followed by three copies of `some [0, 42]`. Those are the possible data reads for one fixed schedule in [`mpAfterFlag`](WeakMemory/Views.lean#L82). [Safety.lean](WeakMemory/Safety.lean) covers every schedule.

I also checked [store buffering and load buffering](WeakMemory/Tests.lean). The view machine allows both store-buffering reads to return 0. In load buffering, whichever thread runs first has to read 0, so both reads can't return 1. [Sequential.lean](WeakMemory/Sequential.lean) proves the two-thread SC checker correct and uses it to rule out the weak outcomes of all three tests under SC.

## Sources and assistance

I started with the small-step semantics. I adapted the memory rules and examples from Ori Lahav and Viktor Vafeiadis's [Weak Memory Consistency](https://people.mpi-sws.org/~viktor/wmc/) course, especially the slides on [operational semantics](https://people.mpi-sws.org/~viktor/wmc/operational.pdf#page=3), [execution graphs](https://people.mpi-sws.org/~viktor/wmc/axiomatic.pdf#page=5), and [correspondence](https://people.mpi-sws.org/~viktor/wmc/op_ax.pdf#page=33).

I used AI assistants to draft study examples. Codex organized the Lean library and wrote the typed flag interface, message-passing proofs and graph construction.