# Decremental DFS (`dfs.py` `do_dec_remove_edge_dfs`): complete correctness proof

Status: mathematical proof, complete. Every invariant below is stated exactly as the oracle script
`witnesses/dfs_deletion/oracle_walk_invariants.py` checks it at every atomic step of the shipped
(iterative) program; see Section 10 for the counts. This document supersedes the open-ended search in
`DFS_DELETION_PROOF_PLAN.md`. The plan's partial invariants (PC, I2a, COVER, ExitC, AN, NX, BUD, CPU,
"relocation at the cursor", K1) are all corollaries of the single invariant GI below. Do not prove them
separately.

Yang et al. (PVLDB 13(2), Algorithms 8-10) give no proof for the deletion side. This document proves the
variant implemented in `dfs.py`, quirks included.

---------------------------------------------------------------------------------------------------------

## 0. The result and the idea

**Theorem 1 (exact output).** Let `J` be a legal DFS state of `G` (Section 1) and `(x, y)` an edge of `G`.

* If `par_J(y) != x` the program returns at once. `J` is then legal for `G' = G - (x,y)`: no tree edge
  changed, and deleting an edge cannot create a forward-cross edge.
* If `par_J(y) = x` the program terminates. Its final state is `J_W`, the state of the
  **oracle walk** `W` (Section 3), field by field: parents, every ordered child list including
  `root_succ`, `pre`, `post` and `rev`. `J_W` is legal for `G'` (Theorem A).

Equivalently, `J_W` is the DFS of `G'` from the virtual root that explores successors in **old preorder**
at every vertex outside `C = T_J(y)`, and in **adjacency-list order** at every vertex of `C` (Remark 3.7).
So the result is pinned exactly, not just "some valid DFS".

**The idea.** `W` is the old Euler tour with the block of `C` cut out. Each vertex `q` outside `C` keeps its
old children and their order. At one fixed point of `q`, its *group point*, `W` re-inserts the `C`-vertices
that `q` can reach first, as graph-DFS blocks. All of `W` is defined from old data.

The program walks `W` from time `c0 = pre(y)` to the time `c1` of the last `C`-event, restamping exactly
those events. At every moment its state equals "`W` up to the clock `ts`, old values after it" (invariant
GI, Section 4). Each step preserves GI, and the proof is just that check. The one non-local step is
`locateNextTrigger`. It is shown (Section 5.6) to pick exactly `W`'s next block root and to hang it exactly
at its `W` position.

**Why the earlier attempts stalled.** They looked for invariants that relate the running state only to the
OLD numbering. Such statements are true but not inductive: whether a vertex is restamped, skipped or
relocated depends on where it sits in the NEW tree. Naming the new tree `W` in advance makes every invariant
an equality, so the induction closes. Section 9 lists which earlier notes are corollaries and which earlier
claims were false.

---------------------------------------------------------------------------------------------------------

## 1. Setting

### 1.1 Graph and state

* `V` is a finite vertex set. `rho` (python `virtual_root = 0`; Lean `c.root`) is the virtual root, and
  `V^ = V ∪ {rho}`.
* `E ⊆ V × V`, possibly with self-loops. `succ(u)` is a duplicate-free list, in the order the program
  iterates `succ[u]`; for python sets this is set-iteration order, and in Lean it is `c.gsucc u`.
  `pred(v) = {u : v ∈ succ(u)}`. The program iterates `pred[v]` only inside a `min`, and Section 5.6
  shows the result does not depend on that order.
* The virtual root implicitly has an edge `rho -> v` to every `v ∈ V`.
* A state `J` has these fields:
  * `par : V -> V^`;
  * `kids : V^ -> List V`, with `kids(rho) = root_succ`;
  * `pre, post : V^ -> Nat`;
  * `rev : Nat -> V^`.
  An *event* is `(v,in)` or `(v,out)`, with time `tau_J(v,in) = pre(v)` and `tau_J(v,out) = post(v)`.
  `graph.Tree.succ[rho]` is the pool of all vertices whose `par` is `rho`, both root children and detached
  vertices. Only `root_succ` is ever traversed. In Lean, `TreeS.rsucc = root_succ`, and a detached vertex
  has `pred = some root` and appears in no list.

### 1.2 Legal state

`J` is **legal for G** if:

* **L1 (tree)** `kids`/`par` form an ordered tree on `V^` rooted at `rho`: `v ∈ kids(u) <-> par(v) = u`,
  the lists are duplicate-free, and every vertex is reachable from `rho`.
* **L2 (Euler numbering)** Let `Eul(v) = (v,in) · Eul(c1) ··· Eul(cm) · (v,out)` for
  `kids(v) = [c1..cm]`. The `i`-th event of `Eul(rho)` has time `t0 + i`, with `t0 = pre(rho) = 1`.
* **L3 (rev)** `rev(tau(e))` is the vertex of `e`, for every event `e`.
* **L4 (tree edges)** If `par(v) = u ≠ rho` then `(u,v) ∈ E`.
* **L5 (no forward-cross)** If `(u,v) ∈ E` then not `post(u) < pre(v)`.

Standard consequences, mostly already in Lean as `OldD` fields, `Dense`, `subTree_iff` and
`ancestor_iff_interval`:

* **N1** Intervals are laminar, and `v ∈ T(u) <-> pre u ≤ pre v ∧ post v ≤ post u`.
* **N2** `kids(v)` is sorted by `pre`, with `pre c1 = pre v + 1`, `pre c(j+1) = post cj + 1` and
  `post v = post cm + 1`. A leaf has `post v = pre v + 1`.
* **N3** The events of `T(u)` fill `[pre u, post u]` exactly, so `post u - pre u + 1 = 2|T(u)|`.
* **N4** Every number in `[pre rho, post rho]` is the time of exactly one event.
* **N5** If `(u,v) ∈ E` then `v ∈ T(u)` or `pre v < pre u`. This follows from L5 and N1.

L1-L5 give the existing `Jungle` and `Configuration` (`dfs_valid` is exactly L5 together with laminarity).

### 1.3 Deletion notation

The input is a legal `J` for `G` and an edge `(x,y) ∈ E` with `par_J(y) = x`, so `x ∈ V`.
`G' = G - (x,y)`: `succ'(x)` is `succ(x)` without `y`, every other list is unchanged, and
`pred'(y) = pred(y) \ {x}`.

* `a = pre_J`, `b = post_J`, `revJ = rev_J` are the frozen **old** stamps. We write `tau_J` for the old
  time of an event.
* `c0 = a(y)`, `by = b(y)`, `C = T_J(y)` (the initial `vc`; Lean `Desc a b y`), `k = |C|`,
  `P = V^ \ C` (so `rho, x ∈ P`).
* By N3, the events of `C` are exactly the old events with time in `[c0, by]`, and `by = c0 + 2k - 1`.
* `Anc` is the set of proper ancestors of `y`, which includes `x` and `rho`: the path
  `rho = q0, q1, ..., qd = x`. The *path kid* of
  `q_i` is `q_(i+1)` (for `x` it would be `y`, which is deleted).
* For `q ∈ P`, every `c ∈ kids_J(q) \ {y}` lies in `P` and is either a **before-kid** (`a(c) < c0`) or
  an **after-kid** (`a(c) > by`). A before-kid either ends before `c0`, or is the path kid of `q`; the path
  kid is the last before-kid. All before-kids of `x` end before `c0`.

**F1.** If `u ∈ P \ {rho}` and `(u,z) ∈ E` with `z ∈ C`, then `u ∈ Anc` or `a(u) > by`.
*Proof.* If `a(u) < c0` and `u ∉ Anc`, then `b(u) < c0 ≤ a(z)`, which is a forward-cross edge (L5). ∎

**F2.** If `z ∈ C`, `v ∈ P` and `(z,v) ∈ E`, then `a(v) < c0`.
*Proof.* By N5, either `v ∈ T(z) ⊆ C` (impossible) or `a(v) < a(z) ≤ by`. Since `v ∉ C`, laminarity
excludes `a(v) ∈ [c0, by]`. ∎

---------------------------------------------------------------------------------------------------------

## 2. The program (recursive reading = Lean `dvisit`; the iterative text is handled in Section 8)

```
delInit:   if par(y) != x: return                           # non-tree deletion
           removeEdge(x, y)                                 # par(y) := rho, y in no list (not in root_succ)
           vc := subTree(y) (= C); vis := {}; ci0 := c0; ci1 := INF; ts := c0; trig := NONE; r := NONE
           locateNext()
delRun:    while vc != {}: visit(r)                         # one call = one "pass"

visit(u):                                                   # dvisit; one frame of delHybridDFS
  dEnter:  vis := vis + {u}
           if pre(u) >= ci0 or u in vc:  pre(u) := ts; rev(ts) := u; ts := ts + 1            # logs (u,in)
           g := (u in vc)
           if g: vc := vc - {u}; clearLoop(u)               # live-list quirk: removes kids at even indices
  dloopF:  i := 0
           repeat:  F := (g ? succ'(u) : kids(u))           # kids(u) is re-read from the CURRENT state
                    if i >= |F|: stop;  v := F[i];  i := i + 1
                    if (g ? (v in vc and v notin vis) : (overlap(v) or v in vc)):
                        if g: pullD(u, v)                   # removeEdge(par(v), v); addEdge(u, v) (append)
                        visit(v)
                        dCheck(v)
  dExit:   if ci1 = INF or post(u) <= ci1:  post(u) := ts; rev(ts) := u; ts := ts + 1; ci0 := ts   # logs (u,out)

overlap(v) := pre(v) <= ci1 and ci0 <= post(v)
dCheck(v)  := if trig = v: (if vc = {}: ci1 := ts - 1  else locateNext())

locateNext():
  tgt  := (trig = NONE ? y : trig)                          # the OLD trigger (read before trig is reassigned)
  lev(p)    := 1 + max(pre(p), max{post(c) : c in kids(p), pre(c) <= pre(tgt)})
  potPar(z) := min over p in {rho} ∪ pred'(z), p notin vc, of (lev(p), p)
  (ev, p, _, t) := min over z in vc of (potPar(z), pre(z), z)        # lexicographic
  v := rev(ev - 1)
  removeEdge(par(t), t)
  if v = p: addEdgeFirst(p, t)  else: addEdgeAfter(p, t, v)          # insert t right after v
  trig := t;   r := lca(r = NONE ? x : r, p)
```

Fidelity notes:

1. `do_dec_remove_edge_dfs` runs the **iterative** `delHybridDFS`. `dvisit` is its recursive reading, with
   the pending-child test after every child, graph frames included (Section 8).
2. Python list iterators are index based: `F[i]` is read from the live list, and once exhausted the
   iterator stays exhausted. `dloopF` stops at the first `none`.
3. `localEarliestVisitTime` reads the closure variable `trigger` while `min` is being evaluated, that is,
   **before** the tuple assignment rebinds it. `lev` therefore uses the OLD trigger. The Lean `lev` uses
   `s.trig` of the pre-state, which is correct. A probe that calls the closure after the assignment computes
   a different function.
4. Python `min` compares vertex labels second. Section 5.6 proves that no two candidates ever tie on
   `ev`, and that `pre(z)` already separates candidates of one parent. Labels never matter.
5. `lca(x', p)` climbs from `x'` until it meets `p`'s ancestor path or reaches `rho`.

---------------------------------------------------------------------------------------------------------

## 3. The oracle walk W

### 3.1 Definition

The *group* of `q ∈ P`:

* `Grp(rho)` is all of `C`, listed by increasing `a`.
* For `q ≠ rho`, `Grp(q) = [z ∈ succ'(q) : z ∈ C]` sorted by `a`.

In Lean, filter the preorder list of `C` (`rev_J` over `[c0, by]`, keeping entry events) by the edge
predicate; no sorting is needed.

Two mutually recursive procedures share a marked set `M ⊆ C` (initially empty) and one output event list.

```
walk(q),  q ∈ P:
   emit (q,in)
   for c in kids_J(q) \ {y} with a(c) < c0, in order:  walk(c)         # before-kids
   for z in Grp(q): if z notin M: block(z)                             # group loop; these z form B(q)
   for c in kids_J(q) \ {y} with a(c) > by, in order:  walk(c)         # after-kids
   emit (q,out)
block(z), z ∈ C:
   M := M + {z};  emit (z,in)
   for z' in succ'(z): if z' ∈ C \ M: block(z')
   emit (z,out)
```

`W` is the event list of `walk(rho)`. The callee relation gives the tree `T_W`: `par_W(v)` is the caller,
and `kids_W(v)` are the callees in call order. Times are `tau_W(e) = t0 + position of e in W`, which
defines `pre_W`, `post_W` and `rev_W`. The resulting state is `J_W`. The walk is computable; see
`witnesses/dfs_deletion/oracle_walk.py`.

Terminology:

* A **block root** is a `C`-vertex entered from `walk`, so `par_W ∈ P`. `B(q) = kids_W(q) ∩ C`.
* The **anchor** `alpha(q)` is `(c,out)` for the last before-kid `c` of `q` if there is one, else
  `(q,in)`.
* The **group point** `g(q) = tau_W(alpha(q)) + 1` is the `W`-time at which `q`'s group loop starts.
* The **group end** `e(q)` is the `W`-time of the first event after the group loop: an after-kid entry,
  or `(q,out)`.

### 3.2 Basic facts

**W0 (well defined; each vertex once).** `P` is closed under old parents, and `C` under old children.
`walk` therefore descends the old tree restricted to `P` and reaches each `P`-vertex exactly once. `block`
marks before it recurses, so each `C`-vertex is entered at most once. Because `Grp(rho) = C`, every
`C`-vertex is marked by the end of `rho`'s group loop. `W` is the Euler tour of `T_W`, so `J_W` satisfies
L1-L3.

**W1 (prefix).** The first `c0 - t0` events of `W` are exactly the old events with time `< c0`, at the
same times. Also `g(x) = c0`.

*Proof.* Let `q ∈ P` with `b(q) < c0`. Then `q ∉ Anc` and `a(q) < c0`, so `Grp(q)` is empty by F1, and the
same holds for all its descendants. Hence `walk(q)` emits exactly `Eul_J(q)`.

Along the path `rho = q0, ..., qd = x`, `walk(q_i)` emits `(q_i,in)`, then the old tours of the
before-kids preceding the path kid, then `walk(q_(i+1))`. At `x` it emits `(x,in)` and the old tours of
`x`'s before-kids, all of which end before `c0`. Then the group loop starts.

The old events with time `< c0` are exactly these events, in this order, since the old event at `c0` is
`(y,in)`. ∎

**W2 (P-skeleton).**
1. `par_W(v) = par_J(v)` for `v ∈ P \ {rho}`.
2. For `q ∈ P`, `kids_W(q)` is the before-kids, then `B(q)`, then the after-kids. The `P`-elements, in
   order, are `kids_J(q) \ {y}`, and `B(q)` is increasing in `a`.
3. `P`-events occur in `W` in the same relative order as in `J`.

*Proof.* Items 1 and 2 hold by construction. For item 3, `W` restricted to `P`-events is the Euler tour of
the old tree with `T(y)` removed, which is also what `J`'s tour becomes when the contiguous `T(y)` segment
is deleted. ∎

### 3.3 Timing identity and the window

**W3 (timing identity).** Let `e` be a `P`-event.
* If `tau_J(e) < c0`, then `tau_W(e) = tau_J(e)`.
* Otherwise `tau_J(e) > by` and `tau_W(e) = tau_J(e) - 2k + n(e)`, where `n(e)` is the number of
  `C`-events before `e` in `W`, `0 ≤ n(e) ≤ 2k`.

Hence `tau_W(e) ≤ tau_J(e)`, with equality iff `tau_J(e) < c0` or `n(e) = 2k`.

*Proof.* Count the predecessors of `e`. By W2.3, both lists have the same `P`-events before `e`.

* In `J`, the `C`-events before `e` number `0` if `tau_J(e) < c0` and `2k` otherwise, because `C` fills
  `[c0, by]` and `P`-events lie outside that range.
* In `W` they number `n(e)`, and `n(e) = 0` when `tau_J(e) < c0` by W1. ∎

Define `c1 = max over C-events of tau_W`: the exit of the last block root.

**W4 (window).**
1. Every `C`-event has `W`-time in `[c0, c1]`, and `c1 ≥ by`.
2. Every event with `W`-time `< c0` or `> c1` has `tau_W = tau_J`.
3. Every `P`-event with `tau_W(e) < c1` satisfies `tau_W(e) < tau_J(e) ≤ c1`. The `2k - n(e)` `C`-events
   after `e` occupy distinct times in `(tau_W(e), c1]`, which gives the bound.
4. In particular, a `P`-event is never at time `c1`.

*Proof.*
1. The `2k` distinct `C`-times are all `≥ c0` by W1, so `c1 ≥ c0 + 2k - 1 = by`.
2. This follows from W1 and from W3 with `n(e) = 2k`.
3. This is direct counting, as stated.
4. The event at `c1` is a `C`-exit. ∎

### 3.4 Group structure

**W5.** Let `q ∈ P`.

1. Every `z ∈ Grp(q)` has `pre_W(z) < e(q)`.
2. Let `B(q) = [t1..tm]`. Then `pre_W(t1) = g(q)`, `pre_W(t(j+1)) = post_W(tj) + 1`, and
   `e(q) = post_W(tm) + 1`, or `e(q) = g(q)` if `m = 0`. No `P`-event lies in `[g(q), e(q))`, so
   `alpha(q)` is the last `P`-event before `g(q)`.
3. When the loop examines `z ∈ Grp(q)`, `z` is entered iff it is unmarked at that moment. Hence each `tj`
   is the `a`-least unexamined, unmarked member at time `pre_W(tj)`.
4. `kids_W(z)` for `z ∈ C` is `[z' ∈ succ'(z) ∩ C : z' unmarked when examined]`, in list order. Every `C`
   member of `succ'(z)` is marked before `post_W(z)`. `P`-members of `succ'(z)` have `a < c0` (F2), so
   `W` visits them before `c0`.
5. A `C`-vertex never has a `P`-child in `T_W`, so a `C`-vertex is never an ancestor of a `P`-vertex.

*Proof.* By construction. ∎

### 3.5 W is legal for G'

**Theorem A.** `J_W` is legal for `G'`.

*Proof.* L1-L3 hold by W0.

L4 (tree edges):
* For `v ∈ P \ {rho}`, `par_W(v) = par_J(v)` (W2), and `(par_J(v), v) ∈ E` is not `(x,y)`.
* A block root `z` of `q ≠ rho` has `z ∈ Grp(q) ⊆ succ'(q)`.
* A non-root `C`-vertex `z'` with parent `z` has `z' ∈ succ'(z)` (W5.4).

L5 (no forward-cross), for each edge `(u,v) ∈ E'`:
* **`u, v ∈ P`.** `(u,v) ∈ E`, so not `b(u) < a(v)`. The events `(u,out)` and `(v,in)` keep their relative
  order (W2.3), so not `post_W(u) < pre_W(v)`.
* **`u ∈ C`, `v ∈ P`.** `a(v) < c0` (F2), so `pre_W(v) = a(v) < c0 ≤ pre_W(u)`.
* **`u, v ∈ C`.** `pre_W(v) < post_W(u)` by W5.4.
* **`u ∈ P`, `v ∈ C`.** `v ∈ Grp(u)`, so `pre_W(v) < e(u) ≤ post_W(u)` by W5.1.
* **Virtual edges.** `rho` is an ancestor of every vertex. ∎

### 3.6 Times W does not change

`J` and `J_W` agree on every event outside `[c0, c1]` (W4.2). `P`-events inside the window move strictly
earlier, but keep their relative order and stay `≤ c1` (W4.3). This is the window/change-summary content
needed downstream.

### 3.7 Remark (canonical characterization; not needed for the Lean route)

`J_W` equals the DFS of `G'` from `rho` with successor orders:
* at `u ∈ C`, `succ'(u)` in list order;
* at `u ∈ P \ {rho}`, `succ'(u)` sorted by `a`;
* at `rho`, all of `V` sorted by `a`.

The reason is that at each step the walk enters the same vertex this DFS would. At a `P`-vertex, every
successor that the walk does not enter is already visited (by L5, F1, F2 and W1). The oracle confirms
this in every case (`canonical_run_check.py`).

---------------------------------------------------------------------------------------------------------

## 4. The simulation invariant

Fix the instance. For a program state `S` write `tau = ts_S`. Relative to `W` at time `tau`, a vertex `v`
is:
* **W-finished** if `post_W(v) < tau`;
* **W-active** if `pre_W(v) < tau ≤ post_W(v)`;
* **W-future** if `pre_W(v) ≥ tau`.

The **W-stack** at `tau` is the list of W-active vertices sorted by `pre_W`; it is a chain of `T_W`
starting at `rho`, and its last element is the **W-top**. `tau` is **between blocks** if no `C`-vertex is
W-active.

`Pend(S)` is `{trig}` if `trig ∈ vc`, and empty otherwise. `Hung(S) = {block roots t : pre_W(t) < tau} ∪
Pend(S)`.

**GI(S)** says that the state is `W` up to `tau`, and old after it.

* **GI1 (stamps)** For all `v ∈ V^` and `κ ∈ {in,out}`: `tau_S(v,κ) = tau_W(v,κ)` if
  `tau_W(v,κ) < tau`, else `tau_J(v,κ)`.
* **GI2 (rev)** `rev_S(i) = rev_W(i)` for `i < tau`, and `rev_S(i) = rev_J(i)` for `i ≥ tau`.
* **GI3 (pending set)** `vc_S = {z ∈ C : pre_W(z) ≥ tau}`, and `vis_S ∩ C = C \ vc_S`.
* **GI4 (P-parents)** `par_S(v) = par_J(v)` for `v ∈ P \ {rho}`.
* **GI5 (P-lists)** For `q ∈ P`, including `rho` (`root_succ`):
  `kids_S(q) = [v ∈ kids_W(q) : v ∈ P ∪ Hung(S)]`, keeping order.
* **GI6 (C-tree)**
  * For `z ∈ C` with `pre_W(z) < tau`: `par_S(z) = par_W(z)` and
    `[w ∈ kids_S(z) : pre_W(w) < tau] = [w ∈ kids_W(z) : pre_W(w) < tau]`.
  * For every `z ∈ C`, each `w ∈ kids_S(z)` with `pre_W(w) ≥ tau` is an old kid of `z`. These are stale
    survivors of `clearLoop`, or unvisited old structure. The one exception: at the entry of a pulled
    vertex `v`, `v ∈ kids_S(par_W(v))` already, with `pre_W(v) = tau`.
  * `TWF` holds (already proved in Lean).
* **GI7 (window)**
  * `ci0 = 1 + max{post_W(v) : c0 ≤ post_W(v) < tau}`, or `c0` if that set is empty. Hence
    `c0 ≤ ci0 ≤ tau`.
  * `ci1 ∈ {INF, c1}`.
  * `tau ≤ c1` implies `ci1 = INF`, and `ci1 = c1` implies `tau = c1 + 1`.
* **GI8 (pass root)** After the first `locateNext`, `r = lca_J(x, {par_W(t) : t ∈ Hung(S)})`, which is a
  vertex of `Anc`, and `par_W(t) ∈ T_J(r)` for `t ∈ Pend(S)`.
* **GI9 (trigger)**
  1. If `trig ∈ vc`, then `pre_W(trig) = min{pre_W(z) : z ∈ vc}`.
  2. Otherwise `trig` is the block root with the largest `pre_W` below `tau`: the current or the last
     block.
  3. At every call entry and every cursor read (that is, outside the `dCheck`/`locateNext` step that
     follows a block root's return): if `tau` is between blocks and `vc ≠ {}`, then `trig` is pending.
* **GI10 (log; ghost `lg`)** `lg` is the list of `W`-events with time in `[c0, tau)`, in order. So the
  program has performed exactly those events.
* **GI11 (visited P)** Every `v ∈ vis ∩ P` has `pre_W(v) < tau`, and is either an open call (on the call
  stack) or returned. If it returned, then `post_W(v) < tau`, or (`ci1 = c1` and `post_W(v) > c1`).

**ST (stack).** The open calls, outermost first, form a prefix of the W-stack at `tau*` that starts at the
current pass root `r`. Here `tau* = tau` if `ci1 = INF`, else `tau* = c1 + 1`. In the recursive proof this
is the nesting of call preconditions; in the task machine it is an explicit invariant.

**LI (loop invariant of a frame of `u` with cursor `i`).**

For a tree frame (`u ∈ P`), with `L = kids_S(u)` read live:
* **LI1** For every `j < i`: `post_W(L[j]) < tau`, or (`ci1 = c1` and `post_W(L[j]) > c1`).
* **LI2** Let `v` be the first element of `L[i..]` that is not W-finished, if there is one.
  * If `ci1 = INF`, then `pre_W(v) ≤ tau`: either `v` is W-active, or `(v,in)` is `W`'s next event.
  * If `ci1 = c1`, then `v` is W-future.
* **LI3** If `ci1 = INF` and every element of `L[i..]` is W-finished, then `post_W(u) = tau`.

For a graph frame (`u ∈ C`), with `F = succ'(u)`:
* **LI4** Every `z ∈ F[0..i) ∩ C` has `pre_W(z) < tau`, and `u` is the W-top.

**CS (call spec).** Suppose `visit(u)` is called in a state `S` satisfying GI and ST, with `u ∉ vis_S`,
and one of:
* **fresh:** `pre_W(u) = tau`;
* **resume:** `u ∈ P` and `pre_W(u) < c0 ≤ tau ≤ post_W(u)`. Then `u ∈ Anc`, `pre_W(u) = a(u)`, and
  `W` is inside `u`.

Then the call returns a state `S'` satisfying GI and ST for the caller, with `u ∈ vis_S'`, and:
* if `post_W(u) ≤ c1`: `tau' = post_W(u) + 1`, so `u`'s exit was stamped at `post_W(u)`;
* if `post_W(u) > c1`: `tau' = c1 + 1` and `ci1 = c1`. `u`'s exit is not stamped, and
  `post(u) = b(u) = post_W(u)`.

In both cases the call has performed exactly the `W`-events of `[tau, tau')`.

**NEXT (consequence of GI9).** Suppose `W`'s next event at `tau` is the entry of a `C`-vertex `t` whose
`W`-parent is in `P`. Then `t = trig ∈ Pend(S)`.

*Proof.* `tau` is between blocks: `T_W`-ancestors of a `P`-vertex are in `P` (W5.5). Also `vc ∋ t`. By
GI9.3, `trig` is pending. By GI9.1, `pre_W(trig) = min over vc = pre_W(t)`. ∎

---------------------------------------------------------------------------------------------------------

## 5. Step lemmas (each preserves GI; proofs use only W0-W5, F1, F2 and L1-L5 of `J`)

### 5.1 Start

After `delInit`'s detach and set-up, and before `locateNext`, GI1-GI7 and GI10 hold at `tau = c0` with
`Hung = {}` and `lg = []`.

* **GI1/GI2:** nothing has changed, and `W` agrees with `J` below `c0` (W1).
* **GI3:** `vc = subTree(y) = C` (Lean `delInit_facts`, `subTree_iff`), and `vis = {}`.
* **GI4:** only `y ∈ C` moved.
* **GI5:** `kids_S(x) = kids_J(x) \ {y}`, and every other `P`-list is the old one. Both are the
  `P`-filter of `kids_W` (W2.2).
* **GI6:** the `C`-part is the old tree.
* **GI7:** `ci0 = c0` and `ci1 = INF`.

At `tau = c0`, `tau` is between blocks, the W-top is `x`, and `x`'s group starts now (`g(x) = c0`, W1).
The first `locateNext` is the **initial case** of KEY (5.6). It establishes GI with `Pend = {t1}`, plus
GI8 and GI9.

### 5.2 Entry (`dEnter`), under the CS precondition

**Fresh, `u ∈ C`.**
* Stamping: `u ∈ vc` (GI3), so `pre(u) := tau = pre_W(u)`, `rev(tau) := u = rev_W(tau)`, and the log gets
  `(u,in)`. This gives GI1, GI2 and GI10.
* Then `vc := vc - {u}`, which gives GI3 at `tau + 1`.
* `clearLoop(u)`: before entry, `kids_S(u)` holds only W-unvisited old kids of `u`.
  * A W-visited `C`-vertex has `par_S = par_W`, which is not `u` because `u` is W-unvisited.
  * A `P`-vertex never sits in a `C`-list (GI4, GI5 and `TWF`).

  Removing some of these kids keeps GI6. The survivors are stale old kids, and `u` has no W-visited kid
  yet. Lean: `clearLoop_succ_all` and `dEnter_succ_self` give the exact survivors (`keepAlt`), but GI6
  only needs "subset of old kids".
* ST: `u` is now the W-top. LI4 holds at `i = 0`.

**Fresh, `u ∈ P`.**
* `pre_S(u) = a(u) ≥ pre_W(u) = tau ≥ ci0` by GI1, W3 and GI7, so the entry is stamped:
  `pre(u) := tau`. GI1, GI2 and GI10 follow.
* `g = false`. `a(u) > by` (W1, W3), so all kids of `u` are after-kids.
* LI at `i = 0`: `W`'s next event after `(u,in)` is the first `W`-kid of `u`, or `(u,out)`. The first
  `W`-kid is either `u`'s first block root, which is pending by NEXT and hence in `L` by GI5, or a
  `P`-kid, which is in `L`. So LI2 and LI3 hold.

**Resume (`u ∈ Anc`).**
* `u ∉ vc`, and `pre_S(u) = a(u) = pre_W(u) < c0 ≤ ci0`. So there is no stamp, and GI1 already holds.
* `vis += u` gives GI11.
* LI at `i = 0`: the first element of `L` that is not W-finished is `u`'s W-active kid, if `u` is not the
  W-top. That kid is a `P`-vertex in `L`. Otherwise it is `u`'s next `W`-kid (P, or pending by NEXT), or
  there is none, in which case `post_W(u) = tau`.

  Why the W-stack below `u` contains no `C`-vertex: such a vertex would have been entered at a time in
  `[c0, tau)`, hence by the program (GI10). That is impossible, because the program has not entered the
  subtree below `u`; frames nest along the tree.

### 5.3 Tree-frame loop step (`u ∈ P`, `L = kids_S(u)`, cursor `i`, `v = L[i]`)

**A. `v` is W-finished.**
* `post_S(v) = post_W(v) < ci0` by GI1 and GI7. If `post_W(v) ≥ c0` then `ci0 > post_W(v)`; otherwise
  `ci0 ≥ c0 > post_W(v)`.
* `v ∉ vc`: `v ∈ P`, or `v ∈ C` and W-visited.
* The test fails and the cursor advances. LI1 still holds.

**B. `ci1 = c1` and `v` is not W-finished.**
* By LI2, `v` is W-future: `pre_S(v) = a(v) ≥ pre_W(v) ≥ c1 + 1 > ci1`.
* `vc = {}`, so the test fails.
* LI1 holds because `post_W(v) > c1`.

**C. `ci1 = INF` and `v` is not W-finished.** By LI2, `v` is W-active or `pre_W(v) = tau`.

* **C1: `v` is W-active.** Then `v ∈ P` and `pre_W(v) < c0`; that is, `v` is the path kid, a resume
  vertex.

  Why: suppose instead `c0 ≤ pre_W(v) < tau`. Then `(v,in) ∈ lg` (GI10), so `v ∈ vis`. By GI11, `v`
  either returned, which forces `post_W(v) < tau` and contradicts W-active, or is an open call, which
  contradicts ST because `u` is the innermost frame.

  The test passes: `overlap(v)` holds, since `post_S(v) = b(v) ≥ post_W(v) ≥ tau ≥ ci0`. The same
  argument shows `v ∉ vis`. So CS(resume) applies.

* **C2: `pre_W(v) = tau`.** Either `v ∈ P`, or `v ∈ Hung` with `pre_W(v) ≥ tau`, i.e. `v = trig ∈ vc`.
  * The test passes: `v ∈ vc`, or `overlap(v)` because `b(v) ≥ post_W(v) > tau ≥ ci0`.
  * `v ∉ vis` because `pre_W(v) = tau`, by GI3 and GI11.
  * CS(fresh) applies.

**After the child returns** (CS gives `tau''`) and after `dCheck` (5.5), the invariant moves on to cursor
`i + 1`. Frame stability (FS) makes this work. During `visit(v)`, `kids_S(u)` only gains block roots
hung by `locateNext`. Each such root is a `W`-kid of `u` whose entry comes after `pre_W(v)`, so GI5 places
it **after** `v`. `P`-lists never lose elements. Hence `v` is still at index `i`.

* LI1: `v` is W-finished, or (`ci1 = c1` and `post_W(v) > c1`).
* LI2/LI3: `W` is back at `u`. Every element after the cursor is a `W`-kid of `u` after `v`, so W-future.
  * `u`'s next `W`-kid has `pre_W = tau''`. It is in `L` if it is a `P`-kid, or if it is a block root,
    because by NEXT it is then the pending trigger, possibly just hung by `dCheck` (5.6, case a).
  * If there is no next kid, `W`'s next event is `(u,out)` at `tau''`.
  * If `dCheck` has just set `ci1 = c1`, all remaining elements are W-future, which is LI2 for
    `ci1 = c1`.

### 5.4 Graph-frame loop step (`u ∈ C`, `F = succ'(u)`, `v = F[i]`)

`W` is inside `block(u)`, examining `succ'(u)` in the same order (LI4).

* **`v ∈ C ∩ vc`** (W-future, unmarked). `W` enters `v` now: `pre_W(v) = tau` and `par_W(v) = u` (W5.4).
  * The program's test is true (GI3), and `pullD(u, v)` runs.
  * `par_S(v)` is a `C`-vertex, or `v` is detached. `v` is in no `P`-list: by GI5, `P`-lists hold only
    `P ∪ Hung`, and `v ∉ Hung` because during a block `trig` is the visited block root (GI9.2). So the
    removal edits only a `C`-list.
  * The append makes `v` the newest element of `kids_S(u)`, which is the GI6 exception at entry. After
    the entry, the visited part of `kids_S(u)` equals the first `W`-kids of `u` (GI6).
  * `par_S(v) = u = par_W(v)`.
  * CS(fresh) applies, and returns with `tau'' = post_W(v) + 1`.
  * `dCheck(v)` is vacuous: `trig` is the block root, entered before `v`, so `trig ≠ v`.
  * LI4 holds at `i + 1`.
* **`v ∈ C \ vc`.** `v` is W-visited and marked, so both `W` and the program skip it.
* **`v ∈ P`.** The program skips it (`v ∉ vc`). `W` never enters `P`-vertices from a block; `v` was
  visited before `c0` (F2, W1).
* **Loop exhausted.** `W` emits `(u,out)` next, so `post_W(u) = tau`.

### 5.5 `dCheck(v)` in a tree frame, after `v` returned

If `v ≠ trig`, nothing happens.

If `v = trig`, then `v` is the block root just finished (GI9.2): `tau = post_W(v) + 1`, `tau` is between
blocks, and the W-top is `u = par_W(v)`.

* **`vc = {}`.** All `C`-entries happened inside `v`'s block (blocks are contiguous, W5.2), so
  `c1 = post_W(v) = tau - 1`. Setting `ci1 := tau - 1 = c1` gives GI7.
* **`vc ≠ {}`.** KEY (5.6) runs, regular case, with `pi = u` and `t_prev = v`.

### 5.6 KEY: `locateNext` picks W's next block root and hangs it at its W position

**Hypotheses.**
* GI1-GI7, GI10 hold.
* `tau` is between blocks, `vc ≠ {}`, and `Pend = {}`: every hung root has been `W`-entered.
* Either
  * **initial:** `tau = c0`, `trig = NONE`, `tgt = y`, `pi = x`; or
  * **regular:** `trig = t_prev`, a block root with `post_W(t_prev) = tau - 1`, `tgt = t_prev`,
    `pi = par_W(t_prev)`.

  In both cases `pi` is the W-top at `tau`.

Let `t*` be the element of `vc` with the least `pre_W` (`W`'s next block root), and `q* = par_W(t*)`.

**Conclusion.**
* `locateNext` chooses `t = t*` and `p = q*`, with `ev ≥ tau`.
* The anchor `v = rev_S(ev - 1)` is the predecessor of `t*` in `[w ∈ kids_W(q*) : w ∈ P ∪ Hung ∪ {t*}]`,
  or `p` itself if there is none.
* `t*` is inserted exactly there.
* Afterwards GI holds with `Pend = {t*}`, and GI8 and GI9 hold.

*Proof.*

**Step 1: candidates are P-vertices.**
Let `q ∈ C` with `q ∉ vc`. By GI3, `pre_W(q) < tau`, and since `tau` is between blocks,
`post_W(q) < tau`. By W5.4, every `C`-successor of `q` has `pre_W < post_W(q) < tau`, so none of them is
in `vc`, and `q` is a candidate for no `z ∈ vc`.

Every candidate `q` (with `q ∈ {rho} ∪ pred'(z)`, `q ∉ vc`, `z ∈ vc`) is therefore in `P`, and
`z ∈ Grp(q)`.

**Step 2: three classes.**
Let `q` be a candidate with `z ∈ vc ∩ Grp(q)`. By W5.1, `pre_W(z) < e(q)`, and `pre_W(z) ≥ tau`, so
`e(q) > tau`.

* **(a) `g(q) ≤ tau`.** `q`'s group loop is running at the between-blocks time `tau`, so `q` is the
  W-top: `q = pi`. In the initial case, `g(x) = c0 = tau`.
* **(b) `g(q) > tau` and `alpha(q) = (c,out)`.**
  * `post_W(c) ≥ tau ≥ c0` and `a(c) < c0` give `b(c) ≥ c0` (W1, W3).
  * Hence `c ∈ Anc` is `q`'s path kid, so `q ∈ Anc` and `q ≠ x`. Recall that `x`'s before-kids end
    before `c0`.
  * `c` is W-active at `tau`.
* **(c) `g(q) > tau` and `alpha(q) = (q,in)`.** `q` is W-future, and `a(q) > by` (W1, W3).

**Step 3: values of `lev`.**
Recall `lev(q) = 1 + max(pre_S(q), max{post_S(c) : c ∈ kids_S(q), pre_S(c) ≤ pre_S(tgt)})`, where
`pre_S(tgt)` is `c0` in the initial case and `pre_W(t_prev) ∈ [c0, tau)` in the regular case.

* **(a) regular.** By GI5, `kids_S(pi)` is the `P ∪ Hung` part of `kids_W(pi)`. Each element is
  W-finished or W-future, because `pi` is the W-top.
  * A W-finished element is `t_prev` or precedes it, so `pre ≤ pre_W(t_prev)` and
    `post ≤ post_W(t_prev) = tau - 1`, with equality for `t_prev`.
  * A W-future element is a `P`-vertex (`Pend = {}`) with `pre_S = a ≥ pre_W ≥ tau > pre_S(tgt)`, so it is
    excluded.
  * `pre_S(pi) < tau`.

  Therefore **`lev(pi) = tau`**.
* **(a) initial.** `kids_S(x) = kids_J(x) \ {y}`. Before-kids have `pre ≤ c0` and `post < c0`; after-kids
  have `pre > by ≥ c0` and are excluded. By N2, the maximum of `a(x)` and the before-kids' posts is
  `c0 - 1`. Therefore **`lev(x) = c0 = tau`**.
* **(b).** `kids_S(q)` is `q`'s `P`-kids: none of `q`'s block roots is entered before `g(q) > tau`, and
  `Pend = {}`.
  * Before-kids are included (`pre = a < c0 ≤ pre_S(tgt)`). Their maximal `post` is `b(c)`, where
    `post_S(c) = b(c)` by GI1 because `post_W(c) ≥ tau`.
  * After-kids are excluded: `a ≥ pre_W ≥ tau > pre_S(tgt)` in the regular case, and `a > by ≥ c0`
    initially.

  Therefore **`lev(q) = b(c) + 1 = tau_J(alpha(q)) + 1 ≥ tau + 1`**, since `b(c) ≥ post_W(c) ≥ tau` (W3).
* **(c).** All kids are after-kids and are excluded, and `pre_S(q) = a(q)`. Therefore
  **`lev(q) = a(q) + 1 = tau_J(alpha(q)) + 1 ≥ pre_W(q) + 1 ≥ tau + 1`**.

**Step 4: the minimum.** Put `N(pi) = tau` and `N(q) = g(q)` for the other classes.

*Fact N.* Every candidate satisfies `N(q) ≥ pre_W(t*)`, and `N(q*) = pre_W(t*)`.

*Proof of Fact N.* Suppose `N(q) < pre_W(t*)`. `W` enters no `C`-vertex during `[tau, pre_W(t*))`, so at
time `N(q)` the vertex `z` is unmarked. At time `N(q)`, `W` is in `q`'s group loop, and `z` has not been
examined: had it been examined, it would have been entered. By W5.2 and W5.3, `W` enters a `C`-vertex at
`N(q)`. That contradicts `t*` being the first `C`-entry after `tau`.

For the equality: `t*` is a block root, because its `W`-parent is W-active at `pre_W(t*)` and cannot be a
`C`-vertex. It is entered in `q*`'s group loop. Entries made by that loop at or after `tau` happen at times
`≥ N(q*)`, so `pre_W(t*) ≥ N(q*)`. Together with the first part, `N(q*) = pre_W(t*)`. ∎

The selection then follows:
* **`pi` is a candidate.** `lev(pi) = tau` is strictly smaller than every other `lev` (Step 3). Also
  `pre_W(t*) ≤ N(pi) = tau ≤ pre_W(t*)`, so `t*` is entered at `tau` by the W-top: `q* = pi`.
* **`pi` is not a candidate.** Every candidate is of class (b) or (c), with `lev(q) = tau_J(alpha(q)) + 1`
  and `N(q) = tau_W(alpha(q)) + 1`.
  * The anchors are `P`-events, whose relative order is the same in `J` and `W` (W2.3).
  * Distinct candidates have distinct anchors: `(q,in)` determines `q`, and `(c,out)` determines
    `q = par_J(c)`.
  * So `lev` and `N` order the candidates identically, without ties, and the `lev`-minimum is `q*`.
* **Ties.** Distinct candidates have distinct `lev`, so Python's label comparison is never reached. For a
  fixed candidate, `pre(z) = a(z)` (GI1) is injective.
* **The trigger.** `potPar(z) = (lev(q*), q*)` exactly for `z ∈ vc ∩ Grp(q*)`, and is larger for every
  other `z`. The outer `min` takes the `a`-least `z ∈ vc ∩ Grp(q*)`. In `W`, `q*` enters the `a`-least
  unexamined unmarked member of its group at `N(q*)` (W5.3). No marking happens in `[tau, N(q*))`, so
  that member is the same `z`, namely `t*`.

Hence `(ev, p, _, t) = (lev(q*), q*, a(t*), t*)`, and **`ev ≥ tau`** (this is K1).

**Step 5: the anchor.** `v = rev_S(ev - 1)`:
* **(a) regular:** `rev_S(tau - 1) = rev_W(tau - 1) = t_prev` (GI2).
* **(a) initial:** `rev_S(c0 - 1) = rev_J(c0 - 1)`, the vertex of `alpha(x)`: `x`, or `x`'s last
  before-kid.
* **(b):** `rev_S(b(c)) = rev_J(b(c)) = c`, by GI2 and L3, since `b(c) ≥ tau`.
* **(c):** `rev_S(a(q*)) = q* = p`, so `addEdgeFirst` runs.

In every case, either `v = p` and `t*` is `p`'s first kid in `W`'s filtered list, or `v ∈ kids_S(p)`
and `t*` comes immediately after `v` in `[w ∈ kids_W(q*) : w ∈ P ∪ Hung ∪ {t*}]`:
* in (a), `t*` is `pi`'s next `W`-kid after `t_prev`;
* in (a) initial and in (b), `t*` is the first block root, right after the last before-kid;
* in (c), `t*` is the first kid.

This **anchor-in-list** fact is the proof obligation behind python's `index()`, which raises on a missing
anchor, whereas Lean's `insAfter` appends.

**Step 6: detach and insert.**
* `t* ∈ vc` is in no `P`-list (GI5), so `removeEdge(par(t*), t*)` touches a `C`-list or nothing, and GI6
  is kept.
* Inserting `t*` after `v` (or first) produces exactly the GI5 list with `Pend = {t*}`. Lean:
  `insAfter_split`, `erase_insAfter_next` and `locateNext_kids_p`.
* `par(t*) := q*`. GI4 constrains only `P`-vertices, so it is unaffected.
* Stamps, `rev`, `vc` and `ci` are untouched (`locateNext_fields`).

**Step 7: `r`.** `lca` of two vertices of `P` climbs only `P`-parents (GI4, W5.5), so `lca_S = lca_J`.
`r' = lca_J(r or x, q*)`, which gives GI8. GI9.1 holds because `t*` is the argmin.

**Step 8: insertion at a cursor.**
* In case (a), `pi`'s frame is running with cursor `index(t_prev) + 1`, which is exactly the insertion
  index.
* In case (b) with `q*` an open frame, that frame is suspended right after reading its path kid `c`, with
  cursor `index(c) + 1`, again the insertion index.
* In case (c), and in case (b) with `q*` above the pass root, `q*` has no frame.

No frame skips or re-reads an element. The earlier probes' "relocation at the cursor" (79/79) is this
corollary. ∎

### 5.7 Exit (`dExit`), when a frame's list is exhausted

* **Graph frame.** `post_W(u) = tau` (5.4) and `ci1 = INF`, because `tau ≤ c1`. The exit is stamped
  `post(u) := tau`, and `ci0 := tau + 1`. This gives GI1, GI2, GI7 and GI10.
* **Tree frame, `ci1 = INF`.** LI3 gives `post_W(u) = tau`, and the exit is stamped in the same way.
* **Tree frame, `ci1 = c1`.** `tau = c1 + 1`, and `u` is an open call, so by ST it is W-active at
  `c1 + 1`. Then `post_W(u) > c1`, and `post_S(u) = b(u) = post_W(u) > ci1` (GI1, W4.2). The exit is not
  stamped, which is correct: the time does not change.

### 5.8 Call spec CS

Induction on the call depth, i.e. the Lean fuel `n`, with an inner induction on the `dloopF` budget. The
body is entry (5.2), then the loop under LI (5.3/5.4, with 5.5 and 5.6 after each child), then exit
(5.7). Each child call meets the CS precondition, as established in 5.3 C1/C2 and 5.4. Each iteration
advances the cursor, and the list can grow only at the cursor (5.6 Step 8), so the loop ends within the
budget of Section 7. The postcondition is the outcome of 5.7.

### 5.9 Passes and the driver (`delRun`)

**Driver invariant before a pass.**
* GI holds, `vc ≠ {}`, `tau` is between blocks, `trig` is pending, and no call is open.
* `r ∈ Anc`, `r ∉ vis`, and `par_W(trig) ∈ T_J(r)`.
* `r` is W-active: `pre_W(r) = a(r) < c0 ≤ tau ≤ pre_W(trig) < post_W(r)`.

Initially (after `delInit`) `tau = c0`, `r = lca_J(x, q1)` and `vis = {}`.

A pass is `visit(r)` under CS(resume). Afterwards:
* **`vc = {}`.** The run is finished, with `ci1 = c1` (5.5).
* **`vc ≠ {}`.** Then `ci1 = INF` and `tau' = post_W(r) + 1`, which is between blocks, and `trig` is
  pending.
  * `r_S ≠ r`: otherwise `par_W(trig) ∈ T_J(r)` would put `trig` inside `T_W(r)` (W2), forcing
    `pre_W(trig) < post_W(r) < tau'`.
  * So the new root `lca_J(r, par_W(trig))` is a proper ancestor of `r`.
  * It is unvisited: every program-visited vertex lies inside the nested `W`-subtrees of the earlier pass
    roots.
  * It is W-active.
* The intermediate ancestors between the old root and the new one are entered by the new pass as resume
  vertices. The old root is skipped, because its exit is stamped and below `ci0`.

There are at most `depth_J(x) + 1` passes.

---------------------------------------------------------------------------------------------------------

## 6. Main theorem and corollaries

**Proof of Theorem 1.** At termination `vc = {}`, `ci1 = c1`, `tau = c1 + 1`, no call is open,
`Pend = {}` and `Hung` is the set of all block roots.

* **Stamps.** GI1 and W4.2: every event with `tau_W ≥ c1 + 1` has `tau_J = tau_W`.
* **`rev`.** `rev_S(i) = rev_W(i)` for `i ≤ c1` (GI2). For `i > c1`, `rev_S(i) = rev_J(i) = rev_W(i)`,
  because the same event sits at time `i` (W4.2, N4).
* **`P`-parents and `P`-lists.** GI4 and GI5, with `Hung = W`'s block roots.
* **`C`.** Every `C`-vertex is visited, so `par_S = par_W`. Every element of `kids_S(z)` is visited: no
  unvisited `C` remains, and `P` never enters a `C`-list. Hence `kids_S(z) = kids_W(z)` (GI6).

So `S = J_W`, which is legal for `G'` (Theorem A). ∎

**Corollaries.**

1. **Configuration for `G'`:** `Jungle`, real tree edges `⊆ E'`, and `dfs_valid`, directly from
   Theorem A. This is the recommended Lean route; FrameworkFacts is not needed.
2. **Change summary.**
   * The re-hung set is exactly `C`; `P`-parents are unchanged (W2).
   * Every event outside `[c0, c1]` keeps its time.
   * `P`-events inside the window keep their relative order and stay `≤ c1`.
   * The new parents of `C` are `par_W`: block roots hang under `P`-vertices `q` with `(q,t) ∈ E'` or
     `q = rho`, and other `C`-vertices hang under their `W`-parent.
3. **The existing Lean target `DelFinal c0 c1 a b y f`** (with `c1` as in W4) follows from GI10 and
   W1-W4:
   * **`pre_iff`:** logged entries are exactly the visited vertices with `a ≥ c0`, namely `C` and fresh
     `P`; resume vertices have `a < c0`.
   * **`post_iff`:** a logged `P`-exit has `tau_W < c1` (W4.4), so `b ≤ c1` (W4.3). Conversely, a visited
     vertex with `b ≤ c1` has `c0 ≤ post_W ≤ b ≤ c1`, so it was performed.
   * **`*_rng`:** from GI10.
   * **`*_fr`:** an unlogged event has `tau_W ∉ [c0, c1]`, so `tau_W = tau_J` (W4.2).
   * **`cov1`/`cov2`:** an old time in `[c0, c1]` belongs to `C`, or to a `P`-event with
     `c0 ≤ tau_W ≤ tau_J ≤ c1`, which is performed, so the vertex is visited.
   * **`win`:** from W4.3, and `b > by` for `Anc`.
   * **`c0 ≤ c1`, `by ≤ c1`:** from W4.1.

   Then `fw_gen_del` gives `FwGenD`. The FrameworkFacts field `inside` is L5 of Theorem A.

---------------------------------------------------------------------------------------------------------

## 7. Termination and the Lean resource premises

* **FRESH.** Every call is on an unvisited vertex (the CS precondition, checked at each call site in
  5.3/5.4/5.9). So there are at most `|V^|` calls in total. Open calls form a chain of distinct vertices
  (ST), so the depth is at most `height(T_W) + 1 ≤ |V^|`.
* **`dvisit c N`.** `N ≥ |V^|` suffices; the clause `| 0, _, s => s` is never reached.
* **`c.bud`.** The cursor advances by one each iteration, and the list grows only at the cursor (5.6 Step
  8). A tree frame of `u` therefore performs at most `|kids_W(u)| + 1 ≤ |V^|` reads, and a graph frame at
  most `|succ'(u)| + 1`. So `c.bud ≥ max(|V^|, maxdeg + 1)` suffices; `dloopF`'s clause
  `| 0, _, s => s` is never reached.
* **`c.wbud`.** `c.wbud ≥ |V^|` covers `subTree` (`subTree_iff` needs `sz ≤ wbud`) and `lca`.
* **`delRun`.** `K ≥ depth_J(x) + 1` passes (5.9).

Prove these "budget never exhausted" facts inside CS, as extra conclusions. Do not assume them as
correctness premises without discharging them; the finite carrier supplies `|V^|`.

---------------------------------------------------------------------------------------------------------

## 8. The iterative program (what `dfs.py` actually runs)

* `do_dec_remove_edge_dfs` calls the iterative `delHybridDFS`; `delHybridDFSRecursive` is dead code.
* `DfsDeletionStack.lean` already proves that the explicit-frame task machine simulates `dvisit`
  (`stack_run`), with live cursors and the pending-child test as its own task. Theorem 1 for
  `dvisit`/`delRun` therefore holds for the machine.
* **Frame-local `trigger`/`r`.** A child frame copies its parent's values on push and writes back on pop.
  Only the top frame runs, so the copies always equal the threaded values; this is modelled as threading.
* **Pending-child test in graph frames.** The iterative text runs it; the recursive text does not. It is
  vacuous (5.4): during a block `trig` is the visited block root, and a pulled vertex is unvisited.
  Hence the two texts compute the same result, which the oracle confirms (`recursive_vs_iterative_diff.py`).
* **Live iterators.** Python list iterators are index based and stay exhausted once they hit the end.
  Insertions happen only at the cursor and `P`-lists never shrink (5.6 Step 8, FS), so no element is
  skipped or read twice.

---------------------------------------------------------------------------------------------------------

## 9. Lean plan

### 9.1 New modules (suggested order; each is a coherent commit)

1. **`DfsDeletionWalk`.** Define `walk`/`block` with fuel (`|V^|`), threading the marked list and the
   event list.
   * `Grp q` is the preorder list of `C` filtered by `q = root ∨ z ∈ c.gsucc q`.
   * Derive `preW`, `postW`, `parW`, `kidsW`, `revW` and `c1`.
   * Prove W0 (tour, each vertex once).

   Prefer one structure `WalkOut` holding these outputs and their tour lemmas.
2. **`DfsDeletionWalkOld`.** W1, W2, W3, W4, by event counting over list positions. Reuse `OldD`,
   `Dense`, `block_events` and `subTree_iff`.
3. **`DfsDeletionWalkGroup`.** F1, F2, W5.
4. **`DfsDeletionWalkLegal`.** Theorem A, then `Jungle`/`Configuration` for `G'`. The virtual root is
   `none` in `Jungle`.
5. **`DfsDeletionSim`.** A structure `GI` with fields GI1-GI11, the derived lemma NEXT, and the start
   lemma 5.1. Reuse `delInit_facts`, `delInit_qe` and `delInit_uo`.
6. **`DfsDeletionSimKey`.** KEY (5.6), using `minCand_min`, `minCand_parent`, `locateNext_ev_le`,
   `locateNext_kids_p`, `insAfter_split`, `erase_insAfter_next`, `RV`/`RF` (GI2) and the `lca` lemmas of
   `DfsDeletionRoot`.
7. **`DfsDeletionSimStep`.** `dEnter` (fresh/resume), `pullD`, `dCheck` and `dExit`: 5.2, 5.4, 5.5, 5.7.
8. **`DfsDeletionSimCall`.** LI, frame stability, and CS by fuel induction with an inner `dloopF`
   induction. The budget facts of Section 7 are proved here.
9. **`DfsDeletionSimRun`.**
   * Passes and `delRun` (5.9).
   * Theorem 1: final state `= J_W`.
   * Configuration and change summary.
   * `DelFinal` if downstream wants it.
   * The machine version via `stack_run`.

A natural statement shape:

```
structure GI (c : Cfg W) (O : OldState W) (Wk : WalkOut W) (s : DS W) : Prop where
  stamps : ∀ v, s.pre v = (if Wk.pre v < s.ts then Wk.pre v else O.a v) ∧
                s.post v = (if Wk.post v < s.ts then Wk.post v else O.b v)
  rev    : ∀ i, s.rev i = (if i < s.ts then Wk.rev i else O.rev i)
  vc     : ∀ z, z ∈ s.vc ↔ Wk.C z ∧ s.ts ≤ Wk.pre z
  ppar   : ∀ v, ¬ Wk.C v → v ≠ c.root → s.tr.pred v = O.tr.pred v
  plist  : ∀ q, ¬ Wk.C q → kidsOf c s.tr q = (Wk.kids q).filter (fun v => ¬ Wk.C v ∨ hung s v)
  ...
theorem dvisit_cs : GI s → Pre u s → n ≥ |V^| → GI (dvisit c n u s) ∧ Post u s (dvisit c n u s)
theorem delete_exact : delRun c N K (delInit c s0) = Wk.state
```

### 9.2 Reuse map of existing modules

| Existing module | Role in this proof |
|---|---|
| `Semantics`, `Stack` | Model, and the iterative refinement (`stack_run`) |
| `Tree`, `WF` | `TWF`, `removeEdge`/`addEdge`/`kidsOf_*` |
| `Old`, `Dense` | `OldD`, `subTree_iff`, `block_events` (W1-W4) |
| `Init`, `Start`, `Bundle` | 5.1 |
| `Book` | `B0`, `Rel`, `Same` (bookkeeping fields of GI) |
| `Rev`, `RevFrame` | GI2 |
| `PC` | `UO` (GI1 restricted to unvisited vertices) |
| `NP`, `SL` | GI4 and the `P`-part of GI5 (`EQ`/`KV`/`NP` are its special case) |
| `Clear` | GI6 through `clearLoop` |
| `InsPos`, `RelocKids` | KEY Step 6 |
| `Min`, `MinEv` | KEY Step 4 |
| `VcMono` | GI3 monotonicity |
| `Root` | GI8 |
| `Gen` | `dvisit_gen`, for any further purely state-wise invariant |
| `Fw` | `DelFinal -> FwGenD`, only if FrameworkFacts is wanted |

`Pigeon`, `Events`, `NV`, `Exo`, `SX`, `VP`, `Chain` and `PredStable` are not needed on this route. Keep
them, since they are proved.

### 9.3 Superseded plan items (do not pursue as separate lemmas)

These are all corollaries of GI:

* the joint PC/FC/BUD induction;
* the I2a pigeonhole route;
* the COVER counting;
* `ExitC` (it is CS);
* AN (it is KEY Steps 1-2);
* NX;
* CPU/CP (Section 5.3 together with KEY Step 8);
* "relocation into an outer active frame" (it is KEY case b).

The refuted claims recorded in the plan (CP, EXO after unstamped exits, the linear theta accounting, the
naive stamp budget) are consistent with this proof and remain refuted. Unstamped exits occur only after
`ci1 = c1`.

### 9.4 Pitfalls

* **`lev` reads the OLD trigger.** The Lean model is right. A probe calling the closure after the tuple
  assignment gets 2 spurious failures in 2,014 class-(a) cases.
* **Anchor-in-list.** Python raises if the anchor is missing, while `insAfter` appends; KEY Step 5
  discharges this.
* **The detached `y`.** `par(y) = rho`, but `y ∉ root_succ`.
* **Stale kids.** After `clearLoop`, stale kids live only in `C`-lists, which are never iterated or
  inspected by `lev`, so the final state has none.
* **Frozen clock.** After `ci1 = c1` the clock stays at `c1 + 1`. Exits of the still-open frames are
  unstamped and keep `b`, which equals `post_W` (W4.2). State LI1/LI2 with this case, as above.
* **Two entry modes.** Pass roots and intermediate ancestors are *resume* entries: no restamp, cursor at
  0, finished kids skipped by `overlap`.
* **Labels.** Ties never reach the label component (KEY Step 4). Either carry `lab` injectivity, which
  matches Python's integer labels, or prove the list is tie-free.
* **Order is observable.** The order of graph successors at `C`-vertices (`c.gsucc`) shows up in the
  output. The order of `pred` does not.

---------------------------------------------------------------------------------------------------------

## 10. Oracle evidence (reproducible)

* **`witnesses/dfs_deletion/oracle_walk.py`** contains `Walk` (Section 3) and `ref_dfs` (Remark 3.7).
* **`witnesses/dfs_deletion/oracle_walk_invariants.py SEEDS NMIN NMAX DENSITY STEPS`** instruments the
  shipped iterative code. It works on random graphs with interleaved `do_inc_add_edge_dfs` insertions,
  which produce varied legal inputs, and random deletions. At every frame entry, cursor read, exit and
  `locateNext` it checks:
  * GI1-GI9, plus GI10 through the stamps;
  * ST and CS;
  * LI1-LI4;
  * the classification of every candidate into (a)/(b)/(c), and its `lev` value;
  * the chosen trigger, parent and anchor;
  * insertion at the cursor;
  * that the graph-frame pending test is vacuous;
  * the static facts W2-W4;
  * final equality with `W`.

  Counters named `VIOL_*` must be absent.

  Final runs of the committed script, all with no `VIOL_` counter:

  | Run | Tree deletions | Global-invariant checks | Loop checks | Stack checks | `lev` checks (a/b/c) | Pass counts (1/2/3/4) |
  |---|---|---|---|---|---|---|
  | A: `3000 2 12 5 8` | 5,152 | 128,808 | 72,488 | 97,792 | 893 / 7,848 / 2,624 | 4,708 / 426 / 18 / 0 |
  | B: `300 10 30 5 6` | 440 | 20,411 | 12,676 | 16,282 | 88 / 998 / 593 | 387 / 47 / 5 / 1 |
  | C: `1500 3 10 9 8` | 2,341 | 59,519 | 34,905 | 45,939 | 628 / 4,163 / 805 | 2,168 / 169 / 4 / 0 |

  Further totals across A-C:
  * 7,933 final equalities with `W`;
  * 8,781 `locateNext` checks with the correct trigger, parent and anchor;
  * 73 insertions into an open frame, every one at its cursor;
  * 9,743 vacuous graph-frame pending tests.

  Earlier development runs, of up to 8,063 deletions each, also found no violation once the probe used the
  old trigger in `lev` (Section 9.4).
* **`witnesses/dfs_deletion/canonical_run_check.py`** checks the program's final `dfs_int`, parents and
  child lists against `W` and against the canonical DFS of Remark 3.7:
  * 5,252/5,252 tree deletions (`n ≤ 14`);
  * 355/355 (`20 ≤ n ≤ 60`);
  * 12,815/12,815 in an earlier session run with sizes up to 80.
