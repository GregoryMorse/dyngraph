module

import LNF.DfsFramework

public section

/-! Pure finite-graph semantics of the shared dynamic DFS deletion backend (`dfs.py`,
    `do_dec_remove_edge_dfs`; Yang et al. Algorithms 8-10).

    The model follows the python text, including its quirks, instead of the intended
    specification:
    * the tree is `graph.Tree` (`pred`, ordered `succ` lists, the virtual root's `root_succ`);
      tree-frame children are read from the LIVE list by index, so a `locateNextTrigger` insertion
      into the current frame's list is seen by the running loop;
    * the clearing loop of a graph frame (`for x in dfs_tree.succ[u]: remove_edge(u, x)`) mutates
      the list it iterates, so it removes only every other child (`clearLoop`);
    * the shipped iterative frame stack performs the `pending_child == trigger` test after EVERY
      child, graph frames included, whereas `delHybridDFSRecursive` tests only in tree frames.
      `dvisit` is the iterative reading (test after every child); the discrepancy with the
      recursive text is a separate obligation.
    `trigger`/`r` are threaded through the state: the iterative frames copy the child's final
    values to the parent on return, which is exactly threading. Nothing assumes the output. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u v
variable {W : Type u} [DecidableEq W]

/-- `graph.Tree`: `succ` holds the real (non-root) children, `rsucc` is `root_succ`; a detached
    vertex has `pred = some root` and appears in no list. -/
structure TreeS (W : Type u) where
  pred : W → Option W
  succ : W → List W
  rsucc : List W

structure DS (W : Type u) where
  tr : TreeS W
  pre : W → Nat
  post : W → Nat
  rev : Nat → W
  vc : List W
  vis : List W
  ci0 : Nat
  /-- `ci[1]`, `none` = +infinity -/
  ci1 : Option Nat
  ts : Nat
  trig : Option W
  r : Option W
  /-- ghost (proof only): vertices whose frame has exited -/
  done : List W
  /-- ghost (proof only): every clock assignment, `(v, false)` = discovery, `(v, true)` = finish -/
  lg : List (W × Bool)

structure Cfg (W : Type u) where
  root : W
  gsucc : W → List W
  gpred : W → List W
  /-- python's total order on vertex labels, used to break ties in `min` -/
  lab : W → Nat
  /-- the deleted edge `x -> y` -/
  x : W
  y : W
  /-- per-frame budget on loop iterations (list lengths) -/
  bud : Nat
  /-- budget for the tree walks (`lca`, `subTree`) -/
  wbud : Nat

@[expose] def upd {α : Type v} (f : W → α) (u : W) (n : α) : W → α :=
  fun v => if v = u then n else f v

@[expose] def updN (f : Nat → W) (i : Nat) (u : W) : Nat → W :=
  fun j => if j = i then u else f j

/-- `list.insert(index(v) + 1, y)`; an absent `v` appends (python raises) -/
@[expose] def insAfter : List W → W → W → List W
  | [], _, y => [y]
  | a :: l, v, y => if a = v then a :: y :: l else a :: insAfter l v y

/-- `Tree.remove_edge(x, y)` -/
@[expose] def removeEdge (c : Cfg W) (T : TreeS W) (x y : W) : TreeS W :=
  if x = c.root then { T with rsucc := T.rsucc.erase y }
  else { T with succ := upd T.succ x ((T.succ x).erase y), pred := upd T.pred y (some c.root) }

/-- `Tree.add_edge(x, y)` -/
@[expose] def addEdge (c : Cfg W) (T : TreeS W) (x y : W) : TreeS W :=
  if x = c.root then { T with rsucc := T.rsucc ++ [y] }
  else { T with succ := upd T.succ x (T.succ x ++ [y]), pred := upd T.pred y (some x) }

/-- `Tree.add_edge_first(x, y)` -/
@[expose] def addEdgeFirst (c : Cfg W) (T : TreeS W) (x y : W) : TreeS W :=
  if x = c.root then { T with rsucc := y :: T.rsucc }
  else { T with succ := upd T.succ x (y :: T.succ x), pred := upd T.pred y (some x) }

/-- `Tree.add_edge_after(x, y, v)` -/
@[expose] def addEdgeAfter (c : Cfg W) (T : TreeS W) (x y v : W) : TreeS W :=
  if x = c.root then { T with rsucc := insAfter T.rsucc v y }
  else { T with succ := upd T.succ x (insAfter (T.succ x) v y), pred := upd T.pred y (some x) }

/-- the children `dfs_tree.succ[p]` / `root_succ` of the frame reads -/
@[expose] def kidsOf (c : Cfg W) (T : TreeS W) (p : W) : List W :=
  if p = c.root then T.rsucc else T.succ p

/-- ancestors of `y` (inclusive), bounded walk up the `pred` chain -/
@[expose] def pathUp (T : TreeS W) : Nat → W → List W
  | 0, y => [y]
  | n + 1, y => match T.pred y with
    | none => [y]
    | some p => y :: pathUp T n p

/-- `Tree.lca(x, y)`: climb from `x` until it lies on `y`'s ancestor path or is the root -/
@[expose] def climb (c : Cfg W) (T : TreeS W) (path : List W) : Nat → W → W
  | 0, x => x
  | n + 1, x => if x ∈ path ∨ x = c.root then x else
      match T.pred x with
      | none => x
      | some p => climb c T path n p

@[expose] def lca (c : Cfg W) (T : TreeS W) (x y : W) : W :=
  climb c T (pathUp T c.wbud y) c.wbud x

/-- `Tree.subTree(y)` as a bounded exploration (python: stack of `succ` lists) -/
@[expose] def subT (T : TreeS W) : Nat → List W → List W → List W
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | n + 1, v :: st, acc => subT T n (T.succ v ++ st) (v :: acc)

@[expose] def subTree (c : Cfg W) (T : TreeS W) (y : W) : List W := subT T c.wbud [y] []

/-- `max(xs, default=d)` -/
@[expose] def maxOr (l : List Nat) (d : Nat) : Nat :=
  match l with
  | [] => d
  | a :: t => t.foldl max a

/-- `localEarliestVisitTime(p)` read at the current state (the closure reads the OLD `trigger`) -/
@[expose] def lev (c : Cfg W) (s : DS W) (p : W) : Nat :=
  let tgt := s.pre (match s.trig with | none => c.y | some t => t)
  let ks := (kidsOf c s.tr p).filter (fun v => decide (s.pre v ≤ tgt))
  max (s.pre p + 1) (maxOr (ks.map s.post) (s.pre p) + 1)

/-- lexicographic `<` on `(ev, label)` -/
@[expose] def keyLt (c : Cfg W) (a : Nat × W) (b : Nat × W) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ c.lab a.2 < c.lab b.2))

/-- python `min` of a list of pairs (first minimal element wins ties) -/
@[expose] def minPair (c : Cfg W) : List (Nat × W) → Option (Nat × W)
  | [] => none
  | a :: l => some (l.foldl (fun m b => if keyLt c b m then b else m) a)

/-- `earliestVisitTimePotPar(u)`: minimum of `(localEarliestVisitTime(p), p)` over the graph
    predecessors of `u` and the virtual root that are not in `vc` -/
@[expose] def potPar (c : Cfg W) (s : DS W) (v : W) : Option (Nat × W) :=
  minPair c (((c.root :: c.gpred v).filter (fun p => decide (p ∉ s.vc))).map fun p => (lev c s p, p))

/-- candidate tuples `(ev, p, pre v, v)` of `locateNextTrigger` -/
@[expose] def cand (c : Cfg W) (s : DS W) : List (Nat × W × Nat × W) :=
  s.vc.filterMap fun v => (potPar c s v).map fun e => (e.1, e.2, s.pre v, v)

@[expose] def candLt (c : Cfg W) (a b : Nat × W × Nat × W) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ (c.lab a.2.1 < c.lab b.2.1 ∨ (a.2.1 = b.2.1 ∧
    (a.2.2.1 < b.2.2.1 ∨ (a.2.2.1 = b.2.2.1 ∧ c.lab a.2.2.2 < c.lab b.2.2.2))))))

@[expose] def minCand (c : Cfg W) : List (Nat × W × Nat × W) → Option (Nat × W × Nat × W)
  | [] => none
  | a :: l => some (l.foldl (fun m b => if candLt c b m then b else m) a)

/-- `locateNextTrigger(trigger, r)`: choose the next trigger, hang it under its earliest potential
    parent right after the vertex of stamp `ev - 1`, and update `r` -/
@[expose] def locateNext (c : Cfg W) (s : DS W) : DS W :=
  match minCand c (cand c s) with
  | none => s
  | some (ev, p, _, t) =>
    let v := s.rev (ev - 1)
    let T1 := match s.tr.pred t with
      | none => s.tr
      | some q => removeEdge c s.tr q t
    let T2 := if v = p then addEdgeFirst c T1 p t else addEdgeAfter c T1 p t v
    { s with tr := T2, trig := some t, r := some (lca c T2 (match s.r with | none => c.x | some r0 => r0) p) }

/-- `n <= b` with `none` = +infinity -/
@[expose] def leB (n : Nat) : Option Nat → Bool
  | none => true
  | some b => decide (n ≤ b)

/-- `range_overlap(dfs_int[v], ci)` -/
@[expose] def overlap (s : DS W) (v : W) : Bool :=
  leB (s.pre v) s.ci1 && decide (s.ci0 ≤ s.post v)

/-- the clearing loop of a graph frame: `for x in dfs_tree.succ[u]: remove_edge(u, x)` over the
    live list; the index advances while the list shrinks, so every other child survives -/
@[expose] def clearLoop (c : Cfg W) (u : W) : Nat → Nat → TreeS W → TreeS W
  | 0, _, T => T
  | k + 1, i, T => match (T.succ u)[i]? with
    | none => T
    | some x => clearLoop c u k (i + 1) (removeEdge c T u x)

/-- entry of `u`: `visited.add(u)`, the discovery stamp, and for `vc` members the graph-frame
    set-up. Returns the graph-search flag and the new state. -/
@[expose] def dEnter (c : Cfg W) (u : W) (s : DS W) : Bool × DS W :=
  let s1 : DS W := { s with vis := u :: s.vis }
  let s2 : DS W :=
    if s.ci0 ≤ s.pre u ∨ u ∈ s.vc then
      { s1 with pre := upd s.pre u s.ts, rev := updN s.rev s.ts u, ts := s.ts + 1, lg := s.lg ++ [(u, false)] }
    else s1
  if u ∈ s2.vc then
    (true, { s2 with vc := s2.vc.filter (fun w => decide (w ≠ u)), tr := clearLoop c u (s2.tr.succ u).length 0 s2.tr })
  else (false, s2)

/-- exit of `u`: stamp `post` when it is inside the window; the window start follows -/
@[expose] def dExit (u : W) (s : DS W) : DS W :=
  if leB (s.post u) s.ci1 then
    { s with post := upd s.post u s.ts, rev := updN s.rev s.ts u, ts := s.ts + 1, ci0 := s.ts + 1, done := u :: s.done, lg := s.lg ++ [(u, true)] }
  else { s with done := u :: s.done }

/-- the `pending_child == trigger` test after the child `v` returned -/
@[expose] def dCheck (c : Cfg W) (v : W) (s : DS W) : DS W :=
  if s.trig = some v then
    (if s.vc = [] then { s with ci1 := some (s.ts - 1) } else locateNext c s)
  else s

/-- graph frame pull of `v` by `u`: re-hang `v` under `u` -/
@[expose] def pullD (c : Cfg W) (u v : W) (s : DS W) : DS W :=
  match s.tr.pred v with
  | none => { s with tr := addEdge c s.tr u v }
  | some q => { s with tr := addEdge c (removeEdge c s.tr q v) u v }

/-- the child test of a frame (graph flag `g`) -/
@[expose] def childOK (s : DS W) (g : Bool) (v : W) : Bool :=
  if g then decide (v ∈ s.vc ∧ v ∉ s.vis) else overlap s v || decide (v ∈ s.vc)

/-- the state in which the child `v` is entered (graph frames pull first) -/
@[expose] def childPre (c : Cfg W) (g : Bool) (u v : W) (s : DS W) : DS W :=
  if g then pullD c u v s else s

/-- the frame's children at the current state: graph successors or the LIVE tree list -/
@[expose] def frameKids (c : Cfg W) (g : Bool) (u : W) (s : DS W) : List W :=
  if g then c.gsucc u else kidsOf c s.tr u

/-- the child cursor of a frame (budget `k`, position `i`); `rec` is the recursive call -/
@[expose] def dloopF (c : Cfg W) (rec : W → DS W → DS W) (u : W) (g : Bool) : Nat → Nat → DS W → DS W
  | 0, _, s => s
  | k + 1, i, s => match (frameKids c g u s)[i]? with
    | none => s
    | some v =>
      if childOK s g v = true then
        dloopF c rec u g k (i + 1) (dCheck c v (rec v (childPre c g u v s)))
      else dloopF c rec u g k (i + 1) s

/-- the recursive deletion traversal (the iterative frame stack read as recursion) -/
@[expose] def dvisit (c : Cfg W) : Nat → W → DS W → DS W
  | 0, _, s => s
  | n + 1, u, s =>
    let e := dEnter c u s
    dExit u (dloopF c (dvisit c n) u e.1 c.bud 0 e.2)

/-- the caller's set-up: detach `y`, `vc := subTree(y)`, `ci := [pre y, inf]`, first trigger.
    `none` when `pred[y] != x` (early return). -/
@[expose] def delInit (c : Cfg W) (s : DS W) : Option (DS W) :=
  if s.tr.pred c.y = some c.x then
    let T1 := removeEdge c s.tr c.x c.y
    let s1 : DS W := { s with tr := T1, vc := subTree c T1 c.y, vis := [], ci0 := s.pre c.y,
                              ci1 := none, ts := s.pre c.y, trig := none, r := none, done := [], lg := [] }
    some (locateNext c s1)
  else none

/-- the driver loop `while len(vc) != 0: delHybridDFS(r, ts, trigger, r)` -/
@[expose] def delRun (c : Cfg W) (N : Nat) : Nat → DS W → DS W
  | 0, s => s
  | k + 1, s => if s.vc = [] then s else delRun c N k (dvisit c N (s.r.getD c.root) s)

end LNF.Reducible.DfsDel
