module

public import SccReach.Spec.Offline

/-! Algorithm 1 (`AddEdgeReachSCC`, printed lines 1-17, p. 94) transcribed (R19).

Semantics. "remove some v from P" is a nondeterministic choice, so the algorithm is a relation: `AddRun var G x y st st' c`
says that the algorithm, called after the edge `(x, y)` was added (so `G` already contains it), can take `st` to `st'`
with cost `c`. `Variant.literal` is the algorithm as printed (line 17 compares the vertex `z` with the set `V` of roots);
`Variant.fixed` differs only at line 17 (`lp.find(z) ∉ V`), erratum E04. Loops over sets (lines 8-11) are folds over the
vertices in increasing order (the paper fixes no order; the result does not depend on it).
`lp.union`, `scc.delete`, `reach.delete` act on the abstract root map of `State`. -/

namespace SccReach

public section

open Classical

/-- Unit costs: component visits, adjacency entries scanned, `find` calls, set elements touched by unions,
elements touched by differences, elements touched by the closure of a split component. The last two counters are not part of
`Cost.total`: `ufu` is the number of `lp.union` calls and `unm` the number of entries reset by `lp.unmerge`; they are the
union-find operations of the run, whose true cost is bounded in `Complexity/UfTime.lean` (X12). `rops` is the number of
assignments to `reach` and deletions of roots, each of which updates the reverse reachability index of Section 4 in at most
`2n` entries (`Complexity/Reverse.lean`, X13). -/
structure Cost where
  visits : Nat := 0
  scan : Nat := 0
  finds : Nat := 0
  union : Nat := 0
  diff : Nat := 0
  closure : Nat := 0
  ufu : Nat := 0
  unm : Nat := 0
  rops : Nat := 0

instance : Add Cost := ⟨fun a b => ⟨a.visits + b.visits, a.scan + b.scan, a.finds + b.finds, a.union + b.union,
  a.diff + b.diff, a.closure + b.closure, a.ufu + b.ufu, a.unm + b.unm, a.rops + b.rops⟩⟩
instance : Zero Cost := ⟨{}⟩

/-- Total cost: every unit except the number of component visits (which is reported separately, `doc/COST_MODEL.md`). -/
@[expose] def Cost.total (c : Cost) : Nat := c.scan + c.finds + c.union + c.diff + c.closure

/-- Sum of `f` over the members of `A`. -/
@[expose] noncomputable def sumOver {n : Nat} (A : VSet n) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map fun c => if c ∈ A then f c else 0).sum

namespace State

variable {n : Nat}

/-- `reach[r] ← S`. -/
@[expose] def setReach (st : State n) (r : Fin n) (S : VSet n) : State n :=
  { st with reach := fun q => if q = r then S else st.reach q }

/-- `scc[r] ← S` (and `r` becomes a key). -/
@[expose] def setScc (st : State n) (r : Fin n) (S : VSet n) : State n :=
  { st with scc := fun q => if q = r then S else st.scc q, dom := st.dom ∪ {r} }

/-- `scc.delete(r); reach.delete(r)`. -/
@[expose] def deleteRoot (st : State n) (r : Fin n) : State n := { st with dom := st.dom \ {r} }

/-- `lp.union(a, b)`: the class of `b` joins the class of `a`, whose root stays the root. -/
@[expose] def union (st : State n) (a b : Fin n) : State n :=
  { st with find := fun w => if st.find w = st.find b then st.find a else st.find w }

end State

/-- Variants of the algorithms: as printed, or with the minimal corrections of the errata. -/
inductive Variant
  | literal
  | fixed

/-- Accumulator of the merge loop (lines 7-11). -/
structure MergeAcc (n : Nat) where
  st : State n
  C : VSet n
  R : VSet n

/-- Lines 9-11 for one candidate root `v`. -/
@[expose] noncomputable def mergeStep {n : Nat} (xc v : Fin n) (a : MergeAcc n) : MergeAcc n :=
  if v ≠ xc ∧ xc ∈ a.st.reach v then                                            -- 9
    { st := (a.st.union xc v).deleteRoot v, C := a.C ∪ a.st.scc v,              -- 10, 11
      R := a.R ∪ a.st.reach v ∪ {v} }
  else a

/-- Lines 8-11: the roots `lp.find(z)` for `z ∈ reach[y_c] ∪ {y_c}` (computed once, before the loop). -/
@[expose] def mergeCands {n : Nat} (st : State n) (yc : Fin n) : VSet n :=
  VSet.ofPred fun v => ∃ z, (z ∈ st.reach yc ∨ z = yc) ∧ st.find z = v

/-- Lines 7-12 (`yc` becomes `xc`). -/
@[expose] noncomputable def mergePhase {n : Nat} (st : State n) (xc yc : Fin n) : State n :=
  let acc := ((List.finRange n).filter fun v => decide (v ∈ mergeCands st yc)).foldl
    (fun a v => mergeStep xc v a) ⟨st, st.scc xc, st.reach xc ∪ {xc}⟩         -- 7, 8
  (acc.st.setScc xc acc.C).setReach xc acc.R                                    -- 12

/-- Set elements touched by the unions of lines 10-11 (`C ← C ∪ scc[v]`, `R ← R ∪ reach[v] ∪ {v}`), summed over the merged
roots `v`. -/
@[expose] noncomputable def mergeUnion {n : Nat} (st : State n) (xc yc : Fin n) : Nat :=
  sumOver (VSet.ofPred fun v => v ∈ mergeCands st yc ∧ v ≠ xc ∧ xc ∈ st.reach v)
    fun v => (st.scc v).card + (st.reach v).card + 1

/-- The number of `lp.union` calls of lines 9-11: one per merged root. -/
@[expose] noncomputable def mergeCount {n : Nat} (st : State n) (xc yc : Fin n) : Nat :=
  (VSet.ofPred fun v => v ∈ mergeCands st yc ∧ v ≠ xc ∧ xc ∈ st.reach v).card

/-- Line 17: the predecessors to add to `P` after visiting `v` (`V` already contains `v`). -/
@[expose] noncomputable def newPreds {n : Nat} (var : Variant) (G : Digraph n) (st : State n) (V : VSet n) (v : Fin n) : VSet n :=
  VSet.ofPred fun r => ∃ w z, w ∈ st.scc v ∧ G.Edge z w ∧ z ∉ st.scc v ∧
    (match var with
     | .literal => z ∉ V
     | .fixed => st.find z ∉ V) ∧ st.find z = r

/-- Adjacency entries scanned when visiting `v`: the predecessors of the members of `scc[v]`. -/
@[expose] noncomputable def scanCount {n : Nat} (G : Digraph n) (st : State n) (v : Fin n) : Nat :=
  ((List.finRange n).map fun w => if w ∈ st.scc v then (G.pred w).card else 0).sum

/-- `lp.find` calls of the predecessor scan after visiting `v` (`V` already contains `v`): one per scanned entry in the
corrected loops, and only for the entries passing the printed test `z ∉ scc[v] ∧ z ∉ V` in the printed Algorithm 1. -/
@[expose] noncomputable def predFinds {n : Nat} (var : Variant) (G : Digraph n) (st : State n) (V : VSet n) (v : Fin n) :
    Nat :=
  match var with
  | .fixed => scanCount G st v
  | .literal => sumOver (st.scc v) fun w => (VSet.ofPred fun z => G.Edge z w ∧ z ∉ st.scc v ∧ z ∉ V).card

/-- Lines 14-17: the propagation loop. `PropRun var G R st P V st' c`: from pending set `P` and visited set `V`,
the loop ends in the state `st'` with cost `c`. -/
inductive PropRun {n : Nat} (var : Variant) (G : Digraph n) (R : VSet n) :
    State n → VSet n → VSet n → State n → Cost → Prop
  | done {st : State n} {P V : VSet n} : (∀ v, v ∉ P) → PropRun var G R st P V st 0
  | step {st st2 : State n} {P V : VSet n} {v : Fin n} {c : Cost} :
      v ∈ P →                                                                  -- 15 (remove some v from P)
      PropRun var G R (st.setReach v (st.reach v ∪ R))                          -- 16
        ((P \ {v}) ∪ newPreds var G st (V ∪ {v}) v) (V ∪ {v}) st2 c →         -- 16, 17
      PropRun var G R st P V st2
        (c + { visits := 1, scan := scanCount G st v, finds := predFinds var G st (V ∪ {v}) v, union := R.card, rops := 1 })

/-- `AddEdgeReachSCC` (Algorithm 1) after the edge `(x, y)` has been added to `G`. -/
inductive AddRun {n : Nat} (var : Variant) (G : Digraph n) (x y : Fin n) :
    State n → State n → Cost → Prop
  | loopNoRoot {st : State n} :                                                -- 1, 2, 3
      x = y → x ∉ st.dom → AddRun var G x y st st 0
  | loopRoot {st : State n} :                                                  -- 1, 2, 3
      x = y → x ∈ st.dom →
      AddRun var G x y st (st.setReach x (st.reach x ∪ {y})) { union := 1, rops := 1 }
  | same {st : State n} :                                                      -- 4, 5
      x ≠ y → st.find x = st.find y → AddRun var G x y st st { finds := 2 }
  | noMerge {st st2 : State n} {c : Cost} :                                    -- 4, 5, 6, 13-17
      x ≠ y → st.find x ≠ st.find y → st.find x ∉ st.reach (st.find y) →
      PropRun var G (st.reach (st.find y) ∪ {st.find y}) st {st.find x} ∅ st2 c →
      AddRun var G x y st st2 (c + { finds := 2, union := (st.reach (st.find y) ∪ {st.find y}).card })
  | merge {st st2 : State n} {c : Cost} :                                      -- 4-17
      x ≠ y → st.find x ≠ st.find y → st.find x ∈ st.reach (st.find y) →
      PropRun var G ((mergePhase st (st.find x) (st.find y)).reach (st.find x) ∪ {st.find x})
        (mergePhase st (st.find x) (st.find y)) {st.find x} ∅ st2 c →
      AddRun var G x y st st2
        (c + { finds := 2 + (st.reach (st.find y)).card + 1, ufu := mergeCount st (st.find x) (st.find y), rops := mergeCount st (st.find x) (st.find y) + 1,
               union := (st.reach (st.find x) ∪ {st.find x}).card + mergeUnion st (st.find x) (st.find y) +
                 ((mergePhase st (st.find x) (st.find y)).reach (st.find x) ∪ {st.find x}).card })

/-- Algorithm 1 as printed (line 17 compares the vertex `z` with the set of roots `V`). -/
abbrev AddRunLit {n : Nat} (G : Digraph n) (x y : Fin n) := AddRun Variant.literal G x y

/-- Algorithm 1 with the minimal correction of line 17 (`lp.find(z) notin V`, erratum E04). -/
abbrev AddRunFix {n : Nat} (G : Digraph n) (x y : Fin n) := AddRun Variant.fixed G x y

/-! Algorithm 2 (`RemoveEdgeReachSCC`, printed lines 1-25, p. 95), transcribed (R23).

`RemoveRun rv G O x y st st' c` says that the algorithm, called after the edge `(x, y)` was removed (`G` is the graph
without it), can take `st` to `st'` with cost `c`, using the oracle `O` for `nuutilaReachSCC (subGraph S)`. A choice with
no candidate (line 13 or line 22) leaves the run stuck: no derivation exists, so "the algorithm gets stuck" is the
statement that no run exists. -/

/-- The result of `nuutilaReachSCC` on a sub-graph: roots of the components, their members, and for every root the vertices
reachable from it by paths of length at least one inside the sub-graph. -/
structure SubResult (n : Nat) where
  roots : VSet n
  comp : Fin n → VSet n
  subreach : Fin n → VSet n

/-- `nuutilaReachSCC (subGraph S)`, modelled as a function of the sub-graph and of its vertex set `S` (contract: R25). -/
abbrev Oracle (n : Nat) := Digraph n → VSet n → SubResult n

/-- Variants of Algorithm 2: as printed; line 13 chosen from `Q` with `subreach` (E01 repaired, nothing else); additionally
`P` seeded with the new sub-component roots (the Appendix A prose, E03); the minimal corrections E01-E04. -/
inductive RVariant
  | literal
  | min
  | seedNew
  | fixed

namespace State

variable {n : Nat}

/-- `lp.unmerge(S)`: every entry of `S` becomes its own root. -/
@[expose] noncomputable def unmerge (st : State n) (S : VSet n) : State n :=
  { st with find := fun w => if w ∈ S then w else st.find w }

end State

/-- Line 15: `for all w in C \ {v}: lp.union(v, w)`, in increasing order of `w`. -/
@[expose] noncomputable def unionComp {n : Nat} (st : State n) (v : Fin n) (C : VSet n) : State n :=
  ((List.finRange n).filter fun w => decide (w ∈ C ∧ w ≠ v)).foldl (fun s w => s.union v w) st

/-- The distinct external components `lp.find(z)` met at line 16 (successors `z` of the members of `scc[v]` outside `S`). -/
@[expose] def extComps {n : Nat} (G : Digraph n) (st : State n) (S : VSet n) (v : Fin n) : VSet n :=
  VSet.ofPred fun c => ∃ w z, w ∈ st.scc v ∧ G.Edge w z ∧ st.find z = c ∧ c ∉ S

/-- Line 16, the external part: `reach[c] + c` for the components `c = lp.find(z)`, `z` a successor of a member, `c` not in `S`. -/
@[expose] def extReach {n : Nat} (G : Digraph n) (st : State n) (S : VSet n) (v : Fin n) : VSet n :=
  VSet.ofPred fun t => ∃ w z, w ∈ st.scc v ∧ G.Edge w z ∧ st.find z ∉ S ∧ (t ∈ st.reach (st.find z) ∨ t = st.find z)

/-- Line 23, the subtrahend: `reach[c] + c` for the successor components `c != v`. -/
@[expose] def succReach {n : Nat} (G : Digraph n) (st : State n) (v : Fin n) : VSet n :=
  VSet.ofPred fun t => ∃ w z, w ∈ st.scc v ∧ G.Edge w z ∧ st.find z ≠ v ∧ (t ∈ st.reach (st.find z) ∨ t = st.find z)

/-- Line 24: predecessor components to add. The printed test `z notin V` compares a vertex with a set of roots
(E04); the corrected test is `lp.find(z) notin V`. -/
@[expose] def predsRem {n : Nat} (rv : RVariant) (G : Digraph n) (st : State n) (V : VSet n) (v : Fin n) : VSet n :=
  VSet.ofPred fun r => ∃ w z, w ∈ st.scc v ∧ G.Edge z w ∧ z ∉ st.scc v ∧
    (match rv with
     | .fixed => st.find z ∉ V
     | _ => z ∉ V) ∧ st.find z = r

/-- Line 13: the candidates. As printed they come from `P`, which is empty at this point (E01); the repaired versions take
the sink-first components of `Q` according to `subreach`. -/
@[expose] def rebuildCand {n : Nat} (rv : RVariant) (st : State n) (sub : SubResult n) (Q : VSet n) (v : Fin n) : Prop :=
  match rv with
  | .literal => v ∈ (∅ : VSet n) ∧ ∀ q, q ∈ Q → ¬ (q ∈ st.reach v ∧ q ≠ v)
  | _ => v ∈ Q ∧ ∀ q, q ∈ Q → ¬ (q ∈ sub.subreach v ∧ q ≠ v)

/-- Lines 14-17 for the chosen sub-component `v` (the update of `S` and `Q` is done by the caller). -/
@[expose] noncomputable def rebuildStep {n : Nat} (G : Digraph n) (sub : SubResult n) (S : VSet n) (st : State n)
    (v : Fin n) : State n :=
  let s1 := st.setScc v (sub.comp v)                                             -- 14
  let s2 := unionComp s1 v (sub.comp v)                                          -- 15
  s2.setReach v (sub.subreach v ∪ extReach G s2 S v)                             -- 16

/-- Adjacency entries of the successor lists of the members of `C`. -/
@[expose] noncomputable def scanSucc {n : Nat} (G : Digraph n) (C : VSet n) : Nat :=
  ((List.finRange n).map fun w => if w ∈ C then (G.succ w).card else 0).sum

/-- Lines 12-17: the rebuild loop over the sub-components, with the current `S` and `Q`. -/
inductive RebuildRun {n : Nat} (rv : RVariant) (G : Digraph n) (sub : SubResult n) :
    State n → VSet n → VSet n → State n → Cost → Prop
  | done {st : State n} {S Q : VSet n} : (∀ v, v ∉ Q) → RebuildRun rv G sub st S Q st 0       -- 12
  | step {st st2 : State n} {S Q : VSet n} {v : Fin n} {c : Cost} :
      rebuildCand rv st sub Q v →                                                              -- 13
      RebuildRun rv G sub (rebuildStep G sub S st v) (S \ sub.comp v) (Q \ {v}) st2 c →         -- 14-17
      RebuildRun rv G sub st S Q st2
        (c + { visits := 1, scan := scanSucc G (sub.comp v), finds := scanSucc G (sub.comp v),
               ufu := (VSet.ofPred fun w => w ∈ sub.comp v ∧ w ≠ v).card, rops := 1,
               union := (sub.subreach v).card +
                 sumOver (extComps G (rebuildStep G sub S st v) S v) fun c => ((rebuildStep G sub S st v).reach c).card + 1 })

/-- Set elements touched by line 23's union `U` of `reach[c] ∪ {c}` over the successor entries of the members of `scc[v]`
leading to a component `c ≠ v` (one union per scanned entry). -/
@[expose] noncomputable def succUnion {n : Nat} (G : Digraph n) (st : State n) (v : Fin n) : Nat :=
  sumOver (st.scc v) fun w => sumOver (G.succ w) fun z => if st.find z ≠ v then (st.reach (st.find z)).card + 1 else 0

/-- Lines 21-25: the subtraction propagation. -/
inductive SubRun {n : Nat} (rv : RVariant) (G : Digraph n) (R : VSet n) :
    State n → VSet n → VSet n → State n → Cost → Prop
  | done {st : State n} {P V : VSet n} : (∀ v, v ∉ P) → SubRun rv G R st P V st 0               -- 21
  | step {st st2 : State n} {P V : VSet n} {v : Fin n} {c : Cost} :
      v ∈ P → (∀ q, q ∈ P → ¬ (q ∈ st.reach v ∧ q ≠ v)) →                                      -- 22
      SubRun rv G R (st.setReach v (st.reach v \ (R \ succReach G st v)))                      -- 23
        ((P \ {v}) ∪ predsRem rv G st V v) (V ∪ {v}) st2 c →                                   -- 24, 25
      SubRun rv G R st P V st2
        (c + { visits := 1, scan := scanCount G st v + scanSucc G (st.scc v),
               finds := scanCount G st v + scanSucc G (st.scc v),
               union := succUnion G st v, diff := R.card + (st.reach v).card, rops := 1 })

/-- Cost of `nuutilaReachSCC (subGraph S)` under the contract (R32): the set elements touched when `subreach` is built bottom-up
over the sub-DAG of components, one unit per member of `S` plus `|reach[z]| + 1` for each edge `w -> z` of the sub-graph
leaving the component of `w`. -/
@[expose] noncomputable def closureCost {n : Nat} (H : Digraph n) (S : VSet n) : Nat :=
  sumOver S fun w => 1 + sumOver (H.succ w) fun z =>
    if H.SameSCC w z then 0 else (VSet.ofPred fun t => H.Reaches z t).card + 1

/-- Scan and `find` cost of the seed of `P` after a split (the correction of E02): the predecessor entries of the members of
the old SCC `S0`, a `find` for those outside it. The other variants do not scan. -/
@[expose] noncomputable def seedCost {n : Nat} (rv : RVariant) (G : Digraph n) (S0 : VSet n) : Cost :=
  match rv with
  | .fixed => { scan := sumOver S0 fun w => (G.pred w).card,
                finds := sumOver S0 fun w => (VSet.ofPred fun z => G.Edge z w ∧ z ∉ S0).card }
  | _ => 0

/-- The vertex set `scc[lp.find(x)]` (line 6). -/
@[expose] def sccOfX {n : Nat} (st : State n) (x : Fin n) : VSet n := st.scc (st.find x)

/-- Line 7: `nuutilaReachSCC (subGraph S)`. -/
@[expose] def subRes {n : Nat} (O : Oracle n) (G : Digraph n) (st : State n) (x : Fin n) : SubResult n :=
  O (G.subGraph (sccOfX st x)) (sccOfX st x)

/-- Lines 10-11: the state after `lp.unmerge(S); scc.delete(x_c); reach.delete(x_c)`. -/
@[expose] noncomputable def unmerged {n : Nat} (st : State n) (x : Fin n) : State n :=
  (st.unmerge (sccOfX st x)).deleteRoot (st.find x)

/-- The initial set `P` of the propagation after a split: empty as printed, the new sub-component roots (the prose of
Appendix A, E03), or the external predecessor components of the old SCC (the correction of E02). -/
@[expose] def splitSeed {n : Nat} (rv : RVariant) (G : Digraph n) (st1 : State n) (S0 roots : VSet n) : VSet n :=
  match rv with
  | .literal => ∅
  | .min => ∅
  | .seedNew => roots
  | .fixed => VSet.ofPred fun r => ∃ w z, w ∈ S0 ∧ G.Edge z w ∧ z ∉ S0 ∧ st1.find z = r

/-- `RemoveEdgeReachSCC` (Algorithm 2) after the edge `(x, y)` has been removed from `G`. -/
inductive RemoveRun {n : Nat} (rv : RVariant) (G : Digraph n) (O : Oracle n) (x y : Fin n) :
    State n → State n → Cost → Prop
  | loopTrivial {st : State n} :                                                               -- 1, 2
      x = y → x ∈ st.dom → st.scc x = {x} →
      RemoveRun rv G O x y st (st.setReach x (st.reach x \ {y})) { diff := 1, rops := 1 }
  | loopOther {st : State n} :                                                                 -- 1, 2, 3
      x = y → ¬ (x ∈ st.dom ∧ st.scc x = {x}) → RemoveRun rv G O x y st st 0
  | intact {st : State n} :                                                                    -- 4-8
      x ≠ y → st.find x = st.find y → (subRes O G st x).roots.card = 1 →
      RemoveRun rv G O x y st st { finds := 2, closure := closureCost (G.subGraph (sccOfX st x)) (sccOfX st x) }
  | split {st st1 st2 : State n} {c1 c2 : Cost} :                                              -- 4-17, 20-25
      x ≠ y → st.find x = st.find y → (subRes O G st x).roots.card ≠ 1 →
      RebuildRun rv G (subRes O G st x) (unmerged st x) (sccOfX st x) (subRes O G st x).roots st1 c1 →
      SubRun rv G (st.reach (st.find x) ∪ {st.find x}) st1
        (splitSeed rv G st1 (sccOfX st x) (subRes O G st x).roots) ∅ st2 c2 →
      RemoveRun rv G O x y st st2
        (c1 + c2 + seedCost rv G (sccOfX st x) +
          { finds := 2, union := (st.reach (st.find x) ∪ {st.find x}).card, unm := (sccOfX st x).card, rops := 1,
            closure := closureCost (G.subGraph (sccOfX st x)) (sccOfX st x) })
  | nosplit {st st2 : State n} {c : Cost} :                                                    -- 4, 5, 18-25
      x ≠ y → st.find x ≠ st.find y →
      SubRun rv G (st.reach (st.find y) ∪ {st.find y}) st {st.find x} ∅ st2 c →
      RemoveRun rv G O x y st st2 (c + { finds := 2, union := (st.reach (st.find y) ∪ {st.find y}).card })

/-! The contract of `nuutilaReachSCC` (erratum E10) and a verified oracle (R25). -/

/-- Contract of `nuutilaReachSCC (subGraph S)`: the answer for `subGraph S` consists of one root per strongly connected
component of `subGraph S` restricted to `S` (a member of it), the members of the component of each root, and for each root
the set of vertices reachable from it by paths of length at least one inside `subGraph S` (its own members iff the
component is non-trivial). The order of emission plays no role for correctness (it matters for the cost, see R36). -/
structure Oracle.Good {n : Nat} (O : Oracle n) : Prop where
  roots_sub : ∀ (G : Digraph n) (S : VSet n) (v : Fin n), v ∈ (O (G.subGraph S) S).roots → v ∈ S
  roots_unique : ∀ (G : Digraph n) (S : VSet n) (v v' : Fin n), v ∈ (O (G.subGraph S) S).roots →
    v' ∈ (O (G.subGraph S) S).roots → (G.subGraph S).SameSCC v v' → v = v'
  comp_eq : ∀ (G : Digraph n) (S : VSet n) (v : Fin n), v ∈ (O (G.subGraph S) S).roots → ∀ w,
    w ∈ (O (G.subGraph S) S).comp v ↔ w ∈ S ∧ (G.subGraph S).SameSCC v w
  cover : ∀ (G : Digraph n) (S : VSet n) (w : Fin n), w ∈ S → ∃ v, v ∈ (O (G.subGraph S) S).roots ∧
    w ∈ (O (G.subGraph S) S).comp v
  subreach_eq : ∀ (G : Digraph n) (S : VSet n) (v : Fin n), v ∈ (O (G.subGraph S) S).roots → ∀ t,
    t ∈ (O (G.subGraph S) S).subreach v ↔ (G.subGraph S).Reaches v t

/-- An oracle meeting the contract, obtained from the transitive closure of the sub-graph: roots are the canonical
representatives (`Digraph.rootOf`) lying in `S`. -/
@[expose] noncomputable def simpleOracle {n : Nat} : Oracle n := fun H S =>
  { roots := VSet.ofPred fun r => r ∈ S ∧ H.rootOf r = r
    comp := fun r => VSet.ofPred fun w => w ∈ S ∧ H.SameSCC r w
    subreach := fun r => VSet.ofPred fun t => H.Reaches r t }

/-- Algorithm 2 with the minimal corrections F1-F5 of the errata: line 13 chooses from `Q` by `subreach` (E01), `P` is
seeded after the rebuild with the external predecessor components of the old SCC (E02, E03), the visited test is on
components (E04), line 22 follows the selection rule, realised by the DFS reverse postorder (R18). It uses both adjacency
lists: `pred` at lines 24 and in the seed, `succ` at lines 16 and 23 (E11). Not stuck: a run always exists (R27-R29). -/
abbrev RemoveRunFix {n : Nat} (G : Digraph n) (O : Oracle n) (x y : Fin n) := RemoveRun RVariant.fixed G O x y

/-- Algorithm 2 as printed. -/
abbrev RemoveRunLit {n : Nat} (G : Digraph n) (O : Oracle n) (x y : Fin n) := RemoveRun RVariant.literal G O x y

end

end SccReach
