module

/-! Challenge for the Lean formalization of Morse and Kozsik, "Incremental maintenance of strongly connected components and
reachability", AMI 63 (2026) 88-106.

Plain-language account. A digraph on `n` vertices is a successor set per vertex (`Digraph`). The algorithm maintains a state
(`State`): a root map `find` (the union-find), and, for every root, the set of vertices of its strongly connected component
(`scc`) and the set of vertices reachable from it by a path of length at least one (`reach`). `Inv G st` says the state is
correct for the graph `G`. `AddRun` is Algorithm 1 (edge insertion) and `RemoveRun` is Algorithm 2 (edge deletion) as relations
between states, so the theorems below hold for every run; both exist in the printed (`literal`) form and in the corrected form
(`fixed`, `RemoveRunFix`). The cost of a run is counted in the model of `doc/COST_MODEL.md` (`Cost`). The SCC subroutine of
Algorithm 2 (Nuutila's algorithm) is an `Oracle` with a specification (`Oracle.Good`).

Fidelity gaps. The theorems about the corrected algorithms formalize the corrected statements: the printed Algorithm 2 is stuck
(E01), the printed visited test makes insertion exponential (E04), the deletion bound O(m + n^2) is false (E05), and the union
find is an abstract root map (its concrete refinement is proved in the development, not in this file). The released Python
implementation (E12, E13) is verified in the development by hand-transcribed machines (rounds X01-X09), not in this file. The definitions below are copied verbatim from the development sources by
`formal/tools/gen_challenge.py`; the statements end in `sorry` here and are proved in `Solution.lean`. -/

namespace SccReach

public section

/-- A set of vertices of the universe `Fin n`. -/
@[expose] def VSet (n : Nat) : Type := Fin n → Prop

namespace VSet

variable {n : Nat}

@[expose] def Mem (A : VSet n) (v : Fin n) : Prop := A v
@[expose] def empty : VSet n := fun _ => False
@[expose] def univ : VSet n := fun _ => True
@[expose] def singleton (v : Fin n) : VSet n := fun w => w = v
@[expose] def union (A B : VSet n) : VSet n := fun v => A v ∨ B v
@[expose] def inter (A B : VSet n) : VSet n := fun v => A v ∧ B v
@[expose] def sdiff (A B : VSet n) : VSet n := fun v => A v ∧ ¬ B v
@[expose] def Subset (A B : VSet n) : Prop := ∀ v, A v → B v

instance : Membership (Fin n) (VSet n) := ⟨fun A v => Mem A v⟩
instance : EmptyCollection (VSet n) := ⟨empty⟩
instance : Singleton (Fin n) (VSet n) := ⟨singleton⟩
instance : Union (VSet n) := ⟨union⟩
instance : Inter (VSet n) := ⟨inter⟩
instance : SDiff (VSet n) := ⟨sdiff⟩
instance : HasSubset (VSet n) := ⟨Subset⟩

/-- Set-builder notation: the set of vertices satisfying a predicate. -/
@[expose] def ofPred (p : Fin n → Prop) : VSet n := p

/-- The set is empty. -/
@[expose] def IsEmpty (A : VSet n) : Prop := ∀ v, v ∉ A

open Classical

/-- Number of elements of `A` in a list of vertices. -/
@[expose] noncomputable def cnt (A : VSet n) (l : List (Fin n)) : Nat :=
  (l.filter (fun v => decide (v ∈ A))).length

/-- Cardinality, counted over the universe. -/
@[expose] noncomputable def card (A : VSet n) : Nat := cnt A (List.finRange n)

end VSet

open Classical

/-- A digraph on the vertices `Fin n`: the set of successors of every vertex. -/
@[expose] def Digraph (n : Nat) : Type := Fin n → VSet n

namespace Digraph

variable {n : Nat}

/-- `(x, y)` is an edge. -/
@[expose] def Edge (G : Digraph n) (x y : Fin n) : Prop := y ∈ G x

/-- The graph without edges. -/
@[expose] def empty : Digraph n := fun _ => ∅

/-- Insert the edge `(a, b)`. -/
@[expose] def insertEdge (G : Digraph n) (a b : Fin n) : Digraph n :=
  fun x => if x = a then G x ∪ {b} else G x

/-- Delete the edge `(a, b)`. -/
@[expose] def deleteEdge (G : Digraph n) (a b : Fin n) : Digraph n :=
  fun x => if x = a then G x \ {b} else G x

/-- Successors of `x`. -/
@[expose] def succ (G : Digraph n) (x : Fin n) : VSet n := G x

/-- Predecessors of `y`. -/
@[expose] def pred (G : Digraph n) (y : Fin n) : VSet n := fun x => Edge G x y

/-- The subgraph induced by `S` (vertices outside `S` become isolated, the universe is unchanged). -/
@[expose] def subGraph (G : Digraph n) (S : VSet n) : Digraph n :=
  fun x => if x ∈ S then G x ∩ S else ∅

/-- Number of edges. -/
@[expose] noncomputable def edgeCount (G : Digraph n) : Nat :=
  ((List.finRange n).map fun x => (G x).card).sum

end Digraph

end

end SccReach

namespace SccReach

public section

namespace Digraph

variable {n : Nat}

/-- Paths of length `>= 1`: the transitive closure of the edge relation. -/
inductive Reaches (G : Digraph n) : Fin n → Fin n → Prop
  | edge {x y : Fin n} : G.Edge x y → Reaches G x y
  | tail {x y z : Fin n} : Reaches G x y → G.Edge y z → Reaches G x z

/-- Paths of length `>= 0`. -/
@[expose] def ReachesRefl (G : Digraph n) (x y : Fin n) : Prop := x = y ∨ G.Reaches x y

end Digraph

end

end SccReach

namespace SccReach

public section

namespace Digraph

variable {n : Nat}

/-- Same SCC: equal, or reachable from each other (paths of length `>= 1`). -/
@[expose] def SameSCC (G : Digraph n) (x y : Fin n) : Prop :=
  x = y ∨ (G.Reaches x y ∧ G.Reaches y x)

/-- Mutual reachability with paths of length `>= 0` (the paper's `x ->* y`). -/
@[expose] def MutualRefl (G : Digraph n) (x y : Fin n) : Prop :=
  G.ReachesRefl x y ∧ G.ReachesRefl y x

/-- The SCC of `v` as a vertex set. -/
@[expose] def sccOf (G : Digraph n) (v : Fin n) : VSet n := fun w => G.SameSCC v w

/-- A set in which every two vertices lie on a common cycle (or are equal). -/
@[expose] def StronglyConnectedSet (G : Digraph n) (S : VSet n) : Prop :=
  ∀ x, x ∈ S → ∀ y, y ∈ S → G.SameSCC x y

/-- A vertex is nontrivial when it lies on a cycle (closed walk of length `>= 1`). -/
@[expose] def Nontrivial (G : Digraph n) (v : Fin n) : Prop := G.Reaches v v

/-- The paper's literal definition of a trivial node: no self-loop and no `y` with `v ->* y ->* v`
(with reflexive reachability). -/
@[expose] def LiterallyTrivial (G : Digraph n) (x : Fin n) : Prop :=
  ¬ G.Edge x x ∧ ¬ ∃ y, G.ReachesRefl x y ∧ G.ReachesRefl y x

/-- Condensation edge between distinct components. -/
@[expose] def CEdge (G : Digraph n) (x y : Fin n) : Prop :=
  ¬ G.SameSCC x y ∧ ∃ x' y', G.SameSCC x x' ∧ G.SameSCC y y' ∧ G.Edge x' y'

end Digraph

open Classical

/-- The maintained data of the paper: the union-find root map and the two dictionaries keyed by roots. -/
structure State (n : Nat) where
  find : Fin n → Fin n
  dom : VSet n
  scc : Fin n → VSet n
  reach : Fin n → VSet n

namespace State

variable {n : Nat}

/-- The query of Section 3: `lp.find(y) in reach[lp.find(x)]`. -/
@[expose] def query (st : State n) (x y : Fin n) : Prop := st.find y ∈ st.reach (st.find x)

end State

/-- The invariant: roots are representatives, the dictionaries hold exactly the SCCs and their reachability. -/
structure Inv {n : Nat} (G : Digraph n) (st : State n) : Prop where
  root_idem : ∀ v, st.find (st.find v) = st.find v
  dom_iff : ∀ r, r ∈ st.dom ↔ st.find r = r
  find_same : ∀ v w, st.find v = st.find w ↔ G.SameSCC v w
  scc_eq : ∀ r, r ∈ st.dom → ∀ w, w ∈ st.scc r ↔ st.find w = r
  reach_eq : ∀ r, r ∈ st.dom → ∀ w, w ∈ st.reach r ↔ ∃ v, st.find v = r ∧ G.Reaches v w

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

/-- The reachability relation among distinct roots. -/
@[expose] def _root_.SccReach.State.RootEdge (st : State n) (r s : Fin n) : Prop :=
  r ∈ st.dom ∧ s ∈ st.dom ∧ s ≠ r ∧ s ∈ st.reach r

end Inv

open Classical

namespace Digraph

variable {n : Nat}

/-- A canonical representative of the SCC of `v` (chosen by `Classical.epsilon`; equal for vertices of one SCC). -/
noncomputable def rootOf (G : Digraph n) (v : Fin n) : Fin n :=
  @Classical.epsilon (Fin n) ⟨v⟩ (G.sccOf v)

end Digraph

/-- The offline state: roots by `rootOf`, exact components and reachability. -/
noncomputable def offline {n : Nat} (G : Digraph n) : State n where
  find := G.rootOf
  dom := VSet.ofPred fun r => G.rootOf r = r
  scc := fun r => G.sccOf r
  reach := fun r => VSet.ofPred fun w => G.Reaches r w

/-- The empty-graph state: every vertex is a singleton component with empty reach. -/
@[expose] def State.initial (n : Nat) : State n where
  find := id
  dom := VSet.univ
  scc := fun r => {r}
  reach := fun _ => ∅

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

end Inv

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

open Classical

namespace Digraph

end Digraph

namespace Dynamic

variable {n : Nat}

/-- An update of the dynamic graph. -/
inductive Upd (n : Nat)
  | ins (x y : Fin n)
  | del (x y : Fin n)

/-- The graph after an update. -/
@[expose] def Upd.apply (G : Digraph n) : Upd n → Digraph n
  | .ins x y => G.insertEdge x y
  | .del x y => G.deleteEdge x y

/-- One update with the algorithms of the paper (Algorithm 1 in either variant, Algorithm 2 corrected, with the oracle
`O`); the deletion of an absent edge changes nothing. -/
inductive StepRun (var : Variant) (O : Oracle n) : Digraph n → State n → Upd n → State n → Cost → Prop
  | ins {G : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} :
      AddRun var (G.insertEdge x y) x y st st2 c → StepRun var O G st (.ins x y) st2 c
  | del {G : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} :
      G.Edge x y → RemoveRunFix (G.deleteEdge x y) O x y st st2 c → StepRun var O G st (.del x y) st2 c
  | delMissing {G : Digraph n} {st : State n} {x y : Fin n} :
      ¬ G.Edge x y → StepRun var O G st (.del x y) st 0

/-- A run over a list of updates; the final graph is the left fold of `Upd.apply`. -/
inductive DynRun (var : Variant) (O : Oracle n) : Digraph n → State n → List (Upd n) → Digraph n → State n → Cost → Prop
  | nil {G : Digraph n} {st : State n} : DynRun var O G st [] G st 0
  | cons {G G2 : Digraph n} {st st1 st2 : State n} {u : Upd n} {us : List (Upd n)} {c1 c2 : Cost} :
      StepRun var O G st u st1 c1 → DynRun var O (u.apply G) st1 us G2 st2 c2 →
      DynRun var O G st (u :: us) G2 st2 (c1 + c2)

end Dynamic

open Classical

namespace UnionFind

variable {n : Nat}

/-- The parent function iterated `k` times. -/
@[expose] def iter (p : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0, v => v
  | k + 1, v => iter p k (p v)

/-- `r` is reached from `v` by following parents. -/
@[expose] def Reach (p : Fin n → Fin n) (v r : Fin n) : Prop := ∃ k, iter p k v = r

/-- The parent array is a forest: every vertex reaches a root (a vertex that is its own parent). -/
@[expose] def WF (p : Fin n → Fin n) : Prop := ∀ v, ∃ r, Reach p v r ∧ p r = r

/-- The root of the tree of `v`. -/
@[expose] noncomputable def root (p : Fin n → Fin n) (v : Fin n) : Fin n :=
  if h : ∃ r, Reach p v r ∧ p r = r then h.choose else v

/-- `union a b`: the root of `b` is linked under the root of `a`. -/
@[expose] noncomputable def link (p : Fin n → Fin n) (a b : Fin n) : Fin n → Fin n :=
  fun w => if w = root p b then root p a else p w

/-- `find v` with path compression: every vertex on the path from `v` to its root now points at the root. -/
@[expose] noncomputable def compress (p : Fin n → Fin n) (v : Fin n) : Fin n → Fin n :=
  fun w => if Reach p v w then root p v else p w

/-- `unmerge S`: every entry of `S` becomes its own root. -/
@[expose] noncomputable def reset (p : Fin n → Fin n) (S : VSet n) : Fin n → Fin n :=
  fun w => if w ∈ S then w else p w

/-- `S` is a union of whole classes of the forest (the precondition of `unmerge`, ALG-21). -/
@[expose] def Complete (p : Fin n → Fin n) (S : VSet n) : Prop := ∀ u, u ∈ S ↔ root p u ∈ S

namespace CState

end CState

end UnionFind

open Classical

namespace UnionFind

variable {n : Nat}

/-- The class of the root `ρ`. -/
@[expose] def cls (p : Fin n → Fin n) (ρ : Fin n) : VSet n := VSet.ofPred fun v => root p v = ρ

/-- The union-find with ranks and names. -/
structure RUF (n : Nat) where
  p : Fin n → Fin n
  rk : Fin n → Nat
  nm : Fin n → Fin n

namespace RUF

/-- The abstract `find` map: the name stored at the root. -/
@[expose] noncomputable def abs (u : RUF n) (v : Fin n) : Fin n := u.nm (root u.p v)

/-- Singletons, rank `0`, every vertex its own name. -/
@[expose] def init (n : Nat) : RUF n := ⟨fun v => v, fun _ => 0, fun v => v⟩

namespace Good

variable {u : RUF n}

end Good

/-- Find with path compression. -/
@[expose] noncomputable def compress (u : RUF n) (v : Fin n) : RUF n := { u with p := UnionFind.compress u.p v }

/-- `unmerge S`: the entries of `S` become singletons with rank `0` and their own name. -/
@[expose] noncomputable def reset (u : RUF n) (S : VSet n) : RUF n :=
  { p := UnionFind.reset u.p S, rk := fun w => if w ∈ S then 0 else u.rk w, nm := fun w => if w ∈ S then w else u.nm w }

/-- `union a b` by rank: the class of `b` joins the class of `a`, which keeps its name. -/
@[expose] noncomputable def union (u : RUF n) (a b : Fin n) : RUF n :=
  if root u.p a = root u.p b then u
  else if u.rk (root u.p a) < u.rk (root u.p b) then
    { p := link u.p b a, rk := u.rk, nm := fun w => if w = root u.p b then u.nm (root u.p a) else u.nm w }
  else if u.rk (root u.p b) < u.rk (root u.p a) then { p := link u.p a b, rk := u.rk, nm := u.nm }
  else { p := link u.p a b, rk := fun w => if w = root u.p a then u.rk (root u.p a) + 1 else u.rk w, nm := u.nm }

end RUF

end UnionFind

open Classical

namespace Ack

/-- `itr f i x = f^{(i)}(x)`. -/
@[expose] def itr (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => itr f i (f x)

/-- The Ackermann hierarchy. -/
@[expose] def A : Nat → Nat → Nat
  | 0, j => j + 1
  | k + 1, j => itr (A k) (j + 1) j

/-- The search for the least `k' >= k` with `n <= A_k'(1)`, with fuel. -/
@[expose] def alphaF (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if n ≤ A k 1 then k else alphaF n f (k + 1)

/-- The inverse Ackermann function: the least `k` with `n <= A_k(1)`. -/
@[expose] def alpha (n : Nat) : Nat := alphaF n n 0

section
variable {r rp : Nat}

end

end Ack

open Classical

namespace Amort

variable {n : Nat}

/-- The sum of `f` over `Fin n`. -/
@[expose] noncomputable def sumF (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

/-- The number of vertices satisfying `S`. -/
@[expose] noncomputable def cntF (S : Fin n → Prop) : Nat := sumF fun w => if S w then 1 else 0

end Amort

open Classical

namespace UnionFind

namespace RUF

open Ack Amort

variable {n : Nat} {u : RUF n}

/-- The number of nodes visited by `find v` (the nodes of the path from `v` to its root). -/
noncomputable def findCost (u : RUF n) (v : Fin n) : Nat := cntF (Reach u.p v)

/-- `union a b` as the algorithm executes it: two finds (with compression), then the link. -/
noncomputable def unionC (u : RUF n) (a b : Fin n) : RUF n := ((u.compress a).compress b).union a b

/-- The nodes visited by the two finds, plus one for the link. -/
noncomputable def unionCost (u : RUF n) (a b : Fin n) : Nat := findCost u a + findCost (u.compress a) b + 1

/-- The runs of the union-find: `Run u0 u c k r` says `u` is reached from `u0` by `k` finds and unions that visited `c` nodes in
total, and by resets of whole classes of total size `r`. -/
inductive Run (u0 : RUF n) : RUF n → Nat → Nat → Nat → Prop
  | nil : Run u0 u0 0 0 0
  | find {u : RUF n} {c k r : Nat} (v : Fin n) : Run u0 u c k r → Run u0 (u.compress v) (c + findCost u v) (k + 1) r
  | union {u : RUF n} {c k r : Nat} (a b : Fin n) : Run u0 u c k r →
      Run u0 (unionC u a b) (c + unionCost u a b) (k + 1) r
  | reset {u : RUF n} {c k r : Nat} (S : VSet n) : Run u0 u c k r → Complete u.p S →
      Run u0 (u.reset S) c k (r + cntF fun w => w ∈ S)

end RUF

end UnionFind

open Classical

namespace Complexity

variable {n : Nat}

/-- The per-update bound `B n = 16 (n^3 + n^2 + n)`. -/
@[expose] def updBound (n : Nat) : Nat := 16 * (n * (n * n) + n * n + n)

end Complexity

end

end SccReach

namespace SccReach

public section

namespace Headline

/-- Section 3, the query `lp.find(y) in reach[lp.find(x)]` (page 92). In every valid state the query answers exactly
whether there is a path of length at least one from `x` to `y` (see E09: the reachability is the transitive, not the
reflexive, closure). -/
theorem query_correct {n : Nat} {G : Digraph n} {st : State n} (h : Inv G st) (x y : Fin n) :
    st.query x y ↔ G.Reaches x y := by
  sorry

/-- Non-vacuity of the invariant: every digraph has a valid state (the canonical offline one), so the statements that start from
a valid state are not about an empty set of states. -/
theorem inv_exists {n : Nat} (G : Digraph n) : ∃ st : State n, Inv G st := by
  sorry

/-- Algorithm 1 (edge insertion, page 91), both the printed variant and the corrected one (E04). Starting from a valid
state of `G0`, every run of the algorithm on the insertion of `(x, y)` ends in a valid state of the new graph. -/
theorem add_correct {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (var : Variant)
    (h : Inv G0 st) (hrun : AddRun var (G0.insertEdge x y) x y st st2 c) : Inv (G0.insertEdge x y) st2 := by
  sorry

/-- Algorithm 1 never gets stuck: from a valid state there is a run for every inserted edge, in both variants. -/
theorem add_exists {n : Nat} {G0 : Digraph n} {st : State n} (var : Variant) (h : Inv G0 st) (x y : Fin n) :
    ∃ st2 c, AddRun var (G0.insertEdge x y) x y st st2 c := by
  sorry

/-- Algorithm 2 (edge deletion, page 95) as corrected in this development (E01 to E03): any good oracle for the SCCs of
a subgraph (Nuutila's algorithm, E10). From a valid state of `G0` containing the edge `(x, y)`, every run on its
deletion ends in a valid state of `G0` minus `(x, y)`. -/
theorem remove_correct {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n}
    {x y : Fin n} {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G O x y st st2 c) : Inv G st2 := by
  sorry

/-- The corrected Algorithm 2 never gets stuck: from a valid state there is a run for every deleted edge. -/
theorem remove_exists {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st : State n}
    {x y : Fin n} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y) :
    ∃ st2 c, RemoveRunFix G O x y st st2 c := by
  sorry

/-- E10: the specification of the SCC subroutine of Algorithm 2 is fulfilled by a simple oracle, so the theorems above hold
unconditionally. -/
theorem simpleOracle_good {n : Nat} : Oracle.Good (simpleOracle : Oracle n) := by
  sorry

/-- Section 4, insertion cost (page 96), in the cost model of `doc/COST_MODEL.md`: the corrected insertion costs at most
`8 (m + n^2 + n)` unit operations (`m` the edges after the insertion), with at most `m + n + 3` find operations. -/
theorem add_cost_le {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (h : Inv G0 st)
    (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) :
    c.total ≤ 8 * ((G0.insertEdge x y).edgeCount + n * n + n) ∧ c.finds ≤ (G0.insertEdge x y).edgeCount + n + 3 := by
  sorry

/-- E04: the corrected insertion visits every component root at most once, so at most `n` visits. -/
theorem add_visits_le {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost}
    (h : Inv G0 st) (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) : c.visits ≤ n := by
  sorry

/-- E04: with the visited test as printed (comparing a vertex with a set of roots) the number of visits is exponential: for
every `k` there is a valid state and an insertion on `4k + 2` vertices with `2^(k+1) - 1` visits, each costing a union. -/
theorem literal_add_exponential (k : Nat) : ∃ (n : Nat) (G0 : Digraph n) (st : State n) (x y : Fin n)
    (st2 : State n) (c : Cost), Inv G0 st ∧ AddRun Variant.literal (G0.insertEdge x y) x y st st2 c ∧
    c.visits = 2 ^ (k + 1) - 1 ∧ c.visits ≤ c.union := by
  sorry

/-- Section 4, deletion cost (page 96): the corrected deletion costs at most `16 (n m + n^2 + n)` unit operations, with at
most `2n` visits (the paper's `O(m + n^2)` does not hold, see E05 below). -/
theorem remove_cost_le {n : Nat} {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n} {x y : Fin n}
    {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G O x y st st2 c) :
    c.total ≤ 16 * (n * G.edgeCount + n * n + n) ∧ c.visits ≤ 2 * n := by
  sorry

/-- E05: the deletion bound `O(m + n^2)` of the abstract and Section 4 fails for Algorithm 2. For every constant `C` there is
a graph with an edge whose deletion has a run for every good oracle, but every run costs more than `C (m + n^2)`. -/
theorem deletion_not_linear (C : Nat) : ∃ (n : Nat) (G0 : Digraph n) (x y : Fin n), G0.Edge x y ∧
    (∀ O : Oracle n, O.Good → ∃ st, Inv G0 st ∧ ∃ st2 c, RemoveRunFix (G0.deleteEdge x y) O x y st st2 c) ∧
    (∀ (O : Oracle n) (st st2 : State n) (c : Cost), Inv G0 st →
      RemoveRunFix (G0.deleteEdge x y) O x y st st2 c → C * ((G0.deleteEdge x y).edgeCount + n * n) < c.total) := by
  sorry

/-- E01: Algorithm 2 as printed chooses an element of the empty set (line 13). When the deleted edge splits its component,
the printed algorithm has no run at all. -/
theorem literal_remove_stuck {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st : State n}
    (hxy : x ≠ y) (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1)
    (hne : ∃ v, v ∈ (subRes O G st x).roots) :
    ¬ ∃ (st2 : State n) (c : Cost), RemoveRun RVariant.literal G O x y st st2 c := by
  sorry

/-- E02: without the propagation step after the split (the `min` variant) the result is not a valid state as soon as an
ancestor component reached something that is no longer reachable. -/
theorem remove_without_propagation_invalid {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n}
    {st st2 : State n} {c : Cost} (hrun : RemoveRun RVariant.min G O x y st st2 c) (hxy : x ≠ y)
    (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1) {p t : Fin n} (hp : p ∈ st.dom)
    (hpx : p ≠ st.find x) (hpr : p ∉ (subRes O G st x).roots) (ht : t ∈ st.reach p) (hnt : ¬ G.Reaches p t) :
    ¬ Inv G st2 := by
  sorry

/-- E03: seeding the propagation with the new sub-components (as the prose of Appendix A suggests) loses the reachability of
the old component: the result is not a valid state. -/
theorem remove_seed_new_invalid {n : Nat} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st st2 : State n}
    {c : Cost} (hrun : RemoveRun RVariant.seedNew G O x y st st2 c) (hxy : x ≠ y)
    (hs : st.find x = st.find y) (hcard : (subRes O G st x).roots.card ≠ 1) {v : Fin n}
    (hv : v ∈ (subRes O G st x).roots) (hvR : v ∈ st.reach (st.find x) ∪ {st.find x}) (hcyc : G.Reaches v v)
    (hcl : ∀ w z, G.SameSCC w v → G.Edge w z → G.SameSCC z v) : ¬ Inv G st2 := by
  sorry

/-- E01, the premises of the statement above are satisfiable: on a three-vertex graph with a good oracle and a valid state, the
deletion of an edge splits its component and the algorithm as printed has no run. -/
theorem literal_remove_stuck_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧ x ≠ y ∧
    ¬ ∃ (st2 : State n) (c : Cost), RemoveRun RVariant.literal G O x y st st2 c := by
  sorry

/-- E02, the premises of the statement above are satisfiable: on a three-vertex graph with a good oracle and a valid state, a run
of the variant without propagation exists, and every run ends in a state that is not valid. -/
theorem min_remove_invalid_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧
    (∃ (st2 : State n) (c : Cost), RemoveRun RVariant.min G O x y st st2 c) ∧
    ∀ (st2 : State n) (c : Cost), RemoveRun RVariant.min G O x y st st2 c → ¬ Inv G st2 := by
  sorry

/-- E03, the premises of the statement above are satisfiable: on a four-vertex graph with a good oracle and a valid state, the
deletion splits the component and every run of the variant seeded with the new sub-components ends in an invalid state.
(The existence of a run of this hypothetical variant is not claimed.) -/
theorem seedNew_remove_invalid_instance : ∃ (n : Nat) (G0 G : Digraph n) (O : Oracle n) (x y : Fin n) (st : State n),
    O.Good ∧ Inv G0 st ∧ G = G0.deleteEdge x y ∧ G0.Edge x y ∧ x ≠ y ∧ st.find x = st.find y ∧
    (subRes O G st x).roots.card ≠ 1 ∧
    ∀ (st2 : State n) (c : Cost), RemoveRun RVariant.seedNew G O x y st st2 c → ¬ Inv G st2 := by
  sorry

/-- E09: the maintained reachability is the transitive closure. On a single vertex without edges the query `x -> x` is false,
although `x ->* x` holds with paths of length zero. -/
theorem query_reflexive_reading_fails :
    ∃ (G : Digraph 1) (st : State 1), Inv G st ∧ ¬ st.query 0 0 ∧ G.ReachesRefl 0 0 := by
  sorry

/-- E08: the definition of a trivial SCC as printed (a component with one vertex and no path from it to itself) is
unsatisfiable: no vertex is literally trivial. -/
theorem not_literallyTrivial {n : Nat} (G : Digraph n) (x : Fin n) : ¬ G.LiterallyTrivial x := by
  sorry

/-- Sections 3 and 4 together (the headline theorem of the development). Run any sequence of insertions and deletions from the
empty graph with either insertion variant and any good oracle: after every prefix of the sequence the state is valid
for the graph built so far, so every query is correct there. -/
theorem dynamic_prefix_inv {n : Nat} {var : Variant} {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n}
    {c : Cost} (pre post : List (Dynamic.Upd n))
    (h : Dynamic.DynRun var O Digraph.empty (State.initial n) (pre ++ post) G2 st2 c) :
    ∃ G1 st1, Inv G1 st1 ∧ G1 = pre.foldl (fun g u => u.apply g) Digraph.empty ∧
      ∀ a b, st1.query a b ↔ G1.Reaches a b := by
  sorry

/-- Non-vacuity of the dynamic theorem: from the empty graph, for any good oracle and every sequence of insertions and
deletions there is a run of the algorithm (never stuck). -/
theorem dynamic_run_exists {n : Nat} {var : Variant} {O : Oracle n} (hO : O.Good) (us : List (Dynamic.Upd n)) :
    ∃ G2 st2 c, Dynamic.DynRun var O Digraph.empty (State.initial n) us G2 st2 c := by
  sorry

/-- COR-8 (Section 3, the inverse-Ackermann claim, as corrected in E07): for union by rank with path compression (`RUF`), any
sequence of `k` finds and unions starting from the initial forest visits at most `(3 alpha n + 5) k` nodes, where `alpha` is
the inverse of the Ackermann function `A_k(1)` (`Ack.alpha`). Resets of whole classes are counted separately. -/
theorem unionfind_amortized {n : Nat} {u : UnionFind.RUF n} {c k r : Nat}
    (hr : UnionFind.RUF.Run (UnionFind.RUF.init n) u c k r) : c ≤ (3 * Ack.alpha n + 5) * k := by
  sorry

/-- Section 4 with the union-find cost made explicit: for the corrected algorithm run on `u` updates from the empty graph, all
unit operations, plus the union-find nodes visited by the finds and unions of the run (with union by rank and path
compression), are bounded by `u B + (3 alpha n + 5) u (B + n) + u n`, where `B n = 16 (n^3 + n^2 + n)`. -/
theorem dynamic_uf_time {n : Nat} {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n}
    {us : List (Dynamic.Upd n)} {c : Cost}
    (h : Dynamic.DynRun Variant.fixed O Digraph.empty (State.initial n) us G2 st2 c)
    {w : UnionFind.RUF n} {visited r : Nat}
    (hR : UnionFind.RUF.Run (UnionFind.RUF.init n) w visited (c.finds + c.ufu) r) :
    c.total + visited + c.unm ≤
      us.length * Complexity.updBound n + (3 * Ack.alpha n + 5) * (us.length * (Complexity.updBound n + n)) + us.length * n := by
  sorry

end Headline

end

end SccReach
