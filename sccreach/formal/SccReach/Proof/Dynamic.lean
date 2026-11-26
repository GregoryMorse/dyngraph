module

public import SccReach.Defs
public import SccReach.Spec.Offline
public import SccReach.Proof.AddCorrect
public import SccReach.Proof.RemoveCorrect

/-! The fully dynamic theorem (R30): any finite sequence of edge insertions and deletions, run from the empty graph with
Algorithm 1 and the corrected Algorithm 2, keeps the invariant after every update; every query is correct at every
point; and the answers do not depend on the choices made inside the algorithms, on the oracle, or on the choice of roots
(ABS-2, IMP-1, IMP-2). -/

namespace SccReach

public section

open Classical

namespace Digraph

/-- Deleting an absent edge changes nothing. -/
theorem deleteEdge_of_not_edge {n : Nat} {G : Digraph n} {a b : Fin n} (h : ¬ G.Edge a b) :
    G.deleteEdge a b = G := by
  ext x y
  rw [edge_deleteEdge]
  constructor
  · exact fun hh => hh.1
  · intro hxy
    refine ⟨hxy, fun hh => h ?_⟩
    obtain ⟨e1, e2⟩ := hh
    rw [← e1, ← e2]
    exact hxy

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

/-- One update preserves the invariant (the oracle meets its contract). -/
theorem StepRun.inv {var : Variant} {O : Oracle n} (hO : O.Good) {G : Digraph n} {st st2 : State n} {u : Upd n}
    {c : Cost} (hI : Inv G st) (h : StepRun var O G st u st2 c) : Inv (u.apply G) st2 := by
  cases h with
  | ins hrun => exact AddRun.correct var hI hrun
  | del hE hrun => exact removeEdgeFix_correct hO hI rfl hE hrun
  | delMissing hE =>
    have : G.deleteEdge _ _ = G := Digraph.deleteEdge_of_not_edge hE
    show Inv (G.deleteEdge _ _) st
    rw [this]
    exact hI

/-- An update can always be run (neither algorithm is stuck). -/
theorem StepRun.exists {var : Variant} {O : Oracle n} (hO : O.Good) {G : Digraph n} {st : State n}
    (hI : Inv G st) (u : Upd n) : ∃ st2 c, StepRun var O G st u st2 c := by
  cases u with
  | ins x y =>
    obtain ⟨st2, c, h⟩ := AddRun.exists var hI x y
    exact ⟨st2, c, StepRun.ins h⟩
  | del x y =>
    by_cases hE : G.Edge x y
    · obtain ⟨st2, c, h⟩ := removeEdgeFix_exists hO hI rfl hE
      exact ⟨st2, c, StepRun.del hE h⟩
    · exact ⟨st, 0, StepRun.delMissing hE⟩

/-- **IMP-1.** Any finite sequence of updates keeps the invariant. -/
theorem run_inv {var : Variant} {O : Oracle n} (hO : O.Good) {G G2 : Digraph n} {st st2 : State n}
    {us : List (Upd n)} {c : Cost} (hI : Inv G st) (h : DynRun var O G st us G2 st2 c) : Inv G2 st2 := by
  induction h with
  | nil => exact hI
  | @cons G' G2' st' st1 st2' u us' c1 c2 hs hr ih => exact ih (hs.inv hO hI)

/-- The final graph of a run is the left fold of the updates. -/
theorem run_graph {var : Variant} {O : Oracle n} {G G2 : Digraph n} {st st2 : State n} {us : List (Upd n)}
    {c : Cost} (h : DynRun var O G st us G2 st2 c) : G2 = us.foldl (fun g u => u.apply g) G := by
  induction h with
  | nil => rfl
  | @cons G' G2' st' st1 st2' u us' c1 c2 hs hr ih => exact ih

/-- A run over any list of updates exists. -/
theorem run_exists {var : Variant} {O : Oracle n} (hO : O.Good) {G : Digraph n} {st : State n} (hI : Inv G st)
    (us : List (Upd n)) : ∃ st2 c, DynRun var O G st us (us.foldl (fun g u => u.apply g) G) st2 c := by
  induction us generalizing G st with
  | nil => exact ⟨st, 0, DynRun.nil⟩
  | cons u us ih =>
    obtain ⟨st1, c1, hs⟩ := StepRun.exists (var := var) hO hI u
    obtain ⟨st2, c2, hr⟩ := ih (hs.inv hO hI)
    exact ⟨st2, _, DynRun.cons hs hr⟩

/-- Every prefix of a run is a run, and the invariant holds at its end. -/
theorem run_prefix {var : Variant} {O : Oracle n} {G G2 : Digraph n} {st st2 : State n} {c : Cost}
    (pre post : List (Upd n)) (h : DynRun var O G st (pre ++ post) G2 st2 c) :
    ∃ G1 st1 c1 c2, DynRun var O G st pre G1 st1 c1 ∧ DynRun var O G1 st1 post G2 st2 c2 := by
  induction pre generalizing G st c with
  | nil => exact ⟨G, st, 0, c, DynRun.nil, h⟩
  | cons u pre ih =>
    cases h with
    | cons hs hr =>
      obtain ⟨G1, st1, c1, c2, h1, h2⟩ := ih hr
      exact ⟨G1, st1, _, c2, DynRun.cons hs h1, h2⟩

/-- **Dynamic.run_inv (headline).** From the empty graph, after every prefix of the update sequence the state satisfies the
invariant for the graph so far, and every query is correct there. -/
theorem prefix_inv {var : Variant} {O : Oracle n} (hO : O.Good) {G2 : Digraph n} {st2 : State n} {c : Cost}
    (pre post : List (Upd n))
    (h : DynRun var O Digraph.empty (State.initial n) (pre ++ post) G2 st2 c) :
    ∃ G1 st1, Inv G1 st1 ∧ G1 = pre.foldl (fun g u => u.apply g) Digraph.empty ∧
      ∀ a b, st1.query a b ↔ G1.Reaches a b := by
  obtain ⟨G1, st1, c1, c2, h1, _⟩ := run_prefix pre post h
  have hI := run_inv hO (initial_inv n) h1
  exact ⟨G1, st1, hI, run_graph h1, fun a b => hI.query_correct a b⟩

/-- **ABS-2 / IMP-2.** Two runs over the same updates, whatever the choices inside the algorithms (the nondeterminism of
the relations), the oracles (any two meeting the contract), the variants of Algorithm 1 and the roots chosen, end in the
same graph and answer all queries alike. -/
theorem semantics_independent_of_choices {var var' : Variant} {O O' : Oracle n} (hO : O.Good) (hO' : O'.Good)
    {G G2 G2' : Digraph n} {st st2 st2' : State n} {us : List (Upd n)} {c c' : Cost} (hI : Inv G st)
    (h : DynRun var O G st us G2 st2 c) (h' : DynRun var' O' G st us G2' st2' c') :
    G2 = G2' ∧ ∀ a b, st2.query a b ↔ st2'.query a b := by
  refine ⟨(run_graph h).trans (run_graph h').symm, fun a b => ?_⟩
  have i1 := run_inv hO hI h
  have i2 := run_inv hO' hI h'
  have e := (run_graph h).trans (run_graph h').symm
  subst e
  exact i1.query_root_independent i2 a b

end Dynamic

end

end SccReach
