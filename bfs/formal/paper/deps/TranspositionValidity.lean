module
public import Examples
public import Relabel

@[expose] public section

/-! The four-vertex transposition example as complete rooted executions,
followed by the non-equivalence and flat-classification consequences. -/
namespace DynamicLexBFS.TranspositionValidity
open Completion

abbrev Vertex := Fin 4

def vertices : List Vertex := [0, 1, 2, 3]

def graph (u v : Vertex) : Bool := Examples.transpositionGraph u.val v.val

local instance frontDecidable (v : Vertex) (Q : List (List Vertex)) :
    Decidable (Partition.Front v Q) :=
  match Q with
  | [] => decidable_of_iff False (by simp [Partition.Front])
  | C :: rest => decidable_of_iff (v ∈ C) (by simp [Partition.Front])

theorem graph_edges : ∀ u v : Vertex, graph u v = true ↔
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by decide +kernel

theorem graph_reachable (v : Vertex) : Reachable graph 0 v := by
  by_cases hv : v = 0
  · subst v
    exact .root
  · have he : ∀ w : Vertex, w ≠ 0 → graph 0 w = true := by decide +kernel
    exact .step .root (he v hv)

theorem rooted_of_valid (order : List Vertex)
    (hh : order.head? = some 0) (hn : order.Nodup)
    (hc : ∀ v : Vertex, v ∈ order)
    (hv : Execution.Valid graph 0 [] 1 order (Size.initial 0 vertices)) :
    RootedOrder graph 0 vertices order :=
  ⟨hh, hn, fun v => ⟨fun _ => hc v, fun _ => graph_reachable v⟩, hv⟩

theorem rooted_witness :
    RootedOrder graph 0 vertices vertices ∧
    RootedOrder graph 0 vertices [0, 2, 1, 3] ∧
    RootedOrder graph 0 vertices [0, 3, 2, 1] ∧
    ¬ RootedOrder graph 0 vertices [0, 1, 3, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine rooted_of_valid vertices (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    simp only [vertices, Execution.Valid, Execution.Reached]
    decide +kernel
  · refine rooted_of_valid [0, 2, 1, 3] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    simp only [Execution.Valid, Execution.Reached]
    decide +kernel
  · refine rooted_of_valid [0, 3, 2, 1] (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    simp only [Execution.Valid, Execution.Reached]
    decide +kernel
  · intro h
    have hn : ¬ Execution.Valid graph 0 [] 1 [0, 1, 3, 2]
        (Size.initial 0 vertices) := by
      simp only [Execution.Valid, Execution.Reached]
      decide +kernel
    exact hn h.2.2.2

def exchange (u v : Vertex) (order : List Vertex) : List Vertex :=
  order.map (fun w => if w = u then v else if w = v then u else w)

def Transposable (u v : Vertex) : Prop :=
  RootedOrder graph 0 vertices (exchange u v vertices)

theorem transposable_witness :
    Transposable 1 2 ∧ Transposable 2 1 ∧
    Transposable 1 3 ∧ ¬ Transposable 2 3 := by
  exact ⟨rooted_witness.2.1, rooted_witness.2.1,
    rooted_witness.2.2.1, rooted_witness.2.2.2⟩

theorem not_transitive :
    ¬ (∀ u v w, Transposable u v → Transposable v w → Transposable u w) := by
  intro h
  exact transposable_witness.2.2.2
    (h 2 1 3 transposable_witness.2.1 transposable_witness.2.2.1)

theorem not_equivalence : ¬ Equivalence Transposable := by
  intro h
  exact transposable_witness.2.2.2
    (h.trans transposable_witness.2.1 transposable_witness.2.2.1)

/-- Assigning one cell identifier to each vertex cannot describe precisely
which pairs can be exchanged in this fixed valid order. -/
theorem no_classification (Cell : Type) :
    ¬ ∃ cell : Vertex → Cell,
      ∀ u v, Transposable u v ↔ cell u = cell v := by
  rintro ⟨cell, hcell⟩
  have h21 := (hcell 2 1).mp transposable_witness.2.1
  have h13 := (hcell 1 3).mp transposable_witness.2.2.1
  exact transposable_witness.2.2.2 ((hcell 2 3).mpr (h21.trans h13))

end DynamicLexBFS.TranspositionValidity
