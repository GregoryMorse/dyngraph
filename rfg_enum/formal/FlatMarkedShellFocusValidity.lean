module
public import FlatMarkedShellFlatness
public import FlatCycles
public import InducedGraph
public import GraphIso

@[expose] public section

/-! Reverse validity at the next focus of the independently assembled shell. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

theorem flat_marked_shell_next_focus_hu {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) :
    HUreducible (flatMarkedShellRelation data) (.inr (.inr focus)) := by
  let E := flatMarkedShellRelation data
  let S : Sum C (Sum L P) → Prop := fun v => match v with
    | .inr (.inr _) => True
    | _ => False
  let inject : P → {v : Sum C (Sum L P) // S v} := fun p => ⟨.inr (.inr p), True.intro⟩
  let project : {v : Sum C (Sum L P) // S v} → P := fun v => match v.val with
    | .inr (.inr p) => p
    | _ => entry
  let iso : GraphIso data.core.val (inducedRelation E S) := {
    forward := inject
    backward := project
    left_inverse := fun _ => rfl
    right_inverse := by
      intro v
      rcases v with ⟨v, member⟩
      rcases v with c | (l | p)
      · exact False.elim member
      · exact False.elim member
      · rfl
    edge_iff := fun _ _ => Iff.rfl }
  have localHU : HUreducible (inside E S) (.inr (.inr focus)) :=
    hu_from_induced (inject focus) (iso_hu iso (collapse_hu data.nextValid))
  apply common_entry_flat_header_hu (flat_marked_shell_assembly_flat data)
    (show S (.inr (.inr entry)) from True.intro) _ localHU
  intro a b outside member edge
  rcases a with c | (l | p) <;> rcases b with d | (k | q)
  · exact False.elim member
  · exact False.elim member
  · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) edge.1
  · exact False.elim member
  · exact False.elim member
  · exact False.elim edge
  · exact False.elim (outside True.intro)
  · exact False.elim (outside True.intro)
  · exact False.elim (outside True.intro)

theorem flat_marked_shell_next_focus_valid (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    T1T2Collapse (flatMarkedShellRelation data) (.inr (.inr focus)) := by
  let vertices := sumListing cones (sumListing limbos cores)
  exact (finite_collapse_iff_hu vertices.elements vertices.complete
    (flat_marked_shell_assembly_strong cones limbos data (.inr (.inr focus)))).mpr
    (flat_marked_shell_next_focus_hu data)

end ReducibleFlow.Formal

