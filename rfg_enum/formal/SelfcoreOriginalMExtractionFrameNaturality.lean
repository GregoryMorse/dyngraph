module
public import SelfcoreOriginalCanonicalPhysicalPrefixUnique

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

/-- Every actual minimum row is independent of unused frame witnesses. -/
theorem selfcore_actual_minimum_ALL_common_physical_prefixes
    (state : MarkedStrongState.{0}) (d : Nat)
    (first second : TowerPhysicalAncestorFrame state (d+1))
    (common : ∀ j,j≤d+1 → first.region j=second.region j)
    (firstRow : {a : {v // first.region (d+1) v} // ∃ b,¬ first.region (d+1) b ∧ state.relation a.val b})
    (secondRow : {a : {v // second.region (d+1) v} // ∃ b,¬ second.region (d+1) b ∧ state.relation a.val b})
    (physical : firstRow.val.val=secondRow.val.val) :
    selfcoreActualMinimumAssignment state d first firstRow=selfcoreActualMinimumAssignment state d second secondRow := by
  let a := selfcoreActualMinimumAssignment state d first firstRow
  let b := selfcoreActualMinimumAssignment state d second secondRow
  have firstSignature := selfcore_actual_minimum_assignment_recovers_original_signature state d first firstRow
  have secondSignature := selfcore_actual_minimum_assignment_recovers_original_signature state d second secondRow
  have ab : a.val<b.val+1 := by
    have bound : b.val+1≤d+1 := by have h := b.isLt; omega
    have edge := (tower_physical_minimum_prefix state second secondRow.val.val (b.val+1) bound).mp
      ⟨b,secondSignature,by omega⟩
    rw [← common (b.val+1) bound,← physical] at edge
    obtain ⟨tag,found,before⟩ := (tower_physical_minimum_prefix state first firstRow.val.val (b.val+1) bound).mpr edge
    have same := Option.some.inj (firstSignature.symm.trans found)
    exact (congrArg Fin.val same).symm ▸ before
  have ba : b.val<a.val+1 := by
    have bound : a.val+1≤d+1 := by have h := a.isLt; omega
    have edge := (tower_physical_minimum_prefix state first firstRow.val.val (a.val+1) bound).mp
      ⟨a,firstSignature,by omega⟩
    rw [common (a.val+1) bound,physical] at edge
    obtain ⟨tag,found,before⟩ := (tower_physical_minimum_prefix state second secondRow.val.val (a.val+1) bound).mpr edge
    have same := Option.some.inj (secondSignature.symm.trans found)
    exact (congrArg Fin.val same).symm ▸ before
  exact Fin.ext (by omega)

/-- The dependent optional-row mask is transported with the entire assignment. -/
theorem selfcore_original_M_raw_extract_assignment_congruence
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (first second : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (same : first=second) (previous : List (List Nat × Nat))
    (graph : SingleEntryInflationGraph primitive.val.val.val (selfcoreNativeOneChildLabel (C := C) child)
      (selfcoreNativeOneChildEntry child point))
    (childReturn : returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
      ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩=
      (selfcoreNativeOneChildReturnGraph child point body returned).graph.val)
    (firstShots : ∀ a : {a : C // returned.graph.val (some a) none},
      graph.val (.inr a.val) (selfcoreNativeOneChildEntry child point r) ↔ (first a).val<d)
    (secondShots : ∀ a : {a : C // returned.graph.val (some a) none},
      graph.val (.inr a.val) (selfcoreNativeOneChildEntry child point r) ↔ (second a).val<d) :
    HEq (selfcoreOriginalMExtractRawFromPhysicalGraph h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d first previous graph childReturn firstShots)
      (selfcoreOriginalMExtractRawFromPhysicalGraph h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d second previous graph childReturn secondShots) := by
  cases same
  rfl

section
variable (state : MarkedStrongState.{0}) (node : OriginalTowerReturnNode state)
  (loopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (d : Nat) (first second : TowerPhysicalAncestorFrame state (d+1))
  (firstParent : first.region d=node.region) (secondParent : second.region d=node.region)
  (firstChild : first.region (d+1)=originalTowerChildRegion state node q)
  (secondChild : second.region (d+1)=originalTowerChildRegion state node q)

include different fat in
theorem selfcore_original_M_minimum_row_ALL_original_physical_coordinates
    (source : {a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q //
      (selfcoreOriginalNodeMChildReturn state node loopless q).graph.val (some a) none}) :
    Option.map Subtype.val source.val.val=some
      ((selfcoreOriginalNodeCanonicalReturnShooterMinimumLabels state node loopless q different fat d first firstParent firstChild).forward source).val.val := by
  obtain ⟨_,_,_,fibers⟩ := original_tower_child_physical_scc state node q different fat
  rcases source with ⟨⟨v,member⟩,outgoing⟩
  cases v with
  | none =>
    obtain ⟨a,impossible,_⟩ := (fibers none).mp member
    cases impossible
  | some a => rfl

include different fat in
theorem selfcore_original_M_child_ENTIRE_minimum_assignment_common_frames
    (common : ∀ j,j≤d+1 → first.region j=second.region j) :
    selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d first firstParent firstChild=
      selfcoreOriginalNodeMMinimumAssignment state node loopless q different fat d second secondParent secondChild := by
  funext source
  apply selfcore_actual_minimum_ALL_common_physical_prefixes state d first second common
  have a := selfcore_original_M_minimum_row_ALL_original_physical_coordinates state node loopless q different fat d first firstParent firstChild source
  have b := selfcore_original_M_minimum_row_ALL_original_physical_coordinates state node loopless q different fat d second secondParent secondChild source
  exact Option.some.inj (a.symm.trans b)

include different fat in
theorem selfcore_original_M_ENTIRE_raw_matrix_common_frames
    (valid : (node.returnState state).AllMarksValid)
    (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
    (previous : List (List Nat × Nat))
    (common : ∀ j,j≤d+1 → first.region j=second.region j) :
    HEq (selfcoreOriginalNodeMExtractedRawMatrix state node valid loopless q singleton different fat d first firstParent firstChild previous)
      (selfcoreOriginalNodeMExtractedRawMatrix state node valid loopless q singleton different fat d second secondParent secondChild previous) := by
  have assignments := selfcore_original_M_child_ENTIRE_minimum_assignment_common_frames state node loopless q different fat d
    first second firstParent secondParent firstChild secondChild common
  unfold selfcoreOriginalNodeMExtractedRawMatrix
  apply selfcore_original_M_raw_extract_assignment_congruence
  exact assignments

end
end ReducibleFlow.Formal

