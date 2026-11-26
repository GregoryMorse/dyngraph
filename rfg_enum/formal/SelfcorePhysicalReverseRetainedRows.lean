module
public import SelfcorePhysicalReverseBranchCount

@[expose] public section

/-! Settled physical shooters are exhausted. The actual surviving row type
and its reduced assignment have EXACT next-boundary histogram, including
the empty terminal carrier, not merely a list arithmetic identity. -/
namespace ReducibleFlow.Formal
universe u v
variable {R : Type u} {D : Type u} {C : Type v}
open Classical

noncomputable def selfcorePhysicalReverseRetainedRows (rows : FiniteListing R) (d : Nat) (assignment : R → Fin (d+1)) :=
  subtypeListing rows (fun a => (assignment a).val<d)

def selfcorePhysicalReverseRetainedAssignment (d : Nat) (assignment : R → Fin (d+1))
    (a : {a : R // (assignment a).val<d}) : Fin d := ⟨(assignment a.val).val,a.property⟩

public def reverseRetainedFiberLabels (d : Nat) (assignment : R → Fin (d+1)) (i : Fin d) :
    LabelIso (TagFiber (selfcorePhysicalReverseRetainedAssignment d assignment) i) (TagFiber assignment i.castSucc) where
  forward := fun a => ⟨a.val.val,Fin.ext (congrArg (fun j : Fin d => j.val) a.property)⟩
  backward := fun a => ⟨⟨a.val,by have same := congrArg Fin.val a.property; have bound := i.isLt; change (assignment a.val).val=i.val at same; omega⟩,
    Fin.ext (congrArg (fun j : Fin (d+1) => j.val) a.property)⟩
  left_inverse := by intro a; apply Subtype.ext; apply Subtype.ext; rfl
  right_inverse := by intro a; apply Subtype.ext; rfl

theorem selfcore_physical_reverse_WHOLE_retained_carrier_histogram_exact
    (rows : FiniteListing R) (d : Nat) (assignment : R → Fin (d+1)) :
    selfcorePhysicalHistogram (selfcorePhysicalReverseRetainedRows rows d assignment) d
      (selfcorePhysicalReverseRetainedAssignment d assignment)=
      (selfcorePhysicalHistogram rows (d+1) assignment).dropLast := by
  have split : selfcorePhysicalHistogram rows (d+1) assignment=
      (finListing d).elements.map (fun i => (tagFiberListing rows assignment i.castSucc).elements.length)++
        [(tagFiberListing rows assignment (Fin.last d)).elements.length] := by
    simp only [selfcorePhysicalHistogram,finListing,List.finRange_succ_last,List.map_append,List.map_map,
      Function.comp_def,List.map_cons,List.map_nil]
  rw [split,List.dropLast_concat]
  unfold selfcorePhysicalHistogram
  apply congrArg (fun f => List.map f (finListing d).elements)
  funext i
  let labels := reverseRetainedFiberLabels d assignment i
  exact bijection_listing_length (tagFiberListing (selfcorePhysicalReverseRetainedRows rows d assignment)
    (selfcorePhysicalReverseRetainedAssignment d assignment) i) (tagFiberListing rows assignment i.castSucc)
    labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem selfcore_physical_reverse_actual_retained_next_state_histogram
    (descendants : FiniteListing D) (current : FiniteListing C) (d : Nat)
    (oldAssignment : D → Fin (d+1)) (reference : C → Fin (d+1))
    (assignment : ColorPopulationAssignment current reference) :
    selfcorePhysicalHistogram
      (selfcorePhysicalReverseRetainedRows (sumListing descendants current) d (Sum.elim oldAssignment assignment.val)) d
      (selfcorePhysicalReverseRetainedAssignment d (Sum.elim oldAssignment assignment.val))=
      List.zipWith (·+·) (selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast
        (selfcorePhysicalHistogram current (d+1) reference).dropLast := by
  rw [selfcore_physical_reverse_WHOLE_retained_carrier_histogram_exact,
    selfcore_physical_reverse_ALL_assignments_next_boundary_exact]

theorem selfcore_physical_reverse_terminal_retained_carrier_empty
    (rows : FiniteListing R) (assignment : R → Fin 1) :
    (selfcorePhysicalReverseRetainedRows rows 0 assignment).elements=[] ∧
      ∀ _a : {a : R // (assignment a).val<0},False := by
  have impossible : ∀ _a : {a : R // (assignment a).val<0},False := fun a => Nat.not_lt_zero _ a.property
  refine ⟨?_,impossible⟩
  cases found : (selfcorePhysicalReverseRetainedRows rows 0 assignment).elements with
  | nil => rfl
  | cons first rest => exact False.elim (impossible first)

end ReducibleFlow.Formal

