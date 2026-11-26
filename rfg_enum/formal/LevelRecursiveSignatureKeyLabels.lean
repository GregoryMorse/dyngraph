module
public import LevelFiniteRefinedKeyResizeLabels

@[expose] public section

/-! Actual recursive keys and original numeric signature keys have BOTH
inverse maps. Original entry/child/full-q getters and root flags are preserved. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

noncomputable def levelRecursiveSignatureKeyLabels (i : Fin c) :
    LabelIso (LevelPartialRecursiveFiniteKey listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      children (levelRecursiveAllocationRoot colors allocation.val i)) (LevelSlotRecursiveKey (signatures i)) :=
  levelFiniteRefinedKeyResizeLabels
    (congrArg (fun size => size - 1) (level_recursive_signature_fiber_size listing colors signatures allocation i))
    (level_recursive_signature_actual_child_budget listing colors signatures allocation i)

theorem level_recursive_signature_key_entry (i : Fin c)
    (key : LevelPartialRecursiveFiniteKey listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      children (levelRecursiveAllocationRoot colors allocation.val i)) :
    levelFiniteRefinedEntry ((levelRecursiveSignatureKeyLabels listing colors signatures allocation i).forward key) =
      levelFiniteRefinedEntry key :=
  level_finite_refined_key_resize_entry _ _ key

theorem level_recursive_signature_key_histogram (i : Fin c)
    (key : LevelPartialRecursiveFiniteKey listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      children (levelRecursiveAllocationRoot colors allocation.val i)) (tag : Nat × Bool) :
    levelFiniteRefinedHistogram ((levelRecursiveSignatureKeyLabels listing colors signatures allocation i).forward key) tag =
      levelFiniteRefinedHistogram key tag :=
  level_finite_refined_key_resize_histogram _ _ key tag

theorem level_recursive_signature_key_return (i : Fin c)
    (key : LevelPartialRecursiveFiniteKey listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      children (levelRecursiveAllocationRoot colors allocation.val i)) :
    levelFiniteRefinedReturn ((levelRecursiveSignatureKeyLabels listing colors signatures allocation i).forward key) =
      levelFiniteRefinedReturn key :=
  level_finite_refined_key_resize_return _ _ key

open Classical

theorem level_recursive_signature_mark_flag (i : Fin c) :
    decide (marks (levelRecursiveAllocationRoot colors allocation.val i).val) = levelSlotRootMarkFlag (signatures i).rootColor := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, level_slot_root_mark_flag]
  exact level_recursive_signature_root_mark listing colors signatures allocation i

theorem level_recursive_signature_child_flag (i : Fin c) :
    decide (children (levelRecursiveAllocationRoot colors allocation.val i).val) = levelSlotRootChildFlag (signatures i).rootColor := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, level_slot_root_child_flag]
  exact level_recursive_signature_root_child listing colors signatures allocation i

theorem level_recursive_signature_exit_flag (i : Fin c) :
    decide (marks (levelRecursiveAllocationRoot colors allocation.val i).val ∨
      children (levelRecursiveAllocationRoot colors allocation.val i).val) =
      (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, level_slot_root_mark_flag, level_slot_root_child_flag]
  exact or_congr (level_recursive_signature_root_mark listing colors signatures allocation i)
    (level_recursive_signature_root_child listing colors signatures allocation i)

end ReducibleFlow.Formal

