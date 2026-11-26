module
public import LayerRefinedProductionCanonicalShape

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem layer_refined_production_histogram_positive_iff
    (classes : LayerRefinedProductionClasses) (output : Nat × Bool) :
    0 < layerRefinedProductionClassHistogram classes output ↔
      ∃ entry, entry ∈ classes ∧ entry.fst = output ∧ 0 < entry.snd := by
  induction classes with
  | nil => simp [layerRefinedProductionClassHistogram]
  | cons head tail ih =>
    change (0 < (if head.fst = output then head.snd else 0) +
      layerRefinedProductionClassHistogram tail output) ↔ _
    constructor
    · intro positive
      by_cases same : head.fst = output
      · by_cases nonzero : 0 < head.snd
        · exact ⟨head, List.mem_cons_self, same, nonzero⟩
        · have zero : head.snd = 0 := by omega
          rw [if_pos same, zero, Nat.zero_add] at positive
          obtain ⟨entry, member, tag, mass⟩ := ih.mp positive
          exact ⟨entry, List.mem_cons.mpr (Or.inr member), tag, mass⟩
      · rw [if_neg same, Nat.zero_add] at positive
        obtain ⟨entry, member, tag, mass⟩ := ih.mp positive
        exact ⟨entry, List.mem_cons.mpr (Or.inr member), tag, mass⟩
    · rintro ⟨entry, member, tag, mass⟩
      rcases List.mem_cons.mp member with equal | inside
      · subst entry
        rw [if_pos tag]
        omega
      · have positive := ih.mpr ⟨entry, inside, tag, mass⟩
        omega

def LayerRefinedProductionClassReturnSupport (classes : LayerRefinedProductionClasses)
    (returnStatus : Nat) : Prop :=
  ∀ entry, entry ∈ classes → 0 < entry.snd → entry.fst.snd = true → returnStatus = 2

theorem layer_refined_production_canonical_entry_count (cap : Nat)
    (classes : LayerRefinedProductionClasses) (entry : (Nat × Bool) × Nat)
    (member : entry ∈ layerRefinedProductionCanonicalClasses cap classes) :
    entry.snd = layerRefinedProductionClassHistogram classes entry.fst := by
  have original := (List.mem_filter.mp member).1
  obtain ⟨tag, _, equal⟩ := List.mem_map.mp original
  subst entry
  rfl

theorem layer_refined_production_canonical_return_support (cap : Nat)
    (classes : LayerRefinedProductionClasses) (returnStatus : Nat)
    (support : LayerRefinedProductionClassReturnSupport classes returnStatus) :
    LayerRefinedProductionClassReturnSupport (layerRefinedProductionCanonicalClasses cap classes) returnStatus := by
  intro entry member positive shot
  have count := layer_refined_production_canonical_entry_count cap classes entry member
  rw [count] at positive
  obtain ⟨original, inside, same, mass⟩ :=
    (layer_refined_production_histogram_positive_iff classes entry.fst).mp positive
  have originalShot := (congrArg Prod.snd same).trans shot
  exact support original inside mass originalShot

theorem layer_refined_production_canonicalize_return_support
    (classes : LayerRefinedProductionClasses) (returnStatus : Nat)
    (support : LayerRefinedProductionClassReturnSupport classes returnStatus) :
    LayerRefinedProductionClassReturnSupport (layerRefinedProductionCanonicalizeClasses classes) returnStatus :=
  layer_refined_production_canonical_return_support _ classes returnStatus support

theorem layer_refined_production_class_shots_bound (classes : LayerRefinedProductionClasses) :
    layerRefinedProductionClassShots classes ≤ layerRefinedProductionClassTotal classes := by
  apply sum_map_weight_le
  intro entry _
  cases entry.fst.snd <;> simp [bitValue]

theorem layer_refined_production_class_shots_zero_unplaced
    (classes : LayerRefinedProductionClasses) (returnStatus : Nat)
    (support : LayerRefinedProductionClassReturnSupport classes returnStatus)
    (notPlaced : returnStatus ≠ 2) :
    layerRefinedProductionClassShots classes = 0 := by
  have terms : ∀ entry, entry ∈ classes → bitValue entry.fst.snd * entry.snd = 0 := by
    intro entry member
    cases shot : entry.fst.snd with
    | false => simp [bitValue]
    | true =>
      have zero : entry.snd = 0 := by
        by_cases positive : 0 < entry.snd
        · exact False.elim (notPlaced (support entry member positive shot))
        · omega
      simp [zero]
  exact (congrArg List.sum (List.map_congr_left terms)).trans (sum_map_zero_weights classes)

end ReducibleFlow.Formal

