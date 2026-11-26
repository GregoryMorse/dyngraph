module
public import LevelRecursiveAssemblyNumericLabels
public import LayerPlainProductionGeneratedOrbitQuery

@[expose] public section

/-! Complete forced-exit mask grouping of the original assembly weight.
The coefficient remains a mathematical family sum in this module. -/
namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

def levelAssemblyExitWord [DecidableEq C] (data : LevelAssemblyData C F) : C → Bool :=
  fun c => decide (data.focus c = none)

def levelForcedExitMaskCheck (cones : FiniteListing C) (forced up : C → Bool) : Bool :=
  cones.elements.all (fun c => decide (forced c = true → up c = true))

theorem level_forced_exit_mask_check (cones : FiniteListing C) (forced up : C → Bool) :
    levelForcedExitMaskCheck cones forced up = true ↔ ∀ c, forced c = true → up c = true := by
  unfold levelForcedExitMaskCheck
  rw [level_finite_listing_boolean_all]
  simp only [decide_eq_true_eq]

theorem level_assembly_exit_word_iff [DecidableEq C] (data : LevelAssemblyData C F) (up : C → Bool) :
    levelAssemblyExitWord data = up ↔ (fun c => data.focus c = none) = (fun c => up c = true) := by
  constructor
  · intro same
    funext c
    apply propext
    have atPoint := congrFun same c
    rw [← atPoint]
    simp only [levelAssemblyExitWord, decide_eq_true_eq]
  · intro same
    funext c
    apply Bool.eq_iff_iff.mpr
    simp only [levelAssemblyExitWord, decide_eq_true_eq]
    exact Iff.of_eq (congrFun same c)

open Classical

noncomputable def levelForcedExitAssemblyPlainCoefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed forced : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) : Nat :=
  ((levelForcedExitAssemblyListing cones frees (fun c => allowed c = true) ret (fun c => forced c = true)).elements.map
    (fun assembly => if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelPlainTerminalWeight frees assembly.val.val ret else 0)).sum

theorem level_forced_exit_assembly_plain_coefficient_cast (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed forced : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    (levelForcedExitAssemblyPlainCoefficient cones frees allowed forced ret key : Int) =
    ((levelForcedExitAssemblyListing cones frees (fun c => allowed c = true) ret (fun c => forced c = true)).elements.map
      (fun assembly => levelPlainDataWeight cones frees ret key assembly.val.val)).sum := by
  unfold levelForcedExitAssemblyPlainCoefficient
  rw [← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  unfold levelPlainDataWeight
  by_cases selected : levelAssemblyPlainKey cones frees assembly.val.val ret = key
  · rw [ite_eq_left selected, ite_eq_left selected]
  · rw [ite_eq_right selected, ite_eq_right selected]
    rfl

theorem level_forced_exit_assembly_plain_mask_sum [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed forced : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    (((computablePiListing cones (fun _ => boolListing) (fun _ => false)).elements.map (fun up =>
      if levelForcedExitMaskCheck cones forced up = true then
        levelAssemblyExitMaskedTable cones frees (fun c => allowed c = true) ret (fun c => up c = true)
          (levelPlainDataWeight cones frees ret key) else 0)).sum : Int) =
      levelForcedExitAssemblyPlainCoefficient cones frees allowed forced ret key := by
  let population := levelAssemblyListing cones frees (fun c => allowed c = true) ret
  let tags := computablePiListing cones (fun _ => boolListing) (fun _ => false)
  let tag := fun assembly : LevelAssembly C F (fun c => allowed c = true) ret => levelAssemblyExitWord assembly.val
  let weight := fun assembly : LevelAssembly C F (fun c => allowed c = true) ret =>
    levelPlainDataWeight cones frees ret key assembly.val
  let value := fun up : C → Bool => if levelForcedExitMaskCheck cones forced up = true then (1 : Int) else 0
  have grouped := weighted_tag_grouping_integer population.elements tags tag weight value
  have left :
      (population.elements.map (fun assembly => weight assembly * value (tag assembly))).sum =
      (levelForcedExitAssemblyPlainCoefficient cones frees allowed forced ret key : Int) := by
    have selected := weighted_subtype_sum_integer population
      (fun assembly => ∀ c, forced c = true → assembly.val.focus c = none) weight
    have each : ∀ assembly : LevelAssembly C F (fun c => allowed c = true) ret,
        weight assembly * value (tag assembly) =
        if (∀ c, forced c = true → assembly.val.focus c = none) then weight assembly else 0 := by
      intro assembly
      have mask : levelForcedExitMaskCheck cones forced (tag assembly) = true ↔
          ∀ c, forced c = true → assembly.val.focus c = none := by
        rw [level_forced_exit_mask_check]
        simp only [tag, levelAssemblyExitWord, decide_eq_true_eq]
      by_cases accepted : ∀ c, forced c = true → assembly.val.focus c = none
      · simp only [value, ite_eq_left (mask.mpr accepted), ite_eq_left accepted, Int.mul_one]
      · have rejected : ¬ levelForcedExitMaskCheck cones forced (tag assembly) = true := fun hit => accepted (mask.mp hit)
        simp only [value, ite_eq_right rejected, ite_eq_right accepted, Int.mul_zero]
    exact (congrArg List.sum (List.map_congr_left (fun assembly _ => each assembly))).trans
      (selected.symm.trans (level_forced_exit_assembly_plain_coefficient_cast cones frees allowed forced ret key).symm)
  have right :
      (tags.elements.map (fun up => (population.elements.map (fun assembly =>
        if tag assembly = up then weight assembly else 0)).sum * value up)).sum =
      (tags.elements.map (fun up => if levelForcedExitMaskCheck cones forced up = true then
        levelAssemblyExitMaskedTable cones frees (fun c => allowed c = true) ret (fun c => up c = true)
          (levelPlainDataWeight cones frees ret key) else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro up _
    have table : (population.elements.map (fun assembly => if tag assembly = up then weight assembly else 0)).sum =
        levelAssemblyExitMaskedTable cones frees (fun c => allowed c = true) ret (fun c => up c = true)
          (levelPlainDataWeight cones frees ret key) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro assembly _
      have same := level_assembly_exit_word_iff assembly.val up
      by_cases accepted : tag assembly = up
      · rw [ite_eq_left accepted, ite_eq_left (same.mp accepted)]
      · have rejected : ¬ (fun c => assembly.val.focus c = none) = (fun c => up c = true) := fun hit => accepted (same.mpr hit)
        rw [ite_eq_right accepted, ite_eq_right rejected]
    rw [table]
    by_cases accepted : levelForcedExitMaskCheck cones forced up = true
    · simp only [value, ite_eq_left accepted, Int.mul_one]
    · simp only [value, ite_eq_right accepted, Int.mul_zero]
  exact right.symm.trans (grouped.symm.trans left)

end ReducibleFlow.Formal

