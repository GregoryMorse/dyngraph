module
public import LevelAssemblyFinitePlainKeys

@[expose] public section

/-! Group the complete independent assembly family by the complete
native plain-key loop, substituting the actual forced-exit/orbit/memo DP. -/
namespace ReducibleFlow.Formal

open Classical

theorem level_slot_recursive_assembly_weighted_plain_loop {c freeCount : Nat}
    (signatures : Fin c → LevelSlotSignature) (ret : Option (Fin freeCount)) (value : (Nat × Nat × Bool) → Nat) :
    ((levelForcedExitAssemblyListing (finListing c) (finListing freeCount)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
      ret (fun i => (signatures i).absorbed = true)).elements.map (fun assembly =>
        levelPlainTerminalWeight (finListing freeCount) assembly.val.val ret *
          value (levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val.val ret))).sum =
    ((levelAssemblyFinitePlainKeyListing c freeCount).elements.map (fun key =>
      levelSlotRecursiveAssemblyCoefficient signatures freeCount ret.isSome (levelAssemblyFinitePlainKeyValue key) *
        value (levelAssemblyFinitePlainKeyValue key))).sum := by
  let population := levelForcedExitAssemblyListing (finListing c) (finListing freeCount)
    (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
    ret (fun i => (signatures i).absorbed = true)
  let tag := fun assembly : LevelForcedExitAssembly (Fin c) (Fin freeCount)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
      ret (fun i => (signatures i).absorbed = true) => levelAssemblyFinitePlainKeyOfData assembly.val.val ret
  let weight := fun assembly : LevelForcedExitAssembly (Fin c) (Fin freeCount)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
      ret (fun i => (signatures i).absorbed = true) => levelPlainTerminalWeight (finListing freeCount) assembly.val.val ret
  have grouped := weighted_tag_grouping_nat population.elements (levelAssemblyFinitePlainKeyListing c freeCount)
    tag weight (fun key => value (levelAssemblyFinitePlainKeyValue key))
  have coefficients (key : LevelAssemblyFinitePlainKey c freeCount) :
      (population.elements.map (fun assembly => if tag assembly = key then weight assembly else 0)).sum =
      levelSlotRecursiveAssemblyCoefficient signatures freeCount ret.isSome (levelAssemblyFinitePlainKeyValue key) := by
    apply Eq.trans _ (level_slot_recursive_assembly_coefficient signatures ret (levelAssemblyFinitePlainKeyValue key)).symm
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    have same := level_assembly_finite_plain_key_eq_iff assembly.val.val ret key
    by_cases selected : tag assembly = key
    · rw [ite_eq_left selected, ite_eq_left (same.mp selected)]
    · have rejected : ¬ levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val.val ret =
          levelAssemblyFinitePlainKeyValue key := fun hit => selected (same.mpr hit)
      rw [ite_eq_right selected, ite_eq_right rejected]
  have original :
      (population.elements.map (fun assembly => weight assembly * value (levelAssemblyFinitePlainKeyValue (tag assembly)))).sum =
      (population.elements.map (fun assembly => weight assembly *
        value (levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val.val ret))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    rw [show levelAssemblyFinitePlainKeyValue (tag assembly) =
      levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val.val ret from
      level_assembly_finite_plain_key_value_of_data assembly.val.val ret]
  apply original.symm.trans
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [coefficients]

end ReducibleFlow.Formal

