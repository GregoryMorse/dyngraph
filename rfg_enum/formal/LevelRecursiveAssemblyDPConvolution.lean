module
public import LevelRecursiveAssemblyWeightedPlainLoop

@[expose] public section

/-! The whole original convolution uses genuine forced-exit/orbit/memo
assembly DP and numeric own loops. Recursive graph coefficients remain counts. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
open Classical

noncomputable def levelRecursiveAssemblyDPCoefficientConvolutionWeight (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      let freeCount := levelRecursiveAllocationFreeCount listing colors allocation.val
      let returnPresent := (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome
      ((levelAssemblyFinitePlainKeyListing c freeCount).elements.map (fun key =>
        levelSlotRecursiveAssemblyCoefficient signatures freeCount returnPresent (levelAssemblyFinitePlainKeyValue key) *
        ((levelSlotRecursiveKeyWordListing signatures).elements.map (fun word =>
          levelSlotNumericCoefficientProduct signatures word *
            levelSlotRecursiveOwnCount signatures (levelAssemblyFinitePlainKeyValue key) word target)).sum)).sum

theorem level_recursive_slot_own_assembly_dp_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveSlotOwnCoefficientConvolutionWeight listing colors signatures target =
      levelRecursiveAssemblyDPCoefficientConvolutionWeight listing colors signatures target := by
  unfold levelRecursiveSlotOwnCoefficientConvolutionWeight levelRecursiveAssemblyDPCoefficientConvolutionWeight
  cases choices : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil => rfl
  | cons allocation rest =>
      let partition := (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      let freeCount := levelRecursiveAllocationFreeCount listing colors allocation.val
      let returned := levelRecursiveAllocationAssemblyReturn listing colors allocation.val
      let words := levelSlotRecursiveKeyWordListing signatures
      let value := fun key : Nat × Nat × Bool => (words.elements.map (fun word =>
        levelSlotNumericCoefficientProduct signatures word * levelSlotRecursiveOwnCount signatures key word target)).sum
      let source := levelPartialRecursiveAssemblyListing listing partition (fun vertex => marks vertex ∨ children vertex) ret
      let targetFamily := levelForcedExitAssemblyListing (finListing c) (finListing freeCount)
        (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
        returned (fun i => (signatures i).absorbed = true)
      let labels := levelRecursiveSignatureAssemblyLabels listing colors signatures allocation
      let sourceWeight := fun assembly : LevelPartialRecursiveAssembly partition (fun vertex => marks vertex ∨ children vertex) ret =>
        2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
          levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
            assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0) *
        value (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret))
      let targetWeight := fun assembly : LevelForcedExitAssembly (Fin c) (Fin freeCount)
          (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
          returned (fun i => (signatures i).absorbed = true) =>
        levelPlainTerminalWeight (finListing freeCount) assembly.val.val returned *
          value (levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val.val returned)
      have preserved : ∀ assembly, sourceWeight assembly = targetWeight (labels.forward assembly) := by
        intro assembly
        dsimp only [sourceWeight, targetWeight]
        rw [level_recursive_signature_assembly_plain_key listing colors signatures allocation assembly,
          level_recursive_signature_assembly_terminal_weight listing colors signatures allocation assembly]
      have transported := weighted_sum_relabel source targetFamily labels sourceWeight targetWeight preserved
      have grouped := level_slot_recursive_assembly_weighted_plain_loop signatures returned value
      apply Eq.trans _ (transported.trans grouped)
      apply congrArg List.sum
      apply List.map_congr_left
      intro assembly _
      have same :
          words.elements.map (fun word => levelSlotNumericCoefficientProduct signatures word *
            (levelSlotRecursiveOwnCount signatures
              (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
                assembly.val (levelPartialAssemblyReturn partition ret)) word target *
              2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
                levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
                  assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0))) =
          words.elements.map (fun word =>
            2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
              levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
                assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0) *
            (levelSlotNumericCoefficientProduct signatures word * levelSlotRecursiveOwnCount signatures
              (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
                assembly.val (levelPartialAssemblyReturn partition ret)) word target)) := by
        apply List.map_congr_left
        intro word _
        simp only [Nat.mul_assoc, Nat.mul_comm]
      exact (congrArg List.sum same).trans (sum_map_mul_left words.elements _ _)

theorem level_recursive_signature_assembly_dp_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) {childBudget : Nat}
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) childBudget) :
    levelRecursiveSignatureArithmeticWeight listing colors signatures
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
      levelRecursiveAssemblyDPCoefficientConvolutionWeight listing colors signatures target :=
  (level_recursive_signature_slot_own_convolution listing colors signatures target).trans
    (level_recursive_slot_own_assembly_dp_convolution listing colors signatures target)

end ReducibleFlow.Formal

