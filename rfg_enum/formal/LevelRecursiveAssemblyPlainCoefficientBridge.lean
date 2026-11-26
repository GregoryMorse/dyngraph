module
public import LevelForcedExitAssemblyPlainOrbit

@[expose] public section

/-! The exact original independent recursive assembly coefficient is
the genuine executable numeric forced-exit/orbit/memo DP coefficient. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
open Classical

noncomputable def levelPartialRecursiveAssemblyPlainCoefficient (listing : FiniteListing V)
    (partition : LevelPartialPartition V h) (seeds : V → Prop) (ret : Option V) (key : Nat × Nat × Bool) : Nat :=
  ((levelPartialRecursiveAssemblyListing listing partition seeds ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        assembly.val (levelPartialAssemblyReturn partition ret) = key then
      2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
        levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0)
    else 0)).sum

theorem level_recursive_signature_assembly_plain_coefficient (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures) (key : Nat × Nat × Bool) :
    levelPartialRecursiveAssemblyPlainCoefficient listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (fun vertex => marks vertex ∨ children vertex) ret key =
    levelSlotRecursiveAssemblyCoefficient signatures (levelRecursiveAllocationFreeCount listing colors allocation.val)
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome key := by
  let partition := (levelRecursiveAllocationIndexed colors allocation.val).val.partition
  let labels := levelRecursiveSignatureAssemblyLabels listing colors signatures allocation
  let source := levelPartialRecursiveAssemblyListing listing partition (fun vertex => marks vertex ∨ children vertex) ret
  let target := levelForcedExitAssemblyListing (finListing c) (finListing (levelRecursiveAllocationFreeCount listing colors allocation.val))
    (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
    (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) (fun i => (signatures i).absorbed = true)
  let sourceWeight := fun assembly : LevelPartialRecursiveAssembly partition (fun vertex => marks vertex ∨ children vertex) ret =>
    if levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        assembly.val (levelPartialAssemblyReturn partition ret) = key then
      2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
        levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0) else 0
  let targetWeight := fun assembly : LevelForcedExitAssembly (Fin c)
      (Fin (levelRecursiveAllocationFreeCount listing colors allocation.val))
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) (fun i => (signatures i).absorbed = true) =>
    if levelAssemblyPlainKey (finListing c) (finListing (levelRecursiveAllocationFreeCount listing colors allocation.val))
        assembly.val.val (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) = key then
      levelPlainTerminalWeight (finListing (levelRecursiveAllocationFreeCount listing colors allocation.val))
        assembly.val.val (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) else 0
  have preserved : ∀ assembly, sourceWeight assembly = targetWeight (labels.forward assembly) := by
    intro assembly
    dsimp only [sourceWeight, targetWeight]
    rw [level_recursive_signature_assembly_plain_key listing colors signatures allocation assembly,
      level_recursive_signature_assembly_terminal_weight listing colors signatures allocation assembly]
  have transported := weighted_sum_relabel source target labels sourceWeight targetWeight preserved
  exact transported.trans
    (level_slot_recursive_assembly_coefficient signatures (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) key).symm

theorem level_recursive_allocation_assembly_return_flag (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (allocation : LevelColoredSlotArray h marks children ret c) :
    (levelRecursiveAllocationAssemblyReturn listing colors allocation).isSome =
      (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret).isSome := by
  unfold levelRecursiveAllocationAssemblyReturn
  cases levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret <;> rfl

end ReducibleFlow.Formal

