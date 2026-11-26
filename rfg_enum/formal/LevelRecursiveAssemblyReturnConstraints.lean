module
public import LevelRefinedSourceSlotOwnConvolution

@[expose] public section

/-! The original physical-return constraint is exactly the complete
numeric forced-exit condition. No assembly or recursive fiber is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_partial_recursive_absorbed_constraint (partition : LevelPartialPartition V h) (ret : Option V)
    (data : LevelAssemblyData (LevelPartialRoot partition) (LevelPartialFree partition)) :
    (∀ r, ret = some r → ∀ root : LevelPartialRoot partition,
      partition.owner r = some root.val → data.focus root = none) ↔
    (∀ root : LevelPartialRoot partition,
      (levelPartialContentReturn partition ret root).isSome = true → data.focus root = none) := by
  constructor
  · intro forced root present
    cases localReturn : levelPartialContentReturn partition ret root with
    | none => simp [localReturn] at present
    | some vertex =>
        exact forced vertex.val ((level_partial_content_return_some_iff partition ret root vertex).mp localReturn)
          root vertex.property
  · intro forced r returned root owned
    let vertex : LevelPartialFiber partition root := ⟨r, owned⟩
    have localReturn := (level_partial_content_return_some_iff partition ret root vertex).mpr returned
    apply forced root
    rw [localReturn]
    rfl

theorem level_recursive_signature_absorbed_constraint (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (data : LevelAssemblyData (LevelPartialRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
      (LevelPartialFree (levelRecursiveAllocationIndexed colors allocation.val).val.partition)) :
    (∀ r, ret = some r → ∀ root : LevelPartialRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition,
      (levelRecursiveAllocationIndexed colors allocation.val).val.partition.owner r = some root.val → data.focus root = none) ↔
    (∀ i : Fin c, (signatures i).absorbed = true → data.focus (levelRecursiveAllocationRoot colors allocation.val i) = none) := by
  rw [level_partial_recursive_absorbed_constraint]
  let labels := levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val
  constructor
  · intro forced i absorbed
    exact forced _ ((level_recursive_signature_return_flag listing colors signatures allocation i).trans absorbed)
  · intro forced root present
    have originalPresent :
        (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret
          (labels.forward (labels.backward root))).isSome = true := by
      rw [labels.right_inverse]
      exact present
    have absorbed := (level_recursive_signature_return_flag listing colors signatures allocation (labels.backward root)).symm.trans
      originalPresent
    have focused := forced (labels.backward root) absorbed
    change data.focus (labels.forward (labels.backward root)) = none at focused
    simpa only [labels.right_inverse] using focused

end ReducibleFlow.Formal

