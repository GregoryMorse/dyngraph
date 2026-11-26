module
public import LevelAssemblyAllPlainWeightTransport
public import NativeTagFiberLabels

@[expose] public section

/-! Both full original recursive assembly/numeric forced-exit family
maps. Native root flags come from the original complete allocation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

def levelPartialRecursiveForcedAssemblyLabels (partition : LevelPartialPartition V h) (seeds : V → Prop) (ret : Option V) :
    LabelIso (LevelPartialRecursiveAssembly partition seeds ret)
      (LevelForcedExitAssembly (LevelPartialRoot partition) (LevelPartialFree partition)
        (fun root => seeds root.val) (levelPartialAssemblyReturn partition ret)
        (fun root => (levelPartialContentReturn partition ret root).isSome = true)) where
  forward := fun assembly => ⟨⟨assembly.val, assembly.property.1⟩,
    (level_partial_recursive_absorbed_constraint partition ret assembly.val).mp assembly.property.2⟩
  backward := fun assembly => ⟨assembly.val.val, assembly.val.property,
    (level_partial_recursive_absorbed_constraint partition ret assembly.val.val).mpr assembly.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

open Classical

noncomputable def levelRecursiveAllocationFreeCount (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (allocation : LevelColoredSlotArray h marks children ret c) : Nat :=
  (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition).elements.length

noncomputable def levelRecursiveAllocationFreeLabels (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (allocation : LevelColoredSlotArray h marks children ret c) :
    LabelIso (LevelPartialFree (levelRecursiveAllocationIndexed colors allocation).val.partition)
      (Fin (levelRecursiveAllocationFreeCount listing colors allocation)) :=
  nativeListingLabels (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation).val.partition)

noncomputable def levelRecursiveAllocationAssemblyReturn (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (allocation : LevelColoredSlotArray h marks children ret c) :
    Option (Fin (levelRecursiveAllocationFreeCount listing colors allocation)) :=
  (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation).val.partition ret).map
    (levelRecursiveAllocationFreeLabels listing colors allocation).forward

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

noncomputable def levelRecursiveSignatureAssemblyLabels :
    LabelIso (LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelForcedExitAssembly (Fin c) (Fin (levelRecursiveAllocationFreeCount listing colors allocation.val))
        (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
        (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) (fun i => (signatures i).absorbed = true)) := by
  let roots := levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val
  have allowed : ∀ root,
      (levelSlotRootMarkFlag (signatures (roots.backward root)).rootColor ||
        levelSlotRootChildFlag (signatures (roots.backward root)).rootColor) = true ↔
      marks root.val ∨ children root.val := by
    intro root
    have flag := level_recursive_signature_exit_flag listing colors signatures allocation (roots.backward root)
    change decide (marks (roots.forward (roots.backward root)).val ∨ children (roots.forward (roots.backward root)).val) = _ at flag
    rw [roots.right_inverse] at flag
    rw [← flag]
    simp only [decide_eq_true_eq]
  have forced : ∀ root, (signatures (roots.backward root)).absorbed = true ↔
      (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret root).isSome = true := by
    intro root
    have flag := level_recursive_signature_return_flag listing colors signatures allocation (roots.backward root)
    change (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret
      (roots.forward (roots.backward root))).isSome = _ at flag
    rw [roots.right_inverse] at flag
    rw [← flag]
  exact (levelPartialRecursiveForcedAssemblyLabels (levelRecursiveAllocationIndexed colors allocation.val).val.partition
    (fun vertex => marks vertex ∨ children vertex) ret).trans
    (levelForcedExitAssemblyLabels roots.symm (levelRecursiveAllocationFreeLabels listing colors allocation.val)
      (fun root => marks root.val ∨ children root.val)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor) = true)
      (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret)
      (fun root => (levelPartialContentReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret root).isSome = true)
      (fun i => (signatures i).absorbed = true) allowed forced)

theorem level_recursive_signature_assembly_plain_key
    (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (fun vertex => marks vertex ∨ children vertex) ret) :
    levelAssemblyPlainKey (finListing c) (finListing (levelRecursiveAllocationFreeCount listing colors allocation.val))
      ((levelRecursiveSignatureAssemblyLabels listing colors signatures allocation).forward assembly).val.val
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) =
    levelAssemblyPlainKey
      (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
      (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
      assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret) :=
  level_all_transport_plain_key _ _ _ _
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val).symm
    (levelRecursiveAllocationFreeLabels listing colors allocation.val) assembly.val _

theorem level_recursive_signature_assembly_terminal_weight
    (assembly : LevelPartialRecursiveAssembly (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (fun vertex => marks vertex ∨ children vertex) ret) :
    levelPlainTerminalWeight (finListing (levelRecursiveAllocationFreeCount listing colors allocation.val))
      ((levelRecursiveSignatureAssemblyLabels listing colors signatures allocation).forward assembly).val.val
      (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) =
    2 ^ selectionSize
      (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition).elements (fun free =>
        levelNonReturnDegree
          (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
          (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
          assembly.val (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret) free ≠ 0) := by
  have transported := level_all_transport_plain_terminal_weight
    (levelPartialRootListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition) (finListing c)
    (levelPartialFreeListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition)
    (finListing (levelRecursiveAllocationFreeCount listing colors allocation.val))
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val).symm
    (levelRecursiveAllocationFreeLabels listing colors allocation.val) assembly.val
    (levelPartialAssemblyReturn (levelRecursiveAllocationIndexed colors allocation.val).val.partition ret)
  exact transported.trans (level_plain_terminal_degree_weight _ _ assembly.val _)

end ReducibleFlow.Formal

