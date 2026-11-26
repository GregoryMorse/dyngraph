module
public import LevelRecursiveArithmeticSelection

@[expose] public section

/-! The literal original graph-key filter factors into its proved
arithmetic own-bit condition and ALL independent free escape choices. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

abbrev LevelPartialRecursiveArithmeticOwnBits (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :=
  {own : LevelPartialRecursiveOwnBits partition seeds ret contents //
    levelPartialRecursiveArithmeticSelection listing partition seeds children ret assembly contents own.val entryKey childHistogram returnIn}

noncomputable def levelPartialRecursiveArithmeticOwnBitsListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    FiniteListing (LevelPartialRecursiveArithmeticOwnBits listing partition seeds children ret assembly contents entryKey childHistogram returnIn) :=
  subtypeListing (levelPartialRecursiveOwnBitsListing listing partition seeds ret contents) _

def levelPartialRecursiveArithmeticBitsLabels (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (childIsSeed : ∀ vertex, children vertex → seeds vertex)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    LabelIso (LevelPartialRecursiveSelectedBits listing partition seeds ret
      (levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn) assembly contents)
      (LevelPartialRecursiveArithmeticOwnBits listing partition seeds children ret assembly contents entryKey childHistogram returnIn ×
        LevelFreeEscapeBits (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret)) where
  forward := fun bits => (⟨bits.val.1,
    (level_recursive_component_arithmetic_query listing partition seeds children ret nonroot proper covered childIsSeed
      ⟨assembly, contents, bits.val⟩ entryKey childHistogram returnIn).mp bits.property⟩, bits.val.2)
  backward := fun pair => ⟨(pair.1.val, pair.2),
    (level_recursive_component_arithmetic_query listing partition seeds children ret nonroot proper covered childIsSeed
      ⟨assembly, contents, pair.1.val, pair.2⟩ entryKey childHistogram returnIn).mpr pair.1.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Prod.ext (Subtype.ext rfl) rfl

theorem level_partial_recursive_free_escape_factor (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (childIsSeed : ∀ vertex, children vertex → seeds vertex)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨levelPartialRecursiveSelectedBitsListing listing partition seeds ret
      (levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn) assembly contents⟩ =
    finiteCardinality ⟨levelPartialRecursiveArithmeticOwnBitsListing listing partition seeds children ret assembly contents
      entryKey childHistogram returnIn⟩ *
      2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
        levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0) := by
  let own := levelPartialRecursiveArithmeticOwnBitsListing listing partition seeds children ret assembly contents entryKey childHistogram returnIn
  let free := levelFreeEscapeBitsListing (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
    assembly.val (levelPartialAssemblyReturn partition ret)
  let labels := levelPartialRecursiveArithmeticBitsLabels listing partition seeds children ret nonroot proper covered childIsSeed
    assembly contents entryKey childHistogram returnIn
  rw [cardinality_bijection _ ⟨productListing own free⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse]
  rw [cardinality_product ⟨own⟩ ⟨free⟩ ⟨productListing own free⟩, level_free_escape_bits_count]

end ReducibleFlow.Formal

