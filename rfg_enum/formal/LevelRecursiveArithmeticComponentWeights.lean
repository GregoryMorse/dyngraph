module
public import LevelRecursiveNumericOwnCoefficients

@[expose] public section

/-! Actual selected escape counts are numeric coefficient constraints
times the original assembly's proved free-escape power of two. This still
uses mathematical coefficient cardinalities, not an assumed native DP. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
open Classical

noncomputable def levelPartialRecursiveArithmeticWeight (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) : Nat :=
  finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing (levelPartialRootListing listing partition)
    (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
    (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents)
    (levelPartialRecursiveChildCoefficient listing partition seeds children ret contents)
    (levelPartialRecursiveReturnCoefficient listing partition seeds ret contents) entryKey childHistogram returnIn⟩ *
    2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
      levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0)

theorem level_partial_recursive_selected_bits_numeric (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (childIsSeed : ∀ vertex, children vertex → seeds vertex)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨levelPartialRecursiveSelectedBitsListing listing partition seeds ret
      (levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn) assembly contents⟩ =
    levelPartialRecursiveArithmeticWeight listing partition seeds children ret assembly contents entryKey childHistogram returnIn := by
  rw [level_partial_recursive_free_escape_factor listing partition seeds children ret nonroot proper covered childIsSeed
    assembly contents entryKey childHistogram returnIn,
    level_partial_recursive_numeric_own_count listing partition seeds children ret assembly contents entryKey childHistogram returnIn]
  rfl

noncomputable def levelRecursiveSignatureArithmeticWeight (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      let partition := ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition
      ((levelPartialRecursiveAssemblyListing listing partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun assembly =>
        ((levelPartialRecursiveContentsListing listing partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun contents =>
          levelPartialRecursiveArithmeticWeight listing partition (fun vertex => marks vertex ∨ children vertex) children ret
            assembly contents entryKey childHistogram returnIn)).sum)).sum

theorem level_recursive_signature_arithmetic_weight (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    levelRecursiveSignatureAssemblyContentWeight listing colors signatures entryKey childHistogram returnIn =
      levelRecursiveSignatureArithmeticWeight listing colors signatures entryKey childHistogram returnIn := by
  unfold levelRecursiveSignatureAssemblyContentWeight levelRecursiveSignatureArithmeticWeight
  cases choices : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil => rfl
  | cons allocation rest =>
      let indexed := (levelCompleteIndexedAllocationLabels colors).backward allocation.val
      have each (assembly : LevelPartialRecursiveAssembly indexed.val.partition (fun vertex => marks vertex ∨ children vertex) ret)
          (contents : LevelPartialRecursiveContents indexed.val.partition (fun vertex => marks vertex ∨ children vertex) ret) :
          finiteCardinality ⟨levelPartialRecursiveSelectedBitsListing listing indexed.val.partition
            (fun vertex => marks vertex ∨ children vertex) ret
            (levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn) assembly contents⟩ =
          levelPartialRecursiveArithmeticWeight listing indexed.val.partition (fun vertex => marks vertex ∨ children vertex)
            children ret assembly contents entryKey childHistogram returnIn :=
        level_partial_recursive_selected_bits_numeric listing indexed.val.partition (fun vertex => marks vertex ∨ children vertex) children ret
          (fun vertex seed => seed.elim (colors.markNonroot vertex) (colors.childNonroot vertex))
          (fun r returned => ⟨(colors.properReturn r returned).1.symm,
            fun seed => seed.elim (colors.properReturn r returned).2.1 (colors.properReturn r returned).2.2⟩)
          indexed.property.2 (fun _ child => Or.inr child) assembly contents entryKey childHistogram returnIn
      simp only [each]
      rfl

end ReducibleFlow.Formal

