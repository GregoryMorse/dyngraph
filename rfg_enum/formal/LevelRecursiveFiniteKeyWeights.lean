module
public import LevelRecursiveFiniteKeyCoefficients
public import WeightedRelabeling

@[expose] public section

/-! The ORIGINAL arithmetic content weight is constant in each complete
finite key-word fiber. The weighted sum therefore factors actual recursive
coefficient counts. This is a counting bridge, not native DP execution. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
open Classical

theorem level_recursive_numeric_own_count_congr {R : Type u} (roots : FiniteListing R) (assemblyKey : Nat × Nat × Bool)
    (isChild : R → Bool) (firstEntry secondEntry : R → Nat × Bool)
    (firstInterior secondInterior : R → (Nat × Bool) → Nat) (firstReturn secondReturn : R → Nat)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
    (entries : firstEntry = secondEntry) (interiors : firstInterior = secondInterior) (returns : firstReturn = secondReturn) :
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing roots assemblyKey isChild firstEntry firstInterior firstReturn
      entryKey childHistogram returnIn⟩ =
    finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing roots assemblyKey isChild secondEntry secondInterior secondReturn
      entryKey childHistogram returnIn⟩ := by
  cases entries
  cases interiors
  cases returns
  rfl

noncomputable def levelPartialRecursiveFiniteKeyWeight (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (assembly : LevelPartialRecursiveAssembly partition seeds ret)
    (word : LevelPartialRecursiveKeyWord listing partition children)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) : Nat :=
  finiteCardinality ⟨levelRecursiveNumericSelectedOwnListing (levelPartialRootListing listing partition)
    (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
    (fun root => levelFiniteRefinedEntry (word root)) (fun root => levelFiniteRefinedHistogram (word root))
    (fun root => levelFiniteRefinedReturn (word root)) entryKey childHistogram returnIn⟩ *
    2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
      levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0)

theorem level_recursive_key_fiber_weight (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (assembly : LevelPartialRecursiveAssembly partition seeds ret)
    (word : LevelPartialRecursiveKeyWord listing partition children) (fibers : LevelPartialRecursiveKeyFiber listing partition seeds children ret word)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    levelPartialRecursiveArithmeticWeight listing partition seeds children ret assembly
      (levelPartialRecursiveKeyContents listing partition seeds children ret word fibers) entryKey childHistogram returnIn =
    levelPartialRecursiveFiniteKeyWeight listing partition seeds children ret assembly word entryKey childHistogram returnIn := by
  have entries : levelPartialRecursiveEntryCoefficient listing partition seeds ret
      (levelPartialRecursiveKeyContents listing partition seeds children ret word fibers) = (fun root => levelFiniteRefinedEntry (word root)) :=
    funext (level_recursive_finite_entry_coefficient listing partition seeds children ret word fibers)
  have interiors : levelPartialRecursiveChildCoefficient listing partition seeds children ret
      (levelPartialRecursiveKeyContents listing partition seeds children ret word fibers) = (fun root => levelFiniteRefinedHistogram (word root)) :=
    funext (fun root => funext (level_recursive_finite_child_coefficient listing partition seeds children ret word fibers root))
  have returns : levelPartialRecursiveReturnCoefficient listing partition seeds ret
      (levelPartialRecursiveKeyContents listing partition seeds children ret word fibers) = (fun root => levelFiniteRefinedReturn (word root)) :=
    funext (level_recursive_finite_return_coefficient listing partition seeds children ret word fibers)
  apply congrArg (fun count => count * 2 ^ selectionSize (levelPartialFreeListing listing partition).elements (fun free =>
    levelNonReturnDegree (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret) free ≠ 0))
  exact level_recursive_numeric_own_count_congr (levelPartialRootListing listing partition)
    (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val)) _ _ _ _ _ _
    entryKey childHistogram returnIn entries interiors returns

theorem level_recursive_weighted_key_sum (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V) (assembly : LevelPartialRecursiveAssembly partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    ((levelPartialRecursiveContentsListing listing partition seeds ret).elements.map (fun contents =>
      levelPartialRecursiveArithmeticWeight listing partition seeds children ret assembly contents entryKey childHistogram returnIn)).sum =
    ((levelPartialRecursiveKeyWordListing listing partition children).elements.map (fun word =>
      finiteCardinality ⟨levelPartialRecursiveKeyFiberListing listing partition seeds children ret word⟩ *
        levelPartialRecursiveFiniteKeyWeight listing partition seeds children ret assembly word entryKey childHistogram returnIn)).sum := by
  let labels := levelPartialRecursiveFiniteKeyLabels listing partition seeds children ret
  let targetWeight := fun indexed : Sigma (LevelPartialRecursiveKeyFiber listing partition seeds children ret) =>
    levelPartialRecursiveArithmeticWeight listing partition seeds children ret assembly (labels.backward indexed) entryKey childHistogram returnIn
  have transported := weighted_sum_relabel (levelPartialRecursiveContentsListing listing partition seeds ret)
    (levelPartialRecursiveIndexedContentsListing listing partition seeds children ret) labels
    (fun contents => levelPartialRecursiveArithmeticWeight listing partition seeds children ret assembly contents entryKey childHistogram returnIn)
    targetWeight (fun contents => by
      change _ = levelPartialRecursiveArithmeticWeight listing partition seeds children ret assembly
        (labels.backward (labels.forward contents)) entryKey childHistogram returnIn
      rw [labels.left_inverse])
  have grouped := weighted_sigma_sum (levelPartialRecursiveKeyWordListing listing partition children)
    (levelPartialRecursiveKeyFiberListing listing partition seeds children ret) targetWeight
  have each (word : LevelPartialRecursiveKeyWord listing partition children) :
      ((levelPartialRecursiveKeyFiberListing listing partition seeds children ret word).elements.map
        (fun fibers => targetWeight ⟨word, fibers⟩)).sum =
      finiteCardinality ⟨levelPartialRecursiveKeyFiberListing listing partition seeds children ret word⟩ *
        levelPartialRecursiveFiniteKeyWeight listing partition seeds children ret assembly word entryKey childHistogram returnIn := by
    have sameMaps :
        (levelPartialRecursiveKeyFiberListing listing partition seeds children ret word).elements.map (fun fibers => targetWeight ⟨word, fibers⟩) =
        (levelPartialRecursiveKeyFiberListing listing partition seeds children ret word).elements.map
          (fun _ => levelPartialRecursiveFiniteKeyWeight listing partition seeds children ret assembly word entryKey childHistogram returnIn) := by
      apply List.map_congr_left
      intro fibers _
      exact level_recursive_key_fiber_weight listing partition seeds children ret assembly word fibers entryKey childHistogram returnIn
    rw [sameMaps, sum_map_constant, cardinality_from_listing _ (levelPartialRecursiveKeyFiberListing listing partition seeds children ret word)]
  simp only [each] at grouped
  exact transported.trans grouped

end ReducibleFlow.Formal

