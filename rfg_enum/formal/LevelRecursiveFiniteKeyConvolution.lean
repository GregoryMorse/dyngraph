module
public import LevelRecursiveFiniteKeyWeights

@[expose] public section

/-! Complete coefficient-key convolution of the ORIGINAL independent
content weight. Coefficients are actual graph fibers; invalid/empty fibers
contribute zero. No native evaluator is assumed or replaced by enumeration. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

noncomputable def levelRecursiveFiniteKeyConvolutionWeight (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      let partition := ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition
      ((levelPartialRecursiveAssemblyListing listing partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun assembly =>
        ((levelPartialRecursiveKeyWordListing listing partition children).elements.map (fun word =>
          ((levelPartialRootListing listing partition).elements.map (fun root =>
            finiteCardinality ⟨levelMarkedFiniteKeyFiberListing (levelPartialFiberListing listing partition root) (levelPartialFiberRoot partition root)
              (fun vertex => (marks vertex.val ∨ children vertex.val) ∧ vertex ≠ levelPartialFiberRoot partition root)
              (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot partition root)
              (levelPartialContentReturn partition ret root) (word root)⟩)).prod *
          levelPartialRecursiveFiniteKeyWeight listing partition (fun vertex => marks vertex ∨ children vertex) children ret
            assembly word entryKey childHistogram returnIn)).sum)).sum

theorem level_recursive_signature_finite_key_convolution (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} {c : Nat} (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    levelRecursiveSignatureArithmeticWeight listing colors signatures entryKey childHistogram returnIn =
      levelRecursiveFiniteKeyConvolutionWeight listing colors signatures entryKey childHistogram returnIn := by
  unfold levelRecursiveSignatureArithmeticWeight levelRecursiveFiniteKeyConvolutionWeight
  cases choices : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil => rfl
  | cons allocation rest =>
      let indexed := (levelCompleteIndexedAllocationLabels colors).backward allocation.val
      have each (assembly : LevelPartialRecursiveAssembly indexed.val.partition (fun vertex => marks vertex ∨ children vertex) ret) :
          ((levelPartialRecursiveContentsListing listing indexed.val.partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun contents =>
            levelPartialRecursiveArithmeticWeight listing indexed.val.partition (fun vertex => marks vertex ∨ children vertex) children ret
              assembly contents entryKey childHistogram returnIn)).sum =
          ((levelPartialRecursiveKeyWordListing listing indexed.val.partition children).elements.map (fun word =>
            ((levelPartialRootListing listing indexed.val.partition).elements.map (fun root =>
              finiteCardinality ⟨levelMarkedFiniteKeyFiberListing (levelPartialFiberListing listing indexed.val.partition root)
                (levelPartialFiberRoot indexed.val.partition root)
                (fun vertex => (marks vertex.val ∨ children vertex.val) ∧ vertex ≠ levelPartialFiberRoot indexed.val.partition root)
                (fun vertex => children vertex.val ∧ vertex ≠ levelPartialFiberRoot indexed.val.partition root)
                (levelPartialContentReturn indexed.val.partition ret root) (word root)⟩)).prod *
            levelPartialRecursiveFiniteKeyWeight listing indexed.val.partition (fun vertex => marks vertex ∨ children vertex) children ret
              assembly word entryKey childHistogram returnIn)).sum := by
        have grouped := level_recursive_weighted_key_sum listing indexed.val.partition (fun vertex => marks vertex ∨ children vertex) children ret
          assembly entryKey childHistogram returnIn
        simp only [level_partial_recursive_key_fiber_product listing indexed.val.partition (fun vertex => marks vertex ∨ children vertex) children ret] at grouped
        exact grouped
      apply congrArg List.sum
      apply List.map_congr_left
      intro assembly _
      exact each assembly

end ReducibleFlow.Formal

