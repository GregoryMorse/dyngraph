module
public import LevelRefinedSourceAssemblyDPConvolution

@[expose] public section

/-! Complete original allocation accounting derives the manuscript's
numeric free count. No graph or decoration inhabitant is required. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

def levelSlotRecursiveFreeCount (parentSize : Nat) (signatures : Fin c → LevelSlotSignature) : Nat :=
  parentSize - ((finListing c).elements.map (fun i => (signatures i).size - 1)).sum - c

theorem level_slot_signature_size_sum (signatures : Fin c → LevelSlotSignature) (positive : ∀ i, 0 < (signatures i).size) :
    ((finListing c).elements.map (fun i => (signatures i).size)).sum =
      ((finListing c).elements.map (fun i => (signatures i).size - 1)).sum + c := by
  have same : (finListing c).elements.map (fun i => (signatures i).size) =
      (finListing c).elements.map (fun i => ((signatures i).size - 1) + 1) := by
    apply List.map_congr_left
    intro i _
    have nonzero := positive i
    omega
  rw [same, sum_map_add_weights, sum_map_constant, fin_listing_length, Nat.mul_one]

open Classical

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

theorem level_recursive_signature_vertex_budget :
    listing.elements.length = 1 + ((finListing c).elements.map (fun i => (signatures i).size)).sum +
      levelRecursiveAllocationFreeCount listing colors allocation.val := by
  let partition := (levelRecursiveAllocationIndexed colors allocation.val).val.partition
  have split := level_partial_vertex_selection_split listing partition (fun _ => True)
  simp [selectionSize] at split
  have full {A : Type u} (labels : List A) : labels.filter (fun _ => true) = labels :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [full] at split
  have roots := weighted_sum_relabel (finListing c) (levelPartialRootListing listing partition)
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val)
    (fun i => (signatures i).size) (fun root => (levelPartialFiberListing listing partition root).elements.length)
    (fun i => (level_recursive_signature_fiber_size listing colors signatures allocation i).symm)
  rw [← roots] at split
  exact split

theorem level_recursive_signature_free_count :
    levelRecursiveAllocationFreeCount listing colors allocation.val =
      levelSlotRecursiveFreeCount (listing.elements.length - 1) signatures := by
  have budget := level_recursive_signature_vertex_budget listing colors signatures allocation
  have sizes := level_slot_signature_size_sum signatures (level_recursive_signature_size_positive listing colors signatures allocation)
  rw [sizes] at budget
  unfold levelSlotRecursiveFreeCount
  omega

include colors allocation in
theorem level_recursive_signature_cone_count_bound : c ≤ listing.elements.length - 1 := by
  have budget := level_recursive_signature_vertex_budget listing colors signatures allocation
  have sizes := level_slot_signature_size_sum signatures (level_recursive_signature_size_positive listing colors signatures allocation)
  rw [sizes] at budget
  omega

end ReducibleFlow.Formal

