module
public import LevelRecursiveSignatureFreeBudget

@[expose] public section

/-! Complete literal return-label conservation derives the manuscript's
residual return bit, without a graph or decoration inhabitant. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

def levelSlotRecursiveAbsorbedCount (signatures : Fin c → LevelSlotSignature) : Nat :=
  ((finListing c).elements.map (fun i => bitValue (signatures i).absorbed)).sum

def levelSlotRecursiveResidualReturn (parentReturn : Bool) (signatures : Fin c → LevelSlotSignature) : Bool :=
  decide (bitValue parentReturn - levelSlotRecursiveAbsorbedCount signatures = 1)

open Classical

variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)

theorem level_recursive_signature_return_budget :
    bitValue ret.isSome = levelSlotRecursiveAbsorbedCount signatures +
      bitValue (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome := by
  let partition := (levelRecursiveAllocationIndexed colors allocation.val).val.partition
  have split := level_partial_vertex_selection_split listing partition (fun vertex => ret = some vertex)
  have notEntry : ¬ ret = some h := fun returned => (colors.properReturn h returned).1 rfl
  rw [level_optional_return_label_count] at split
  simp only [ite_eq_right notEntry, Nat.zero_add, level_partial_fiber_return_label_count,
    level_partial_free_return_label_count] at split
  have roots := weighted_sum_relabel (finListing c) (levelPartialRootListing listing partition)
    (levelIndexedPartialRootLabels (levelRecursiveAllocationIndexed colors allocation.val).val)
    (fun i => bitValue (signatures i).absorbed) (fun root => bitValue (levelPartialContentReturn partition ret root).isSome)
    (fun i => (congrArg bitValue (level_recursive_signature_return_flag listing colors signatures allocation i)).symm)
  rw [← roots] at split
  rw [level_recursive_allocation_assembly_return_flag listing colors allocation.val]
  exact split

include listing colors allocation in
theorem level_recursive_signature_absorbed_count_bound :
    levelSlotRecursiveAbsorbedCount signatures ≤ bitValue ret.isSome := by
  have budget := level_recursive_signature_return_budget listing colors signatures allocation
  omega

theorem level_recursive_signature_residual_return_budget :
    bitValue (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome =
      bitValue ret.isSome - levelSlotRecursiveAbsorbedCount signatures := by
  have budget := level_recursive_signature_return_budget listing colors signatures allocation
  omega

theorem level_recursive_signature_residual_return_flag :
    (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome =
      levelSlotRecursiveResidualReturn ret.isSome signatures := by
  have residual := level_recursive_signature_residual_return_budget listing colors signatures allocation
  apply Bool.eq_iff_iff.mpr
  unfold levelSlotRecursiveResidualReturn
  simp only [decide_eq_true_eq]
  rw [← residual]
  cases (levelRecursiveAllocationAssemblyReturn listing colors allocation.val).isSome <;> simp [bitValue]

end ReducibleFlow.Formal

