module
public import AnchorListStates

@[expose] public section

namespace ReducibleFlow.Formal

universe u

theorem finite_listing_empty {V : Type u} (vertices : FiniteListing V) (empty : ∀ v : V, False) :
    vertices.elements = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun v _ => empty v)

theorem finite_listing_unique {V : Type u} (vertices : FiniteListing V) (point : V)
    (unique : ∀ v, v = point) : vertices.elements = [point] := by
  let single : FiniteListing V := ⟨[point], by simp, fun v => by rw [unique v]; simp⟩
  have perm := label_iso_listing_permutation vertices single ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  simp only [List.map_id_fun] at perm
  exact List.perm_singleton.mp perm

theorem empty_setoid_quotient {V : Type u} (empty : ∀ v : V, False) (partition : Setoid V)
    (block : Quotient partition) : False := by
  induction block using Quotient.inductionOn with
  | h v => exact empty v

/-- There is one empty unordered assembly, with empty state and unit weight. -/
theorem mass_assembly_empty {V : Type u} (vertices : FiniteListing V) (empty : ∀ v : V, False)
    (mass : V → Nat) (value : List Nat → Int) : massAssemblySum vertices mass value = value [] := by
  classical
  let partition : Setoid V := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  have unique : ∀ other : Setoid V, other = partition := by
    intro other
    apply partition_ext
    intro v _
    exact False.elim (empty v)
  have partitions := finite_listing_unique (unrootedPartitionListing vertices) partition unique
  have noBlocks := empty_setoid_quotient empty partition
  have blocks := finite_listing_empty (quotientListing vertices partition) noBlocks
  let vector : PartitionMassVector vertices partition mass := fun block => False.elim (noBlocks block)
  have uniqueVectors : ∀ other : PartitionMassVector vertices partition mass, other = vector := by
    intro other
    funext block
    exact False.elim (noBlocks block)
  have vectors := finite_listing_unique (partitionMassVectorListing vertices partition mass) vector uniqueVectors
  unfold massAssemblySum
  rw [partitions]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
  rw [vectors]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
  unfold partitionKernelCoefficient partitionSortedMassState
  rw [blocks]
  simp [sortedMassList]

theorem list_mass_assembly_empty (value : List Nat → Int) : listMassAssemblySum [] value = value [] :=
  mass_assembly_empty (finListing 0) (fun v => Fin.elim0 v) _ value

end ReducibleFlow.Formal

