module
public import WeightedModels
public import CountingPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u
variable {V : Type u} [Finite V]

def ordinaryListing (V : Type u) [Finite V] : FiniteListing V := by
  classical
  letI := Fintype.ofFinite V
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by intro v; simp⟩
theorem selected_card_bridge (vertices : FiniteListing V) (allowed : V → Prop) :
    selectionSize vertices.elements allowed=Nat.card {v : V // allowed v} :=
  (selection_size_listing vertices allowed).symm.trans (listing_nat_card _).symm

theorem outdegree_bridge (vertices : FiniteListing V) (E : V → V → Prop) (v : V) :
    graphOutDegree vertices E v=Nat.card {w : V // E v w} := by
  rw [graph_outdegree_row_count,listing_nat_card (subtypeListing vertices (E v))]
theorem mass_weight_bridge (vertices : FiniteListing V) (capacity : V → Nat) (E : V → V → Prop) :
    graphMassWeight vertices capacity E=massWeight capacity E := by
  unfold graphMassWeight massWeight
  rw [listing_product vertices]
  simp only [outdegree_bridge]
theorem header_mass_bridge (vertices : FiniteListing V) (capacity : V → Nat) :
    unpointedHeaderMass vertices capacity=headerMass capacity := by
  unfold unpointedHeaderMass headerMass
  rw [listing_sum (somewhereStrongGraphListing vertices)]
  simp only [mass_weight_bridge]
theorem retained_mass_bridge (vertices : FiniteListing V) (weight : V → Nat) (allowed : V → Prop) :
    retainedBlockTotalMass vertices weight allowed=retainedMass weight allowed := by
  exact (listing_sum (subtypeListing vertices allowed) _).symm
theorem unsigned_block_bridge (vertices : FiniteListing V) (weight : V → Nat) (allowed : V → Prop) :
    blockUnsignedMassFactor vertices weight allowed=unsignedBlock weight allowed := by
  unfold blockUnsignedMassFactor unsignedBlock
  simp only [←listing_nat_card,selected_card_bridge,retained_mass_bridge,←listing_sum]
theorem partition_sign_bridge (vertices : FiniteListing V) (partition : Setoid V) :
    partitionSieveSign vertices partition=partitionSign partition := by
  unfold partitionSieveSign partitionSign
  simp only [listing_nat_card (quotientListing vertices partition),listing_nat_card vertices,AlternatingSign]
theorem partition_capacity_bridge (vertices : FiniteListing V) (partition : Setoid V)
    (weight : V → Nat) (allowed : V → Prop) :
    partitionQuotientMass vertices partition weight allowed=headerMass (partitionCapacity partition weight allowed) := by
  unfold partitionQuotientMass partitionCapacity
  rw [header_mass_bridge]
  congr 1
  funext block
  rw [←retained_mass_bridge (partitionBlockListing vertices partition block)]
  change 2^partitionRetainedMass vertices partition weight allowed block-1 =
    2^retainedBlockTotalMass (partitionBlockListing vertices partition block)
      (fun v => weight v.val) (globalRetainedToBlocks partition allowed block)-1
  rw [partition_local_retained_mass]
theorem partition_factor_bridge (vertices : FiniteListing V) (partition : Setoid V)
    (weight : V → Nat) (allowed : V → Prop) (block : Quotient partition) :
    partitionUnsignedBlockFactor vertices partition weight allowed block=
      unsignedBlock (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val) := by
  rw [partition_unsigned_factor_local,unsigned_block_bridge]
  rfl
theorem partition_factor_function_bridge (vertices : FiniteListing V) (partition : Setoid V)
    (weight : V → Nat) (allowed : V → Prop) :
    partitionUnsignedBlockFactor vertices partition weight allowed=
      (fun block => unsignedBlock (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)) :=
  funext (partition_factor_bridge vertices partition weight allowed)

theorem mass_package : MassSpecification := by
  constructor
  · intro V finite base weight size
    let vertices := ordinaryListing V
    have h := unpointed_mass_unsigned_block_expansion vertices base weight
      (by simpa only [←listing_nat_card vertices] using size)
    simpa only [header_mass_bridge,native_factorial_eq,←listing_nat_card,←listing_sum,←listing_product,
      partition_sign_bridge,partition_capacity_bridge,partition_factor_function_bridge,selected_card_bridge,
      AlternatingSign,partitionFactor] using h
  · intro V finite partition nonzero
    let vertices := ordinaryListing V
    have h := publication_mass_decreases vertices partition (by simpa only [partition_sign_bridge] using nonzero)
    simpa only [←listing_nat_card] using h
  · intro V finite size capacity
    let vertices := ordinaryListing V
    simpa only [header_mass_bridge] using singleton_header_mass vertices
      (by simpa only [←listing_nat_card] using size) capacity
  · intro n
    have h := unit_input_existential_count n
    simpa only [header_mass_bridge,←somewhere_eq_native,Nat.pow_one,Nat.reduceSub] using h

#print axioms mass_package
end ReducibleFlow.Statement
