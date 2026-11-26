module
public import ProtectedModels
public import WeightedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u
variable {V : Type u} [Finite V]

theorem two_root_mass_bridge (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) :
    twoHeaderGraphMass vertices capacity a b=twoRootMass capacity a b := by
  unfold twoHeaderGraphMass twoRootMass
  rw [listing_sum (twoHeaderStrongGraphListing vertices a b)]
  simp only [mass_weight_bridge]
theorem terminal_mass_bridge (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) :
    twoRootTerminalMass vertices capacity a b=terminalMass capacity a b := by
  unfold twoRootTerminalMass terminalMass
  rw [listing_sum (twoRootTerminalGraphListing vertices a b)]
  simp only [mass_weight_bridge]
theorem fixed_root_factor_bridge (vertices : FiniteListing V) (weight : V → Nat) (allowed : V → Prop) (root : V) :
    fixedRootUnsignedMassFactor vertices weight allowed root=fixedRootFactor weight allowed root := by
  unfold fixedRootUnsignedMassFactor fixedRootFactor
  simp only [←listing_nat_card,←listing_sum,retained_mass_bridge]
theorem protected_block_factor_bridge (vertices : FiniteListing V) (partition : Setoid V)
    (weight : V → Nat) (allowed : V → Prop) (a b : V) :
    protectedPartitionUnsignedBlockFactor vertices partition weight allowed a b=
      protectedBlockFactor partition weight allowed a b := by
  funext block
  rw [protected_partition_unsigned_factor_local]
  unfold protectedLocalUnsignedFactor protectedBlockFactor
  simp only [globalRetainedToBlocks]
  rw [listing_sum (protectedLocalRootListing vertices partition a b block (fun v => allowed v.val))]
  simp only [fixed_root_factor_bridge]
  rfl
theorem protected_quotient_mass_bridge (vertices : FiniteListing V) (partition : Setoid V)
    (weight : V → Nat) (allowed : V → Prop) (a b : V) :
    protectedPartitionQuotientMass vertices partition weight allowed a b=
      twoRootMass (partitionCapacity partition weight allowed) (Quotient.mk partition a) (Quotient.mk partition b) := by
  unfold protectedPartitionQuotientMass partitionCapacity
  rw [two_root_mass_bridge]
  congr 1
  funext block
  rw [←retained_mass_bridge (partitionBlockListing vertices partition block)]
  change 2^partitionRetainedMass vertices partition weight allowed block-1=
    2^retainedBlockTotalMass (partitionBlockListing vertices partition block)
      (fun v => weight v.val) (globalRetainedToBlocks partition allowed block)-1
  rw [partition_local_retained_mass]
theorem protected_package : ProtectedSpecification := by
  constructor
  intro V finite weight a b different
  let vertices := ordinaryListing V
  have h := two_header_mass_unsigned_block_expansion vertices weight a b different
  simpa only [two_root_mass_bridge,terminal_mass_bridge,←listing_nat_card,←listing_sum,←listing_product,
    partition_sign_bridge,protected_block_factor_bridge,protected_quotient_mass_bridge,selected_card_bridge,
    AlternatingSign,protectedFactor] using h

#print axioms protected_package
end ReducibleFlow.Statement
