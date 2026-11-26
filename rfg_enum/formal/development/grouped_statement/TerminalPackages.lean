module
public import TerminalModels
public import ProtectedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
variable {V : Type} [Finite V]

theorem complement_values (vertices : FiniteListing V) (root : V) :
    (subtypeListing vertices (fun v => v≠root)).elements.map Subtype.val=
      @List.erase _ (@instBEqOfDecidableEq _ (Classical.typeDecidableEq _)) vertices.elements root := by
  classical
  letI : DecidableEq V := Classical.typeDecidableEq V
  change (uniqueList (subtypeVertices (fun v => v≠root) vertices.elements)).map Subtype.val=_
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup _ vertices.nodup),subtypeVertices_values,
    vertices.nodup.erase_eq_filter root]
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp
theorem fan_endpoint_bridge (vertices : FiniteListing V) (root : V) (observe : V → Nat) :
    wordEndpointSum (@List.erase _ (@instBEqOfDecidableEq _ (Classical.typeDecidableEq _)) vertices.elements root)
      root observe=fanEndpoint root (observe root) observe := by
  classical
  letI : DecidableEq V := Classical.typeDecidableEq V
  let tail := subtypeListing vertices (fun v => v≠root)
  have values := complement_values vertices root
  have size : (vertices.elements.erase root).length=Nat.card {v : V // v≠root} := by
    rw [←values,List.length_map,listing_nat_card]
  have sum : ((vertices.elements.erase root).map observe).sum=
      populationSum (fun v : {v : V // v≠root} => observe v.val) := by
    rw [listing_sum tail,←values,List.map_map]
    rfl
  have empty : vertices.elements.erase root=[] ↔ Nat.card {v : V // v≠root}=0 := by
    rw [←size,List.length_eq_zero_iff]
  unfold wordEndpointSum fanEndpoint
  simp only [empty,size,sum,native_factorial_eq]
theorem predecessor_mass_bridge (vertices : FiniteListing V) (capacity : V → Nat) (a b p : V) :
    terminalPredecessorMass vertices capacity a b p=predecessorMass capacity a b p := by
  unfold terminalPredecessorMass predecessorMass
  rw [listing_sum (twoRootTerminalGraphListing vertices a b)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have same : terminalPredecessor vertices graph=p ↔ graph.val p a := by
    constructor
    · intro eq
      rw [←eq]
      exact terminal_predecessor_edge vertices graph
    · intro edge
      exact (terminal_predecessor_only vertices graph edge).symm
  rw [propext same,mass_weight_bridge]
theorem flat_fan_bridge (vertices : FiniteListing V) (capacity : V → Nat) (a b : V)
    (different : b≠a) (observe : V → Nat) :
    terminalFlatEndpointValue vertices capacity different observe=flatFanMass capacity a b different observe := by
  unfold terminalFlatEndpointValue flatFanMass
  dsimp only
  have endpoint := fan_endpoint_bridge (subtypeListing vertices (fun v => v≠a))
    (⟨b,different⟩ : {v : V // v≠a}) (fun v => observe v.val)
  simpa only [←listing_nat_card,←listing_product] using
    congrArg (fun value => capacity a^(vertices.elements.length-1) *
      ((subtypeListing vertices (fun v => v≠a)).elements.map (fun v => capacity v.val)).prod * value) endpoint
theorem fan_block_bridge (vertices : FiniteListing V) (capacity : V → Nat) {a b : V}
    (block : TerminalBlock V a b) (observe : V → Nat) :
    terminalBlockEndpointKernel vertices capacity block
      (fun entry p => terminalPredecessorMass (blockListing vertices block)
        (fun v => capacity v.val) entry ⟨b,block.property.2⟩ p) observe=fanBlockMass capacity block observe := by
  unfold terminalBlockEndpointKernel fanBlockMass terminalExteriorMass
  dsimp only
  simp only [←listing_nat_card,←listing_product,←listing_sum]
  apply congrArg (fun value => capacity a^Nat.card {v : V // ¬block.val v} *
    populationProduct (fun v : {v : {v : V // ¬block.val v} // v≠⟨a,block.property.1⟩} => capacity v.val.val) * value)
  apply congrArg populationSum
  funext entry
  apply congrArg populationSum
  funext p
  rw [predecessor_mass_bridge]
  have endpoint := terminal_entry_outer_endpoint_value vertices capacity block entry p observe
  dsimp only at endpoint
  rw [endpoint]
  unfold fanEndpoint
  have size := listing_nat_card (subtypeListing (complementListing vertices block)
    (fun v => v≠(⟨a,block.property.1⟩ : {v : V // ¬block.val v})))
  have empty : (subtypeListing (complementListing vertices block)
      (fun v => v≠(⟨a,block.property.1⟩ : {v : V // ¬block.val v}))).elements=[] ↔
      Nat.card {v : {v : V // ¬block.val v} // v≠⟨a,block.property.1⟩}=0 := by
    rw [size,List.length_eq_zero_iff]
  simp only [empty,size,native_factorial_eq]
  have scaled : populationSum (fun v : {v : {v : V // ¬block.val v} // v≠⟨a,block.property.1⟩} =>
      (capacity entry.val+capacity p.val)*observe v.val.val) =
      (capacity entry.val+capacity p.val)*populationSum (fun v : {v : {v : V // ¬block.val v} // v≠⟨a,block.property.1⟩} =>
        observe v.val.val) := by
    rw [listing_sum (subtypeListing (complementListing vertices block) (fun v => v≠⟨a,block.property.1⟩)),
      listing_sum (subtypeListing (complementListing vertices block) (fun v => v≠⟨a,block.property.1⟩)),sum_map_mul_left_nat]
  rw [scaled,←listing_sum]
theorem fan_package : FanSpecification := by
  constructor
  · intro V finite capacity a b p different
    let vertices := ordinaryListing V
    have h := terminal_predecessor_endpoint_recurrence vertices capacity different p
    simp only [fan_block_bridge] at h
    simpa only [predecessor_mass_bridge,flat_fan_bridge,←listing_sum] using h
  · intro V finite a b block
    let vertices := ordinaryListing V
    simpa only [←listing_nat_card] using terminal_distribution_inner_smaller vertices block
  · intro V finite capacity a b
    let vertices := ordinaryListing V
    rw [←terminal_mass_bridge vertices]
    have functions : predecessorMass capacity a b=terminalPredecessorMass vertices capacity a b :=
      funext (fun p => (predecessor_mass_bridge vertices capacity a b p).symm)
    rw [functions,listing_sum vertices]
    exact terminal_predecessor_mass_total vertices capacity a b

#print axioms fan_package
end ReducibleFlow.Statement
