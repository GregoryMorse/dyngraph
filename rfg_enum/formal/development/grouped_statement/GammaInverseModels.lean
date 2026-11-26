module
public import GammaForestPackages

/-! The finite partition operator for the full equivariant Gamma recurrence.
Its lookup is explicit: the correctness theorem supplies the same physical
Gamma census at strictly smaller orbit-count states, not a table oracle.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- Complete finite carriers can be used as mathematical finite populations. -/
theorem gamma_listing_finite {V : Type} (vertices : FiniteListing V) : Finite V := by
  letI : Fintype V := Fintype.ofList vertices.elements vertices.complete
  infer_instance

/-- Inverse-contraction sign and all independent block choices over every
proper set partition. Discrete partitions are excluded before any lookup. -/
def gammaInverseSum {I : Type} [Finite I] (cycles : FiniteListing I)
    (nodes : I → GammaNode) (lookup : List GammaNode → Int) : Int :=
  populationSum (fun partition : {P : Setoid I // P ≠ discretePartition I} =>
    (-1 : Int) ^ (Nat.card I - Nat.card (Quotient partition.val) + 1) *
      gammaPartitionCensus cycles nodes partition.val lookup)

/-- All calls are on the complete returned payload word, with one key per block. -/
def gammaPartitionWord {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    List GammaNode :=
  (quotientListing cycles partition).elements.map (fun block =>
    electionT2PhysicalChoiceReturnedKey (partitionBlockListing cycles partition block)
      (fun v => nodes v.val) (choices block))

/-- The all-orders recurrence with literal physical input and recursive census.
Payload entries need be positive; sortedness and a Counter representation are
not mathematical hypotheses. Empty/singleton physical carriers are separate
boundaries, rather than being silently included in this nontrivial equation. -/
def GammaInverseSpecification : Prop :=
  ∀ (V : Type) [Finite V] (vertices : FiniteListing V) (base : V) (action : LabelIso V V),
    2 ≤ Nat.card V → ∀ gamma : PermutationOrbit action → List Nat,
    (∀ orbit d, d ∈ gamma orbit → 0 < d) →
    electionT2RootedGammaSomeCensus vertices action gamma =
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) *
        gammaCycleTerm vertices action base gamma +
      (letI := gamma_listing_finite (permutationOrbitListing vertices action)
       gammaInverseSum (permutationOrbitListing vertices action)
         (fun orbit => (finiteOrbitPeriod vertices action orbit, gamma orbit))
         electionT2NumericReturnedGammaSomeCensus)

end ReducibleFlow.Statement
