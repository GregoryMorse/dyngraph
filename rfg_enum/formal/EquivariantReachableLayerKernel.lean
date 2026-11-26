module
public import EquivariantReachableHeaderLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p c d
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z} {P : Type p} {C : Type c} {D : Type d}

/-- The subtraction-layer free edges have the actual gcd kernel
from unreached tails to reached headers. -/
theorem equivariant_reachable_header_layer_cycle_kernel (pools : FiniteListing P)
    (leftTails : FiniteListing A) (rightTails : FiniteListing B) (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J) (poolPermutation : LabelIso P P)
    (tailCycles : FiniteListing C) (headCycles : FiniteListing D)
    (tailSizes : C → Nat) (tailPositive : ∀ c, 0 < tailSizes c) (headSizes : D → Nat) (headPositive : ∀ d, 0 < headSizes d)
    (tailAtlas : PermutationCycleAtlas rightTailPermutation tailSizes tailPositive)
    (headAtlas : PermutationCycleAtlas leftHeadPermutation headSizes headPositive) :
    finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools (sumListing leftTails rightTails) (sumListing leftHeads rightHeads)
      (Sum.map leftOwner rightOwner) (leftTailPermutation.sum rightTailPermutation)
      (leftHeadPermutation.sum rightHeadPermutation) poolPermutation leftSourceRequired⟩ =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools leftTails leftHeads leftOwner
        leftTailPermutation leftHeadPermutation poolPermutation⟩ *
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing rightTails rightHeads rightOwner rightTailPermutation rightHeadPermutation⟩ *
      2 ^ CycleEdgeKernel tailCycles headCycles tailSizes headSizes := by
  have kernel := (invariant_bipartite_edge_predicate_count rightTails leftHeads rightTailPermutation leftHeadPermutation).symm.trans
    (invariant_bipartite_edge_cycle_kernel rightTails leftHeads rightTailPermutation leftHeadPermutation
      tailCycles headCycles tailSizes tailPositive headSizes headPositive tailAtlas headAtlas)
  exact (equivariant_reachable_header_layer_graph_count pools leftTails rightTails leftHeads rightHeads
    leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation poolPermutation).trans
    (congrArg (fun number =>
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools leftTails leftHeads leftOwner
        leftTailPermutation leftHeadPermutation poolPermutation⟩ *
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing rightTails rightHeads rightOwner rightTailPermutation rightHeadPermutation⟩ * number) kernel)

end ReducibleFlow.Formal

