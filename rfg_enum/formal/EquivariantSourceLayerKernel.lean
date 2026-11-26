module
public import EquivariantSourceOrbitSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z k l
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z} {K : Type k} {L : Type l}

/-- The source-layer factorization with the literal invariant cross edges
evaluated by the double gcd sum of their actual cycle profiles. -/
theorem equivariant_source_header_layer_cycle_kernel
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J)
    (leftTailPermutation : LabelIso A A) (rightTailPermutation : LabelIso B B)
    (leftHeadPermutation : LabelIso I I) (rightHeadPermutation : LabelIso J J)
    (tailCycles : FiniteListing K) (headCycles : FiniteListing L)
    (tailSizes : K → Nat) (tailPositive : ∀ c, 0 < tailSizes c)
    (headSizes : L → Nat) (headPositive : ∀ c, 0 < headSizes c)
    (tailAtlas : PermutationCycleAtlas leftTailPermutation tailSizes tailPositive)
    (headAtlas : PermutationCycleAtlas rightHeadPermutation headSizes headPositive) :
    finiteCardinality ⟨equivariantSourceHeaderLayerListing leftTails rightTails leftHeads rightHeads
      leftOwner rightOwner leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation⟩ =
        finiteCardinality ⟨equivariantAcyclicHeaderGraphListing rightTails rightHeads rightOwner
          rightTailPermutation rightHeadPermutation⟩ *
            2 ^ CycleEdgeKernel tailCycles headCycles tailSizes headSizes := by
  have kernel := (invariant_bipartite_edge_predicate_count leftTails rightHeads leftTailPermutation rightHeadPermutation).symm.trans
    (invariant_bipartite_edge_cycle_kernel leftTails rightHeads leftTailPermutation rightHeadPermutation
      tailCycles headCycles tailSizes tailPositive headSizes headPositive tailAtlas headAtlas)
  exact (equivariant_source_header_layer_count leftTails rightTails leftHeads rightHeads leftOwner rightOwner
    leftTailPermutation rightTailPermutation leftHeadPermutation rightHeadPermutation).trans
      (congrArg (fun n => finiteCardinality ⟨equivariantAcyclicHeaderGraphListing rightTails rightHeads rightOwner
        rightTailPermutation rightHeadPermutation⟩ * n) kernel)

end ReducibleFlow.Formal

