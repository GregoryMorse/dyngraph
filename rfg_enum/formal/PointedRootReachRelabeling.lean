module
public import PointedRootReachSubsetCounts

@[expose] public section

/-! Whole actual entry-reachable fixed graphs transport in both directions
under permutation conjugacy, preserving literal loops and the entry. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem pointed_root_reach_fixed_graph_ext {permutation : LabelIso V V} {loops : Bool}
    (first second : PointedRootReachFixedGraph permutation loops)
    (roots : first.fst.val = second.fst.val) (edges : first.snd.val.val.val = second.snd.val.val.val) : first = second := by
  obtain ⟨⟨h, fixedH⟩, ⟨⟨⟨E, loopE⟩, invariantE⟩, flowE⟩⟩ := first
  obtain ⟨⟨j, fixedJ⟩, ⟨⟨⟨F, loopF⟩, invariantF⟩, flowF⟩⟩ := second
  change h = j at roots
  subst j
  change E = F at edges
  subst F
  rfl

def pointedRootReachTransport (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (loops : Bool) (graph : PointedRootReachFixedGraph first loops) : PointedRootReachFixedGraph second loops :=
  ⟨transportPermutationFixedPoint labels first second commutes graph.fst,
    ⟨⟨⟨transportedRelation labels graph.snd.val.val.val, by
      cases loops with
      | true => exact True.intro
      | false => exact fun v edge => graph.snd.val.val.property (labels.backward v) edge⟩, by
      intro a b
      change graph.snd.val.val.val (labels.backward a) (labels.backward b) ↔
        graph.snd.val.val.val (labels.backward (second.forward a)) (labels.backward (second.forward b))
      rw [conjugate_backward_commutes labels first second commutes a,
        conjugate_backward_commutes labels first second commutes b]
      exact graph.snd.val.property (labels.backward a) (labels.backward b)⟩,
      iso_flow (transportedRelationIso labels graph.snd.val.val.val) graph.snd.property⟩⟩

def pointedRootReachTransportLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (loops : Bool) :
    LabelIso (PointedRootReachFixedGraph first loops) (PointedRootReachFixedGraph second loops) where
  forward := pointedRootReachTransport labels first second commutes loops
  backward := pointedRootReachTransport labels.symm second first (conjugate_backward_commutes labels first second commutes) loops
  left_inverse graph := pointed_root_reach_fixed_graph_ext _ _ (labels.left_inverse graph.fst.val)
    (transported_relation_roundtrip labels graph.snd.val.val.val)
  right_inverse graph := pointed_root_reach_fixed_graph_ext _ _ (labels.right_inverse graph.fst.val)
    (transported_relation_roundtrip labels.symm graph.snd.val.val.val)

theorem pointed_root_reach_whole_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (loops : Bool) :
    finiteCardinality ⟨pointedRootReachFixedGraphListing source first loops⟩ =
      finiteCardinality ⟨pointedRootReachFixedGraphListing target second loops⟩ :=
  cardinality_bijection _ _ (pointedRootReachTransportLabels labels first second commutes loops).forward
    (pointedRootReachTransportLabels labels first second commutes loops).backward
    (pointedRootReachTransportLabels labels first second commutes loops).left_inverse
    (pointedRootReachTransportLabels labels first second commutes loops).right_inverse

noncomputable def actualPointedRootReachProfileCount (loops : Bool) (profile : NumericCycleProfile) : Nat :=
  finiteCardinality ⟨pointedRootReachFixedGraphListing (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) loops⟩

theorem pointed_root_reach_whole_profile_count_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (profile : NumericCycleProfile) (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ = actualPointedRootReachProfileCount loops profile :=
  pointed_root_reach_whole_count_relabel vertices (numericCycleProfileVertexListing profile)
    (actualCycleInventoryConjugacy vertices (numericCycleProfileVertexListing profile) permutation
      (numericCycleProfilePermutation profile) (inventory.trans (numeric_cycle_profile_permutation_inventory profile).symm))
    permutation (numericCycleProfilePermutation profile)
    (actual_cycle_inventory_conjugacy_commutes _ _ _ _ _) loops

end ReducibleFlow.Formal

