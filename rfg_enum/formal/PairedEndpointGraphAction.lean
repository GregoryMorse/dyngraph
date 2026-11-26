module
public import PositiveStrongSetEulerNative
public import PointedRootReachOrbitAction

@[expose] public section

/-! Literal distinct physical entry/exit and entire endpoint graph family,
under simultaneous endpoint/edge relabeling by the full symmetric group. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev PairedEndpointGraph (V : Type u) (loops : Bool) :=
  (pair : {p : V × V // p.snd ≠ p.fst}) ×
    {E : V → V → Prop // sccSourceLoopFamily loops E ∧ EndpointReach E pair.val.fst pair.val.snd}

noncomputable def pairedEndpointGraphListing (vertices : FiniteListing V) (loops : Bool) :
    FiniteListing (PairedEndpointGraph V loops) :=
  sigmaListing (subtypeListing (productListing vertices vertices) (fun p => p.snd ≠ p.fst))
    (fun pair => rootedGraphFamilyListing vertices (fun E => sccSourceLoopFamily loops E ∧ EndpointReach E pair.val.fst pair.val.snd))

theorem paired_endpoint_graph_ext {loops : Bool} (first second : PairedEndpointGraph V loops)
    (pairs : first.fst.val = second.fst.val) (edges : first.snd.val = second.snd.val) : first = second := by
  obtain ⟨⟨⟨a, b⟩, away⟩, ⟨E, validE⟩⟩ := first
  obtain ⟨⟨⟨c, d⟩, apart⟩, ⟨F, validF⟩⟩ := second
  change (a, b) = (c, d) at pairs
  have entry := congrArg Prod.fst pairs
  have exit := congrArg Prod.snd pairs
  dsimp only at entry exit
  subst c
  subst d
  change E = F at edges
  subst F
  rfl

def pairedEndpointGraphTransport (labels : LabelIso V V) (loops : Bool) (graph : PairedEndpointGraph V loops) :
    PairedEndpointGraph V loops :=
  ⟨⟨(labels.forward graph.fst.val.fst, labels.forward graph.fst.val.snd),
      fun same => graph.fst.property (label_iso_injective labels same)⟩,
    ⟨transportedRelation labels graph.snd.val, ⟨by
      cases loops with
      | true => exact True.intro
      | false => exact fun v edge => graph.snd.property.1 (labels.backward v) edge,
      ⟨iso_flow (transportedRelationIso labels graph.snd.val) graph.snd.property.2.1, by
        intro v
        have moved := (iso_reach_iff (transportedRelationIso labels graph.snd.val)).mp
          (graph.snd.property.2.2 (labels.backward v))
        change Reach (transportedRelation labels graph.snd.val)
          (labels.forward (labels.backward v)) (labels.forward graph.fst.val.snd) at moved
        rw [labels.right_inverse] at moved
        exact moved⟩⟩⟩⟩

def pairedEndpointGraphAction (V : Type u) (loops : Bool) : FiniteGroupAction (LabelIso V V) (PairedEndpointGraph V loops) where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act := fun labels => pairedEndpointGraphTransport labels loops
  one_act := fun _ => paired_endpoint_graph_ext _ _ rfl rfl
  multiply_act := fun _ _ _ => paired_endpoint_graph_ext _ _ rfl rfl

theorem paired_endpoint_action_fixed_iff (permutation : LabelIso V V) (loops : Bool) (graph : PairedEndpointGraph V loops) :
    (pairedEndpointGraphAction V loops).act permutation graph = graph ↔
      permutation.forward graph.fst.val.fst = graph.fst.val.fst ∧
      permutation.forward graph.fst.val.snd = graph.fst.val.snd ∧ PermutationInvariant permutation graph.snd.val := by
  constructor
  · intro fixed
    have endpoints := congrArg (fun data : PairedEndpointGraph V loops => data.fst.val) fixed
    refine ⟨congrArg Prod.fst endpoints, congrArg Prod.snd endpoints, ?_⟩
    have edges := congrArg (fun data : PairedEndpointGraph V loops => data.snd.val) fixed
    intro a b
    have atForward := congrFun (congrFun edges (permutation.forward a)) (permutation.forward b)
    change graph.snd.val (permutation.backward (permutation.forward a)) (permutation.backward (permutation.forward b)) =
      graph.snd.val (permutation.forward a) (permutation.forward b) at atForward
    rw [permutation.left_inverse, permutation.left_inverse] at atForward
    exact Iff.of_eq atForward
  · rintro ⟨entry, exit, invariant⟩
    apply paired_endpoint_graph_ext _ _ (Prod.ext entry exit)
    funext a b
    apply propext
    have backwards := invariant (permutation.backward a) (permutation.backward b)
    rw [permutation.right_inverse, permutation.right_inverse] at backwards
    exact backwards

end ReducibleFlow.Formal

