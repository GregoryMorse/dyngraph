module
public import PointedRootReachNativeCounts
public import ActualRootedFamilyBurnside

@[expose] public section

/-! Full symmetric-group action on literal graph/physical-entry pairs.
Its actual fixed points are exactly the previously counted whole family. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev EntryReachGraph (V : Type u) (loops : Bool) :=
  (root : V) × {E : V → V → Prop // sccSourceLoopFamily loops E ∧ Flow E root}

noncomputable def entryReachGraphListing (vertices : FiniteListing V) (loops : Bool) : FiniteListing (EntryReachGraph V loops) :=
  sigmaListing vertices (fun root => rootedGraphFamilyListing vertices (fun E => sccSourceLoopFamily loops E ∧ Flow E root))

theorem entry_reach_graph_ext {loops : Bool} (first second : EntryReachGraph V loops)
    (roots : first.fst = second.fst) (edges : first.snd.val = second.snd.val) : first = second := by
  obtain ⟨h, ⟨E, validE⟩⟩ := first
  obtain ⟨j, ⟨F, validF⟩⟩ := second
  change h = j at roots
  subst j
  change E = F at edges
  subst F
  rfl

def entryReachGraphTransport (labels : LabelIso V V) (loops : Bool) (graph : EntryReachGraph V loops) : EntryReachGraph V loops :=
  ⟨labels.forward graph.fst, ⟨transportedRelation labels graph.snd.val, ⟨by
    cases loops with
    | true => exact True.intro
    | false => exact fun v edge => graph.snd.property.1 (labels.backward v) edge,
    iso_flow (transportedRelationIso labels graph.snd.val) graph.snd.property.2⟩⟩⟩

def entryReachGraphAction (V : Type u) (loops : Bool) : FiniteGroupAction (LabelIso V V) (EntryReachGraph V loops) where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act := fun labels => entryReachGraphTransport labels loops
  one_act := fun _ => entry_reach_graph_ext _ _ rfl rfl
  multiply_act := fun _ _ _ => entry_reach_graph_ext _ _ rfl rfl

theorem entry_reach_action_fixed_iff (permutation : LabelIso V V) (loops : Bool) (graph : EntryReachGraph V loops) :
    (entryReachGraphAction V loops).act permutation graph = graph ↔
      permutation.forward graph.fst = graph.fst ∧ PermutationInvariant permutation graph.snd.val := by
  constructor
  · intro fixed
    refine ⟨congrArg Sigma.fst fixed, ?_⟩
    have edges := congrArg (fun data : EntryReachGraph V loops => data.snd.val) fixed
    intro a b
    have atForward := congrFun (congrFun edges (permutation.forward a)) (permutation.forward b)
    change graph.snd.val (permutation.backward (permutation.forward a)) (permutation.backward (permutation.forward b)) =
      graph.snd.val (permutation.forward a) (permutation.forward b) at atForward
    rw [permutation.left_inverse, permutation.left_inverse] at atForward
    exact Iff.of_eq atForward
  · rintro ⟨root, invariant⟩
    apply entry_reach_graph_ext _ _ root
    funext a b
    apply propext
    have backwards := invariant (permutation.backward a) (permutation.backward b)
    rw [permutation.right_inverse, permutation.right_inverse] at backwards
    exact backwards

def entryReachFixedGraphLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso {graph : EntryReachGraph V loops // (entryReachGraphAction V loops).act permutation graph = graph}
      (PointedRootReachFixedGraph permutation loops) where
  forward graph := ⟨⟨graph.val.fst, ((entry_reach_action_fixed_iff permutation loops graph.val).mp graph.property).1⟩,
    ⟨⟨⟨graph.val.snd.val, graph.val.snd.property.1⟩,
      ((entry_reach_action_fixed_iff permutation loops graph.val).mp graph.property).2⟩, graph.val.snd.property.2⟩⟩
  backward graph := ⟨⟨graph.fst.val, ⟨graph.snd.val.val.val, graph.snd.val.val.property, graph.snd.property⟩⟩,
    (entry_reach_action_fixed_iff permutation loops _).mpr ⟨graph.fst.property, graph.snd.val.property⟩⟩
  left_inverse _ := Subtype.ext (entry_reach_graph_ext _ _ rfl rfl)
  right_inverse _ := pointed_root_reach_fixed_graph_ext _ _ rfl rfl

theorem entry_reach_whole_action_fixed_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (groupActionFixedPointListing (entryReachGraphAction V loops) (entryReachGraphListing vertices loops) permutation).elements.length =
      finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ := by
  rw [cardinality_from_listing _ (pointedRootReachFixedGraphListing vertices permutation loops)]
  exact bijection_listing_length _ _ (entryReachFixedGraphLabels permutation loops).forward
    (entryReachFixedGraphLabels permutation loops).backward (entryReachFixedGraphLabels permutation loops).left_inverse
    (entryReachFixedGraphLabels permutation loops).right_inverse

end ReducibleFlow.Formal

