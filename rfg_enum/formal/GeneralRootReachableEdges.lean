module
public import OeisBaselineFamilies
public import SelectedCounting
public import SigmaCounting

@[expose] public section

/-! Exact unrestricted loopless digraph coordinates. Free slots are ALL
outgoing non-diagonal edges of vertices outside the root-reachable set. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev GeneralLooplessGraph (V : Type u) := {E : V → V → Prop // Loopless E}
abbrev GeneralRootedCfg (V : Type u) (h : V) := {E : V → V → Prop // oeisBaselineSimpleRooted E h}

noncomputable def generalLooplessGraphListing (vertices : FiniteListing V) : FiniteListing (GeneralLooplessGraph V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def generalRootedCfgListing (vertices : FiniteListing V) (h : V) : FiniteListing (GeneralRootedCfg V h) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

def GeneralRootFreeEdge (selected : V → Prop) :=
  {pair : V × V // ¬ selected pair.fst ∧ pair.fst ≠ pair.snd}

noncomputable def generalRootFreeEdgeListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (GeneralRootFreeEdge selected) :=
  subtypeListing (productListing vertices vertices) _

def generalRootFreeEdgeRowLabels (selected : V → Prop) :
    LabelIso (GeneralRootFreeEdge selected) (Sigma (fun tail : {v : V // ¬ selected v} => {v : V // v ≠ tail.val})) where
  forward pair := ⟨⟨pair.val.fst, pair.property.1⟩, ⟨pair.val.snd, Ne.symm pair.property.2⟩⟩
  backward pair := ⟨(pair.fst.val, pair.snd.val), pair.fst.property, Ne.symm pair.snd.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse pair := by cases pair; rfl

theorem general_root_free_edge_slot_count (vertices : FiniteListing V) (selected : V → Prop) :
    (generalRootFreeEdgeListing vertices selected).elements.length =
      (subtypeListing vertices (fun v => ¬ selected v)).elements.length * (vertices.elements.length - 1) := by
  let tails := subtypeListing vertices (fun v => ¬ selected v)
  let rows := sigmaListing tails (fun tail => subtypeListing vertices (fun v => v ≠ tail.val))
  let labels := generalRootFreeEdgeRowLabels selected
  have counted := bijection_listing_length (generalRootFreeEdgeListing vertices selected) rows
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  change _ = (listSigma tails.elements (fun tail =>
    (subtypeListing vertices (fun v => v ≠ tail.val)).elements)).length at counted
  rw [listSigma_length] at counted
  have sizes : (tails.elements.map (fun tail => (subtypeListing vertices (fun v => v ≠ tail.val)).elements.length)).sum =
      (tails.elements.map (fun _ => vertices.elements.length - 1)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro tail _
    exact allowed_one_length vertices tail.val
  exact counted.trans (sizes.trans (sum_map_constant _ _))

noncomputable def generalRootFreeBitsListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (GeneralRootFreeEdge selected → Prop) :=
  predicateListing (generalRootFreeEdgeListing vertices selected).elements (generalRootFreeEdgeListing vertices selected).complete

theorem general_root_free_bits_count (vertices : FiniteListing V) (selected : V → Prop) :
    finiteCardinality ⟨generalRootFreeBitsListing vertices selected⟩ =
      2 ^ ((subtypeListing vertices (fun v => ¬ selected v)).elements.length * (vertices.elements.length - 1)) := by
  rw [cardinality_predicates (generalRootFreeEdgeListing vertices selected), general_root_free_edge_slot_count]

end ReducibleFlow.Formal

