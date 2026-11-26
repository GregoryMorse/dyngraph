module
public import LayerOptionalEdgeBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w}

open Classical

theorem layer_optional_edges_ext {V : Type q} (first second : LayerOptionalEdges F V)
    (free : first.freeEdges = second.freeEdges) (direct : first.direct = second.direct) : first = second := by
  cases first
  cases second
  cases free
  cases direct
  rfl

/-- A fixed focus map and an actual prefix of placed layers. Position
zero means not yet placed. Every forced predecessor of a placed target
must have been placed strictly earlier, as required by a transition. -/
structure LayerPrefixPlan (C : Type u) (F : Type w) where
  focus : C → Option C
  acyclic : Acyclic (fun a b => focus a = some b)
  position : Sum C F → Nat
  depth : Nat
  bounded : ∀ v, position v ≤ depth
  ret : Option F
  focusEarlier : ∀ a c, focus a = some c → 0 < position (.inl c) →
    0 < position (.inl a) ∧ position (.inl a) < position (.inl c)

abbrev LayerPlacedNode (plan : LayerPrefixPlan C F) := {v : Sum C F // 0 < plan.position v}

noncomputable def layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerPlacedNode plan) :=
  subtypeListing (sumListing cones frees) (fun v => 0 < plan.position v)

def layerPrefixForced (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) (c : C) : Prop :=
  match target.val with
  | .inl t => plan.focus c = some t
  | .inr _ => False

noncomputable def layerPrefixProfile (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) :
    LayerIncomingProfile C F where
  forced := layerPrefixForced plan target
  previousCones := fun c => 0 < plan.position (.inl c) ∧
    plan.position (.inl c) + 1 = plan.position target.val
  previousFrees := fun f => 0 < plan.position (.inr f) ∧
    plan.position (.inr f) + 1 = plan.position target.val
  eligibleFrees := fun f => 0 < plan.position (.inr f) ∧
    plan.position (.inr f) < plan.position target.val ∧ plan.ret ≠ some f
  first := decide (plan.position target.val = 1)

theorem layer_prefix_forced_earlier (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan)
    (c : C) (forced : layerPrefixForced plan target c) :
    0 < plan.position (.inl c) ∧ plan.position (.inl c) < plan.position target.val := by
  rcases target with ⟨node, active⟩
  cases node with
  | inl t => exact plan.focusEarlier c t forced active
  | inr f => exact False.elim forced

def layerPrefixGraphFromOptional (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) :
    Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop
  | _, none => False
  | none, some target => data.val.direct target = true
  | some source, some target => match source.val with
    | .inl c => layerPrefixForced plan target c
    | .inr f => data.val.freeEdges f target

/-- Independent graph specification, not a count defined by a recurrence.
Cone arcs are the fixed focus arcs; free arcs go only to later layers,
and the optional return never emits. The virtual root emits the direct set. -/
def LayerPrefixGraphSpec (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  (∀ source, ¬ E source none) ∧
    ∀ source target : LayerPlacedNode plan, match source.val with
    | .inl c => E (some source) (some target) ↔ layerPrefixForced plan target c
    | .inr f => E (some source) (some target) → (layerPrefixProfile plan target).eligibleFrees f

abbrev LayerPrefixGraphFamily (plan : LayerPrefixPlan C F) :=
  {E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop // LayerPrefixGraphSpec plan E}

noncomputable def layerPrefixGraphListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerPrefixGraphFamily plan) :=
  subtypeListing (relationListing (optionListing (layerPlacedNodeListing cones frees plan)).elements
    (optionListing (layerPlacedNodeListing cones frees plan)).complete) (LayerPrefixGraphSpec plan)

theorem layer_prefix_optional_graph_spec (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) :
    LayerPrefixGraphSpec plan (layerPrefixGraphFromOptional plan data) := by
  constructor
  · intro source edge
    cases source <;> exact edge
  · intro ⟨source, active⟩ target
    cases source with
    | inl c => exact Iff.rfl
    | inr f => exact data.property f target

noncomputable def layerPrefixOptionalFromGraph (plan : LayerPrefixPlan C F)
    (graph : LayerPrefixGraphFamily plan) : LayerEligibleOptionalEdges (layerPrefixProfile plan) := by
  let edges := fun f (target : LayerPlacedNode plan) =>
    if active : 0 < plan.position (.inr f) then graph.val (some ⟨.inr f, active⟩) (some target) else False
  refine ⟨⟨edges, fun target => decide (graph.val none (some target))⟩, ?_⟩
  intro f target edge
  dsimp only [edges] at edge
  by_cases active : 0 < plan.position (.inr f)
  · rw [dif_pos active] at edge
    exact graph.property.2 ⟨.inr f, active⟩ target edge
  · rw [dif_neg active] at edge
    exact False.elim edge

theorem layer_prefix_optional_graph_inverse (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) :
    layerPrefixOptionalFromGraph plan ⟨layerPrefixGraphFromOptional plan data,
      layer_prefix_optional_graph_spec plan data⟩ = data := by
  apply Subtype.ext
  apply layer_optional_edges_ext
  · funext f target
    apply propext
    change (if active : 0 < plan.position (.inr f) then
      layerPrefixGraphFromOptional plan data (some ⟨.inr f, active⟩) (some target) else False) ↔
        data.val.freeEdges f target
    by_cases active : 0 < plan.position (.inr f)
    · rw [dif_pos active]
      rfl
    · rw [dif_neg active]
      exact ⟨False.elim, fun edge => False.elim (active (data.property f target edge).1)⟩
  · funext target
    cases shape : data.val.direct target <;>
      simp [layerPrefixOptionalFromGraph, layerPrefixGraphFromOptional, shape]

theorem layer_prefix_graph_optional_inverse (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan) :
    layerPrefixGraphFromOptional plan (layerPrefixOptionalFromGraph plan graph) = graph.val := by
  funext source target
  apply propext
  cases target with
  | none =>
    constructor
    · intro impossible
      cases source <;> exact False.elim impossible
    · intro edge
      exact False.elim (graph.property.1 source edge)
  | some target =>
    cases source with
    | none =>
      change decide (graph.val none (some target)) = true ↔ graph.val none (some target)
      simp
    | some source =>
      rcases source with ⟨node, active⟩
      cases node with
      | inl c => exact (graph.property.2 ⟨.inl c, active⟩ target).symm
      | inr f =>
        change (if h : 0 < plan.position (.inr f) then
          graph.val (some ⟨.inr f, h⟩) (some target) else False) ↔ _
        rw [dif_pos active]

noncomputable def layerPrefixOptionalGraphLabels (plan : LayerPrefixPlan C F) :
    LabelIso (LayerEligibleOptionalEdges (layerPrefixProfile plan)) (LayerPrefixGraphFamily plan) where
  forward := fun data => ⟨layerPrefixGraphFromOptional plan data, layer_prefix_optional_graph_spec plan data⟩
  backward := layerPrefixOptionalFromGraph plan
  left_inverse := layer_prefix_optional_graph_inverse plan
  right_inverse := fun graph => Subtype.ext (layer_prefix_graph_optional_inverse plan graph)

def layerPrefixVertexRank (plan : LayerPrefixPlan C F) : Option (LayerPlacedNode plan) → Nat
  | none => 0
  | some v => plan.position v.val

theorem layer_prefix_edge_strict_rank (plan : LayerPrefixPlan C F) (graph : LayerPrefixGraphFamily plan)
    (source target : Option (LayerPlacedNode plan)) (edge : graph.val source target) :
    layerPrefixVertexRank plan source < layerPrefixVertexRank plan target := by
  cases target with
  | none => exact False.elim (graph.property.1 source edge)
  | some target =>
    cases source with
    | none => exact target.property
    | some source =>
      rcases source with ⟨node, active⟩
      cases node with
      | inl c => exact (layer_prefix_forced_earlier plan target c
          ((graph.property.2 ⟨.inl c, active⟩ target).mp edge)).2
      | inr f => exact ((graph.property.2 ⟨.inr f, active⟩ target) edge).2.1

end ReducibleFlow.Formal

