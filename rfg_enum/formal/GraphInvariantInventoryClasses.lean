module
public import MarkedPermutationInventoryConjugacy
public import RootExitGraphBurnsideModel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def MarkedRelabelingStable (marked : V → Prop) (family : (V → V → Prop) → Prop) : Prop :=
  ∀ labels : LabelIso V V, (∀ vertex, marked vertex → labels.forward vertex = vertex) →
    ∀ edges, family edges → family (transportedRelation labels edges)

theorem fixed_marked_label_inverse (marked : V → Prop) (labels : LabelIso V V)
    (fixed : ∀ vertex, marked vertex → labels.forward vertex = vertex) :
    ∀ vertex, marked vertex → labels.backward vertex = vertex := by
  intro vertex selected
  have projected := congrArg labels.backward (fixed vertex selected)
  simpa only [labels.left_inverse] using projected.symm

def graphInvariantConjugacyLabels (family : (V → V → Prop) → Prop)
    (first second : LabelIso V V) (labels : LabelIso V V)
    (forwardStable : ∀ edges, family edges → family (transportedRelation labels edges))
    (backwardStable : ∀ edges, family edges → family (transportedRelation labels.symm edges))
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex)) :
    LabelIso {graph : {edges // family edges} // PermutationInvariant first graph.val}
      {graph : {edges // family edges} // PermutationInvariant second graph.val} where
  forward graph := ⟨⟨transportedRelation labels graph.val.val, forwardStable _ graph.val.property⟩,
    transported_permutation_invariant labels first second commutes graph.property⟩
  backward graph := ⟨⟨transportedRelation labels.symm graph.val.val, backwardStable _ graph.val.property⟩,
    transported_permutation_invariant labels.symm second first
      (conjugate_backward_commutes labels first second commutes) graph.property⟩
  left_inverse := fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels graph.val.val))
  right_inverse := fun graph => Subtype.ext (Subtype.ext (transported_relation_roundtrip labels.symm graph.val.val))

theorem marked_graph_invariant_count_cycle_constant (vertices : FiniteListing V) (marked : V → Prop)
    (family : (V → V → Prop) → Prop) (stable : MarkedRelabelingStable marked family)
    (first second : LabelIso V V)
    (firstFixed : ∀ vertex, marked vertex → first.forward vertex = vertex)
    (secondFixed : ∀ vertex, marked vertex → second.forward vertex = vertex)
    (same : markedPermutationInventory vertices marked first firstFixed =
      markedPermutationInventory vertices marked second secondFixed) :
    (rootedGraphInvariantListing vertices family first).elements.length =
      (rootedGraphInvariantListing vertices family second).elements.length := by
  let labels := markedInventoryConjugacy vertices marked first second firstFixed secondFixed same
  have fixed : ∀ vertex, marked vertex → labels.forward vertex = vertex :=
    marked_inventory_conjugacy_fixed vertices marked first second firstFixed secondFixed same
  let graphs := graphInvariantConjugacyLabels family first second labels
    (stable labels fixed) (stable labels.symm (fixed_marked_label_inverse marked labels fixed))
    (marked_inventory_conjugacy_commutes vertices marked first second firstFixed secondFixed same)
  exact bijection_listing_length (rootedGraphInvariantListing vertices family first)
    (rootedGraphInvariantListing vertices family second) graphs.forward graphs.backward
    graphs.left_inverse graphs.right_inverse

theorem rooted_relabeling_marked_stable (root : V) (family : (V → V → Prop) → Prop)
    (stable : RootedRelabelingStable root family) : MarkedRelabelingStable (fun vertex => vertex = root) family := by
  intro labels fixed edges belongs
  exact stable ⟨labels, fixed root rfl⟩ edges belongs

theorem root_exit_relabeling_marked_stable (root exit : V) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) :
    MarkedRelabelingStable (fun vertex => vertex = root ∨ vertex = exit) family := by
  intro labels fixed edges belongs
  exact stable ⟨labels, fixed root (Or.inl rfl), fixed exit (Or.inr rfl)⟩ edges belongs

theorem rootFixingMarkedPoints (root : V) (labels : RootFixingLabelIso root) :
    ∀ vertex, vertex = root → labels.val.forward vertex = vertex := by
  intro vertex selected
  subst vertex
  exact labels.property

theorem rootExitFixingMarkedPoints (root exit : V) (labels : RootExitFixingLabelIso root exit) :
    ∀ vertex, vertex = root ∨ vertex = exit → labels.val.forward vertex = vertex := by
  intro vertex selected
  rcases selected with selected | selected
  · subst vertex
    exact labels.property.1
  · subst vertex
    exact labels.property.2

noncomputable def rootFixingCycleInventory (vertices : FiniteListing V) (root : V)
    (labels : RootFixingLabelIso root) : Nat → Nat :=
  markedPermutationInventory vertices (fun vertex => vertex = root) labels.val (rootFixingMarkedPoints root labels)

noncomputable def rootExitFixingCycleInventory (vertices : FiniteListing V) (root exit : V)
    (labels : RootExitFixingLabelIso root exit) : Nat → Nat :=
  markedPermutationInventory vertices (fun vertex => vertex = root ∨ vertex = exit)
    labels.val (rootExitFixingMarkedPoints root exit labels)

theorem rooted_graph_invariant_count_cycle_constant (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family)
    (first second : RootFixingLabelIso root)
    (same : rootFixingCycleInventory vertices root first = rootFixingCycleInventory vertices root second) :
    (rootedGraphInvariantListing vertices family first.val).elements.length =
      (rootedGraphInvariantListing vertices family second.val).elements.length :=
  marked_graph_invariant_count_cycle_constant vertices (fun vertex => vertex = root) family
    (rooted_relabeling_marked_stable root family stable) first.val second.val
    (rootFixingMarkedPoints root first) (rootFixingMarkedPoints root second) same

theorem root_exit_graph_invariant_count_cycle_constant (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (stable : RootExitRelabelingStable root exit family)
    (first second : RootExitFixingLabelIso root exit)
    (same : rootExitFixingCycleInventory vertices root exit first =
      rootExitFixingCycleInventory vertices root exit second) :
    (rootedGraphInvariantListing vertices family first.val).elements.length =
      (rootedGraphInvariantListing vertices family second.val).elements.length :=
  marked_graph_invariant_count_cycle_constant vertices (fun vertex => vertex = root ∨ vertex = exit) family
    (root_exit_relabeling_marked_stable root exit family stable) first.val second.val
    (rootExitFixingMarkedPoints root exit first) (rootExitFixingMarkedPoints root exit second) same

end ReducibleFlow.Formal

