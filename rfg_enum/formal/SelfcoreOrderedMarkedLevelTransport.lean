module
public import SelfcoreOrderedListingTransport

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
universe u v

noncomputable def selfcoreOrderedMarkedStateRelabel (state : MarkedStrongState.{u}) {C : Type v}
    (labels : LabelIso state.carrier C) : MarkedStrongState.{v} := by
  let vertices := selfcoreOrderedListingRelabel state.vertices labels
  let graph := transportedRelationIso labels state.relation
  have strong := graph_iso_strong graph state.strong
  have valid := (finite_graph_iso_collapse_iff state.vertices vertices graph state.header
    (state.strong state.header)).mp state.headerValid
  exact ⟨C,vertices,transportedRelation labels state.relation,labels.forward state.header,
    (fun a => state.marks (labels.backward a)),strong,valid⟩

noncomputable def selfcoreOrderedMarkedStateGraphIso (state : MarkedStrongState.{u}) {C : Type v}
    (labels : LabelIso state.carrier C) :
    GraphIso state.relation (selfcoreOrderedMarkedStateRelabel state labels).relation :=
  transportedRelationIso labels state.relation

noncomputable def selfcoreOrderedMarkedLevelLabels (state : MarkedStrongState.{u}) {C : Type v}
    (labels : LabelIso state.carrier C) :
    LabelIso (MarkedLevelVertex state) (MarkedLevelVertex (selfcoreOrderedMarkedStateRelabel state labels)) :=
  ((selfcoreOrderedMarkedStateGraphIso state labels).deleted state.header).componentLabels

theorem selfcore_ordered_marked_level_ALL_physical_label_coordinates
    (state : MarkedStrongState.{u}) {C : Type v} (labels : LabelIso state.carrier C) (a : state.carrier) :
    (selfcoreOrderedMarkedLevelLabels state labels).forward (markedLevelLabel state a)=
      markedLevelLabel (selfcoreOrderedMarkedStateRelabel state labels) (labels.forward a) := rfl

theorem selfcore_ordered_marked_level_QUOTIENT_listing_order_exact
    (state : MarkedStrongState.{u}) {C : Type v} (labels : LabelIso state.carrier C) :
    (markedLevelVertices state).elements.map (selfcoreOrderedMarkedLevelLabels state labels).forward=
      (markedLevelVertices (selfcoreOrderedMarkedStateRelabel state labels)).elements := by
  let level := selfcoreOrderedMarkedLevelLabels state labels
  change (uniqueList (state.vertices.elements.map (markedLevelLabel state))).map level.forward=
    uniqueList ((state.vertices.elements.map labels.forward).map
      (markedLevelLabel (selfcoreOrderedMarkedStateRelabel state labels)))
  rw [selfcore_ordered_uniqueList_map level.forward (label_iso_injective level)]
  have firstMap : (state.vertices.elements.map (markedLevelLabel state)).map level.forward=
      state.vertices.elements.map (fun a => level.forward (markedLevelLabel state a)) := List.map_map
  have secondMap : (state.vertices.elements.map labels.forward).map
      (markedLevelLabel (selfcoreOrderedMarkedStateRelabel state labels))=
      state.vertices.elements.map (fun a => markedLevelLabel (selfcoreOrderedMarkedStateRelabel state labels) (labels.forward a)) := List.map_map
  have middle := List.map_congr_left (l := state.vertices.elements) (fun a _ =>
    selfcore_ordered_marked_level_ALL_physical_label_coordinates state labels a)
  exact congrArg uniqueList (firstMap.trans (middle.trans secondMap.symm))

theorem selfcore_ordered_marked_level_ALL_native_numeric_coordinates
    (state : MarkedStrongState.{u}) {C : Type v} (labels : LabelIso state.carrier C) (q : MarkedLevelVertex state) :
    ((listingLabelIso (markedLevelVertices (selfcoreOrderedMarkedStateRelabel state labels))).forward
      ((selfcoreOrderedMarkedLevelLabels state labels).forward q)).val=
      ((listingLabelIso (markedLevelVertices state)).forward q).val :=
  selfcore_ordered_listing_ALL_numeric_coordinates _ _ _
    (selfcore_ordered_marked_level_QUOTIENT_listing_order_exact state labels) q

end ReducibleFlow.Formal

