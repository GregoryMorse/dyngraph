module
public import ActualExitFamilyBurnside
public import SourceSinkBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem root_exit_two_vertex_labels_identity (entry : Fin 1)
    (labels : RootExitFixingLabelIso (some entry) (none : Option (Fin 1))) :
    ∀ vertex, labels.val.forward vertex = vertex := by
  intro vertex
  cases vertex with
  | none => exact labels.property.2
  | some vertex =>
    have same : vertex = entry := Fin.ext (by
      have firstBound := vertex.isLt
      have secondBound := entry.isLt
      omega)
    subst vertex
    exact labels.property.1

theorem actual_source_sink_two_vertex_fixed_count (entry : Fin 1)
    (labels : RootExitFixingLabelIso (some entry) (none : Option (Fin 1))) :
    (rootedGraphInvariantListing (optionListing (finListing 1))
      (fun edges => Loopless edges ∧ RootedSourceSink (some entry) none edges) labels.val).elements.length = 1 := by
  let fixed := rootedGraphInvariantListing (optionListing (finListing 1))
    (fun edges => Loopless edges ∧ RootedSourceSink (some entry) none edges) labels.val
  let population := freshSourceSinkGraphListing (finListing 1) entry
  have counted := bijection_listing_length fixed population (fun graph => graph.val)
    (fun graph => ⟨graph, by
      intro first second
      rw [root_exit_two_vertex_labels_identity entry labels first,
        root_exit_two_vertex_labels_identity entry labels second]⟩)
    (fun _ => Subtype.ext rfl) (fun _ => rfl)
  have single := fresh_source_sink_singleton_count (finListing 1) entry (fun vertex => Fin.ext (by
    have firstBound := vertex.isLt
    have secondBound := entry.isLt
    omega))
  rw [cardinality_from_listing _ (freshSourceSinkGraphListing (finListing 1) entry)] at single
  exact counted.trans single

end ReducibleFlow.Formal


