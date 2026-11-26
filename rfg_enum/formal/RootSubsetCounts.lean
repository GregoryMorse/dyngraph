module
public import HeaderCounts
public import ContainedSubsets

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

noncomputable def rootSubsetGraphListing (listing : FiniteListing V) (selected : V → Prop) :
    FiniteListing (RootSubsetGraph V selected) :=
  subtypeListing (relationListing listing.elements listing.complete) _

noncomputable def RootSubsetNumber (listing : FiniteListing V) (selected : V → Prop) : Nat :=
  finiteCardinality ⟨rootSubsetGraphListing listing selected⟩

theorem subset_iso_backward_selected (iso : LabelIso V V) (P Q : V → Prop)
    (compatible : ∀ v, Q (iso.forward v) ↔ P v) (v : V) :
    P (iso.backward v) ↔ Q v := by
  have correspondence := compatible (iso.backward v)
  rw [iso.right_inverse] at correspondence
  exact correspondence.symm

noncomputable def transportRootSubsetGraph (listing : FiniteListing V) (iso : LabelIso V V)
    (P Q : V → Prop) (compatible : ∀ v, Q (iso.forward v) ↔ P v)
    (graph : RootSubsetGraph V P) : RootSubsetGraph V Q := by
  let relation := transportedRelation iso graph.val
  let labels := transportedRelationIso iso graph.val
  have strong : Strong relation := graph_iso_strong labels graph.property.1
  refine ⟨relation, strong, (fun v => graph.property.2.1 (iso.backward v)), ?_⟩
  intro v selected
  have oldSelected := (subset_iso_backward_selected iso P Q compatible v).mpr selected
  have oldValid := graph.property.2.2 (iso.backward v) oldSelected
  have hu := iso_hu labels (collapse_hu oldValid)
  change HUreducible relation (iso.forward (iso.backward v)) at hu
  rw [iso.right_inverse] at hu
  exact (finite_collapse_iff_hu listing.elements listing.complete (strong v)).mpr hu

/-- Fixed-root-subset counts are invariant under an actual subset-
preserving label permutation, including literal reduction witnesses. -/
theorem root_subset_number_relabel (listing : FiniteListing V) (iso : LabelIso V V)
    (P Q : V → Prop) (compatible : ∀ v, Q (iso.forward v) ↔ P v) :
    RootSubsetNumber listing P = RootSubsetNumber listing Q :=
  cardinality_bijection _ _ (transportRootSubsetGraph listing iso P Q compatible)
    (transportRootSubsetGraph listing iso.symm Q P (subset_iso_backward_selected iso P Q compatible))
    (fun graph => Subtype.ext (transported_relation_roundtrip iso graph.val))
    (fun graph => Subtype.ext (transported_relation_roundtrip iso.symm graph.val))

theorem root_subset_number_equal_size (listing : FiniteListing V) (P Q : V → Prop)
    (same : selectionSize listing.elements P = selectionSize listing.elements Q) :
    RootSubsetNumber listing P = RootSubsetNumber listing Q :=
  root_subset_number_relabel listing (subsetLabelIso listing P Q same) P Q
    (subset_label_iso_selected listing P Q same)

/-- The first moment's fixed one-root kernel is the actual W-family. -/
theorem root_subset_singleton_number (listing : FiniteListing V) (h : V) :
    RootSubsetNumber listing (fun v => v = h) = StrongRootNumber listing.elements.length := by
  have bridge : finiteCardinality ⟨rootSubsetGraphListing listing (fun v => v = h)⟩ =
      finiteCardinality ⟨strongRootedGraphListing listing h⟩ :=
    cardinality_bijection _ _
      (fun graph => ⟨graph.val, graph.property.1, graph.property.2.1, graph.property.2.2 h rfl⟩)
      (fun graph => ⟨graph.val, graph.property.1, graph.property.2.1,
        fun _ same => same ▸ graph.property.2.2⟩)
      (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)
  exact bridge.trans (strong_rooted_graph_count_by_size listing h)

end ReducibleFlow.Formal

