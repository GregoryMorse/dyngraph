module
public import EndpointSinkGraphProduct

@[expose] public section

/-! Lossless original sink labels inside the disjoint source complement.
The source cut supplies exactly the missing no-exit-to-source clause. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def endpointSinkComplementLabels (source sink : V → Prop) (disjoint : ∀ v, source v → ¬ sink v) :
    LabelIso {v : {v : V // ¬ source v} // sink v.val} {v : V // sink v} where
  forward v := ⟨v.val.val, v.property⟩
  backward v := ⟨⟨v.val, fun member => disjoint v.val member v.property⟩, v.property⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext rfl

def endpointSinkComplementGraphIso (E : V → V → Prop) (source sink : V → Prop)
    (disjoint : ∀ v, source v → ¬ sink v) :
    GraphIso (inducedRelation (inducedRelation E (fun v => ¬ source v)) (fun v => sink v.val)) (inducedRelation E sink) where
  forward := (endpointSinkComplementLabels source sink disjoint).forward
  backward := (endpointSinkComplementLabels source sink disjoint).backward
  left_inverse := (endpointSinkComplementLabels source sink disjoint).left_inverse
  right_inverse := (endpointSinkComplementLabels source sink disjoint).right_inverse
  edge_iff _ _ := Iff.rfl

theorem endpoint_sink_cut_source_complement_iff (E : V → V → Prop) (source sink : V → Prop)
    (disjoint : ∀ v, source v → ¬ sink v) (sourceCut : SccSourceCut E source) :
    SccSinkCut E sink ↔ SccSinkCut (inducedRelation E (fun v => ¬ source v)) (fun v => sink v.val) := by
  let labels := endpointSinkComplementGraphIso E source sink disjoint
  constructor
  · intro cut
    refine ⟨fun a b edge => (iso_scc_iff labels).mpr (cut.1 (labels.forward a) (labels.forward b) edge), ?_⟩
    intro a b selected outside
    exact cut.2 a.val b.val selected outside
  · intro cut
    refine ⟨fun a b edge => (iso_scc_iff labels.symm).mpr (cut.1 (labels.backward a) (labels.backward b) edge), ?_⟩
    intro a b selected outside
    have aOutside : ¬ source a := fun member => disjoint a member selected
    by_cases bSelected : source b
    · exact sourceCut.2 a b aOutside bSelected
    · exact cut.2 ⟨a, aOutside⟩ ⟨b, bSelected⟩ selected outside

theorem endpoint_sink_complement_permutation_commutes (permutation : LabelIso V V)
    (source sink : InvariantPredicate permutation) (disjoint : ∀ v, source.val v → ¬ sink.val v)
    (v : {v : {v : V // ¬ source.val v} // sink.val v.val}) :
    (endpointSinkComplementLabels source.val sink.val disjoint).forward
      ((invariantSubsetPermutation (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
        (invariantPredicateRestriction permutation (complementInvariantPredicate permutation source) sink)).forward v) =
      (invariantSubsetPermutation permutation sink).forward
        ((endpointSinkComplementLabels source.val sink.val disjoint).forward v) := Subtype.ext rfl

end ReducibleFlow.Formal

