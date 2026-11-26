module
public import SccSourceCuts
public import ComponentAutomorphisms
public import EquivariantSourceOrbitSieve

@[expose] public section

/-! Both full inverse maps between literal invariant source cuts and
subsets of the ACTUAL graph-dependent source-SCC permutation orbits. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def sccSourceComponentPermutation (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) : LabelIso (Component E) (Component E) :=
  (permutationInvariantGraphIso permutation E invariant).componentLabels

theorem scc_source_condensation_invariant (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) :
    PermutationInvariant (sccSourceComponentPermutation permutation E invariant) (Condensation E) :=
  component_iso_condensation (permutationInvariantGraphIso permutation E invariant)

abbrev SccSourceOrbit (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) :=
  PermutationOrbit (sccSourceComponentPermutation permutation E invariant)

def sccSourceVertexOrbit (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) (v : V) : SccSourceOrbit permutation E invariant :=
  permutationOrbitOf (sccSourceComponentPermutation permutation E invariant) (componentOf E v)

theorem scc_source_vertex_orbit_forward (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) (v : V) :
    sccSourceVertexOrbit permutation E invariant (permutation.forward v) =
      sccSourceVertexOrbit permutation E invariant v :=
  permutation_orbit_forward (sccSourceComponentPermutation permutation E invariant) (componentOf E v)

abbrev SccSourceInvariantCut (permutation : LabelIso V V) (E : V → V → Prop) :=
  {selected : InvariantPredicate permutation // SccSourceCut E selected.val}

abbrev SccSourceOrbitChoices (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) :=
  {chosen : SccSourceOrbit permutation E invariant → Prop //
    ∀ orbit, chosen orbit → Source
      (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant)) orbit}

def sccSourceCutComponentMark {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (cut : SccSourceInvariantCut permutation E) :
    InvariantPredicate (sccSourceComponentPermutation permutation E invariant) :=
  ⟨Quotient.lift cut.val.val (fun a b same =>
      propext (((scc_source_cut_union_iff E cut.val.val).mp cut.property).1 a b same)), by
    intro component
    induction component using Quotient.inductionOn with
    | h v => exact cut.val.property v⟩

def sccSourceCutToChoices {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (cut : SccSourceInvariantCut permutation E) :
    SccSourceOrbitChoices permutation E invariant :=
  ⟨(invariantPredicateOrbitLabels (sccSourceComponentPermutation permutation E invariant)).forward
      (sccSourceCutComponentMark invariant cut), by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h component =>
      induction component using Quotient.inductionOn with
      | h v =>
        intro chosen
        exact (permutation_orbit_source_iff (scc_source_condensation_invariant permutation E invariant)
          (componentOf E v)).mpr (((scc_source_cut_union_iff E cut.val.val).mp cut.property).2 v chosen)⟩

def sccSourceChoicesToCut {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (chosen : SccSourceOrbitChoices permutation E invariant) :
    SccSourceInvariantCut permutation E :=
  ⟨⟨fun v => chosen.val (sccSourceVertexOrbit permutation E invariant v), fun v =>
    Iff.of_eq (congrArg chosen.val (scc_source_vertex_orbit_forward permutation E invariant v)).symm⟩,
    (scc_source_cut_union_iff E _).mpr ⟨fun _a _b same =>
      Iff.of_eq (congrArg (fun component => chosen.val
        (permutationOrbitOf (sccSourceComponentPermutation permutation E invariant) component))
          (component_eq_iff.mpr same)), fun v selected =>
      (permutation_orbit_source_iff (scc_source_condensation_invariant permutation E invariant)
        (componentOf E v)).mp (chosen.property _ selected)⟩⟩

theorem scc_source_choices_cut_roundtrip {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (cut : SccSourceInvariantCut permutation E) :
    sccSourceChoicesToCut invariant (sccSourceCutToChoices invariant cut) = cut :=
  Subtype.ext (Subtype.ext rfl)

theorem scc_source_cut_choices_roundtrip {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (chosen : SccSourceOrbitChoices permutation E invariant) :
    sccSourceCutToChoices invariant (sccSourceChoicesToCut invariant chosen) = chosen := by
  apply Subtype.ext
  funext orbit
  induction orbit using Quotient.inductionOn with
  | h component => induction component using Quotient.inductionOn with | h _ => rfl

def sccSourceCutOrbitChoiceLabels (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) :
    LabelIso (SccSourceInvariantCut permutation E) (SccSourceOrbitChoices permutation E invariant) where
  forward := sccSourceCutToChoices invariant
  backward := sccSourceChoicesToCut invariant
  left_inverse := scc_source_choices_cut_roundtrip invariant
  right_inverse := scc_source_cut_choices_roundtrip invariant

noncomputable def sccSourceOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) :
    FiniteListing (SccSourceOrbit permutation E invariant) :=
  quotientListing (quotientListing vertices (sccSetoid E))
    (permutationOrbitSetoid (sccSourceComponentPermutation permutation E invariant))

noncomputable def sccSourceInvariantCutListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) : FiniteListing (SccSourceInvariantCut permutation E) :=
  subtypeListing (invariantPredicateListing vertices permutation) _

noncomputable def sccSourceOrbitChoicesListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) :
    FiniteListing (SccSourceOrbitChoices permutation E invariant) :=
  subtypeListing (predicateListing (sccSourceOrbitListing vertices permutation E invariant).elements
    (sccSourceOrbitListing vertices permutation E invariant).complete) _

theorem scc_source_cut_whole_weighted_choices (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E)
    (weight : SccSourceInvariantCut permutation E → Int) :
    ((sccSourceInvariantCutListing vertices permutation E).elements.map weight).sum =
      ((sccSourceOrbitChoicesListing vertices permutation E invariant).elements.map (fun chosen =>
        weight (sccSourceChoicesToCut invariant chosen))).sum :=
  weighted_sum_relabel_integer _ _ (sccSourceCutOrbitChoiceLabels permutation E invariant) _ _
    (fun cut => congrArg weight (scc_source_choices_cut_roundtrip invariant cut).symm)

end ReducibleFlow.Formal

