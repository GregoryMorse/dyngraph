module
public import MarkedSourceReachability

@[expose] public section

/-! BOTH whole inverse maps for cuts containing the marked root SCC.
Other source-SCC ORBITS are selected freely, with the actual root-source
guard retained; no unsupported/root-not-source graphs are discarded. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev MarkedSccSourceCut (permutation : LabelIso V V) (E : V → V → Prop) (root : V) :=
  {cut : SccSourceInvariantCut permutation E // cut.val.val root}

abbrev OtherSccSourceOrbit (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) (root : V) :=
  {orbit : SccSourceOrbit permutation E invariant // orbit ≠ sccSourceVertexOrbit permutation E invariant root}

abbrev MarkedSccSourceChoices (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) (root : V) :=
  {chosen : OtherSccSourceOrbit permutation E invariant root → Prop //
    Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))
      (sccSourceVertexOrbit permutation E invariant root) ∧
    ∀ orbit, chosen orbit → Source (PermutationOrbitRelation (Condensation E)
      (sccSourceComponentPermutation permutation E invariant)) orbit.val}

def markedSccSourceCutToChoices {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) {root : V} (cut : MarkedSccSourceCut permutation E root) :
    MarkedSccSourceChoices permutation E invariant root :=
  ⟨fun orbit => (sccSourceCutToChoices invariant cut.val).val orbit.val,
    (sccSourceCutToChoices invariant cut.val).property _ cut.property,
    fun _orbit chosen => (sccSourceCutToChoices invariant cut.val).property _ chosen⟩

noncomputable def markedSccSourceExtendChoices {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) {root : V}
    (chosen : MarkedSccSourceChoices permutation E invariant root) : SccSourceOrbitChoices permutation E invariant := by
  classical
  refine ⟨fun orbit => if different : orbit ≠ sccSourceVertexOrbit permutation E invariant root then
    chosen.val ⟨orbit, different⟩ else True, ?_⟩
  intro orbit selected
  by_cases different : orbit ≠ sccSourceVertexOrbit permutation E invariant root
  · rw [dite_eq_left different] at selected
    exact chosen.property.2 ⟨orbit, different⟩ selected
  · have same := Classical.byContradiction different
    subst orbit
    exact chosen.property.1

noncomputable def markedSccSourceChoicesToCut {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) {root : V}
    (chosen : MarkedSccSourceChoices permutation E invariant root) : MarkedSccSourceCut permutation E root :=
  ⟨sccSourceChoicesToCut invariant (markedSccSourceExtendChoices invariant chosen), by
    classical
    change (if different : sccSourceVertexOrbit permutation E invariant root ≠
      sccSourceVertexOrbit permutation E invariant root then chosen.val ⟨_, different⟩ else True)
    rw [dite_eq_right (fun different => different rfl)]
    exact True.intro⟩

theorem marked_scc_source_cut_choices_roundtrip {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) {root : V}
    (chosen : MarkedSccSourceChoices permutation E invariant root) :
    markedSccSourceCutToChoices invariant (markedSccSourceChoicesToCut invariant chosen) = chosen := by
  classical
  apply Subtype.ext
  funext orbit
  change (sccSourceCutToChoices invariant (sccSourceChoicesToCut invariant
    (markedSccSourceExtendChoices invariant chosen))).val orbit.val = chosen.val orbit
  rw [scc_source_cut_choices_roundtrip]
  change (if different : orbit.val ≠ sccSourceVertexOrbit permutation E invariant root then
    chosen.val ⟨orbit.val, different⟩ else True) = chosen.val orbit
  rw [dite_eq_left orbit.property]

theorem marked_scc_source_choices_cut_roundtrip {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) {root : V} (cut : MarkedSccSourceCut permutation E root) :
    markedSccSourceChoicesToCut invariant (markedSccSourceCutToChoices invariant cut) = cut := by
  classical
  have extension : markedSccSourceExtendChoices invariant (markedSccSourceCutToChoices invariant cut) =
      sccSourceCutToChoices invariant cut.val := by
    apply Subtype.ext
    funext orbit
    change (if different : orbit ≠ sccSourceVertexOrbit permutation E invariant root then
      (sccSourceCutToChoices invariant cut.val).val orbit else True) = (sccSourceCutToChoices invariant cut.val).val orbit
    by_cases different : orbit ≠ sccSourceVertexOrbit permutation E invariant root
    · rw [dite_eq_left different]
    · have same := Classical.byContradiction different
      subst orbit
      rw [dite_eq_right (fun different => different rfl)]
      apply propext
      exact ⟨fun _ => cut.property, fun _ => True.intro⟩
  apply Subtype.ext
  change sccSourceChoicesToCut invariant (markedSccSourceExtendChoices invariant
    (markedSccSourceCutToChoices invariant cut)) = cut.val
  rw [extension, scc_source_choices_cut_roundtrip]

noncomputable def markedSccSourceCutChoiceLabels (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) (root : V) :
    LabelIso (MarkedSccSourceCut permutation E root) (MarkedSccSourceChoices permutation E invariant root) where
  forward := markedSccSourceCutToChoices invariant
  backward := markedSccSourceChoicesToCut invariant
  left_inverse := marked_scc_source_choices_cut_roundtrip invariant
  right_inverse := marked_scc_source_cut_choices_roundtrip invariant

noncomputable def markedSccSourceCutListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (root : V) : FiniteListing (MarkedSccSourceCut permutation E root) :=
  subtypeListing (sccSourceInvariantCutListing vertices permutation E) _

noncomputable def otherSccSourceOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V) :
    FiniteListing (OtherSccSourceOrbit permutation E invariant root) :=
  subtypeListing (sccSourceOrbitListing vertices permutation E invariant) _

noncomputable def markedSccSourceChoicesListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V) :
    FiniteListing (MarkedSccSourceChoices permutation E invariant root) :=
  subtypeListing (predicateListing (otherSccSourceOrbitListing vertices permutation E invariant root).elements
    (otherSccSourceOrbitListing vertices permutation E invariant root).complete) _

theorem marked_scc_source_whole_weighted_choices (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V)
    (weight : MarkedSccSourceCut permutation E root → Int) :
    ((markedSccSourceCutListing vertices permutation E root).elements.map weight).sum =
      ((markedSccSourceChoicesListing vertices permutation E invariant root).elements.map
        (fun chosen => weight (markedSccSourceChoicesToCut invariant chosen))).sum :=
  weighted_sum_relabel_integer _ _ (markedSccSourceCutChoiceLabels permutation E invariant root) _ _
    (fun cut => congrArg weight (marked_scc_source_choices_cut_roundtrip invariant cut).symm)

end ReducibleFlow.Formal

