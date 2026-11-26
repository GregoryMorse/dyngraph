module
public import DoubleMarkedCutOverlap

@[expose] public section

/-! Actual internal SCC permutation-orbit counts, preserved by full graph
reversal and additive across the disjoint source/sink/intersection regions. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def endpointSelectedSccOrbitCount (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E)
    (selected : InvariantPredicate permutation) : Nat :=
  sccSourceGraphOrbitCount (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected)
    (inducedRelation E selected.val) (sccSourceInducedInvariant invariant selected)

def endpointInvariantUnion {permutation : LabelIso V V} (first second : InvariantPredicate permutation) :
    InvariantPredicate permutation :=
  ⟨fun v => first.val v ∨ second.val v, fun v => or_congr (first.property v) (second.property v)⟩

def endpointReverseComponentLabels (E : V → V → Prop) :
    LabelIso (Component (fun a b => E b a)) (Component E) where
  forward := Quotient.lift (componentOf E) (fun a b same =>
    Quotient.sound ((endpoint_scc_reverse_iff E a b).mp same))
  backward := Quotient.lift (componentOf (fun a b => E b a)) (fun a b same =>
    Quotient.sound ((endpoint_scc_reverse_iff E a b).mpr same))
  left_inverse := by intro component; induction component using Quotient.inductionOn with | h _ => rfl
  right_inverse := by intro component; induction component using Quotient.inductionOn with | h _ => rfl

theorem endpoint_reverse_component_permutation_commutes (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) (component : Component (fun a b => E b a)) :
    (endpointReverseComponentLabels E).forward
      ((sccSourceComponentPermutation permutation (fun a b => E b a) (endpoint_reverse_invariant permutation E invariant)).forward component) =
      (sccSourceComponentPermutation permutation E invariant).forward ((endpointReverseComponentLabels E).forward component) := by
  induction component using Quotient.inductionOn with | h _ => rfl

theorem endpoint_scc_graph_orbit_count_reverse (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) :
    sccSourceGraphOrbitCount vertices permutation (fun a b => E b a) (endpoint_reverse_invariant permutation E invariant) =
      sccSourceGraphOrbitCount vertices permutation E invariant := by
  let labels := equivariantOrbitLabels (endpointReverseComponentLabels E)
    (sccSourceComponentPermutation permutation (fun a b => E b a) (endpoint_reverse_invariant permutation E invariant))
    (sccSourceComponentPermutation permutation E invariant)
    (endpoint_reverse_component_permutation_commutes permutation E invariant)
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem endpoint_selected_scc_orbit_count_reverse (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (selected : InvariantPredicate permutation) :
    endpointSelectedSccOrbitCount vertices permutation (fun a b => E b a)
      (endpoint_reverse_invariant permutation E invariant) selected =
      endpointSelectedSccOrbitCount vertices permutation E invariant selected :=
  endpoint_scc_graph_orbit_count_reverse (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) (inducedRelation E selected.val)
    (sccSourceInducedInvariant invariant selected)

theorem endpoint_disjoint_selection_union {A : Type u} (labels : List A) (first second : A → Prop)
    (disjoint : ∀ a, first a → ¬ second a) :
    selectionSize labels (fun a => first a ∨ second a) = selectionSize labels first + selectionSize labels second := by
  classical
  induction labels with
  | nil => rfl
  | cons a tail ih =>
    by_cases one : first a <;> by_cases two : second a
    · exact False.elim (disjoint a one two)
    · simp [selectionSize, one, two] at ih ⊢
      omega
    · simp [selectionSize, one, two] at ih ⊢
      omega
    · simpa only [selectionSize, List.filter_cons, one, two, decide_false,
        Bool.false_eq_true, ite_false, or_self] using ih

theorem endpoint_source_cut_union_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E)
    (first second : InvariantPredicate permutation) (firstCut : SccSourceCut E first.val)
    (secondCut : SccSourceCut E second.val) (disjoint : ∀ v, first.val v → ¬ second.val v) :
    endpointSelectedSccOrbitCount vertices permutation E invariant (endpointInvariantUnion first second) =
      endpointSelectedSccOrbitCount vertices permutation E invariant first +
        endpointSelectedSccOrbitCount vertices permutation E invariant second := by
  let one : SccSourceInvariantCut permutation E := ⟨first, firstCut⟩
  let two : SccSourceInvariantCut permutation E := ⟨second, secondCut⟩
  let both : SccSourceInvariantCut permutation E :=
    ⟨endpointInvariantUnion first second, endpoint_source_cut_union E _ _ firstCut secondCut⟩
  have choices : ∀ orbit, (sccSourceCutToChoices invariant both).val orbit ↔
      (sccSourceCutToChoices invariant one).val orbit ∨ (sccSourceCutToChoices invariant two).val orbit := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h component => induction component using Quotient.inductionOn with | h _ => exact Iff.rfl
  have noOverlap : ∀ orbit, (sccSourceCutToChoices invariant one).val orbit →
      ¬ (sccSourceCutToChoices invariant two).val orbit := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h component => induction component using Quotient.inductionOn with | h v => exact disjoint v
  have markedSame := congrArg (selectionSize (sccSourceOrbitListing vertices permutation E invariant).elements)
    (funext (fun orbit => propext (choices orbit)))
  exact (scc_source_cut_internal_orbit_count vertices permutation E invariant both).symm.trans
    (markedSame.trans ((endpoint_disjoint_selection_union _ _ _ noOverlap).trans
      (by rw [scc_source_cut_internal_orbit_count vertices permutation E invariant one,
        scc_source_cut_internal_orbit_count vertices permutation E invariant two]; rfl)))

theorem endpoint_sink_cut_union_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E)
    (first second : InvariantPredicate permutation) (firstCut : SccSinkCut E first.val)
    (secondCut : SccSinkCut E second.val) (disjoint : ∀ v, first.val v → ¬ second.val v) :
    endpointSelectedSccOrbitCount vertices permutation E invariant (endpointInvariantUnion first second) =
      endpointSelectedSccOrbitCount vertices permutation E invariant first +
        endpointSelectedSccOrbitCount vertices permutation E invariant second := by
  have reversed := endpoint_source_cut_union_orbit_count vertices permutation (fun a b => E b a)
    (endpoint_reverse_invariant permutation E invariant) first second
    ((marked_sink_actual_cut_iff E first.val).mpr firstCut) ((marked_sink_actual_cut_iff E second.val).mpr secondCut) disjoint
  exact (endpoint_selected_scc_orbit_count_reverse vertices permutation E invariant (endpointInvariantUnion first second)).symm.trans
    (reversed.trans ((congrArg (fun count => count + endpointSelectedSccOrbitCount vertices permutation (fun a b => E b a)
      (endpoint_reverse_invariant permutation E invariant) second)
      (endpoint_selected_scc_orbit_count_reverse vertices permutation E invariant first)).trans
        (congrArg (fun count => endpointSelectedSccOrbitCount vertices permutation E invariant first + count)
          (endpoint_selected_scc_orbit_count_reverse vertices permutation E invariant second))))

end ReducibleFlow.Formal

