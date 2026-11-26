module
public import MarkedSinkCutCancellation

@[expose] public section

/-! Whole paired source/sink cuts, including overlaps and every invalid
underlying graph. The complete signed sum is the literal endpoint indicator. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def EndpointReach (E : V → V → Prop) (entry exit : V) : Prop :=
  Flow E entry ∧ ∀ vertex, Reach E vertex exit

abbrev DoubleMarkedSccCuts (permutation : LabelIso V V) (E : V → V → Prop) (entry exit : V) :=
  MarkedSccSourceCut permutation E entry × MarkedSccSinkCut permutation E exit

noncomputable def doubleMarkedSccCutListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (entry exit : V) : FiniteListing (DoubleMarkedSccCuts permutation E entry exit) :=
  productListing (markedSccSourceCutListing vertices permutation E entry)
    (markedSccSinkCutListing vertices permutation E exit)

noncomputable def doubleMarkedSccCutSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V)
    (cuts : DoubleMarkedSccCuts permutation E entry exit) : Int :=
  markedSccSourceCutSign vertices permutation E invariant entry cuts.fst *
    markedSccSinkCutSign vertices permutation E invariant exit cuts.snd

theorem double_marked_cut_whole_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V) :
    ((doubleMarkedSccCutListing vertices permutation E entry exit).elements.map
      (doubleMarkedSccCutSign vertices permutation E invariant entry exit)).sum =
      ((markedSccSourceCutListing vertices permutation E entry).elements.map
        (markedSccSourceCutSign vertices permutation E invariant entry)).sum *
      ((markedSccSinkCutListing vertices permutation E exit).elements.map
        (markedSccSinkCutSign vertices permutation E invariant exit)).sum := by
  rw [doubleMarkedSccCutListing, weighted_product_sum_integer]
  unfold doubleMarkedSccCutSign
  have rows := List.map_congr_left
    (l := (markedSccSourceCutListing vertices permutation E entry).elements) (fun cut _ =>
      sum_map_mul_left_integer (markedSccSinkCutListing vertices permutation E exit).elements
        (markedSccSourceCutSign vertices permutation E invariant entry cut)
        (markedSccSinkCutSign vertices permutation E invariant exit))
  exact (congrArg List.sum rows).trans (sum_map_mul_right_integer _ _ _)

theorem double_marked_cut_whole_endpoint_indicator (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V)
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    ((doubleMarkedSccCutListing vertices permutation E entry exit).elements.map
      (doubleMarkedSccCutSign vertices permutation E invariant entry exit)).sum =
      @ite Int (EndpointReach E entry exit) (Classical.propDecidable _) 1 0 := by
  classical
  rw [double_marked_cut_whole_product,
    marked_source_cut_whole_reach_indicator vertices permutation E invariant entry entryFixed,
    marked_sink_cut_whole_coreach_indicator vertices permutation E invariant exit exitFixed]
  unfold EndpointReach
  by_cases first : Flow E entry <;> by_cases last : ∀ vertex, Reach E vertex exit <;>
    simp only [first, last, true_and, and_self, and_false, false_and, ite_true, ite_false, Int.one_mul, Int.zero_mul]

theorem endpoint_reach_same_scc_iff_strong (E : V → V → Prop) (entry exit : V) :
    EndpointReach E entry exit ∧ SameSCC E entry exit ↔ Strong E := by
  constructor
  · intro both a b
    exact reach_trans (both.1.2 a) (reach_trans both.2.2 (both.1.1 b))
  · intro strong
    exact ⟨⟨strong entry, fun vertex => strong vertex exit⟩, strong entry exit, strong exit entry⟩

theorem endpoint_reach_coincident_iff_strong (E : V → V → Prop) (entry : V) :
    EndpointReach E entry entry ↔ Strong E := by
  exact ⟨fun both => (endpoint_reach_same_scc_iff_strong E entry entry).mp ⟨both, sameSCC_refl E entry⟩,
    fun strong => ((endpoint_reach_same_scc_iff_strong E entry entry).mpr strong).1⟩

end ReducibleFlow.Formal

