module
public import MarkedSourceWholeRootCounts
public import PythonPointedInitiallyProgram

@[expose] public section

/-! Literal outgoing sink-SCC cuts are reversed incoming source cuts.
The whole signed sink-cut sum is the actual all-vertices-to-exit indicator. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SccSinkCut (E : V → V → Prop) (selected : V → Prop) : Prop :=
  SccDiscrete (inducedRelation E selected) ∧ ∀ a b, selected a → ¬ selected b → ¬ E a b

theorem endpoint_scc_reverse_iff (E : V → V → Prop) (a b : V) :
    SameSCC (fun x y => E y x) a b ↔ SameSCC E a b :=
  ⟨fun paths => ⟨reach_reverse paths.2, reach_reverse paths.1⟩,
    fun paths => ⟨reach_reverse paths.2, reach_reverse paths.1⟩⟩

theorem endpoint_discrete_reverse_iff (E : V → V → Prop) :
    SccDiscrete (fun x y => E y x) ↔ SccDiscrete E := by
  constructor
  · intro discrete a b edge
    exact sameSCC_symm ((endpoint_scc_reverse_iff E b a).mp (discrete b a edge))
  · intro discrete a b edge
    exact (endpoint_scc_reverse_iff E a b).mpr (sameSCC_symm (discrete b a edge))

theorem marked_sink_actual_cut_iff (E : V → V → Prop) (selected : V → Prop) :
    SccSourceCut (fun a b => E b a) selected ↔ SccSinkCut E selected := by
  change (SccDiscrete (fun a b : {v // selected v} => E b.val a.val) ∧ _) ↔ _
  rw [endpoint_discrete_reverse_iff]
  constructor
  · intro cut
    exact ⟨cut.1, fun a b inside outside => cut.2 b a outside inside⟩
  · intro cut
    exact ⟨cut.1, fun a b outside inside => cut.2 b a inside outside⟩

theorem endpoint_reverse_invariant (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) : PermutationInvariant permutation (fun a b => E b a) :=
  fun a b => invariant b a

abbrev MarkedSccSinkCut (permutation : LabelIso V V) (E : V → V → Prop) (exit : V) :=
  MarkedSccSourceCut permutation (fun a b => E b a) exit

noncomputable def markedSccSinkCutListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (exit : V) : FiniteListing (MarkedSccSinkCut permutation E exit) :=
  markedSccSourceCutListing vertices permutation (fun a b => E b a) exit

noncomputable def markedSccSinkCutSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (exit : V)
    (cut : MarkedSccSinkCut permutation E exit) : Int :=
  markedSccSourceCutSign vertices permutation (fun a b => E b a) (endpoint_reverse_invariant permutation E invariant) exit cut

theorem marked_sink_cut_support (permutation : LabelIso V V) (E : V → V → Prop) (exit : V)
    (cut : MarkedSccSinkCut permutation E exit) :
    SccSinkCut E cut.val.val.val ∧ cut.val.val.val exit :=
  ⟨(marked_sink_actual_cut_iff E cut.val.val.val).mp cut.val.property, cut.property⟩

theorem marked_sink_cut_whole_coreach_indicator (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (exit : V)
    (fixed : permutation.forward exit = exit) :
    ((markedSccSinkCutListing vertices permutation E exit).elements.map
      (markedSccSinkCutSign vertices permutation E invariant exit)).sum =
      @ite Int (∀ v, Reach E v exit) (Classical.propDecidable _) 1 0 := by
  classical
  have reversed := marked_source_cut_whole_reach_indicator vertices permutation (fun a b => E b a)
    (endpoint_reverse_invariant permutation E invariant) exit fixed
  have iffCoreach : Flow (fun a b => E b a) exit ↔ ∀ v, Reach E v exit :=
    ⟨fun flow v => reach_reverse (flow v), fun coreach v => reach_reverse (coreach v)⟩
  unfold markedSccSinkCutListing
  change ((markedSccSourceCutListing vertices permutation (fun a b => E b a) exit).elements.map
    (markedSccSourceCutSign vertices permutation (fun a b => E b a) (endpoint_reverse_invariant permutation E invariant) exit)).sum = _
  simpa only [iffCoreach] using reversed

end ReducibleFlow.Formal

