module
public import DoublePointedEndpointCounts

@[expose] public section

/-! Complete source/sink cut overlap decomposition. The intersection is
an isolated strong-component bundle, with no incoming or outgoing arcs.
Both inverse maps retain every cut, mark and invariant vertex coordinate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem endpoint_source_cut_subunion (E : V → V → Prop) (large small : V → Prop)
    (cut : SccSourceCut E large) (stable : ∀ a b, SameSCC E a b → (small a ↔ small b))
    (contained : ∀ v, small v → large v) : SccSourceCut E small :=
  (scc_source_cut_union_iff E small).mpr ⟨stable,
    fun v member => ((scc_source_cut_union_iff E large).mp cut).2 v (contained v member)⟩

theorem endpoint_sink_cut_stable (E : V → V → Prop) (selected : V → Prop) (cut : SccSinkCut E selected) :
    ∀ a b, SameSCC E a b → (selected a ↔ selected b) := by
  intro a b same
  exact ((scc_source_cut_union_iff (fun x y => E y x) selected).mp
    ((marked_sink_actual_cut_iff E selected).mpr cut)).1 a b ((endpoint_scc_reverse_iff E a b).mpr same)

theorem endpoint_sink_cut_subunion (E : V → V → Prop) (large small : V → Prop)
    (cut : SccSinkCut E large) (stable : ∀ a b, SameSCC E a b → (small a ↔ small b))
    (contained : ∀ v, small v → large v) : SccSinkCut E small :=
  (marked_sink_actual_cut_iff E small).mp (endpoint_source_cut_subunion (fun x y => E y x) large small
    ((marked_sink_actual_cut_iff E large).mpr cut)
    (fun a b same => stable a b ((endpoint_scc_reverse_iff E a b).mp same)) contained)

theorem endpoint_source_cut_union (E : V → V → Prop) (first second : V → Prop)
    (firstCut : SccSourceCut E first) (secondCut : SccSourceCut E second) :
    SccSourceCut E (fun v => first v ∨ second v) := by
  have one := (scc_source_cut_union_iff E first).mp firstCut
  have two := (scc_source_cut_union_iff E second).mp secondCut
  apply (scc_source_cut_union_iff E _).mpr
  refine ⟨fun a b same => or_congr (one.1 a b same) (two.1 a b same), ?_⟩
  intro v member
  exact member.elim (one.2 v) (two.2 v)

theorem endpoint_sink_cut_union (E : V → V → Prop) (first second : V → Prop)
    (firstCut : SccSinkCut E first) (secondCut : SccSinkCut E second) :
    SccSinkCut E (fun v => first v ∨ second v) :=
  (marked_sink_actual_cut_iff E _).mp (endpoint_source_cut_union (fun x y => E y x) first second
    ((marked_sink_actual_cut_iff E first).mpr firstCut) ((marked_sink_actual_cut_iff E second).mpr secondCut))

structure EndpointSeparatedCuts (permutation : LabelIso V V) (E : V → V → Prop) (entry exit : V) where
  sourceOnly : InvariantPredicate permutation
  sinkOnly : InvariantPredicate permutation
  isolated : InvariantPredicate permutation
  sourceCut : SccSourceCut E sourceOnly.val
  sinkCut : SccSinkCut E sinkOnly.val
  isolatedSource : SccSourceCut E isolated.val
  isolatedSink : SccSinkCut E isolated.val
  sourceSinkDisjoint : ∀ v, sourceOnly.val v → ¬ sinkOnly.val v
  sourceIsolatedDisjoint : ∀ v, sourceOnly.val v → ¬ isolated.val v
  sinkIsolatedDisjoint : ∀ v, sinkOnly.val v → ¬ isolated.val v
  entrySelected : sourceOnly.val entry ∨ isolated.val entry
  exitSelected : sinkOnly.val exit ∨ isolated.val exit

noncomputable def doubleMarkedCutSeparate {permutation : LabelIso V V} {E : V → V → Prop} {entry exit : V}
    (cuts : DoubleMarkedSccCuts permutation E entry exit) : EndpointSeparatedCuts permutation E entry exit := by
  classical
  let A := cuts.fst.val.val
  let B := cuts.snd.val.val
  have acut : SccSourceCut E A.val := cuts.fst.val.property
  have bcut : SccSinkCut E B.val := (marked_sink_cut_support permutation E exit cuts.snd).1
  have astable := ((scc_source_cut_union_iff E A.val).mp acut).1
  have bstable := endpoint_sink_cut_stable E B.val bcut
  have firstStable : ∀ a b, SameSCC E a b → (A.val a ∧ ¬ B.val a ↔ A.val b ∧ ¬ B.val b) :=
    fun a b same => and_congr (astable a b same) (not_congr (bstable a b same))
  have secondStable : ∀ a b, SameSCC E a b → (B.val a ∧ ¬ A.val a ↔ B.val b ∧ ¬ A.val b) :=
    fun a b same => and_congr (bstable a b same) (not_congr (astable a b same))
  have meetStable : ∀ a b, SameSCC E a b → (A.val a ∧ B.val a ↔ A.val b ∧ B.val b) :=
    fun a b same => and_congr (astable a b same) (bstable a b same)
  refine ⟨⟨fun v => A.val v ∧ ¬ B.val v, fun v => and_congr (A.property v) (not_congr (B.property v))⟩,
    ⟨fun v => B.val v ∧ ¬ A.val v, fun v => and_congr (B.property v) (not_congr (A.property v))⟩,
    ⟨fun v => A.val v ∧ B.val v, fun v => and_congr (A.property v) (B.property v)⟩,
    endpoint_source_cut_subunion E A.val _ acut firstStable (fun _ member => member.1),
    endpoint_sink_cut_subunion E B.val _ bcut secondStable (fun _ member => member.1),
    endpoint_source_cut_subunion E A.val _ acut meetStable (fun _ member => member.1),
    endpoint_sink_cut_subunion E B.val _ bcut meetStable (fun _ member => member.2),
    fun _ first second => first.2 second.1,
    fun _ first common => first.2 common.2,
    fun _ second common => second.2 common.1, ?_, ?_⟩
  · by_cases inside : B.val entry
    · exact Or.inr ⟨cuts.fst.property, inside⟩
    · exact Or.inl ⟨cuts.fst.property, inside⟩
  · by_cases inside : A.val exit
    · exact Or.inr ⟨inside, cuts.snd.property⟩
    · exact Or.inl ⟨cuts.snd.property, inside⟩

def doubleMarkedCutMerge {permutation : LabelIso V V} {E : V → V → Prop} {entry exit : V}
    (data : EndpointSeparatedCuts permutation E entry exit) : DoubleMarkedSccCuts permutation E entry exit :=
  (⟨⟨⟨fun v => data.sourceOnly.val v ∨ data.isolated.val v,
    fun v => or_congr (data.sourceOnly.property v) (data.isolated.property v)⟩,
    endpoint_source_cut_union E _ _ data.sourceCut data.isolatedSource⟩, data.entrySelected⟩,
   ⟨⟨⟨fun v => data.sinkOnly.val v ∨ data.isolated.val v,
    fun v => or_congr (data.sinkOnly.property v) (data.isolated.property v)⟩,
    (marked_sink_actual_cut_iff E _).mpr (endpoint_sink_cut_union E _ _ data.sinkCut data.isolatedSink)⟩, data.exitSelected⟩)

theorem double_marked_cut_merge_separate {permutation : LabelIso V V} {E : V → V → Prop} {entry exit : V}
    (cuts : DoubleMarkedSccCuts permutation E entry exit) : doubleMarkedCutMerge (doubleMarkedCutSeparate cuts) = cuts := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change (cuts.fst.val.val.val v ∧ ¬ cuts.snd.val.val.val v ∨
      cuts.fst.val.val.val v ∧ cuts.snd.val.val.val v) = cuts.fst.val.val.val v
    apply propext
    by_cases second : cuts.snd.val.val.val v <;> simp only [second, not_true_eq_false,
      not_false_eq_true, and_false, and_true, or_false, false_or]
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change (cuts.snd.val.val.val v ∧ ¬ cuts.fst.val.val.val v ∨
      cuts.fst.val.val.val v ∧ cuts.snd.val.val.val v) = cuts.snd.val.val.val v
    apply propext
    by_cases first : cuts.fst.val.val.val v <;> simp only [first, not_true_eq_false,
      not_false_eq_true, and_false, and_true, true_and, false_and, or_false, false_or]

theorem endpoint_separated_cuts_ext {permutation : LabelIso V V} {E : V → V → Prop} {entry exit : V}
    (first second : EndpointSeparatedCuts permutation E entry exit)
    (sameSource : first.sourceOnly = second.sourceOnly) (sameSink : first.sinkOnly = second.sinkOnly)
    (sameIsolated : first.isolated = second.isolated) : first = second := by
  cases first
  cases second
  cases sameSource
  cases sameSink
  cases sameIsolated
  rfl

theorem double_marked_cut_separate_merge {permutation : LabelIso V V} {E : V → V → Prop} {entry exit : V}
    (data : EndpointSeparatedCuts permutation E entry exit) : doubleMarkedCutSeparate (doubleMarkedCutMerge data) = data := by
  apply endpoint_separated_cuts_ext
  · apply Subtype.ext
    funext v
    change ((data.sourceOnly.val v ∨ data.isolated.val v) ∧
      ¬ (data.sinkOnly.val v ∨ data.isolated.val v)) = data.sourceOnly.val v
    apply propext
    constructor
    · rintro ⟨selected, notOther⟩
      exact selected.elim id (fun common => False.elim (notOther (Or.inr common)))
    · intro selected
      exact ⟨Or.inl selected, fun other => other.elim
        (data.sourceSinkDisjoint v selected) (data.sourceIsolatedDisjoint v selected)⟩
  · apply Subtype.ext
    funext v
    change ((data.sinkOnly.val v ∨ data.isolated.val v) ∧
      ¬ (data.sourceOnly.val v ∨ data.isolated.val v)) = data.sinkOnly.val v
    apply propext
    constructor
    · rintro ⟨selected, notOther⟩
      exact selected.elim id (fun common => False.elim (notOther (Or.inr common)))
    · intro selected
      exact ⟨Or.inl selected, fun other => other.elim
        (fun first => data.sourceSinkDisjoint v first selected) (data.sinkIsolatedDisjoint v selected)⟩
  · apply Subtype.ext
    funext v
    change ((data.sourceOnly.val v ∨ data.isolated.val v) ∧
      (data.sinkOnly.val v ∨ data.isolated.val v)) = data.isolated.val v
    apply propext
    constructor
    · rintro ⟨first, second⟩
      exact first.elim (fun source => second.elim
        (fun sink => False.elim (data.sourceSinkDisjoint v source sink)) id) id
    · intro common
      exact ⟨Or.inr common, Or.inr common⟩

noncomputable def doubleMarkedCutOverlapLabels (permutation : LabelIso V V) (E : V → V → Prop) (entry exit : V) :
    LabelIso (DoubleMarkedSccCuts permutation E entry exit) (EndpointSeparatedCuts permutation E entry exit) where
  forward := doubleMarkedCutSeparate
  backward := doubleMarkedCutMerge
  left_inverse := double_marked_cut_merge_separate
  right_inverse := double_marked_cut_separate_merge

theorem endpoint_separated_isolated_no_arcs {permutation : LabelIso V V} {E : V → V → Prop} {entry exit : V}
    (data : EndpointSeparatedCuts permutation E entry exit) (a b : V)
    (inside : data.isolated.val a) (outside : ¬ data.isolated.val b) : ¬ E a b ∧ ¬ E b a :=
  ⟨data.isolatedSink.2 a b inside outside, data.isolatedSource.2 b a outside inside⟩

noncomputable def endpointSeparatedCutListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (entry exit : V) : FiniteListing (EndpointSeparatedCuts permutation E entry exit) where
  elements := (doubleMarkedSccCutListing vertices permutation E entry exit).elements.map doubleMarkedCutSeparate
  nodup := nodup_map_on (doubleMarkedSccCutListing vertices permutation E entry exit).nodup
    (fun _ _ _ _ same => label_iso_injective (doubleMarkedCutOverlapLabels permutation E entry exit) same)
  complete data := List.mem_map.mpr ⟨doubleMarkedCutMerge data,
    (doubleMarkedSccCutListing vertices permutation E entry exit).complete _, double_marked_cut_separate_merge data⟩

theorem double_marked_cut_whole_overlap_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (entry exit : V) (weight : DoubleMarkedSccCuts permutation E entry exit → Int) :
    ((doubleMarkedSccCutListing vertices permutation E entry exit).elements.map weight).sum =
      ((endpointSeparatedCutListing vertices permutation E entry exit).elements.map
        (fun data => weight (doubleMarkedCutMerge data))).sum :=
  weighted_sum_relabel_integer _ _ (doubleMarkedCutOverlapLabels permutation E entry exit) _ _
    (fun cuts => congrArg weight (double_marked_cut_merge_separate cuts).symm)

theorem double_marked_cut_whole_separated_indicator (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (entry exit : V)
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    ((endpointSeparatedCutListing vertices permutation E entry exit).elements.map
      (fun data => doubleMarkedSccCutSign vertices permutation E invariant entry exit (doubleMarkedCutMerge data))).sum =
      @ite Int (EndpointReach E entry exit) (Classical.propDecidable _) 1 0 :=
  (double_marked_cut_whole_overlap_reindex vertices permutation E entry exit
    (doubleMarkedSccCutSign vertices permutation E invariant entry exit)).symm.trans
      (double_marked_cut_whole_endpoint_indicator vertices permutation E invariant entry exit entryFixed exitFixed)

end ReducibleFlow.Formal

