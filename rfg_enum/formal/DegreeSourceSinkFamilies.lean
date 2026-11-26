module
public import OeisPairedEndpointExports
public import OeisBaselineFamilies

@[expose] public section

/-! A398257's literal unpointed degree-zero source/sink family. Actual
physical endpoints are unique, so BOTH whole graph/mark and quotient maps
preserve every original graph without a pointing multiplicity. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def degreeSourceSinkPredicate (loops : Bool) (E : V → V → Prop) : Prop :=
  sccSourceLoopFamily loops E ∧ ∃ entry exit, oeisBaselineSourceSink E entry exit

abbrev DegreeSourceSinkGraph (V : Type) (loops : Bool) := {E : V → V → Prop // degreeSourceSinkPredicate loops E}

abbrev DegreeSourceSinkMarkedGraph (V : Type) (loops : Bool) :=
  (pair : V × V) × {E : V → V → Prop // sccSourceLoopFamily loops E ∧ oeisBaselineSourceSink E pair.fst pair.snd}

def degreeSourceSinkForget {loops : Bool} (graph : DegreeSourceSinkMarkedGraph V loops) : DegreeSourceSinkGraph V loops :=
  ⟨graph.snd.val, graph.snd.property.1, graph.fst.fst, graph.fst.snd, graph.snd.property.2⟩

noncomputable def degreeSourceSinkSelect {loops : Bool} (graph : DegreeSourceSinkGraph V loops) : DegreeSourceSinkMarkedGraph V loops :=
  let entry := Classical.choose graph.property.2
  let exit := Classical.choose (Classical.choose_spec graph.property.2)
  ⟨(entry, exit), graph.val, graph.property.1, Classical.choose_spec (Classical.choose_spec graph.property.2)⟩

theorem degree_source_sink_marked_ext {loops : Bool} (first second : DegreeSourceSinkMarkedGraph V loops)
    (entry : first.fst.fst = second.fst.fst) (exit : first.fst.snd = second.fst.snd)
    (edges : first.snd.val = second.snd.val) : first = second := by
  obtain ⟨⟨a, b⟩, ⟨E, validE⟩⟩ := first
  obtain ⟨⟨c, d⟩, ⟨F, validF⟩⟩ := second
  dsimp only at entry exit edges
  subst c
  subst d
  subst F
  rfl

theorem degree_source_sink_select_forget {loops : Bool} (graph : DegreeSourceSinkMarkedGraph V loops) :
    degreeSourceSinkSelect (degreeSourceSinkForget graph) = graph := by
  let selected := degreeSourceSinkSelect (degreeSourceSinkForget graph)
  apply degree_source_sink_marked_ext
  · exact oeis_baseline_global_source_unique selected.snd.property.2.1 graph.snd.property.2.1
  · exact oeis_baseline_global_sink_unique selected.snd.property.2.2 graph.snd.property.2.2
  · rfl

theorem degree_source_sink_forget_select {loops : Bool} (graph : DegreeSourceSinkGraph V loops) :
    degreeSourceSinkForget (degreeSourceSinkSelect graph) = graph := Subtype.ext rfl

noncomputable def degreeSourceSinkGraphMarkLabels (V : Type) (loops : Bool) :
    LabelIso (DegreeSourceSinkMarkedGraph V loops) (DegreeSourceSinkGraph V loops) where
  forward := degreeSourceSinkForget
  backward := degreeSourceSinkSelect
  left_inverse := degree_source_sink_select_forget
  right_inverse := degree_source_sink_forget_select

abbrev DegreeSourceSinkMarkedIsomorphic {loops : Bool} (first second : DegreeSourceSinkMarkedGraph V loops) :=
  ∃ iso : GraphIso first.snd.val second.snd.val,
    iso.forward first.fst.fst = second.fst.fst ∧ iso.forward first.fst.snd = second.fst.snd

theorem degree_source_sink_plain_marked_isomorphism {loops : Bool} (first second : DegreeSourceSinkMarkedGraph V loops) :
    Nonempty (GraphIso first.snd.val second.snd.val) ↔ DegreeSourceSinkMarkedIsomorphic first second := by
  constructor
  · rintro ⟨iso⟩
    have moved := (oeis_baseline_source_sink_isomorphism_iff iso).mp first.snd.property.2
    exact ⟨iso, oeis_baseline_global_source_unique moved.1 second.snd.property.2.1,
      oeis_baseline_global_sink_unique moved.2 second.snd.property.2.2⟩
  · rintro ⟨iso, _, _⟩
    exact ⟨iso⟩

def degreeSourceSinkMarkedSetoid (V : Type) (loops : Bool) : Setoid (DegreeSourceSinkMarkedGraph V loops) where
  r := DegreeSourceSinkMarkedIsomorphic
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.snd.val, rfl, rfl⟩, by
    rintro first second ⟨iso, entry, exit⟩
    refine ⟨iso.symm, ?_, ?_⟩
    · exact (congrArg iso.backward entry).symm.trans (iso.left_inverse _)
    · exact (congrArg iso.backward exit).symm.trans (iso.left_inverse _), by
    rintro first second third ⟨firstIso, firstEntry, firstExit⟩ ⟨secondIso, secondEntry, secondExit⟩
    exact ⟨firstIso.trans secondIso, (congrArg secondIso.forward firstEntry).trans secondEntry,
      (congrArg secondIso.forward firstExit).trans secondExit⟩⟩

noncomputable def degreeSourceSinkOrbitMarkLabels (V : Type) (loops : Bool) :
    LabelIso (Quotient (degreeSourceSinkMarkedSetoid V loops)) (Quotient (graphFamilyPlainSetoid (@degreeSourceSinkPredicate V loops))) where
  forward := Quotient.lift (fun graph => Quotient.mk _ (degreeSourceSinkForget graph)) (by
    rintro first second ⟨iso, _, _⟩
    exact Quotient.sound ⟨iso⟩)
  backward := Quotient.lift (fun graph => Quotient.mk _ (degreeSourceSinkSelect graph)) (by
    rintro first second ⟨iso⟩
    apply Quotient.sound
    exact (degree_source_sink_plain_marked_isomorphism _ _).mp ⟨iso⟩)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => exact congrArg (Quotient.mk _) (degree_source_sink_select_forget graph)
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => exact congrArg (Quotient.mk _) (degree_source_sink_forget_select graph)

noncomputable def degreeSourceSinkGraphListing (vertices : FiniteListing V) (loops : Bool) : FiniteListing (DegreeSourceSinkGraph V loops) :=
  rootedGraphFamilyListing vertices (degreeSourceSinkPredicate loops)

noncomputable def degreeSourceSinkMarkedGraphListing (vertices : FiniteListing V) (loops : Bool) :
    FiniteListing (DegreeSourceSinkMarkedGraph V loops) :=
  sigmaListing (productListing vertices vertices) (fun pair => rootedGraphFamilyListing vertices
    (fun E => sccSourceLoopFamily loops E ∧ oeisBaselineSourceSink E pair.fst pair.snd))

noncomputable def degreeSourceSinkPlainOrbitListing (vertices : FiniteListing V) (loops : Bool) :=
  graphFamilyPlainOrbitListing vertices (degreeSourceSinkPredicate loops)

noncomputable def degreeSourceSinkMarkedOrbitListing (vertices : FiniteListing V) (loops : Bool) :=
  quotientListing (degreeSourceSinkMarkedGraphListing vertices loops) (degreeSourceSinkMarkedSetoid V loops)

theorem degree_source_sink_whole_graph_mark_count (vertices : FiniteListing V) (loops : Bool) :
    finiteCardinality ⟨degreeSourceSinkGraphListing vertices loops⟩ =
      finiteCardinality ⟨degreeSourceSinkMarkedGraphListing vertices loops⟩ :=
  (cardinality_bijection _ _ (degreeSourceSinkGraphMarkLabels V loops).forward (degreeSourceSinkGraphMarkLabels V loops).backward
    (degreeSourceSinkGraphMarkLabels V loops).left_inverse (degreeSourceSinkGraphMarkLabels V loops).right_inverse).symm

theorem degree_source_sink_whole_plain_marked_orbit_count (vertices : FiniteListing V) (loops : Bool) :
    finiteCardinality ⟨degreeSourceSinkPlainOrbitListing vertices loops⟩ =
      finiteCardinality ⟨degreeSourceSinkMarkedOrbitListing vertices loops⟩ :=
  (cardinality_bijection _ _ (degreeSourceSinkOrbitMarkLabels V loops).forward (degreeSourceSinkOrbitMarkLabels V loops).backward
    (degreeSourceSinkOrbitMarkLabels V loops).left_inverse (degreeSourceSinkOrbitMarkLabels V loops).right_inverse).symm

theorem degree_source_sink_endpoint_loops_absent {loops : Bool} (graph : DegreeSourceSinkMarkedGraph V loops) :
    ¬ graph.snd.val graph.fst.fst graph.fst.fst ∧ ¬ graph.snd.val graph.fst.snd graph.fst.snd :=
  ⟨graph.snd.property.2.1.1 _, graph.snd.property.2.2.1 _⟩

theorem degree_source_sink_coincidence_only_singleton {loops : Bool} (graph : DegreeSourceSinkMarkedGraph V loops)
    (same : graph.fst.fst = graph.fst.snd) : ∀ v, v = graph.fst.fst := by
  obtain ⟨⟨entry, exit⟩, ⟨E, valid⟩⟩ := graph
  change entry = exit at same
  subst exit
  exact oeis_baseline_source_sink_coincident_singleton valid.2

end ReducibleFlow.Formal

