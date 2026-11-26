module
public import OeisSourceSinkOrbitFamilies

@[expose] public section

/-! The literal A400122 family retains every directed edge, including
diagonal edges away from its genuine global source and sink. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def oeisLoopySourceSinkPredicate (h t : V) (E : V → V → Prop) : Prop :=
  Flow E h ∧ Source E h ∧ Sink E t ∧ (∀ v, Reach E v t) ∧ OeisUniqueCycleHeaders E h

def OeisLoopySourceSinkCfgFamily (V : Type u) (h t : V) :=
  {E : V → V → Prop // oeisLoopySourceSinkPredicate h t E}

def compileOeisLoopySourceSinkCfg (vertices : FiniteListing V) {h t : V}
    (graph : OeisLoopySourceSinkCfgFamily V h t) : {E : V → V → Prop // RootedSourceSink h t E} :=
  ⟨graph.val, ⟨graph.property.1,
    (finite_collapse_iff_hu vertices.elements vertices.complete graph.property.1).mpr
      ((oeis_unique_cycle_headers_hu_iff graph.property.1).mp graph.property.2.2.2.2)⟩,
    graph.property.2.1, graph.property.2.2.1, graph.property.2.2.2.1⟩

def extractOeisLoopySourceSinkCfg {h t : V}
    (graph : {E : V → V → Prop // RootedSourceSink h t E}) : OeisLoopySourceSinkCfgFamily V h t :=
  ⟨graph.val, graph.property.1.1, graph.property.2.1, graph.property.2.2.1,
    graph.property.2.2.2,
    (oeis_unique_cycle_headers_hu_iff graph.property.1.1).mpr (collapse_hu graph.property.1.2)⟩

theorem oeis_loopy_source_sink_cfg_compile_extract (vertices : FiniteListing V) {h t : V}
    (graph : {E : V → V → Prop // RootedSourceSink h t E}) :
    compileOeisLoopySourceSinkCfg vertices (extractOeisLoopySourceSinkCfg graph) = graph := Subtype.ext rfl

theorem oeis_loopy_source_sink_cfg_extract_compile (vertices : FiniteListing V) {h t : V}
    (graph : OeisLoopySourceSinkCfgFamily V h t) :
    extractOeisLoopySourceSinkCfg (compileOeisLoopySourceSinkCfg vertices graph) = graph := Subtype.ext rfl

abbrev OeisUnlabeledLoopySourceSinkCfg (V : Type u) (h t : V) :=
  Quotient (graphFamilyPlainSetoid (oeisLoopySourceSinkPredicate h t))

def compileOeisLoopySourceSinkOrbit (vertices : FiniteListing V) {h t : V} :
    OeisUnlabeledLoopySourceSinkCfg V h t → Quotient (graphFamilyPlainSetoid (RootedSourceSink h t)) :=
  Quotient.lift (fun graph => Quotient.mk _ (compileOeisLoopySourceSinkCfg vertices graph))
    (fun _ _ same => Quotient.sound same)

def extractOeisLoopySourceSinkOrbit {h t : V} :
    Quotient (graphFamilyPlainSetoid (RootedSourceSink h t)) → OeisUnlabeledLoopySourceSinkCfg V h t :=
  Quotient.lift (fun graph => Quotient.mk _ (extractOeisLoopySourceSinkCfg graph))
    (fun _ _ same => Quotient.sound same)

theorem oeis_loopy_source_sink_orbit_compile_extract (vertices : FiniteListing V) {h t : V}
    (orbit : Quotient (graphFamilyPlainSetoid (RootedSourceSink h t))) :
    compileOeisLoopySourceSinkOrbit vertices (extractOeisLoopySourceSinkOrbit orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_loopy_source_sink_cfg_compile_extract vertices graph)

theorem oeis_loopy_source_sink_orbit_extract_compile (vertices : FiniteListing V) {h t : V}
    (orbit : OeisUnlabeledLoopySourceSinkCfg V h t) :
    extractOeisLoopySourceSinkOrbit (compileOeisLoopySourceSinkOrbit vertices orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_loopy_source_sink_cfg_extract_compile vertices graph)

theorem oeis_loopy_source_sink_isomorphism_fixes_endpoints {h t : V}
    (first second : OeisLoopySourceSinkCfgFamily V h t) (labels : GraphIso first.val second.val) :
    labels.forward h = h ∧ labels.forward t = t :=
  ⟨source_flow_isomorphism_fixes_root labels first.property.2.1 second.property.1,
    sink_coflow_isomorphism_fixes_sink labels first.property.2.2.1 second.property.2.2.2.1⟩

noncomputable def oeisUnlabeledLoopySourceSinkCfgListing (vertices : FiniteListing V) (h t : V) :
    FiniteListing (OeisUnlabeledLoopySourceSinkCfg V h t) :=
  quotientListing (subtypeListing (relationListing vertices.elements vertices.complete) _)
    (graphFamilyPlainSetoid (oeisLoopySourceSinkPredicate h t))

theorem oeis_loopy_source_sink_orbit_original_count (vertices : FiniteListing V) (h t : V) :
    finiteCardinality ⟨oeisUnlabeledLoopySourceSinkCfgListing vertices h t⟩ =
      (rootExitGraphFamilyOrbitListing vertices h t (RootedSourceSink h t)).elements.length := by
  have original := cardinality_bijection ⟨oeisUnlabeledLoopySourceSinkCfgListing vertices h t⟩
    ⟨graphFamilyPlainOrbitListing vertices (RootedSourceSink h t)⟩
    (compileOeisLoopySourceSinkOrbit vertices) extractOeisLoopySourceSinkOrbit
    (oeis_loopy_source_sink_orbit_extract_compile vertices) (oeis_loopy_source_sink_orbit_compile_extract vertices)
  exact original.trans ((cardinality_from_listing
    ⟨graphFamilyPlainOrbitListing vertices (RootedSourceSink h t)⟩
    (graphFamilyPlainOrbitListing vertices (RootedSourceSink h t))).trans
      (canonical_source_sink_plain_root_exit_class_count vertices h t _
        (fun _ valid => ⟨valid.2.1, valid.1.1, valid.2.2.1, valid.2.2.2⟩)))

theorem oeis_loopy_source_sink_orbit_singleton (vertices : FiniteListing V) (h : V) (single : ∀ v, v = h) :
    finiteCardinality ⟨oeisUnlabeledLoopySourceSinkCfgListing vertices h h⟩ = 1 := by
  let only := extractOeisLoopySourceSinkCfg
    ⟨(singletonSourceSinkGraph h single).val, (singletonSourceSinkGraph h single).property.2⟩
  apply finite_listing_unique_cardinality (oeisUnlabeledLoopySourceSinkCfgListing vertices h h) (Quotient.mk _ only)
  intro orbit
  induction orbit using Quotient.inductionOn with
  | h graph =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext x y
    change graph.val x y = False
    apply propext
    constructor
    · intro edge
      rw [single y] at edge
      exact graph.property.2.1 x edge
    · intro empty
      cases empty

end ReducibleFlow.Formal

