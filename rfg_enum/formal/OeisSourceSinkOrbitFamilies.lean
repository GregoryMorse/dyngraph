module
public import OeisLabeledExitFamilies
public import ActualExitFamilyBurnside
public import EquivariantEmptyHeaderCounts

@[expose] public section

/-! The A399875 literal source-sink family uses ordinary isomorphisms.
The actual canonical endpoints are retained, including their coincidence. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def oeisSourceSinkOrbitPredicate (h t : V) (E : V → V → Prop) : Prop :=
  Loopless E ∧ Flow E h ∧ Source E h ∧ Sink E t ∧ (∀ v, Reach E v t) ∧ OeisUniqueCycleHeaders E h

abbrev OeisUnlabeledSourceSinkCfg (V : Type u) (h t : V) :=
  Quotient (graphFamilyPlainSetoid (oeisSourceSinkOrbitPredicate h t))

def compileOeisSourceSinkOrbit (vertices : FiniteListing V) {h t : V} :
    OeisUnlabeledSourceSinkCfg V h t →
      Quotient (graphFamilyPlainSetoid (fun E => Loopless E ∧ RootedSourceSink h t E)) :=
  Quotient.lift (fun graph => Quotient.mk _ (compileOeisSourceSinkCfg vertices graph))
    (fun _ _ same => Quotient.sound same)

def extractOeisSourceSinkOrbit {h t : V} :
    Quotient (graphFamilyPlainSetoid (fun E : V → V → Prop => Loopless E ∧ RootedSourceSink h t E)) →
      OeisUnlabeledSourceSinkCfg V h t :=
  Quotient.lift (fun graph => Quotient.mk _ (extractOeisSourceSinkCfg graph))
    (fun _ _ same => Quotient.sound same)

theorem oeis_source_sink_orbit_compile_extract (vertices : FiniteListing V) {h t : V}
    (orbit : Quotient (graphFamilyPlainSetoid (fun E => Loopless E ∧ RootedSourceSink h t E))) :
    compileOeisSourceSinkOrbit vertices (extractOeisSourceSinkOrbit orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_source_sink_cfg_compile_extract vertices graph)

theorem oeis_source_sink_orbit_extract_compile (vertices : FiniteListing V) {h t : V}
    (orbit : OeisUnlabeledSourceSinkCfg V h t) :
    extractOeisSourceSinkOrbit (compileOeisSourceSinkOrbit vertices orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_source_sink_cfg_extract_compile vertices graph)

theorem oeis_source_sink_plain_isomorphism_fixes_endpoints {h t : V}
    (first second : OeisSourceSinkCfgFamily V h t) (labels : GraphIso first.val second.val) :
    labels.forward h = h ∧ labels.forward t = t :=
  ⟨source_flow_isomorphism_fixes_root labels first.property.2.2.1 second.property.2.1,
    sink_coflow_isomorphism_fixes_sink labels first.property.2.2.2.1 second.property.2.2.2.2.1⟩

noncomputable def oeisUnlabeledSourceSinkCfgListing (vertices : FiniteListing V) (h t : V) :
    FiniteListing (OeisUnlabeledSourceSinkCfg V h t) :=
  quotientListing (oeisSourceSinkCfgListing vertices h t) (graphFamilyPlainSetoid (oeisSourceSinkOrbitPredicate h t))

theorem oeis_source_sink_orbit_original_count (vertices : FiniteListing V) (h t : V) :
    finiteCardinality ⟨oeisUnlabeledSourceSinkCfgListing vertices h t⟩ =
      (rootExitGraphFamilyOrbitListing vertices h t (fun E => Loopless E ∧ RootedSourceSink h t E)).elements.length := by
  have original := cardinality_bijection ⟨oeisUnlabeledSourceSinkCfgListing vertices h t⟩
    ⟨graphFamilyPlainOrbitListing vertices (fun E => Loopless E ∧ RootedSourceSink h t E)⟩
    (compileOeisSourceSinkOrbit vertices) extractOeisSourceSinkOrbit
    (oeis_source_sink_orbit_extract_compile vertices) (oeis_source_sink_orbit_compile_extract vertices)
  exact original.trans ((cardinality_from_listing
    ⟨graphFamilyPlainOrbitListing vertices (fun E => Loopless E ∧ RootedSourceSink h t E)⟩
    (graphFamilyPlainOrbitListing vertices (fun E => Loopless E ∧ RootedSourceSink h t E))).trans
      (canonical_source_sink_plain_root_exit_class_count vertices h t _
        (fun _ valid => ⟨valid.2.2.1, valid.2.1.1, valid.2.2.2.1, valid.2.2.2.2⟩)))

theorem oeis_source_sink_orbit_singleton (vertices : FiniteListing V) (h : V) (single : ∀ v, v = h) :
    finiteCardinality ⟨oeisUnlabeledSourceSinkCfgListing vertices h h⟩ = 1 := by
  let only := extractOeisSourceSinkCfg (singletonSourceSinkGraph h single)
  apply finite_listing_unique_cardinality (oeisUnlabeledSourceSinkCfgListing vertices h h) (Quotient.mk _ only)
  intro orbit
  induction orbit using Quotient.inductionOn with
  | h graph =>
    apply congrArg (Quotient.mk _)
    have same := source_sink_singleton_unique single (compileOeisSourceSinkCfg vertices graph)
    exact (oeis_source_sink_cfg_extract_compile vertices graph).symm.trans (congrArg extractOeisSourceSinkCfg same)

end ReducibleFlow.Formal

