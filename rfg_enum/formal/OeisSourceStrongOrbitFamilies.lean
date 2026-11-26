module
public import OeisRootedOrbitFamilies
public import RootedSourceIsomorphism

@[expose] public section

/-! Literal A399036 plain source classes and A399037 pointed strong classes.
The existing labeled family maps preserve every actual edge and vertex. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def oeisSourceOrbitPredicate (h : V) (E : V → V → Prop) : Prop :=
  Loopless E ∧ Flow E h ∧ Source E h ∧ OeisUniqueCycleHeaders E h

def oeisStrongOrbitPredicate (h : V) (E : V → V → Prop) : Prop :=
  Loopless E ∧ Strong E ∧ OeisUniqueCycleHeaders E h

abbrev OeisUnlabeledSourceCfg (V : Type u) (h : V) := Quotient (graphFamilyPlainSetoid (oeisSourceOrbitPredicate h))
abbrev OeisUnlabeledStrongCfg (V : Type u) (h : V) := Quotient (rootedFamilySetoid h (oeisStrongOrbitPredicate h))

def compileOeisSourceOrbit (vertices : FiniteListing V) {h : V} :
    OeisUnlabeledSourceCfg V h → Quotient (graphFamilyPlainSetoid (fun E => Loopless E ∧ RootedSource h E)) :=
  Quotient.lift (fun graph => Quotient.mk _ (compileOeisSourceCfg vertices graph))
    (fun _ _ same => Quotient.sound same)

def extractOeisSourceOrbit {h : V} :
    Quotient (graphFamilyPlainSetoid (fun E : V → V → Prop => Loopless E ∧ RootedSource h E)) →
      OeisUnlabeledSourceCfg V h :=
  Quotient.lift (fun graph => Quotient.mk _ (extractOeisSourceCfg graph))
    (fun _ _ same => Quotient.sound same)

theorem oeis_source_orbit_compile_extract (vertices : FiniteListing V) {h : V}
    (orbit : Quotient (graphFamilyPlainSetoid (fun E => Loopless E ∧ RootedSource h E))) :
    compileOeisSourceOrbit vertices (extractOeisSourceOrbit orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_source_cfg_compile_extract vertices graph)

theorem oeis_source_orbit_extract_compile (vertices : FiniteListing V) {h : V}
    (orbit : OeisUnlabeledSourceCfg V h) : extractOeisSourceOrbit (compileOeisSourceOrbit vertices orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_source_cfg_extract_compile vertices graph)

def compileOeisStrongOrbit (vertices : FiniteListing V) {h : V} :
    OeisUnlabeledStrongCfg V h →
      Quotient (rootedFamilySetoid h (fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E h)) :=
  Quotient.lift (fun graph => Quotient.mk _ (compileOeisStrongCfg vertices graph))
    (fun _ _ same => Quotient.sound same)

def extractOeisStrongOrbit {h : V} :
    Quotient (rootedFamilySetoid h (fun E : V → V → Prop => Strong E ∧ Loopless E ∧ T1T2Collapse E h)) →
      OeisUnlabeledStrongCfg V h :=
  Quotient.lift (fun graph => Quotient.mk _ (extractOeisStrongCfg graph))
    (fun _ _ same => Quotient.sound same)

theorem oeis_strong_orbit_compile_extract (vertices : FiniteListing V) {h : V}
    (orbit : Quotient (rootedFamilySetoid h (fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E h))) :
    compileOeisStrongOrbit vertices (extractOeisStrongOrbit orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_strong_cfg_compile_extract vertices graph)

theorem oeis_strong_orbit_extract_compile (vertices : FiniteListing V) {h : V}
    (orbit : OeisUnlabeledStrongCfg V h) : extractOeisStrongOrbit (compileOeisStrongOrbit vertices orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_strong_cfg_extract_compile vertices graph)

theorem oeis_source_plain_isomorphism_fixes_entry {h : V}
    (first second : OeisSourceCfgFamily V h) (labels : GraphIso first.val second.val) : labels.forward h = h :=
  source_flow_isomorphism_fixes_root labels first.property.2.2.1 second.property.2.1

noncomputable def oeisUnlabeledSourceCfgListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisUnlabeledSourceCfg V h) :=
  quotientListing (oeisSourceCfgListing vertices h) (graphFamilyPlainSetoid (oeisSourceOrbitPredicate h))

noncomputable def oeisUnlabeledStrongCfgListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisUnlabeledStrongCfg V h) :=
  quotientListing (oeisStrongCfgListing vertices h) (rootedFamilySetoid h (oeisStrongOrbitPredicate h))

theorem oeis_source_orbit_original_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨oeisUnlabeledSourceCfgListing vertices h⟩ =
      (rootedGraphFamilyOrbitListing vertices h (fun E => Loopless E ∧ RootedSource h E)).elements.length := by
  have original := cardinality_bijection ⟨oeisUnlabeledSourceCfgListing vertices h⟩
    ⟨graphFamilyPlainOrbitListing vertices (fun E => Loopless E ∧ RootedSource h E)⟩
    (compileOeisSourceOrbit vertices) extractOeisSourceOrbit
    (oeis_source_orbit_extract_compile vertices) (oeis_source_orbit_compile_extract vertices)
  exact original.trans ((cardinality_from_listing
    ⟨graphFamilyPlainOrbitListing vertices (fun E => Loopless E ∧ RootedSource h E)⟩
    (graphFamilyPlainOrbitListing vertices (fun E => Loopless E ∧ RootedSource h E))).trans
      (source_family_plain_rooted_class_count vertices h _ (fun _ valid => ⟨valid.2.2, valid.2.1.1⟩)))

theorem oeis_strong_orbit_original_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨oeisUnlabeledStrongCfgListing vertices h⟩ =
      (rootedGraphFamilyOrbitListing vertices h (fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E h)).elements.length :=
  (cardinality_bijection ⟨oeisUnlabeledStrongCfgListing vertices h⟩
    ⟨rootedGraphFamilyOrbitListing vertices h (fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E h)⟩
    (compileOeisStrongOrbit vertices) extractOeisStrongOrbit
    (oeis_strong_orbit_extract_compile vertices) (oeis_strong_orbit_compile_extract vertices)).trans
      (cardinality_from_listing ⟨rootedGraphFamilyOrbitListing vertices h (fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E h)⟩
        (rootedGraphFamilyOrbitListing vertices h (fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E h)))

end ReducibleFlow.Formal

