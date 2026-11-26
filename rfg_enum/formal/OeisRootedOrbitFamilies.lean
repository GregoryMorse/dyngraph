module
public import OeisLabeledCfgFamilies
public import RootedGraphBurnsideModel

@[expose] public section

/-! Literal entry-preserving isomorphism classes for A397968/A398796.
The loop flag changes only the permitted diagonal edges. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def oeisRootedOrbitPredicate (loops : Bool) (h : V) (E : V → V → Prop) : Prop :=
  (if loops then True else Loopless E) ∧ Flow E h ∧ OeisUniqueCycleHeaders E h

def oeisOriginalRootedOrbitPredicate (loops : Bool) (h : V) : (V → V → Prop) → Prop :=
  match loops with
  | false => fun E => Loopless E ∧ RootedReducible h E
  | true => RootedReducible h

def OeisRootedOrbitGraph (loops : Bool) (V : Type u) (h : V) :=
  {E : V → V → Prop // oeisRootedOrbitPredicate loops h E}

theorem oeis_rooted_orbit_predicate_original_iff (vertices : FiniteListing V)
    (loops : Bool) (h : V) (E : V → V → Prop) :
    oeisRootedOrbitPredicate loops h E ↔ oeisOriginalRootedOrbitPredicate loops h E := by
  have reducible : Flow E h ∧ OeisUniqueCycleHeaders E h ↔ RootedReducible h E := by
    constructor
    · intro graph
      exact ⟨graph.1, (finite_collapse_iff_hu vertices.elements vertices.complete graph.1).mpr
        ((oeis_unique_cycle_headers_hu_iff graph.1).mp graph.2)⟩
    · intro graph
      exact ⟨graph.1, (oeis_unique_cycle_headers_hu_iff graph.1).mpr (collapse_hu graph.2)⟩
  cases loops with
  | false => exact and_congr Iff.rfl reducible
  | true => exact (show True ∧ (Flow E h ∧ OeisUniqueCycleHeaders E h) ↔
      Flow E h ∧ OeisUniqueCycleHeaders E h from ⟨fun valid => valid.2, fun valid => ⟨True.intro, valid⟩⟩).trans reducible

def compileOeisRootedOrbitGraph (vertices : FiniteListing V) {loops : Bool} {h : V}
    (graph : OeisRootedOrbitGraph loops V h) : {E // oeisOriginalRootedOrbitPredicate loops h E} :=
  ⟨graph.val, (oeis_rooted_orbit_predicate_original_iff vertices loops h graph.val).mp graph.property⟩

def extractOeisRootedOrbitGraph (vertices : FiniteListing V) {loops : Bool} {h : V}
    (graph : {E // oeisOriginalRootedOrbitPredicate loops h E}) : OeisRootedOrbitGraph loops V h :=
  ⟨graph.val, (oeis_rooted_orbit_predicate_original_iff vertices loops h graph.val).mpr graph.property⟩

theorem oeis_rooted_orbit_graph_compile_extract (vertices : FiniteListing V) {loops : Bool} {h : V}
    (graph : {E // oeisOriginalRootedOrbitPredicate loops h E}) :
    compileOeisRootedOrbitGraph vertices (extractOeisRootedOrbitGraph vertices graph) = graph := Subtype.ext rfl

theorem oeis_rooted_orbit_graph_extract_compile (vertices : FiniteListing V) {loops : Bool} {h : V}
    (graph : OeisRootedOrbitGraph loops V h) :
    extractOeisRootedOrbitGraph vertices (compileOeisRootedOrbitGraph vertices graph) = graph := Subtype.ext rfl

abbrev OeisUnlabeledRootedCfg (loops : Bool) (V : Type u) (h : V) :=
  Quotient (rootedFamilySetoid h (oeisRootedOrbitPredicate loops h))

def compileOeisRootedOrbit (vertices : FiniteListing V) {loops : Bool} {h : V} :
    OeisUnlabeledRootedCfg loops V h →
      Quotient (rootedFamilySetoid h (oeisOriginalRootedOrbitPredicate loops h)) :=
  Quotient.lift (fun graph => Quotient.mk _ (compileOeisRootedOrbitGraph vertices graph))
    (fun _ _ same => Quotient.sound same)

def extractOeisRootedOrbit (vertices : FiniteListing V) {loops : Bool} {h : V} :
    Quotient (rootedFamilySetoid h (oeisOriginalRootedOrbitPredicate loops h)) →
      OeisUnlabeledRootedCfg loops V h :=
  Quotient.lift (fun graph => Quotient.mk _ (extractOeisRootedOrbitGraph vertices graph))
    (fun _ _ same => Quotient.sound same)

theorem oeis_rooted_orbit_compile_extract (vertices : FiniteListing V) {loops : Bool} {h : V}
    (orbit : Quotient (rootedFamilySetoid h (oeisOriginalRootedOrbitPredicate loops h))) :
    compileOeisRootedOrbit vertices (extractOeisRootedOrbit vertices orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_rooted_orbit_graph_compile_extract vertices graph)

theorem oeis_rooted_orbit_extract_compile (vertices : FiniteListing V) {loops : Bool} {h : V}
    (orbit : OeisUnlabeledRootedCfg loops V h) :
    extractOeisRootedOrbit vertices (compileOeisRootedOrbit vertices orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_rooted_orbit_graph_extract_compile vertices graph)

noncomputable def oeisRootedOrbitGraphListing (vertices : FiniteListing V) (loops : Bool) (h : V) :
    FiniteListing (OeisRootedOrbitGraph loops V h) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def oeisUnlabeledRootedCfgListing (vertices : FiniteListing V) (loops : Bool) (h : V) :
    FiniteListing (OeisUnlabeledRootedCfg loops V h) :=
  quotientListing (oeisRootedOrbitGraphListing vertices loops h) (rootedFamilySetoid h (oeisRootedOrbitPredicate loops h))

theorem oeis_rooted_orbit_original_count (vertices : FiniteListing V) (loops : Bool) (h : V) :
    finiteCardinality ⟨oeisUnlabeledRootedCfgListing vertices loops h⟩ =
      (rootedGraphFamilyOrbitListing vertices h (oeisOriginalRootedOrbitPredicate loops h)).elements.length :=
  (cardinality_bijection ⟨oeisUnlabeledRootedCfgListing vertices loops h⟩
    ⟨rootedGraphFamilyOrbitListing vertices h (oeisOriginalRootedOrbitPredicate loops h)⟩ (compileOeisRootedOrbit vertices) (extractOeisRootedOrbit vertices)
    (oeis_rooted_orbit_extract_compile vertices) (oeis_rooted_orbit_compile_extract vertices)).trans
      (cardinality_from_listing ⟨rootedGraphFamilyOrbitListing vertices h (oeisOriginalRootedOrbitPredicate loops h)⟩
        (rootedGraphFamilyOrbitListing vertices h (oeisOriginalRootedOrbitPredicate loops h)))

end ReducibleFlow.Formal

