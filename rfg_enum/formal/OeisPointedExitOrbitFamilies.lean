module
public import OeisRootedOrbitExports
public import RootExitGraphBurnsideModel

@[expose] public section

/-! Literal entry/exit-preserving isomorphism classes. The exit need not
have out-degree zero; the two distinguished vertices coincide at size one. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def oeisPointedExitOrbitPredicate (loops : Bool) (h t : V) (E : V → V → Prop) : Prop :=
  oeisRootedOrbitPredicate loops h E ∧ ∀ v, Reach E v t

def oeisOriginalPointedExitOrbitPredicate (loops : Bool) (h t : V) : (V → V → Prop) → Prop :=
  if loops then RootedExit h t else fun E => Loopless E ∧ RootedExit h t E

theorem oeis_pointed_exit_orbit_predicate_original_iff (vertices : FiniteListing V)
    (loops : Bool) (h t : V) (E : V → V → Prop) :
    oeisPointedExitOrbitPredicate loops h t E ↔ oeisOriginalPointedExitOrbitPredicate loops h t E := by
  unfold oeisPointedExitOrbitPredicate
  rw [oeis_rooted_orbit_predicate_original_iff vertices loops h E]
  cases loops with
  | true => rfl
  | false => exact ⟨fun graph => ⟨graph.1.1, graph.1.2, graph.2⟩, fun graph => ⟨⟨graph.1, graph.2.1⟩, graph.2.2⟩⟩

def OeisPointedExitOrbitGraph (loops : Bool) (V : Type u) (h t : V) :=
  {E : V → V → Prop // oeisPointedExitOrbitPredicate loops h t E}

def compileOeisPointedExitOrbitGraph (vertices : FiniteListing V) {loops : Bool} {h t : V}
    (graph : OeisPointedExitOrbitGraph loops V h t) : {E // oeisOriginalPointedExitOrbitPredicate loops h t E} :=
  ⟨graph.val, (oeis_pointed_exit_orbit_predicate_original_iff vertices loops h t graph.val).mp graph.property⟩

def extractOeisPointedExitOrbitGraph (vertices : FiniteListing V) {loops : Bool} {h t : V}
    (graph : {E // oeisOriginalPointedExitOrbitPredicate loops h t E}) : OeisPointedExitOrbitGraph loops V h t :=
  ⟨graph.val, (oeis_pointed_exit_orbit_predicate_original_iff vertices loops h t graph.val).mpr graph.property⟩

theorem oeis_pointed_exit_orbit_graph_compile_extract (vertices : FiniteListing V) {loops : Bool} {h t : V}
    (graph : {E // oeisOriginalPointedExitOrbitPredicate loops h t E}) :
    compileOeisPointedExitOrbitGraph vertices (extractOeisPointedExitOrbitGraph vertices graph) = graph := Subtype.ext rfl

theorem oeis_pointed_exit_orbit_graph_extract_compile (vertices : FiniteListing V) {loops : Bool} {h t : V}
    (graph : OeisPointedExitOrbitGraph loops V h t) :
    extractOeisPointedExitOrbitGraph vertices (compileOeisPointedExitOrbitGraph vertices graph) = graph := Subtype.ext rfl

abbrev OeisUnlabeledPointedExitCfg (loops : Bool) (V : Type u) (h t : V) :=
  Quotient (rootExitFamilySetoid h t (oeisPointedExitOrbitPredicate loops h t))

def compileOeisPointedExitOrbit (vertices : FiniteListing V) {loops : Bool} {h t : V} :
    OeisUnlabeledPointedExitCfg loops V h t →
      Quotient (rootExitFamilySetoid h t (oeisOriginalPointedExitOrbitPredicate loops h t)) :=
  Quotient.lift (fun graph => Quotient.mk _ (compileOeisPointedExitOrbitGraph vertices graph))
    (fun _ _ same => Quotient.sound same)

def extractOeisPointedExitOrbit (vertices : FiniteListing V) {loops : Bool} {h t : V} :
    Quotient (rootExitFamilySetoid h t (oeisOriginalPointedExitOrbitPredicate loops h t)) →
      OeisUnlabeledPointedExitCfg loops V h t :=
  Quotient.lift (fun graph => Quotient.mk _ (extractOeisPointedExitOrbitGraph vertices graph))
    (fun _ _ same => Quotient.sound same)

theorem oeis_pointed_exit_orbit_compile_extract (vertices : FiniteListing V) {loops : Bool} {h t : V}
    (orbit : Quotient (rootExitFamilySetoid h t (oeisOriginalPointedExitOrbitPredicate loops h t))) :
    compileOeisPointedExitOrbit vertices (extractOeisPointedExitOrbit vertices orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_pointed_exit_orbit_graph_compile_extract vertices graph)

theorem oeis_pointed_exit_orbit_extract_compile (vertices : FiniteListing V) {loops : Bool} {h t : V}
    (orbit : OeisUnlabeledPointedExitCfg loops V h t) :
    extractOeisPointedExitOrbit vertices (compileOeisPointedExitOrbit vertices orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h graph => exact congrArg (Quotient.mk _) (oeis_pointed_exit_orbit_graph_extract_compile vertices graph)

noncomputable def oeisUnlabeledPointedExitCfgListing (vertices : FiniteListing V) (loops : Bool) (h t : V) :
    FiniteListing (OeisUnlabeledPointedExitCfg loops V h t) :=
  quotientListing (subtypeListing (relationListing vertices.elements vertices.complete) _)
    (rootExitFamilySetoid h t (oeisPointedExitOrbitPredicate loops h t))

theorem oeis_pointed_exit_orbit_original_count (vertices : FiniteListing V) (loops : Bool) (h t : V) :
    finiteCardinality ⟨oeisUnlabeledPointedExitCfgListing vertices loops h t⟩ =
      (rootExitGraphFamilyOrbitListing vertices h t (oeisOriginalPointedExitOrbitPredicate loops h t)).elements.length :=
  (cardinality_bijection ⟨oeisUnlabeledPointedExitCfgListing vertices loops h t⟩
    ⟨rootExitGraphFamilyOrbitListing vertices h t (oeisOriginalPointedExitOrbitPredicate loops h t)⟩
    (compileOeisPointedExitOrbit vertices) (extractOeisPointedExitOrbit vertices)
    (oeis_pointed_exit_orbit_extract_compile vertices) (oeis_pointed_exit_orbit_compile_extract vertices)).trans
      (cardinality_from_listing ⟨rootExitGraphFamilyOrbitListing vertices h t (oeisOriginalPointedExitOrbitPredicate loops h t)⟩
        (rootExitGraphFamilyOrbitListing vertices h t (oeisOriginalPointedExitOrbitPredicate loops h t)))

theorem oeis_pointed_exit_coincident_singleton_count (vertices : FiniteListing V) (loops : Bool)
    (h : V) (single : ∀ v, v = h) :
    finiteCardinality ⟨oeisUnlabeledPointedExitCfgListing vertices loops h h⟩ =
      finiteCardinality ⟨oeisUnlabeledRootedCfgListing vertices loops h⟩ := by
  let forget : OeisUnlabeledPointedExitCfg loops V h h → OeisUnlabeledRootedCfg loops V h :=
    Quotient.lift (fun graph => Quotient.mk _ ⟨graph.val, graph.property.1⟩)
      (fun _ _ ⟨labels, fixed, _⟩ => Quotient.sound ⟨labels, fixed⟩)
  let restore : OeisUnlabeledRootedCfg loops V h → OeisUnlabeledPointedExitCfg loops V h h :=
    Quotient.lift (fun graph => Quotient.mk _ ⟨graph.val, graph.property,
      fun v => by rw [single v]; exact Reach.refl⟩)
      (fun _ _ ⟨labels, fixed⟩ => Quotient.sound ⟨labels, fixed, fixed⟩)
  apply cardinality_bijection _ _ forget restore
  · intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  · intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

end ReducibleFlow.Formal

