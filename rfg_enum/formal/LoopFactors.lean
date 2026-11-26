module
public import ProductCounting

@[expose] public section

/-! A free-diagonal factor with optional forbidden loop vertices.
Source and sink constraints are instantiated below, not hidden in the
word "free". -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev SimpleCoreFamily (Q : (V → V → Prop) → Prop) :=
  {E : V → V → Prop // Loopless E ∧ Q E}

abbrev LoopFiber (Q : (V → V → Prop) → Prop) (forbidden : V → Prop) :=
  {E : V → V → Prop // Q (withoutLoops E) ∧ ∀ v, forbidden v → ¬ E v v}

def decorateLoops (E : V → V → Prop) (forbidden : V → Prop)
    (bits : {v // ¬ forbidden v} → Prop) (a b : V) : Prop :=
  E a b ∨ ∃ h : ¬ forbidden a, a = b ∧ bits ⟨a, h⟩

theorem decorated_withoutLoops {E : V → V → Prop} (loopless : Loopless E)
    (forbidden : V → Prop) (bits : {v // ¬ forbidden v} → Prop) :
    withoutLoops (decorateLoops E forbidden bits) = E := by
  funext a b
  apply propext
  constructor
  · intro ⟨ne, cases⟩
    rcases cases with edge | ⟨_, eq, _⟩
    · exact edge
    · exact False.elim (ne eq)
  · intro edge
    exact ⟨fun eq => loopless a (eq ▸ edge), Or.inl edge⟩

def splitLoops {Q : (V → V → Prop) → Prop} {forbidden : V → Prop}
    (graph : LoopFiber Q forbidden) :
    SimpleCoreFamily Q × ({v // ¬ forbidden v} → Prop) :=
  (⟨withoutLoops graph.val, fun _ edge => edge.1 rfl, graph.property.1⟩,
    fun v => graph.val v.val v.val)

def joinLoops {Q : (V → V → Prop) → Prop} {forbidden : V → Prop}
    (data : SimpleCoreFamily Q × ({v // ¬ forbidden v} → Prop)) : LoopFiber Q forbidden := by
  refine ⟨decorateLoops data.1.val forbidden data.2, ?_, ?_⟩
  · rw [decorated_withoutLoops data.1.property.1]
    exact data.1.property.2
  · intro v hv edge
    rcases edge with edge | ⟨allowed, _, _⟩
    · exact data.1.property.1 v edge
    · exact allowed hv

theorem join_split_loops {Q : (V → V → Prop) → Prop} {forbidden : V → Prop}
    (graph : LoopFiber Q forbidden) : joinLoops (splitLoops graph) = graph := by
  classical
  apply Subtype.ext
  funext a b
  apply propext
  constructor
  · intro cases
    rcases cases with edge | ⟨_, eq, edge⟩
    · exact edge.2
    · change graph.val a a at edge
      simpa only [eq] using edge
  · intro edge
    by_cases eq : a = b
    · have allowed : ¬ forbidden a := by
        intro h
        exact graph.property.2 a h (eq ▸ edge)
      exact Or.inr ⟨allowed, eq, eq ▸ edge⟩
    · exact Or.inl ⟨eq, edge⟩

theorem split_join_loops {Q : (V → V → Prop) → Prop} {forbidden : V → Prop}
    (data : SimpleCoreFamily Q × ({v // ¬ forbidden v} → Prop)) :
    splitLoops (joinLoops data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    exact decorated_withoutLoops data.1.property.1 forbidden data.2
  · funext v
    apply propext
    constructor
    · intro cases
      rcases cases with edge | ⟨_, _, bit⟩
      · exact False.elim (data.1.property.1 v.val edge)
      · exact bit
    · intro bit
      exact Or.inr ⟨v.property, rfl, bit⟩

theorem core_family_finite (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop) :
    Nonempty (FiniteListing (SimpleCoreFamily Q)) :=
  ⟨subtypeListing (relationListing vertices.elements vertices.complete) _⟩

theorem loop_fiber_finite (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop)
    (forbidden : V → Prop) : Nonempty (FiniteListing (LoopFiber Q forbidden)) :=
  ⟨subtypeListing (relationListing vertices.elements vertices.complete) _⟩

noncomputable def allowedLoopListing (vertices : FiniteListing V) (forbidden : V → Prop) :
    FiniteListing {v // ¬ forbidden v} := subtypeListing vertices _

theorem free_loop_factor (vertices : FiniteListing V) (Q : (V → V → Prop) → Prop)
    (forbidden : V → Prop) :
    finiteCardinality (loop_fiber_finite vertices Q forbidden) =
      finiteCardinality (core_family_finite vertices Q) *
        2 ^ (allowedLoopListing vertices forbidden).elements.length := by
  let allowed := allowedLoopListing vertices forbidden
  have bitsFinite : Nonempty (FiniteListing ({v // ¬ forbidden v} → Prop)) :=
    ⟨predicateListing allowed.elements allowed.complete⟩
  have productFinite : Nonempty (FiniteListing
      (SimpleCoreFamily Q × ({v // ¬ forbidden v} → Prop))) :=
    ⟨productListing (Classical.choice (core_family_finite vertices Q)) (Classical.choice bitsFinite)⟩
  rw [cardinality_bijection (loop_fiber_finite vertices Q forbidden) productFinite
    splitLoops joinLoops join_split_loops split_join_loops,
    cardinality_product (core_family_finite vertices Q) bitsFinite productFinite,
    cardinality_predicates allowed bitsFinite]

theorem flow_withoutLoops_iff {E : V → V → Prop} {root : V} :
    Flow (withoutLoops E) root ↔ Flow E root :=
  ⟨fun flow v => reach_withoutLoops.mp (flow v), fun flow v => reach_withoutLoops.mpr (flow v)⟩

theorem collapse_withoutLoops_iff {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) :
    T1T2Collapse (withoutLoops E) root ↔ T1T2Collapse E root := by
  constructor
  · intro collapse
    exact hu_collapse_bounded vertices.length V E root vertices (Nat.le_refl _) complete flow
      (hu_withoutLoops_iff.mp (collapse_hu collapse))
  · intro collapse
    exact hu_collapse_bounded vertices.length V (withoutLoops E) root vertices
      (Nat.le_refl _) complete (flow_withoutLoops_iff.mpr flow)
      (hu_withoutLoops_iff.mpr (collapse_hu collapse))

def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v

theorem source_withoutLoops_iff {E : V → V → Prop} {source : V} :
    Source E source ↔ Source (withoutLoops E) source ∧ ¬ E source source := by
  classical
  constructor
  · intro noEntry
    exact ⟨fun _ edge => noEntry _ edge.2, noEntry source⟩
  · intro ⟨core, noLoop⟩ v edge
    by_cases eq : v = source
    · subst v
      exact noLoop edge
    · exact core v ⟨eq, edge⟩

theorem sink_withoutLoops_iff {E : V → V → Prop} {sink : V} :
    Sink E sink ↔ Sink (withoutLoops E) sink ∧ ¬ E sink sink := by
  classical
  constructor
  · intro noExit
    exact ⟨fun _ edge => noExit _ edge.2, noExit sink⟩
  · intro ⟨core, noLoop⟩ v edge
    by_cases eq : sink = v
    · subst v
      exact noLoop edge
    · exact core v ⟨eq, edge⟩

end ReducibleFlow.Formal

