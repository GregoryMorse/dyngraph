module

public import LNF.Reducible.DominatorWitnessData
import LNF.Dominance

public section

/-!
Path-dominance and the UNIQUE canonical immediate dominators for the
manuscript DAG example. Both complete candidate parent structures are
verified from the independently proved dominator recurrence. Existing
dominator-parent uniqueness then identifies the canonical trees; the
desired parent values are conclusions, not input assumptions.
-/

set_option autoImplicit false
namespace LNF.Reducible.DomWitness
open LNF ReducibleFlow.Formal

attribute [local instance] oldGraphDecidable currentGraphDecidable

private theorem sole_root_predecessor_dom (E : Vertex → Vertex → Prop)
    (target : Vertex) (different : target ≠ .r)
    (sole : ∀ source, E source target ↔ source = .r) (candidate : Vertex) :
    Dominates E .r candidate target ↔ candidate = target ∨ candidate = .r := by
  rw [dominates_nonroot_recurrence different]
  constructor
  · rintro (same | predecessors)
    · exact Or.inl same
    · exact Or.inr ((dominates_at_root_iff E .r candidate).mp (predecessors .r ((sole .r).mpr rfl)))
  · rintro (same | same)
    · exact Or.inl same
    · subst candidate
      exact Or.inr (fun source _ => dominates_root E .r source)

theorem oldDomA (candidate : Vertex) :
    Dominates oldGraph .r candidate .a ↔ candidate = .a ∨ candidate = .r :=
  sole_root_predecessor_dom oldGraph .a (by decide)
    (by intro source; cases source <;> decide) candidate

theorem oldDomB (candidate : Vertex) :
    Dominates oldGraph .r candidate .b ↔ candidate = .b ∨ candidate = .r :=
  sole_root_predecessor_dom oldGraph .b (by decide)
    (by intro source; cases source <;> decide) candidate

theorem currentDomA (candidate : Vertex) :
    Dominates currentGraph .r candidate .a ↔ candidate = .a ∨ candidate = .r :=
  sole_root_predecessor_dom currentGraph .a (by decide)
    (by intro source; cases source <;> decide) candidate

theorem currentDomB (candidate : Vertex) :
    Dominates currentGraph .r candidate .b ↔ candidate = .b ∨ candidate = .r :=
  sole_root_predecessor_dom currentGraph .b (by decide)
    (by intro source; cases source <;> decide) candidate

/-- Exact OLD path-dominator set of v: v, a and r. -/
theorem oldDomV (candidate : Vertex) :
    Dominates oldGraph .r candidate .v ↔ candidate = .v ∨ candidate = .a ∨ candidate = .r := by
  rw [dominates_nonroot_recurrence (by decide : Vertex.v ≠ Vertex.r)]
  constructor
  · rintro (same | predecessors)
    · exact Or.inl same
    · exact Or.inr ((oldDomA candidate).mp (predecessors .a (by rfl)))
  · rintro (same | earlier)
    · exact Or.inl same
    · right
      intro source edge
      have atA : source = .a := by
        cases source <;> simp_all [oldGraph, oldEdge]
      subst source
      exact (oldDomA candidate).mpr earlier

/-- Exact CURRENT path-dominator set of v: only v and r. The two
independently returning predecessor corridors exclude a and b. -/
theorem currentDomV (candidate : Vertex) :
    Dominates currentGraph .r candidate .v ↔ candidate = .v ∨ candidate = .r := by
  rw [dominates_nonroot_recurrence (by decide : Vertex.v ≠ Vertex.r)]
  constructor
  · rintro (same | predecessors)
    · exact Or.inl same
    · have fromA := (currentDomA candidate).mp (predecessors .a (by rfl))
      have fromB := (currentDomB candidate).mp (predecessors .b (by rfl))
      rcases fromA with atA | atRoot
      · subst candidate
        rcases fromB with impossible | impossible <;> contradiction
      · exact Or.inr atRoot
  · rintro (same | same)
    · exact Or.inl same
    · subst candidate
      exact Or.inr (fun source _ => dominates_root currentGraph .r source)

def oldParentMap : Vertex → Vertex
  | .v => .a
  | _ => .r

def currentParentMap : Vertex → Vertex := fun _ => .r

/-- Every OLD nearest-strict-parent clause is verified from actual path
dominance, covering the entire real-vertex table. Root uses the standard
self-parent convention of the imported DominatorParents semantics. -/
def oldParents : DominatorParents oldGraph .r where
  parent := oldParentMap
  root := rfl
  strict := by
    intro node different
    cases node with
    | r => exact False.elim (different rfl)
    | a => exact ⟨dominates_root oldGraph .r .a, by decide⟩
    | v => exact ⟨(oldDomV .a).mpr (Or.inr (Or.inl rfl)), by decide⟩
    | b => exact ⟨dominates_root oldGraph .r .b, by decide⟩
  nearest := by
    intro node notRoot candidate different dominated
    cases node with
    | r => exact False.elim (notRoot rfl)
    | a =>
      rcases (oldDomA candidate).mp dominated with same | same
      · exact False.elim (different same)
      · subst candidate
        exact dominates_self oldGraph .r .r
    | v =>
      rcases (oldDomV candidate).mp dominated with same | same | same
      · exact False.elim (different same)
      · subst candidate
        exact dominates_self oldGraph .r .a
      · subst candidate
        exact dominates_root oldGraph .r .a
    | b =>
      rcases (oldDomB candidate).mp dominated with same | same
      · exact False.elim (different same)
      · subst candidate
        exact dominates_self oldGraph .r .r

/-- Every CURRENT nearest-strict-parent clause is verified, with r the
parent of all three nonroot vertices. This is an output construction whose
obligations are proved, not a supplied correct-idom-table premise. -/
def currentParents : DominatorParents currentGraph .r where
  parent := currentParentMap
  root := rfl
  strict := by
    intro node different
    cases node with
    | r => exact False.elim (different rfl)
    | a => exact ⟨dominates_root currentGraph .r .a, by decide⟩
    | v => exact ⟨dominates_root currentGraph .r .v, by decide⟩
    | b => exact ⟨dominates_root currentGraph .r .b, by decide⟩
  nearest := by
    intro node notRoot candidate different dominated
    cases node with
    | r => exact False.elim (notRoot rfl)
    | a =>
      rcases (currentDomA candidate).mp dominated with same | same
      · exact False.elim (different same)
      · subst candidate
        exact dominates_self currentGraph .r .r
    | v =>
      rcases (currentDomV candidate).mp dominated with same | same
      · exact False.elim (different same)
      · subst candidate
        exact dominates_self currentGraph .r .r
    | b =>
      rcases (currentDomB candidate).mp dominated with same | same
      · exact False.elim (different same)
      · subst candidate
        exact dominates_self currentGraph .r .r

/-- The actual canonical OLD tree has the verified entire parent map. -/
theorem oldCanonical_eq :
    (canonicalDominatorParents vertices registered oldFlow).parent = oldParentMap :=
  dominator_parent_unique oldFlow (canonicalDominatorParents vertices registered oldFlow) oldParents

/-- The actual canonical CURRENT tree has the verified entire parent map. -/
theorem currentCanonical_eq :
    (canonicalDominatorParents vertices registered currentFlow).parent = currentParentMap :=
  dominator_parent_unique currentFlow (canonicalDominatorParents vertices registered currentFlow) currentParents

theorem oldIdomV : (canonicalDominatorParents vertices registered oldFlow).parent .v = .a :=
  congrFun oldCanonical_eq .v

theorem currentIdomV : (canonicalDominatorParents vertices registered currentFlow).parent .v = .r :=
  congrFun currentCanonical_eq .v

/-- Canonical dominator trees really DIFFER, despite identical empty LNF. -/
theorem differentDominatorTrees :
    (canonicalDominatorParents vertices registered oldFlow).parent ≠
      (canonicalDominatorParents vertices registered currentFlow).parent := by
  intro same
  have atV := congrFun same .v
  rw [oldIdomV, currentIdomV] at atV
  contradiction

/-- The entire EXACT manuscript witness is derived: both ordinary DAGs,
both actual valid configurations and real-root flows, single b->v insertion,
unchanged jungle, SAME actual empty static forests, and changed UNIQUE
canonical idom(v) from a to r. No clause is an input correctness certificate. -/
theorem dominatorCounterexample :
    ValidInput oldInputs ∧ ValidInput currentInputs ∧
      Acyclic oldGraph ∧ Acyclic currentGraph ∧
      Flow oldGraph .r ∧ Flow currentGraph .r ∧
      (∀ source target, currentInputs.edge source target =
        if source = .b ∧ target = .v then true else oldInputs.edge source target) ∧
      currentInputs.jungle = oldInputs.jungle ∧
      collapse oldInputs = some initialState ∧ collapse currentInputs = some initialState ∧
      (∀ node : Vertex, (initialState : CollapseState Vertex).headers node = none) ∧
      (canonicalDominatorParents vertices registered oldFlow).parent .v = .a ∧
      (canonicalDominatorParents vertices registered currentFlow).parent .v = .r ∧
      (canonicalDominatorParents vertices registered oldFlow).parent ≠
        (canonicalDominatorParents vertices registered currentFlow).parent := by
  exact ⟨oldValid, currentValid, oldAcyclic, currentAcyclic, oldFlow, currentFlow,
    single_insertion, rfl, emptyForests.1, emptyForests.2.1, fun _ => rfl,
    oldIdomV, currentIdomV, differentDominatorTrees⟩

end LNF.Reducible.DomWitness
