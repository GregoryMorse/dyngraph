module
public import TerminalBlockQuotient

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def returnSurvivorOld (u : V) (v : Survivors (none : Option V)) : V := v.val.getD u

theorem return_survivor_old_some (u v : V) :
    returnSurvivorOld u ⟨some v, by simp⟩ = v := rfl

theorem return_survivor_old_injective (u : V) :
    ∀ p q, returnSurvivorOld u p = returnSurvivorOld u q → p = q := by
  intro p q same
  cases p with
  | mk p pSafe =>
      cases p with
      | none => exact False.elim (pSafe rfl)
      | some p =>
          cases q with
          | mk q qSafe =>
              cases q with
              | none => exact False.elim (qSafe rfl)
              | some q => exact Subtype.ext (congrArg some same)

theorem return_merge_old_projection (u : V) (different : (some u : Option V) ≠ none) (v : Option V) :
    returnSurvivorOld u (mergeMap (some u) none different v) = v.getD u := by
  cases v with
  | none => rw [mergeMap_removed]; rfl
  | some v => rw [mergeMap_survivor (x := ⟨some v, by simp⟩)]; rfl

/-- At an allowed exit, contraction of the return vertex adds only a
self-loop or an already-existing entry edge. The exact quotient arcs
project into the old graph with one harmless self-loop. -/
theorem allowed_return_contract_edge {E : V → V → Prop} {e u : V} {exits : V → Prop}
    (exitU : exits u) (only : ∀ v, exits v → v = u) (allowed : u = e ∨ E u e)
    (p q : Survivors (none : Option V))
    (edge : contractRelation (entryReturnRelation E e exits) (some u) none
      (entry_return_unique_predecessor (E := E) (e := e) exitU only).2.1 p q) :
    insertEdge E u u (returnSurvivorOld u p) (returnSurvivorOld u q) := by
  obtain ⟨x, y, old, source, target⟩ := edge
  have pOld := (congrArg (returnSurvivorOld u) source).symm.trans (return_merge_old_projection u _ x)
  have qOld := (congrArg (returnSurvivorOld u) target).symm.trans (return_merge_old_projection u _ y)
  cases x with
  | none =>
      cases y with
      | none => exact False.elim old
      | some y =>
          change y = e at old
          change returnSurvivorOld u p = u at pOld
          change returnSurvivorOld u q = y at qOld
          rcases allowed with atEntry | existing
          · exact Or.inr ⟨pOld, qOld.trans (old.trans atEntry.symm)⟩
          · exact Or.inl (pOld.symm ▸ (qOld.trans old).symm ▸ existing)
  | some x =>
      cases y with
      | none =>
          change returnSurvivorOld u p = x at pOld
          change returnSurvivorOld u q = u at qOld
          exact Or.inr ⟨pOld.trans (only x old), qOld⟩
      | some y =>
          change returnSurvivorOld u p = x at pOld
          change returnSurvivorOld u q = y at qOld
          exact Or.inl (pOld.symm ▸ qOld.symm ▸ old)

theorem allowed_return_old_root_hu {E : V → V → Prop} {e u root : V} {exits : V → Prop}
    (exitU : exits u) (only : ∀ v, exits v → v = u) (allowed : u = e ∨ E u e)
    (oldValid : HUreducible E root) : HUreducible (entryReturnRelation E e exits) (some root) := by
  let predecessor := entry_return_unique_predecessor (E := E) (e := e) exitU only
  let liftedRoot : Survivors (none : Option V) := ⟨some root, by simp⟩
  have loopValid := hu_inserted_backedge oldValid (dominates_self E root u)
  have contracted : HUreducible (contractRelation (entryReturnRelation E e exits) (some u) none
      predecessor.2.1) liftedRoot :=
    hu_injective_pullback (returnSurvivorOld u) (return_survivor_old_injective u)
      (allowed_return_contract_edge exitU only allowed) loopValid
  exact hu_contract_backward predecessor liftedRoot contracted

theorem allowed_return_every_header (vertices : FiniteListing V) {E : V → V → Prop}
    {e u : V} {exits : V → Prop} (strong : Strong E)
    (everywhere : ∀ root, T1T2Collapse E root) (exitU : exits u)
    (only : ∀ v, exits v → v = u) (allowed : u = e ∨ E u e) :
    ∀ root, T1T2Collapse (entryReturnRelation E e exits) root := by
  have allOld : ∀ root, HUreducible (entryReturnRelation E e exits) (some root) :=
    fun root => allowed_return_old_root_hu exitU only allowed (collapse_hu (everywhere root))
  have augmentedStrong := entry_return_strong strong e ⟨u, exitU⟩
  intro root
  apply (finite_collapse_iff_hu (optionVertexListing vertices).elements
    (optionVertexListing vertices).complete (augmentedStrong root)).mpr
  cases root with
  | some root => exact allOld root
  | none =>
      apply hu_root_successor _ (allOld e)
      intro v edge
      cases v with
      | none => exact False.elim edge
      | some v => exact congrArg some edge

theorem two_root_terminal_flat_root_edges (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) (flat : Acyclic (deleteVertex E a)) :
    ∀ v, v ≠ a → E a v := by
  intro v different
  have allShoot := hub_terminal_all_shoot (subtypeListing vertices (fun v => v ≠ a))
    (root_complement_flat_acyclic flat) (split_root_flat_terminal vertices terminal)
  exact allShoot ⟨v, different⟩

end ReducibleFlow.Formal

