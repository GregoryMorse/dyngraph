module

public import LNF.Reducible.BackAcceptance
import LNF.Reducible.CoreEquivalence
import LNF.Reducible.CollectFrames

public section

/-! The actual already-captured back-insertion early return preserves the
entire static header/type forest and all stored-body sets. Exact list order
is irrelevant to the source maintained maps and subsequent static stages. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

theorem backInsertionBody_skipped_forest (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (already : (backCollection I registered unique oldFinal oldRun source head).eff
      ((backCollection I registered unique oldFinal oldRun source head).lift source) = some head) :
    ∃ newFinal, collapse (withBackEdge I source head true) = some newFinal ∧
      newFinal.headers = oldFinal.headers ∧ newFinal.types = oldFinal.types ∧ newFinal.owner = oldFinal.owner ∧
      ∀ p v, v ∈ newFinal.bodies p ↔ v ∈ oldFinal.bodies p := by
  let current := withBackEdge I source head true
  let D := backCollection I registered unique oldFinal oldRun source head
  have empty : backInsertionBody I registered unique oldFinal oldRun source head = some [] := by
    change (if D.eff (D.lift source) = some head then some [] else _) = some []
    have captured : D.eff (D.lift source) = some head := already
    rw [if_pos captured]
  have reducible := (backInsertionBody_acceptance_iff I valid registered unique source head back oldFinal oldRun).mp ⟨[], empty⟩
  obtain ⟨newFinal, newRun⟩ := (j_reducible_iff_augmented_hu current
    (withBackEdge_insert_valid I valid source head back) registered unique).mpr reducible
  obtain ⟨history, rest, before, split, oldPrefix, newPrefix, _, _⟩ :=
    back_update_actual_boundary I registered unique source head true back oldFinal oldRun
  have oldCollected := collapse_boundary_collected_body I registered unique oldFinal before head history rest
    oldRun split oldPrefix
  have newCollected := collapse_boundary_collected_body current registered unique newFinal before head history rest
    newRun split newPrefix
  obtain ⟨delta, collected, difference, _, _⟩ :=
    back_collect_delta_exact I registered unique source head back oldFinal newFinal oldRun newRun
  have collectedEmpty : collectValidate D = some [] :=
    (backInsertionBody_eq_collection I registered unique source head back oldFinal oldRun).symm.trans empty
  have deltaEmpty : delta = [] := Option.some.inj (collected.symm.trans collectedEmpty)
  subst delta
  have sameBody : ∀ v, v ∈ oldFinal.bodies head ↔ v ∈ newFinal.bodies head := by
    intro v
    constructor
    · intro included
      have oldClosure := (collected_body_exact _ registered oldCollected v).mp included
      apply (collected_body_exact _ registered newCollected v).mpr
      apply closure_mono (next := fun w p => expand (staticCollection current before head) w p = true)
        (more := fun key => staticSeeds current before head key = true) ?_ ?_ oldClosure
      · intro w p edge
        rw [← static_expand_back_equal I source head true back before head]
        exact edge
      · intro key selected
        rw [staticSeeds_insert_back I source head (registered source) back before key]
        rw [Bool.or_eq_true]
        exact Or.inl selected
    · intro included
      by_cases old : v ∈ oldFinal.bodies head
      · exact old
      · exact False.elim (List.not_mem_nil ((difference v).mpr ⟨included, old⟩))
  have oldMembers := collapse_member_invariant I registered unique oldRun
  have included : D.lift source ∈ oldFinal.bodies head := (oldMembers.bodies head _).mpr already
  have oldSeeded : I.vertices.any (staticSeeds I before head) = true := by
    cases seeded : I.vertices.any (staticSeeds I before head) with
    | true => rfl
    | false =>
      have seedless := collect_seedless (staticCollection I before head) registered seeded
      have noBody : oldFinal.bodies head = [] := Option.some.inj (oldCollected.symm.trans seedless)
      rw [noBody] at included
      exact False.elim (List.not_mem_nil included)
  have classification := (staticBack_iff I source head).mp back
  have newSeeded : current.vertices.any (staticSeeds current before head) = true := by
    apply List.any_eq_true.mpr
    refine ⟨before.owner source, registered _, ?_⟩
    exact (staticSeeds_iff current before head _).mpr
      ⟨source, registered source, by simp [current, withBackEdge], classification.1, classification.2, rfl⟩
  let oldNext := captureBody before head (oldFinal.bodies head)
  let newNext := captureBody before head (newFinal.bodies head)
  have oldStep : collapseStep I before head = some oldNext := by
    rw [collapseStep, if_pos oldSeeded, oldCollected]
    rfl
  have newStep : collapseStep current before head = some newNext := by
    rw [collapseStep, if_pos newSeeded, newCollected]
    rfl
  have oldSuffix : collapseStages I (head :: rest) before = some oldFinal := by
    unfold collapse at oldRun
    rw [split, collapseStages_append, oldPrefix] at oldRun
    exact oldRun
  have newSuffix : collapseStages current (head :: rest) before = some newFinal := by
    unfold collapse at newRun
    change collapseStages current (reversePreorder I) initialState = some newFinal at newRun
    rw [split, collapseStages_append, newPrefix] at newRun
    exact newRun
  have oldTail : collapseStages I rest oldNext = some oldFinal := by
    simpa only [collapseStages, oldStep] using oldSuffix
  have newTail : collapseStages current rest newNext = some newFinal := by
    simpa only [collapseStages, newStep] using newSuffix
  have core := captureBody_core_congr before before (collapseCoreEq_refl before) head _ _ sameBody
  obtain ⟨other, otherRun, finalCore⟩ := collapseStages_core_transport I rest oldNext newNext oldFinal core oldTail
  have ordered := reversePreorder_strict I unique
  rw [split, List.pairwise_append] at ordered
  have absent : head ∉ rest := by
    intro present
    exact Nat.lt_irrefl _ ((List.pairwise_cons.mp ordered.2.1).1 head present)
  have frame := collapseStages_back_prefix I source head true back rest absent newNext
  have sameFinal : other = newFinal := Option.some.inj ((frame.symm.trans otherRun).symm.trans newTail)
  subst other
  refine ⟨newFinal, newRun, finalCore.headers.symm, finalCore.types.symm, finalCore.owner.symm, ?_⟩
  intro p v
  rw [(collapse_member_invariant current registered unique newRun).bodies p v,
    finalCore.headers.symm, (oldMembers.bodies p v)]

/-- The source early-return guard on the actual maintained headers
preserves the full maintained invariant by leaving the state unchanged. -/
theorem maintained_back_skip_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source head : V) (back : staticBack I source head = true)
    (skip : state.headers (findLoopHead I.jungle state.headers
      (maintained_strict_headers I registered unique state invariant.1) source head) = some head) :
    MaintainedInvariant (withBackEdge I source head true) state := by
  obtain ⟨oldFinal, oldRun, headers, types⟩ := invariant.1
  have query := findLoopHead_headers_congr I.jungle state.headers oldFinal.headers
    (maintained_strict_headers I registered unique state invariant.1)
    (collapse_strict_headers I registered unique oldRun) headers source head
  have already : (backCollection I registered unique oldFinal oldRun source head).eff
      ((backCollection I registered unique oldFinal oldRun source head).lift source) = some head := by
    change oldFinal.headers (findLoopHead I.jungle oldFinal.headers
      (collapse_strict_headers I registered unique oldRun) source head) = some head
    rw [← query, ← headers]
    exact skip
  obtain ⟨newFinal, newRun, newHeaders, newTypes, _, _⟩ :=
    backInsertionBody_skipped_forest I valid registered unique source head back oldFinal oldRun already
  exact ⟨⟨newFinal, newRun, headers.trans newHeaders.symm, types.trans newTypes.symm⟩, invariant.2⟩

end LNF.Reducible
