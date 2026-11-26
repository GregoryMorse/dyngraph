module

public import LNF.Reducible.Collapse

public section

/-! Static collapse uses ownership, headers and types as its computational
core. Stored-body list order does not affect subsequent stages. This
congruence is used for body-set comparisons and exact maintained maps. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

structure CollapseCoreEq (left right : CollapseState V) : Prop where
  owner : left.owner = right.owner
  headers : left.headers = right.headers
  types : left.types = right.types

omit [DecidableEq V] in
theorem collapseCoreEq_refl (state : CollapseState V) : CollapseCoreEq state state :=
  ⟨rfl, rfl, rfl⟩

theorem captureBody_core_congr (left right : CollapseState V) (core : CollapseCoreEq left right)
    (head : V) (oldBody newBody : List V) (same : ∀ v, v ∈ oldBody ↔ v ∈ newBody) :
    CollapseCoreEq (captureBody left head oldBody) (captureBody right head newBody) := by
  refine ⟨?_, ?_, ?_⟩
  · funext v
    simp only [captureBody, core.owner, same]
  · funext v
    simp only [captureBody, same, core.headers]
  · simp only [captureBody]
    rw [core.types]

theorem markSeedless_core_congr (I : CollapseInputs V) (left right : CollapseState V)
    (core : CollapseCoreEq left right) (head : V) :
    CollapseCoreEq (markSeedless I left head) (markSeedless I right head) := by
  refine ⟨core.owner, core.headers, ?_⟩
  simp only [markSeedless]
  rw [core.types]

theorem collapseStep_core_transport (I : CollapseInputs V) (left right next : CollapseState V)
    (core : CollapseCoreEq left right) (head : V) (success : collapseStep I left head = some next) :
    ∃ other, collapseStep I right head = some other ∧ CollapseCoreEq next other := by
  have seeds : staticSeeds I left head = staticSeeds I right head := by
    funext key
    unfold staticSeeds
    rw [core.owner]
  have collection : staticCollection I left head = staticCollection I right head := by
    simp only [staticCollection]
    rw [core.owner, seeds]
  by_cases seeded : I.vertices.any (staticSeeds I left head) = true
  · rw [collapseStep, if_pos seeded] at success
    cases collected : collectValidate (staticCollection I left head) with
    | none => simp [collected] at success
    | some body =>
      simp only [collected, Option.map_some, Option.some.injEq] at success
      subst next
      refine ⟨captureBody right head body, ?_, captureBody_core_congr left right core head body body (fun _ => Iff.rfl)⟩
      rw [collapseStep, ← seeds, if_pos seeded, ← collection, collected]
      rfl
  · rw [collapseStep, if_neg seeded] at success
    have same := Option.some.inj success
    subst next
    refine ⟨markSeedless I right head, ?_, markSeedless_core_congr I left right core head⟩
    rw [collapseStep, ← seeds, if_neg seeded]

theorem collapseStages_core_transport (I : CollapseInputs V) (order : List V)
    (left right finalState : CollapseState V) (core : CollapseCoreEq left right)
    (success : collapseStages I order left = some finalState) :
    ∃ other, collapseStages I order right = some other ∧ CollapseCoreEq finalState other := by
  induction order generalizing left right with
  | nil =>
    have same := Option.some.inj success
    subst finalState
    exact ⟨right, rfl, core⟩
  | cons head rest ih =>
    cases executed : collapseStep I left head with
    | none => simp [collapseStages, executed] at success
    | some next =>
      obtain ⟨other, rightStep, nextCore⟩ := collapseStep_core_transport I left right next core head executed
      have continued : collapseStages I rest next = some finalState := by
        simpa only [collapseStages, executed] using success
      obtain ⟨result, rightTail, finalCore⟩ := ih next other nextCore continued
      exact ⟨result, by simpa only [collapseStages, rightStep] using rightTail, finalCore⟩

end LNF.Reducible
