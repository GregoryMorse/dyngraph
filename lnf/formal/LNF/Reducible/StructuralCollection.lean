module

import LNF.CheckedStepTrace
public import LNF.CostSums
public import LNF.Reducible.CollectAttemptTrace

public section

/-! A graph-defined body envelope for every frozen collector query.
Admissible edges and seeds are determined before execution. Their least
closure contains every popped key, including rejection, and agrees exactly
with the validated body on success. No observed-cost parameter is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def admissibleExpand (I : CollectInputs V) (key node : V) : Bool :=
  expand I key node && I.allowed key

@[expose] def admissibleSeeds (I : CollectInputs V) (key : V) : Bool :=
  I.seeds key && I.allowed key

@[expose] def admissiblePredClosure (I : CollectInputs V) (key : V) : Prop :=
  PredClosure (fun a b => admissibleExpand I a b = true)
    (fun a => I.seeds a = true ∧ I.allowed a = true) key

@[expose] def structuralCollectBody (I : CollectInputs V) : List V :=
  worklist (admissibleExpand I) I.vertices (admissibleSeeds I)

theorem admissibleExpand_iff (I : CollectInputs V) (key node : V) :
    admissibleExpand I key node = true ↔ expand I key node = true ∧ I.allowed key = true := by
  simp [admissibleExpand]

omit [DecidableEq V] in
theorem admissibleSeeds_iff (I : CollectInputs V) (key : V) :
    admissibleSeeds I key = true ↔ I.seeds key = true ∧ I.allowed key = true := by
  simp [admissibleSeeds]

theorem structuralCollectBody_exact (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) (key : V) :
    key ∈ structuralCollectBody I ↔ admissiblePredClosure I key := by
  unfold structuralCollectBody admissiblePredClosure
  rw [worklist_exact_registered _ _ registered]
  simp only [admissibleSeeds_iff]

theorem structuralCollectBody_finite (I : CollectInputs V) :
    (structuralCollectBody I).Nodup ∧ structuralCollectBody I ⊆ I.vertices ∧
      (structuralCollectBody I).length ≤ I.vertices.length := by
  have spec := worklist_spec (admissibleExpand I) I.vertices (admissibleSeeds I)
  exact ⟨spec.once, spec.registered, spec.pops⟩

theorem checkAt_admissibleExpand (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) (node : V) (passed : checkAt I node = true)
    (key : V) : expand I key node = admissibleExpand I key node := by
  have safe : expand I key node = true → I.allowed key = true := by
    intro expanded
    obtain ⟨source, _, raw, same⟩ :=
      (liftedRead_iff I key node).mp ((expand_iff I key node).mp expanded).1
    have allowed := (allImplies_true _ registered _ _).mp passed source raw
    rwa [same] at allowed
  unfold admissibleExpand
  cases expanded : expand I key node
  · rfl
  · simp only [safe expanded, Bool.and_true]

omit [DecidableEq V] in
theorem admissibleSeeds_eq_of_validation (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices)
    (validated : allImplies I.vertices I.seeds I.allowed = true) :
    admissibleSeeds I = I.seeds := by
  funext key
  have safe := (allImplies_true _ registered _ _).mp validated key
  unfold admissibleSeeds
  cases seeded : I.seeds key
  · rfl
  · simp only [safe seeded, Bool.and_true]

theorem collectAttemptTrace_admissible_steps (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) :
    checkedWorklistTrace (expand I) (checkAt I) I.vertices I.seeds =
      checkedWorklistTrace (admissibleExpand I) (checkAt I) I.vertices I.seeds :=
  checkedWorklistTrace_checked_step_congr _ _ _ (checkAt_admissibleExpand I registered) _ _

theorem collectAttemptTrace_structural_prefix (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) :
    ∃ suffix, (collectAttemptTrace I).1 ++ suffix = structuralCollectBody I := by
  unfold collectAttemptTrace
  by_cases validated : allImplies I.vertices I.seeds I.allowed = true
  · simp only [if_pos validated]
    rw [collectAttemptTrace_admissible_steps I registered]
    unfold structuralCollectBody
    rw [admissibleSeeds_eq_of_validation I registered validated]
    exact checkedWorklistTrace_pops_prefix _ _ _ _
  · simp only [if_neg validated]
    exact ⟨structuralCollectBody I, rfl⟩

theorem collectAttemptTrace_structural_subset (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) :
    (collectAttemptTrace I).1 ⊆ structuralCollectBody I := by
  obtain ⟨suffix, same⟩ := collectAttemptTrace_structural_prefix I registered
  intro key included
  rw [← same]
  exact List.mem_append_left suffix included

theorem collectValidate_structural_body (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) {body : List V}
    (success : collectValidate I = some body) : body = structuralCollectBody I := by
  have validated : allImplies I.vertices I.seeds I.allowed = true :=
    (allImplies_true _ registered _ _).mpr ((collect_success I registered body).mp success).1
  have execution : checkedWorklist (expand I) (checkAt I) I.vertices I.seeds = some body := by
    simpa only [collectValidate, if_pos validated] using success
  have same := congrArg Prod.snd (collectAttemptTrace_admissible_steps I registered)
  rw [checkedWorklistTrace_result, checkedWorklistTrace_result] at same
  have nextExecution : checkedWorklist (admissibleExpand I) (checkAt I) I.vertices I.seeds = some body :=
    same.symm.trans execution
  unfold structuralCollectBody
  rw [admissibleSeeds_eq_of_validation I registered validated]
  exact ((checkedWorklist_success _ _ _ _ body).mp nextExecution).1

theorem structuralCollectBody_allowed (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) (key : V)
    (included : key ∈ structuralCollectBody I) : I.allowed key = true := by
  have closure := (structuralCollectBody_exact I registered key).mp included
  apply closure_least (P := fun a => I.allowed a = true) ?_ ?_ closure
  · intro a seed
    exact seed.2
  · intro a b edge _
    exact ((admissibleExpand_iff I a b).mp edge).2

theorem structuralCollectBody_excludes_head (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) (noSelfSeed : I.seeds I.head = false)
    (key : V) (included : key ∈ structuralCollectBody I) : key ≠ I.head := by
  have closure := (structuralCollectBody_exact I registered key).mp included
  apply closure_least (P := fun a => a ≠ I.head) ?_ ?_ closure
  · intro a seed same
    rw [same, noSelfSeed] at seed
    simp at seed
  · intro a b edge _
    exact ((expand_iff I a b).mp ((admissibleExpand_iff I a b).mp edge).1).2.1

theorem structuralCollectBody_seedless (I : CollectInputs V)
    (seedless : ∀ key, I.seeds key = false) : structuralCollectBody I = [] := by
  unfold structuralCollectBody
  apply worklist_empty
  apply List.filter_eq_nil_iff.mpr
  intro key _
  simp [admissibleSeeds, seedless key]

/-- The envelope is a graph closure even when its enumeration uses another
legal pop order. This does not yet refine a physical Python collector. -/
theorem structuralCollectBody_legal_pop_order (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) {output : List V}
    (run : WorklistRun (admissibleExpand I) I.vertices (admissibleSeeds I) output) (key : V) :
    key ∈ output ↔ key ∈ structuralCollectBody I := by
  unfold structuralCollectBody
  rw [worklist_run_exact_registered registered run, worklist_exact_registered _ _ registered]

theorem collectAttemptTrace_structural_pops (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) :
    (collectAttemptTrace I).1.length ≤ (structuralCollectBody I).length := by
  obtain ⟨suffix, same⟩ := collectAttemptTrace_structural_prefix I registered
  rw [← same, List.length_append]
  exact Nat.le_add_right _ _

theorem collectAttemptTrace_structural_weight (I : CollectInputs V)
    (registered : ∀ key, key ∈ I.vertices) (weight : V → Nat) :
    vertexWeightSum weight (collectAttemptTrace I).1 ≤
      vertexWeightSum weight (structuralCollectBody I) :=
  vertexWeightSum_le_of_nodup_subset weight (collectAttemptTrace_single_pop I).1
    (collectAttemptTrace_structural_subset I registered)

end LNF.Reducible
