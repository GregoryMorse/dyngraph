module

import LNF.Reducible.Self
public import LNF.Reducible.Boundary

public section

/-! Fixed-jungle back-edge updates. Back edges never participate in the
non-back predecessor collector. Only the target's seed set can change;
every earlier actual static stage is therefore identical, including its
owners, headers, bodies, types and rejection outcome. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def withBackEdge (I : CollapseInputs V) (source target : V) (present : Bool) : CollapseInputs V :=
  { I with edge := fun a b => if a = source ∧ b = target then present else I.edge a b }

theorem withBackEdge_off_target (I : CollapseInputs V) (source target : V) (present : Bool) (a b : V)
    (different : b ≠ target) : (withBackEdge I source target present).edge a b = I.edge a b := by
  simp [withBackEdge, different]

theorem withBackEdge_diagonal (I : CollapseInputs V) (source target : V) (present : Bool)
    (different : source ≠ target) (v : V) : (withBackEdge I source target present).edge v v = I.edge v v := by
  have notBoth : ¬ (v = source ∧ v = target) := fun both => different (both.1.symm.trans both.2)
  simp [withBackEdge, notBoth]

theorem static_raw_back_equal (I : CollapseInputs V) (source target : V) (present : Bool)
    (back : staticBack I source target = true) (state : CollapseState V) (head : V) :
    rawCandidate (staticCollection I state head) =
      rawCandidate (staticCollection (withBackEdge I source target present) state head) := by
  funext w v
  by_cases changed : w = source ∧ v = target
  · rcases changed with ⟨sameSource, sameTarget⟩
    subst w
    subst v
    simp only [rawCandidate, staticCollection]
    change (I.edge source target && decide (source ≠ target) && !staticBack I source target) =
      ((withBackEdge I source target present).edge source target && decide (source ≠ target) && !staticBack I source target)
    simp [back]
  · simp only [rawCandidate, staticCollection, withBackEdge, if_neg changed]
    rfl

theorem staticSeeds_back_other (I : CollapseInputs V) (source target : V) (present : Bool)
    (state : CollapseState V) (head : V) (different : head ≠ target) :
    staticSeeds I state head = staticSeeds (withBackEdge I source target present) state head := by
  funext key
  unfold staticSeeds
  apply congrArg (fun test => I.vertices.any test)
  funext v
  rw [withBackEdge_off_target I source target present v head different]
  rfl

theorem static_collect_back_other (I : CollapseInputs V) (source target : V) (present : Bool)
    (back : staticBack I source target = true) (state : CollapseState V) (head : V) (different : head ≠ target) :
    collectValidate (staticCollection I state head) =
      collectValidate (staticCollection (withBackEdge I source target present) state head) :=
  collect_query_ext _ _ rfl rfl rfl rfl rfl
    (staticSeeds_back_other I source target present state head different)
    (static_raw_back_equal I source target present back state head)

theorem markSeedless_back_equal (I : CollapseInputs V) (source target : V) (present : Bool)
    (back : staticBack I source target = true) (state : CollapseState V) (head : V) :
    markSeedless I state head = markSeedless (withBackEdge I source target present) state head := by
  have diagonal := withBackEdge_diagonal I source target present ((staticBack_iff I source target).mp back).1 head
  unfold markSeedless
  rw [diagonal]

theorem collapseStep_back_other (I : CollapseInputs V) (source target : V) (present : Bool)
    (back : staticBack I source target = true) (state : CollapseState V) (head : V) (different : head ≠ target) :
    collapseStep I state head = collapseStep (withBackEdge I source target present) state head := by
  have seeds := staticSeeds_back_other I source target present state head different
  have collected := static_collect_back_other I source target present back state head different
  unfold collapseStep
  change (if I.vertices.any (staticSeeds I state head) then
      (collectValidate (staticCollection I state head)).map (captureBody state head) else some (markSeedless I state head)) =
    (if I.vertices.any (staticSeeds (withBackEdge I source target present) state head) then
      (collectValidate (staticCollection (withBackEdge I source target present) state head)).map (captureBody state head)
      else some (markSeedless (withBackEdge I source target present) state head))
  rw [← seeds, ← collected, ← markSeedless_back_equal I source target present back state head]

theorem collapseStages_back_prefix (I : CollapseInputs V) (source target : V) (present : Bool)
    (back : staticBack I source target = true) (order : List V) (absent : target ∉ order) (state : CollapseState V) :
    collapseStages I order state = collapseStages (withBackEdge I source target present) order state := by
  induction order generalizing state with
  | nil => rfl
  | cons head rest ih =>
    have different : head ≠ target := by
      intro same
      subst head
      exact absent List.mem_cons_self
    have restAbsent : target ∉ rest := fun member => absent (List.mem_cons_of_mem head member)
    change (match collapseStep I state head with
      | none => none
      | some next => collapseStages I rest next) =
      (match collapseStep (withBackEdge I source target present) state head with
      | none => none
      | some next => collapseStages (withBackEdge I source target present) rest next)
    rw [← collapseStep_back_other I source target present back state head different]
    cases executed : collapseStep I state head with
    | none => rfl
    | some next => exact ih restAbsent next

/-- Both runs share one witnessed state immediately before the target header. -/
theorem back_update_actual_boundary (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source target : V) (present : Bool) (back : staticBack I source target = true)
    (finalState : CollapseState V) (success : collapse I = some finalState) :
    ∃ history rest before, reversePreorder I = history ++ target :: rest ∧
      collapseStages I history initialState = some before ∧
      collapseStages (withBackEdge I source target present) history initialState = some before ∧
      StageInvariant I.jungle history.reverse before ∧ MemberInvariant history.reverse before := by
  have included : target ∈ reversePreorder I := (reversePreorder_registered I target).mpr (registered target)
  obtain ⟨history, rest, before, split, prefixRun, _⟩ :=
    collapseStages_boundary I (reversePreorder I) initialState finalState target included success
  have ordered := reversePreorder_strict I unique
  rw [split, List.pairwise_append] at ordered
  have absent : target ∉ history := by
    intro member
    exact Nat.lt_irrefl _ (ordered.2.2 target member target List.mem_cons_self)
  have frame := collapseStages_back_prefix I source target present back history absent initialState
  have beforeInv := collapse_boundary_invariants I registered unique before target history rest split prefixRun
  exact ⟨history, rest, before, split, prefixRun, frame.symm.trans prefixRun, beforeInv.1, beforeInv.2.1⟩

theorem static_expand_back_equal (I : CollapseInputs V) (source target : V) (present : Bool)
    (back : staticBack I source target = true) (state : CollapseState V) (head : V) :
    expand (staticCollection I state head) = expand (staticCollection (withBackEdge I source target present) state head) := by
  have raw := static_raw_back_equal I source target present back state head
  have reads : liftedRead (staticCollection I state head) =
      liftedRead (staticCollection (withBackEdge I source target present) state head) := by
    funext key v
    simp only [liftedRead]
    rw [raw]
    rfl
  funext key v
  simp only [expand]
  rw [reads]
  rfl

theorem withBackEdge_insert_mono (I : CollapseInputs V) (source target : V) (a b : V)
    (edge : I.edge a b = true) : (withBackEdge I source target true).edge a b = true := by
  by_cases changed : a = source ∧ b = target <;> simp [withBackEdge, changed, edge]

/-- At the target, insertion adds just the current owner of the inserted source. -/
theorem staticSeeds_insert_back (I : CollapseInputs V) (source target : V)
    (registered : source ∈ I.vertices) (back : staticBack I source target = true)
    (state : CollapseState V) (key : V) :
    staticSeeds (withBackEdge I source target true) state target key =
      (staticSeeds I state target key || decide (state.owner source = key)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, decide_eq_true_eq]
  have classified := (staticBack_iff I source target).mp back
  constructor
  · intro seed
    obtain ⟨v, inRegistry, edge, different, below, owner⟩ :=
      (staticSeeds_iff (withBackEdge I source target true) state target key).mp seed
    by_cases same : v = source
    · subst v
      exact Or.inr owner
    · have oldEdge : I.edge v target = true := by simpa [withBackEdge, same] using edge
      exact Or.inl ((staticSeeds_iff I state target key).mpr ⟨v, inRegistry, oldEdge, different, below, owner⟩)
  · rintro (oldSeed | owner)
    · obtain ⟨v, inRegistry, edge, different, below, owner⟩ := (staticSeeds_iff I state target key).mp oldSeed
      exact (staticSeeds_iff (withBackEdge I source target true) state target key).mpr
        ⟨v, inRegistry, withBackEdge_insert_mono I source target v target edge, different, below, owner⟩
    · exact (staticSeeds_iff (withBackEdge I source target true) state target key).mpr
        ⟨source, registered, by simp [withBackEdge], classified.1, classified.2, owner⟩

/-- The maintained old map computes the owner of the actual updated prefix. -/
theorem maintained_back_query_boundary (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source target : V) (present : Bool) (back : staticBack I source target = true)
    (state : MaintainedState V) (forest : ForestExact I state) :
    let strict := maintained_strict_headers I registered unique state forest
    ∃ history rest before, reversePreorder I = history ++ target :: rest ∧
      collapseStages I history initialState = some before ∧
      collapseStages (withBackEdge I source target present) history initialState = some before ∧
      ∀ x, I.jungle.Anc target x → findLoopHead I.jungle state.headers strict x target = before.owner x := by
  dsimp only
  obtain ⟨finalState, success, headers, _⟩ := forest
  obtain ⟨history, rest, before, split, prefixRun, newPrefix, _, _⟩ :=
    back_update_actual_boundary I registered unique source target present back finalState success
  refine ⟨history, rest, before, split, prefixRun, newPrefix, ?_⟩
  intro x below
  have query := collapse_final_query_boundary I registered unique finalState before target history rest
    success split prefixRun x below
  exact (findLoopHead_headers_congr I.jungle state.headers finalState.headers _ _ headers x target).trans query

end LNF.Reducible
