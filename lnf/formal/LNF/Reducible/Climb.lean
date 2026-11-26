module

public import LNF.Reducible.EntryRoot

public section

/-! Overlay-aware header climbs and sentinel guards. Strict effective header
ranks are a termination hypothesis; repair must establish this hypothesis
for the actual overlay rather than assume a correct representative query. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- `none` means absent; `some none` explicitly clears the committed header. -/
@[expose] def effectiveHeaders (base : V → Option V) (overlay : V → Option (Option V)) (v : V) : Option V :=
  match overlay v with
  | none => base v
  | some value => value

@[expose] def StrictHeaders (J : Jungle V) (headers : V → Option V) : Prop :=
  ∀ v p, headers v = some p → J.pre (some p) < J.pre (some v)

@[expose] def ClimbStopped (J : Jungle V) (headers : V → Option V) (head v : V) : Prop :=
  headers v = none ∨ ∃ p, headers v = some p ∧ intervalAncestor J p head

/-- Exactly the source while-loop, with termination justified by effective rank. -/
@[expose] def findLoopHead (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head : V) : V :=
  match _current : headers x with
  | none => x
  | some p => if intervalAncestor J p head then x else findLoopHead J headers strict p head
termination_by J.pre (some x)
decreasing_by exact strict x p _current

theorem findLoopHead_none (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head : V) (current : headers x = none) : findLoopHead J headers strict x head = x := by
  rw [findLoopHead, current]

theorem findLoopHead_stop (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head p : V) (current : headers x = some p) (contains : intervalAncestor J p head) :
    findLoopHead J headers strict x head = x := by
  rw [findLoopHead, current]
  simp only [if_pos contains]

theorem findLoopHead_step (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head p : V) (current : headers x = some p) (contains : ¬ intervalAncestor J p head) :
    findLoopHead J headers strict x head = findLoopHead J headers strict p head := by
  rw [findLoopHead, current]
  simp only [if_neg contains]

/-- Operational runs count actual parent traversals, not DFS timestamp gaps. -/
inductive ClimbRun (J : Jungle V) (headers : V → Option V) (head : V) : V → V → Nat → Prop where
  | stop {v : V} : ClimbStopped J headers head v → ClimbRun J headers head v v 0
  | step {v p result : V} {n : Nat} : headers v = some p → ¬ intervalAncestor J p head →
      ClimbRun J headers head p result n → ClimbRun J headers head v result (n + 1)

theorem findLoopHead_run (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head : V) : ∃ n, ClimbRun J headers head x (findLoopHead J headers strict x head) n ∧
      n + J.pre (some (findLoopHead J headers strict x head)) ≤ J.pre (some x) := by
  cases current : headers x with
  | none =>
    refine ⟨0, ?_, ?_⟩
    · simpa only [findLoopHead_none J headers strict x head current] using (ClimbRun.stop (Or.inl current) : ClimbRun J headers head x x 0)
    · simp only [findLoopHead_none J headers strict x head current, Nat.zero_add, Nat.le_refl]
  | some p =>
    by_cases contains : intervalAncestor J p head
    · refine ⟨0, ?_, ?_⟩
      · simpa only [findLoopHead_stop J headers strict x head p current contains] using
          (ClimbRun.stop (Or.inr ⟨p, current, contains⟩) : ClimbRun J headers head x x 0)
      · simp only [findLoopHead_stop J headers strict x head p current contains, Nat.zero_add, Nat.le_refl]
    · obtain ⟨n, run, bound⟩ := findLoopHead_run J headers strict p head
      refine ⟨n + 1, ?_, ?_⟩
      · simpa only [findLoopHead_step J headers strict x head p current contains] using ClimbRun.step current contains run
      · simp only [findLoopHead_step J headers strict x head p current contains]
        have decreases := strict x p current
        omega
termination_by J.pre (some x)
decreasing_by exact strict x p current

theorem climbRun_stopped {J : Jungle V} {headers : V → Option V} {head x result : V} {n : Nat}
    (run : ClimbRun J headers head x result n) : ClimbStopped J headers head result := by
  induction run with
  | stop stopped => exact stopped
  | step _ _ _ ih => exact ih

theorem climb_stop_disjoint {J : Jungle V} {headers : V → Option V} {head v p : V}
    (stopped : ClimbStopped J headers head v) (current : headers v = some p)
    (continues : ¬ intervalAncestor J p head) : False := by
  rcases stopped with absent | ⟨q, atQ, contains⟩
  · rw [current] at absent
    contradiction
  · have same := Option.some.inj (atQ.symm.trans current)
    subst q
    exact continues contains

theorem climbRun_unique {J : Jungle V} {headers : V → Option V} {head x left right : V} {n m : Nat}
    (first : ClimbRun J headers head x left n) (second : ClimbRun J headers head x right m) :
    left = right ∧ n = m := by
  induction first generalizing right m with
  | stop stopped =>
    cases second with
    | stop _ => exact ⟨rfl, rfl⟩
    | step current continues _ => exact False.elim (climb_stop_disjoint stopped current continues)
  | step current continues _ ih =>
    cases second with
    | stop stopped => exact False.elim (climb_stop_disjoint stopped current continues)
    | step other _ rest =>
      have same := Option.some.inj (current.symm.trans other)
      subst same
      obtain ⟨equalResult, equalLength⟩ := ih rest
      exact ⟨equalResult, congrArg (fun k => k + 1) equalLength⟩

theorem findLoopHead_correct (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (x head : V) :
    ClimbStopped J headers head (findLoopHead J headers strict x head) ∧
    ∀ result n, ClimbRun J headers head x result n → result = findLoopHead J headers strict x head := by
  obtain ⟨n, run, _⟩ := findLoopHead_run J headers strict x head
  exact ⟨climbRun_stopped run, fun _ _ other => (climbRun_unique other run).1⟩

theorem climbRun_header_path {J : Jungle V} {headers : V → Option V} {head x result : V} {n : Nat}
    (run : ClimbRun J headers head x result n) : Reach (HeaderEdge headers) result x := by
  induction run with
  | stop _ => exact Reach.refl
  | step current _ _ ih => exact Reach.tail ih current

theorem climbRun_subtree {J : Jungle V} {headers : V → Option V} {head x result : V} {n : Nat}
    (links : ∀ v p, headers v = some p → J.Anc p v)
    (run : ClimbRun J headers head x result n) : J.Anc result x := by
  exact reach_simulate (fun a b edge => links b a edge) (climbRun_header_path run)

/-- The guard includes equality with the prospective enclosing header. -/
theorem findLoopHead_equal_parent_stops (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (x head : V) (current : headers x = some head) :
    findLoopHead J headers strict x head = x :=
  findLoopHead_stop J headers strict x head head current
    ((ancestor_iff_interval J head head).mp (ancestor_refl J head))

/-- A direct member's result cannot satisfy a proper-ancestor-only stopping rule. -/
theorem equal_parent_not_proper_stop (headers : V → Option V) (x head : V)
    (current : headers x = some head) :
    ¬ (headers x = none ∨ ∃ p, headers x = some p ∧ p ≠ head) := by
  rintro (absent | ⟨p, other, different⟩)
  · rw [current] at absent
    contradiction
  · exact different (Option.some.inj (other.symm.trans current))

theorem header_root_ancestor (headers : V → Option V) {a b : V}
    (root : headers b = none) (walk : Reach (HeaderEdge headers) a b) : a = b := by
  cases walk with
  | refl => rfl
  | @tail p _ _ edge =>
    have impossible : (none : Option V) = some p := root.symm.trans edge
    contradiction

theorem climbRun_owner_eq {J : Jungle V} {processed : List V} {state : CollapseState V}
    {head x result : V} {n : Nat} (members : MemberInvariant processed state)
    (run : ClimbRun J state.headers head x result n) : state.owner result = state.owner x := by
  induction run with
  | stop _ => rfl
  | step current _ _ ih => exact ih.trans (members.ownerEdges _ _ current)

theorem stage_strict_headers (J : Jungle V) (processed : List V) (state : CollapseState V)
    (structureInv : StageInvariant J processed state) : StrictHeaders J state.headers := by
  intro v p edge
  have proper := structureInv.links v p edge
  exact proper_ancestor_pre_lt proper.1 proper.2

/-- At the actual static processing boundary the climb computes the partition owner. -/
theorem stage_findLoopHead_eq_owner (J : Jungle V) (processed : List V) (state : CollapseState V)
    (members : MemberInvariant processed state) (strict : StrictHeaders J state.headers)
    (head : V) (previous : ∀ p, p ∈ processed → J.pre (some head) < J.pre (some p)) (x : V) :
    findLoopHead J state.headers strict x head = state.owner x := by
  obtain ⟨n, run, _⟩ := findLoopHead_run J state.headers strict x head
  have absent : state.headers (findLoopHead J state.headers strict x head) = none := by
    rcases climbRun_stopped run with noneParent | ⟨p, edge, contains⟩
    · exact noneParent
    · have past := members.named _ p edge
      have greater := previous p past
      have weak := contains.1
      omega
  have root := header_root_ancestor state.headers absent
    (members.chains (findLoopHead J state.headers strict x head))
  exact root.symm.trans (climbRun_owner_eq members run)

/-- The option-aware ancestor test used by the integer sentinel implementation. -/
@[expose] def rootAwareAncestor (J : Jungle V) (value : Option V) (head : V) : Prop :=
  match value with
  | none => True
  | some p => intervalAncestor J p head

theorem rootAwareAncestor_interval (J : Jungle V) (value : Option V) (head : V) :
    rootAwareAncestor J value head ↔
      J.pre value ≤ J.pre (some head) ∧ J.post (some head) ≤ J.post value := by
  cases value with
  | none => exact ⟨fun _ => (J.ancestry_intervals none (some head)).mp (J.spans head), fun _ => True.intro⟩
  | some p => rfl

/-- Any nonzero real-vertex encoding licenses zero as the absent header. -/
def encodeHeader (code : V → Nat) : Option V → Nat
  | none => 0
  | some v => code v

@[expose] def optionClimbGuard (J : Jungle V) (base : V → Option V) (overlay : V → Option (Option V))
    (x head : V) : Prop :=
  ∃ p, effectiveHeaders base overlay x = some p ∧ ¬ intervalAncestor J p head

def encodedClimbGuard (J : Jungle V) (code : V → Nat) (base : V → Option V)
    (overlay : V → Option (Option V)) (x head : V) : Prop :=
  (encodeHeader code (base x) ≠ 0 ∨ overlay x ≠ none) ∧
    ¬ rootAwareAncestor J (effectiveHeaders base overlay x) head

theorem encodeHeader_ne_zero (code : V → Nat) (nonzero : ∀ v, code v ≠ 0) (value : Option V) :
    encodeHeader code value ≠ 0 ↔ value ≠ none := by
  cases value <;> simp [encodeHeader, nonzero]

/-- This includes an explicit overlay write of NONE, which also stops. -/
theorem sentinel_guard_equivalent (J : Jungle V) (code : V → Nat) (nonzero : ∀ v, code v ≠ 0)
    (base : V → Option V) (overlay : V → Option (Option V)) (x head : V) :
    encodedClimbGuard J code base overlay x head ↔ optionClimbGuard J base overlay x head := by
  rw [encodedClimbGuard, encodeHeader_ne_zero code nonzero]
  cases overridden : overlay x with
  | none =>
    cases committed : base x <;>
      simp [optionClimbGuard, effectiveHeaders, overridden, committed, rootAwareAncestor]
  | some value =>
    cases value <;>
      simp [optionClimbGuard, effectiveHeaders, overridden, rootAwareAncestor]

/-- The complete overlay-aware source helper. Proof arguments erase at runtime. -/
@[expose] def findLoopHeadOverlay (J : Jungle V) (base : V → Option V) (overlay : V → Option (Option V))
    (strict : StrictHeaders J (effectiveHeaders base overlay)) (x head : V) : V :=
  findLoopHead J (effectiveHeaders base overlay) strict x head

theorem overlay_findLoopHead_correct (J : Jungle V) (base : V → Option V)
    (overlay : V → Option (Option V)) (strict : StrictHeaders J (effectiveHeaders base overlay))
    (x head : V) :
    ClimbStopped J (effectiveHeaders base overlay) head (findLoopHeadOverlay J base overlay strict x head) ∧
    ∀ result n, ClimbRun J (effectiveHeaders base overlay) head x result n →
      result = findLoopHeadOverlay J base overlay strict x head :=
  findLoopHead_correct J (effectiveHeaders base overlay) strict x head

/-- The library has a concrete injective encoding with no real vertex at zero. -/
def jungleHeaderCode (J : Jungle V) (v : V) : Nat := J.pre (some v) + 1

theorem jungleHeaderCode_nonzero (J : Jungle V) (v : V) : jungleHeaderCode J v ≠ 0 := by
  simp [jungleHeaderCode]

theorem jungleHeaderCode_injective (J : Jungle V) {v w : V}
    (same : jungleHeaderCode J v = jungleHeaderCode J w) : v = w := by
  apply Option.some.inj
  apply J.pre_injective
  exact Nat.add_right_cancel same

variable [DecidableEq V]

/-- The actual static result supplies the strict-rank premise for committed climbs. -/
theorem collapse_strict_headers (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) {state : CollapseState V} (success : collapse I = some state) :
    StrictHeaders I.jungle state.headers :=
  fun v p link => collapse_header_strict I registered unique success p v link

omit [DecidableEq V] in
/-- A climb never enters the queried header through a parent step, because that parent triggers the stop test. -/
theorem findLoopHead_ne_query_header (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source head : V) (different : source ≠ head) : findLoopHead J headers strict source head ≠ head := by
  cases current : headers source with
  | none => rw [findLoopHead_none J headers strict source head current]; exact different
  | some parent =>
    by_cases contains : intervalAncestor J parent head
    · rw [findLoopHead_stop J headers strict source head parent current contains]
      exact different
    · rw [findLoopHead_step J headers strict source head parent current contains]
      apply findLoopHead_ne_query_header J headers strict parent head
      intro same
      subst parent
      exact contains ⟨Nat.le_refl _, Nat.le_refl _⟩
termination_by J.pre (some source)
decreasing_by exact strict source parent current

end LNF.Reducible
