module

public import LNF.Reducible.QueryFacts

public section

/-! Stability of prospective-header queries under a later body write.
The primitive write frame, validated ancestry and frozen-query fixed points
suffice. This will connect a static processing boundary to its final forest
and support duplicate/order reasoning without assuming oracle equality. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem climb_next_subtree (J : Jungle V) (headers : V → Option V)
    (links : ∀ v p, headers v = some p → J.Anc p v) (x head p : V)
    (below : J.Anc head x) (current : headers x = some p) (continues : ¬ intervalAncestor J p head) :
    J.Anc head p ∧ head ≠ p := by
  have nextBelow : J.Anc head p := by
    rcases ancestor_comparable J below (links x p current) with inner | outer
    · exact inner
    · exact False.elim (continues ((ancestor_iff_interval J p head).mp outer))
  refine ⟨nextBelow, ?_⟩
  intro same
  subst p
  exact continues ((ancestor_iff_interval J head head).mp (ancestor_refl J head))

variable [DecidableEq V]

/-- Every old trace below h survives a validated write at a no-later-preorder header. -/
theorem climbRun_later_body_write (J : Jungle V) (headers updated : V → Option V)
    (strict : StrictHeaders J headers) (links : ∀ v p, headers v = some p → J.Anc p v)
    (head other : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some other else headers v)
    (bodyAncestors : ∀ v, v ∈ body → J.Anc other v)
    (bodyFixed : ∀ v, v ∈ body → findLoopHead J headers strict v other = v)
    (later : J.pre (some other) ≤ J.pre (some head)) {x result : V} {n : Nat}
    (run : ClimbRun J headers head x result n) (below : J.Anc head x) :
    ClimbRun J updated head x result n := by
  revert below
  induction run with
  | @stop v stopped =>
    intro below
    apply ClimbRun.stop
    by_cases included : v ∈ body
    · have otherAncestor : J.Anc other head := by
        rcases ancestor_comparable J below (bodyAncestors v included) with inner | outer
        · have weak := ((ancestor_iff_interval J head other).mp inner).1
          have same : head = other := Option.some.inj (J.pre_injective _ _ (Nat.le_antisymm weak later))
          subst other
          exact ancestor_refl J head
        · exact outer
      exact Or.inr ⟨other, by rw [writes v, if_pos included],
        (ancestor_iff_interval J other head).mp otherAncestor⟩
    · have same : updated v = headers v := by rw [writes v, if_neg included]
      rcases stopped with terminal | ⟨p, link, contains⟩
      · exact Or.inl (same.trans terminal)
      · exact Or.inr ⟨p, same.trans link, contains⟩
  | @step v p result n link continues previous ih =>
    intro below
    have next := climb_next_subtree J headers links v head p below link continues
    have cannotOther : ¬ intervalAncestor J p other := by
      intro contains
      have smaller := proper_ancestor_pre_lt next.1 next.2
      have weak := contains.1
      omega
    have outside : v ∉ body := by
      intro included
      have stopped := (findLoopHead_correct J headers strict v other).1
      rw [bodyFixed v included] at stopped
      exact climb_stop_disjoint stopped link cannotOther
    exact ClimbRun.step (by rw [writes v, if_neg outside]; exact link) continues (ih next.1)

theorem findLoopHead_later_body_write (J : Jungle V) (headers updated : V → Option V)
    (strict : StrictHeaders J headers) (newStrict : StrictHeaders J updated)
    (links : ∀ v p, headers v = some p → J.Anc p v) (head other : V) (body : List V)
    (writes : ∀ v, updated v = if v ∈ body then some other else headers v)
    (bodyAncestors : ∀ v, v ∈ body → J.Anc other v)
    (bodyFixed : ∀ v, v ∈ body → findLoopHead J headers strict v other = v)
    (later : J.pre (some other) ≤ J.pre (some head)) (x : V) (below : J.Anc head x) :
    findLoopHead J updated newStrict x head = findLoopHead J headers strict x head := by
  obtain ⟨n, run, _⟩ := findLoopHead_run J headers strict x head
  have newRun := climbRun_later_body_write J headers updated strict links head other body writes bodyAncestors bodyFixed later run below
  exact ((findLoopHead_correct J updated newStrict x head).2 _ n newRun).symm

/-- Actual dynamic collection supplies every structural premise of the frame. -/
theorem dynamic_collect_later_query_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head other : V) {body : List V}
    (collected : collectValidate (dynamicCollection I headers overlay proper other
      (repairSeeds I headers overlay proper other)) = some body)
    (later : I.jungle.pre (some other) ≤ I.jungle.pre (some head)) (x : V) (below : I.jungle.Anc head x) :
    findLoopHeadOverlay I.jungle headers (writeBody overlay other body).heads
      (properEffective_strict I.jungle headers (writeBody overlay other body)
        (dynamic_collect_preserves_proper I registered headers overlay proper other collected)) x head =
    findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) x head := by
  apply findLoopHead_later_body_write I.jungle (effectiveHeaders headers overlay.heads)
    (effectiveHeaders headers (writeBody overlay other body).heads) _ _
    (fun v p edge => (proper v p edge).1) head other body _ _ _ later x below
  · intro v
    by_cases included : v ∈ body
    · rw [effectiveHeaders, body_write_member overlay other body v included, if_pos included]
    · rw [effectiveHeaders, body_write_frame overlay other body v included, if_neg included]
      rfl
  · intro v included
    have allowed := collected_body_allowed _ registered collected included
    have interval : intervalAncestor I.jungle other v := by simpa only [dynamicCollection, decide_eq_true_eq] using allowed
    exact (ancestor_iff_interval I.jungle other v).mpr interval
  · intro v included
    exact dynamic_collect_fixed I registered headers overlay proper other collected v included

end LNF.Reducible