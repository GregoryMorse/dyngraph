module

public import LNF.ResidualWorklist
public import LNF.Reducible.Collect

public section

/-! Exact executable collector deltas. Already absorbed representatives
are suppressed by the same direct-header exclusion used by the source
collector. Predecessor closedness is an explicit primitive premise; the
result computes the full validated body minus the absorbed set. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def suppressAbsorbed (I : CollectInputs V) (absorbed : V → Bool) : CollectInputs V :=
  { I with
    eff := fun v => if absorbed v then some I.head else I.eff v
    seeds := residualSeeds I.seeds absorbed }

theorem expand_suppressAbsorbed (I : CollectInputs V) (absorbed : V → Bool) :
    expand (suppressAbsorbed I absorbed) = residualEdge (expand I) absorbed := by
  funext key v
  change (liftedRead I key v && decide (key ≠ I.head) &&
    decide ((if absorbed key then some I.head else I.eff key) ≠ some I.head)) =
    ((liftedRead I key v && decide (key ≠ I.head) && decide (I.eff key ≠ some I.head)) &&
      decide (absorbed key = false))
  cases absorbed key <;> simp

/-- Success, exact set difference and termination all follow from the actual finite program. -/
theorem collect_suppressAbsorbed (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    (absorbed : V → Bool)
    (closed : ∀ w v, absorbed v = true → expand I w v = true → absorbed w = true)
    {fullBody : List V} (success : collectValidate I = some fullBody) :
    ∃ body, collectValidate (suppressAbsorbed I absorbed) = some body ∧
      (∀ v, v ∈ body ↔ v ∈ fullBody ∧ absorbed v = false) ∧
      body.Nodup ∧ body.length ≤ I.vertices.length := by
  let D := suppressAbsorbed I absorbed
  let body := worklist (expand D) D.vertices D.seeds
  have checked := (collect_success I registered fullBody).mp success
  have difference : ∀ v, v ∈ body ↔ v ∈ fullBody ∧ absorbed v = false := by
    intro v
    change v ∈ worklist (expand (suppressAbsorbed I absorbed)) I.vertices (residualSeeds I.seeds absorbed) ↔ _
    rw [expand_suppressAbsorbed]
    have residual := residual_worklist_exact (expand I) I.seeds absorbed I.vertices registered closed v
    rw [← checked.2.1] at residual
    exact residual
  have accepted : collectValidate D = some body := by
    apply (collect_success D registered body).mpr
    refine ⟨?_, rfl, ?_⟩
    · intro key seed
      change (I.seeds key && decide (absorbed key = false)) = true at seed
      simp only [Bool.and_eq_true, decide_eq_true_eq] at seed
      exact checked.1 key seed.1
    · intro v included w candidate
      exact checked.2.2 v ((difference v).mp included).1 w candidate
  have finite := collected_body_single_pop D registered accepted
  exact ⟨body, accepted, difference, finite.1, finite.2⟩

/-- Validated absorbed keys and a successful residual collector suffice
for full acceptance. No full-body success is assumed in this direction. -/
theorem collect_unsuppressAbsorbed (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    (absorbed : V → Bool)
    (closed : ∀ w v, absorbed v = true → expand I w v = true → absorbed w = true)
    (absorbedAllowed : ∀ v, absorbed v = true → I.allowed v = true)
    (absorbedChecked : ∀ v, absorbed v = true → ∀ w, rawCandidate I w v = true →
      I.allowed (I.lift w) = true)
    {body : List V} (success : collectValidate (suppressAbsorbed I absorbed) = some body) :
    collectValidate I = some (worklist (expand I) I.vertices I.seeds) := by
  let D := suppressAbsorbed I absorbed
  have checked := (collect_success D registered body).mp success
  have difference : ∀ v, v ∈ body ↔
      v ∈ worklist (expand I) I.vertices I.seeds ∧ absorbed v = false := by
    intro v
    rw [checked.2.1]
    change v ∈ worklist (expand (suppressAbsorbed I absorbed)) I.vertices (residualSeeds I.seeds absorbed) ↔ _
    rw [expand_suppressAbsorbed]
    exact residual_worklist_exact (expand I) I.seeds absorbed I.vertices registered closed v
  apply (collect_success I registered _).mpr
  refine ⟨?_, rfl, ?_⟩
  · intro key seed
    cases already : absorbed key with
    | true => exact absorbedAllowed key already
    | false =>
      apply checked.1 key
      change (I.seeds key && decide (absorbed key = false)) = true
      simp [seed, already]
  · intro v included w candidate
    cases already : absorbed v with
    | true => exact absorbedChecked v already w candidate
    | false => exact checked.2.2 v ((difference v).mpr ⟨included, already⟩) w candidate

end LNF.Reducible
