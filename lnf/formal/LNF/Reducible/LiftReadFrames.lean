module

public import LNF.Reducible.CollectFrames

public section

/-! Exact success transport when lifts agree on raw reads at actually reached
vertices. Validation is still performed before expansion exclusions. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

/-- A successful raw-read lift frame transports the exact deterministic body list. -/
theorem collect_success_lift_read_frame (old next : CollectInputs V)
    (registered : ∀ v, v ∈ old.vertices) (vertices : old.vertices = next.vertices)
    (head : old.head = next.head) (edge : old.edge = next.edge) (back : old.back = next.back)
    (allowed : old.allowed = next.allowed) (seeds : old.seeds = next.seeds)
    (headed : ∀ key, old.eff key = some old.head ↔ next.eff key = some next.head)
    {body : List V} (success : collectValidate old = some body)
    (lifts : ∀ v, v ∈ body → ∀ w, rawCandidate old w v = true → old.lift w = next.lift w) :
    collectValidate next = some body := by
  have raw : ∀ w v, rawCandidate old w v = rawCandidate next w v := by
    intro w v
    simp only [rawCandidate, edge, back]
  have reads : ∀ v, v ∈ body → ∀ key, liftedRead old key v = liftedRead next key v := by
    intro v included key
    apply Bool.eq_iff_iff.mpr
    rw [liftedRead_iff, liftedRead_iff]
    constructor
    · rintro ⟨w, registeredW, candidate, lifted⟩
      exact ⟨w, vertices ▸ registeredW, (raw w v).symm.trans candidate, (lifts v included w candidate).symm.trans lifted⟩
    · rintro ⟨w, registeredW, candidate, lifted⟩
      have oldCandidate := (raw w v).trans candidate
      exact ⟨w, vertices.symm ▸ registeredW, oldCandidate, (lifts v included w oldCandidate).trans lifted⟩
  apply collect_success_read_frame old next registered vertices seeds allowed success
  · intro v included key
    have guards : decide (old.eff key ≠ some old.head) = decide (next.eff key ≠ some next.head) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact not_congr (headed key)
    rw [expand, expand, reads v included key, guards, head]
  · intro v included
    unfold checkAt allImplies
    rw [← vertices]
    congr 1
    funext w
    dsimp only
    by_cases candidate : rawCandidate old w v = true
    · rw [← raw w v, lifts v included w candidate, allowed]
    · have absent : rawCandidate old w v = false := Bool.eq_false_iff.mpr candidate
      simp only [← raw w v, absent, Bool.not_false, Bool.true_or]

end LNF.Reducible
