module
public import Init.Data.Nat.Lemmas

/-! A finite, separated filtration turns a one-step contraction into a
unique computable fixed point. This supporting theorem supplies no
arithmetic kernel: a concrete application must state and prove its actual
operator and contraction law. -/
@[expose] public section
namespace ReducibleFlow.Statement
universe u

def finitePicard {X : Type u} (step : X → X) (seed : X) : Nat → X
  | 0 => seed
  | fuel+1 => step (finitePicard step seed fuel)

theorem finite_picard_shift {X : Type u} (step : X → X) (seed : X) (fuel : Nat) :
    finitePicard step (step seed) fuel=step (finitePicard step seed fuel) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change step (finitePicard step (step seed) fuel)=step (step (finitePicard step seed fuel))
    rw [ih]

theorem finite_picard_agreement {X : Type u} (agree : Nat → X → X → Prop) (step : X → X)
    (base : ∀ first second, agree 0 first second)
    (contract : ∀ depth first second, agree depth first second → agree (depth+1) (step first) (step second))
    (depth : Nat) (first second : X) :
    agree depth (finitePicard step first depth) (finitePicard step second depth) := by
  induction depth with
  | zero => exact base first second
  | succ depth ih => exact contract depth _ _ ih

/-- Exactly horizon iterations yield a fixed point, without a limiting
process or an existence/choice oracle. -/
theorem finite_picard_fixed {X : Type u} (agree : Nat → X → X → Prop) (step : X → X)
    (base : ∀ first second, agree 0 first second)
    (contract : ∀ depth first second, agree depth first second → agree (depth+1) (step first) (step second))
    (horizon : Nat) (separated : ∀ first second, agree horizon first second → first=second) (seed : X) :
    step (finitePicard step seed horizon)=finitePicard step seed horizon := by
  have equal := separated _ _ (finite_picard_agreement agree step base contract horizon seed (step seed))
  rw [finite_picard_shift] at equal
  exact equal.symm

theorem finite_picard_unique {X : Type u} (agree : Nat → X → X → Prop) (step : X → X)
    (base : ∀ first second, agree 0 first second)
    (contract : ∀ depth first second, agree depth first second → agree (depth+1) (step first) (step second))
    (horizon : Nat) (separated : ∀ first second, agree horizon first second → first=second)
    (seed candidate : X) (fixed : step candidate=candidate) : candidate=finitePicard step seed horizon := by
  have stable : ∀ fuel, finitePicard step candidate fuel=candidate := by
    intro fuel
    induction fuel with
    | zero => rfl
    | succ fuel ih =>
      change step (finitePicard step candidate fuel)=candidate
      rw [ih,fixed]
  have equal := separated _ _ (finite_picard_agreement agree step base contract horizon candidate seed)
  simpa only [stable] using equal

/-- Every extra iteration is redundant; the fixed point is independent of
the seed as well, by the same separated agreement law. -/
theorem finite_picard_stable {X : Type u} (agree : Nat → X → X → Prop) (step : X → X)
    (base : ∀ first second, agree 0 first second)
    (contract : ∀ depth first second, agree depth first second → agree (depth+1) (step first) (step second))
    (horizon : Nat) (separated : ∀ first second, agree horizon first second → first=second)
    (seed : X) (extra : Nat) :
    finitePicard step seed (horizon+extra)=finitePicard step seed horizon := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change step (finitePicard step seed (horizon+extra))=finitePicard step seed horizon
    rw [ih,finite_picard_fixed agree step base contract horizon separated seed]

end ReducibleFlow.Statement
