module
public import ScalarDegreeRows

/-! Whole seven-clause equivalence: source degrees, exit degrees, shifts,
single-column support, capacity bounds, disjoint sums and own escapes. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat

theorem scalar_exit_lift_count {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (degree : T → Nat) :
    scalarExitLift rows targets required degree=(Nat.card (ExitDegreeLift R T required degree) : Int) :=
  (scalar_exit_coefficient rows targets required degree).symm.trans (refined_exit_lift_count rows targets required degree)

theorem scalar_shifted_exit_lift_count {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (base degree : T → Nat) :
    scalarShiftedExitLift rows targets required base degree=(Nat.card (ShiftedExitDegreeLift R T required base degree) : Int) := by
  unfold scalarShiftedExitLift
  by_cases bounded : ∀ t, base t≤degree t
  · rw [if_pos bounded,scalar_exit_lift_count]
    apply congrArg (fun count : Nat => (count : Int))
    apply Nat.card_congr
    refine ⟨?_,?_,?_,?_⟩
    · intro edges
      refine ⟨edges.val,edges.property.1,edges.property.2.1,?_⟩
      intro t
      rw [edges.property.2.2 t]
      change base t+(degree t-base t)=degree t
      have below := bounded t
      omega
    · intro edges
      refine ⟨edges.val,edges.property.1,edges.property.2.1,?_⟩
      intro t
      have same := edges.property.2.2 t
      change base t+Nat.card {r // edges.val t r}=degree t at same
      change Nat.card {r // edges.val t r}=degree t-base t
      omega
    · intro edges
      rfl
    · intro edges
      rfl
  · rw [if_neg bounded]
    letI : IsEmpty (ShiftedExitDegreeLift R T required base degree) := ⟨fun edges =>
      bounded (fun t => by have same := edges.property.2.2 t; omega)⟩
    simp

theorem scalar_shifted_exit_coefficient {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (base degree : T → Nat) :
    degreePolynomialCoefficient
      (degreePolynomialMapProfile (exitLiftAddBase base) (refinedExitLiftPolynomial rows targets required)) degree=
      scalarShiftedExitLift rows targets required base degree :=
  (refined_shifted_exit_lift_count rows targets required base degree).trans
    (scalar_shifted_exit_lift_count rows targets required base degree).symm

theorem scalar_column_coefficient {R : Type u} {T : Type v} (rows : FiniteListing R)
    (target : T) (needed : Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (requiredTargetColumnPolynomial rows target needed) degree=
      (Nat.card (ScalarColumnFiber R T target needed degree) : Int) := by
  rw [requiredTargetColumnPolynomial,degree_family_polynomial_coefficient_count,native_card_eq_nat_card]
  apply congrArg (fun count : Nat => (count : Int))
  apply Nat.card_congr
  refine ⟨?_,?_,?_,?_⟩
  · intro chosen
    refine ⟨chosen.val.val,chosen.val.property,?_⟩
    intro other
    have same := congrFun chosen.property other
    simpa only [targetColumnChoiceDegree,lift_selected_card] using same
  · intro chosen
    refine ⟨⟨chosen.val,chosen.property.1⟩,?_⟩
    funext other
    simpa only [targetColumnChoiceDegree,lift_selected_card] using chosen.property.2 other
  · intro chosen
    rfl
  · intro chosen
    rfl

theorem scalar_refined_lift_specification_iff :
    ScalarRefinedLiftSpecification.{u,v,w} ↔ RefinedLiftSpecification.{u,v,w} := by
  constructor
  · intro h
    constructor
    · intro R F M rows free mandatory degree
      rw [scalar_row_coefficient]
      exact h.rows rows free mandatory degree
    · intro R T rows targets required degree
      rw [scalar_exit_coefficient]
      exact h.exits rows targets required degree
    · intro R T rows targets required base degree
      rw [scalar_shifted_exit_coefficient]
      exact h.shifted rows targets required base degree
    · intro R T rows target needed degree
      rw [scalar_column_coefficient]
      exact h.column rows target needed degree
    · intro R F M rows free mandatory degree r large
      rw [scalar_row_coefficient]
      exact h.bound rows free mandatory degree r large
    · exact h.add
    · exact h.escapes
  · intro h
    constructor
    · intro R F M rows free mandatory degree
      rw [←scalar_row_coefficient]
      exact h.rows rows free mandatory degree
    · intro R T rows targets required degree
      rw [←scalar_exit_coefficient]
      exact h.exits rows targets required degree
    · intro R T rows targets required base degree
      rw [←scalar_shifted_exit_coefficient]
      exact h.shifted rows targets required base degree
    · intro R T rows target needed degree
      rw [←scalar_column_coefficient]
      exact h.column rows target needed degree
    · intro R F M rows free mandatory degree r large
      rw [←scalar_row_coefficient]
      exact h.bound rows free mandatory degree r large
    · exact h.add
    · exact h.escapes

theorem scalar_refined_lift_package : ScalarRefinedLiftSpecification.{u,v,w} :=
  scalar_refined_lift_specification_iff.mpr refined_lift_package

end ReducibleFlow.Statement
