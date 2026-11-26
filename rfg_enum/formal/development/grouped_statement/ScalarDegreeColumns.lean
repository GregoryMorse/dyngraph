module
public import ScalarDegreeCoverModels

/-! Exact independent-column factors and the closed scalar exit kernel. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat

theorem scalar_true_decision (choice : Decidable True) : @decide True choice=true := by
  cases choice with
  | isTrue proof => rfl
  | isFalse absent => exact False.elim (absent True.intro)

theorem scalar_indicator_product {T : Type v} (targets : FiniteListing T) (claim : T → Prop) [DecidablePred claim] :
    (targets.elements.map (fun t => if claim t then (1 : Int) else 0)).prod=
      if ∀ t, claim t then 1 else 0 := by
  by_cases all : ∀ t, claim t
  · simp [all,bipartite_integer_product_ones]
  · rw [if_neg all]
    obtain ⟨t,bad⟩ : ∃ t, ¬claim t := Classical.not_forall.mp all
    apply list_product_zero_member_integer
    exact List.mem_map.mpr ⟨t,targets.complete t,by simp [bad]⟩

theorem scalar_column_choices {R : Type u} (rows : FiniteListing R) (needed : Prop) (degree : Nat) :
    ((requiredColumnChoiceListing rows needed).elements.map
      (fun chosen => if selectionSize rows.elements chosen.val=degree then (1 : Int) else 0)).sum=
      degreeColumnFactor rows.elements.length degree (decide needed) := by
  have column := required_target_column_binomial_coefficient rows () needed (fun _ : Unit => degree)
  rw [requiredTargetColumnPolynomial,degree_family_polynomial_coefficient] at column
  have same (chosen : RequiredColumnChoice R needed) :
      targetColumnChoiceDegree rows () chosen.val=(fun _ : Unit => degree) ↔
        selectionSize rows.elements chosen.val=degree := by
    constructor
    · intro equal
      simpa [targetColumnChoiceDegree] using congrFun equal ()
    · intro equal
      funext t
      cases t
      simpa [targetColumnChoiceDegree] using equal
  simp_rw [same] at column
  have support : TargetColumnProfileSupport () (fun _ : Unit => degree) := by
    intro other different
    cases other
    exact False.elim (different rfl)
  simpa [support,degreeColumnFactor,native_binomial_eq_choose] using column

theorem scalar_target_product_coefficient {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (degreePolynomialProduct (targets.elements.map
      (fun t => requiredTargetColumnPolynomial rows t (required t)))) degree=
      (targets.elements.map (fun t => degreeColumnFactor rows.elements.length (degree t) (decide (required t)))).prod := by
  rw [bipartite_target_column_product_expansion,degree_family_polynomial_coefficient]
  have flag (choices : RequiredColumnChoices R T required) :
      (if bipartiteTargetDegree rows (requiredColumnChoicesToMatrix required choices).val=degree then (1 : Int) else 0)=
        (targets.elements.map (fun t => if selectionSize rows.elements (choices t).val=degree t then (1 : Int) else 0)).prod := by
    have keys : bipartiteTargetDegree rows (requiredColumnChoicesToMatrix required choices).val=degree ↔
        ∀ t, selectionSize rows.elements (choices t).val=degree t := by
      exact ⟨fun same t => congrFun same t,fun same => funext same⟩
    rw [keys]
    exact (scalar_indicator_product targets (fun t => selectionSize rows.elements (choices t).val=degree t)).symm
  simp_rw [flag]
  change ((generalPiListing targets (fun t => requiredColumnChoiceListing rows (required t))).elements.map
    (fun choices => (targets.elements.map (fun t =>
      if selectionSize rows.elements (choices t).val=degree t then (1 : Int) else 0)).prod)).sum=_
  exact (weighted_pi_sum_general_integer targets (fun t => requiredColumnChoiceListing rows (required t))
    (fun t chosen => if selectionSize rows.elements chosen.val=degree t then (1 : Int) else 0)).trans
      (congrArg List.prod (List.map_congr_left (fun t _ => scalar_column_choices rows (required t) (degree t))))

theorem scalar_exit_coefficient {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree=
      scalarExitLift rows targets required degree := by
  unfold refinedExitLiftPolynomial
  rw [degree_polynomial_coefficient_sum,List.map_map]
  calc
    _=((predicateCandidates rows.elements).map (fun selected =>
        (-1 : Int)^(rows.elements.length-selectionSize rows.elements selected)*
          (targets.elements.map (fun t => degreeColumnFactor (selectionSize rows.elements selected)
            (degree t) (decide (required t)))).prod)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected member
      dsimp only [Function.comp_def]
      rw [degree_polynomial_coefficient_scale,scalar_target_product_coefficient,selection_size_listing]
      rfl
    _=IntPrefixSum (rows.elements.length+1) (fun kept =>
        (Binomial rows.elements.length kept : Int)*((-1 : Int)^(rows.elements.length-kept)*
          (targets.elements.map (fun t => degreeColumnFactor kept (degree t) (decide (required t)))).prod)) :=
      subset_integer_size_sum rows (fun kept => (-1 : Int)^(rows.elements.length-kept)*
        (targets.elements.map (fun t => degreeColumnFactor kept (degree t) (decide (required t)))).prod)
    _=scalarExitLift rows targets required degree := by
      simp only [scalarExitLift,degreeCoverKernel,List.map_map,Function.comp_def,Nat.zero_add,
        native_binomial_eq_choose,Int.mul_assoc]

end ReducibleFlow.Statement
