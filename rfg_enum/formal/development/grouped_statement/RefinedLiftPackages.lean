module
public import RefinedLiftModels
public import CoverDegreeCounting

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

theorem lift_selected_card {F : Type v} (frees : FiniteListing F) (selected : F → Prop) :
    selectionSize frees.elements selected = Nat.card {f // selected f} :=
  (selection_size_listing frees selected).symm.trans (listing_nat_card _).symm

theorem lift_degree_card {R : Type u} {T : Type v} (targets : FiniteListing T)
    (edges : R → T → Prop) (r : R) :
    bipartiteOutDegree targets edges r = Nat.card {t // edges r t} :=
  (selection_size_listing targets (edges r)).symm.trans (listing_nat_card _).symm

theorem refined_row_lift_count {R : Type u} {F : Type v} {M : Type w}
    (rows : FiniteListing R) (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree =
      (Nat.card (RowDegreeLift R F M degree) : Int) := by
  rw [displayed_refined_lift_polynomial_coefficient_count]
  unfold BipartiteCoverageDegreeCount
  rw [native_card_eq_nat_card]
  apply congrArg (fun n : Nat => (n : Int))
  apply Nat.card_congr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro graph
    exact ⟨graph.val.val.val, (fun r => graph.val.property r (rows.complete r)),
      (fun m => graph.val.val.property (.inr m) True.intro),
      fun r => (lift_degree_card (sumListing free mandatory) graph.val.val.val r).symm.trans (graph.property r)⟩
  · intro edges
    refine ⟨⟨⟨edges.val, ?_⟩, (fun r _ => edges.property.1 r)⟩, ?_⟩
    · intro t needed
      cases t with
      | inl f => exact False.elim needed
      | inr m => exact edges.property.2.1 m
    · intro r
      exact (lift_degree_card (sumListing free mandatory) edges.val r).trans (edges.property.2.2 r)
  · intro graph; rfl
  · intro edges; rfl

theorem refined_exit_lift_count {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree =
      (Nat.card (ExitDegreeLift R T required degree) : Int) := by
  rw [refined_exit_lift_polynomial_degree_count, native_card_eq_nat_card]
  apply congrArg (fun n : Nat => (n : Int))
  apply Nat.card_congr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro graph
    exact ⟨graph.val.val, graph.val.property.1, graph.val.property.2,
      fun t => (lift_degree_card rows graph.val.val t).symm.trans (congrFun graph.property t)⟩
  · intro edges
    exact ⟨⟨edges.val, edges.property.1, edges.property.2.1⟩,
      funext (fun t => (lift_degree_card rows edges.val t).trans (edges.property.2.2 t))⟩
  · intro graph; rfl
  · intro edges; rfl

theorem refined_shifted_exit_lift_count {R : Type u} {T : Type v}
    (rows : FiniteListing R) (targets : FiniteListing T) (required : T → Prop) (base degree : T → Nat) :
    degreePolynomialCoefficient
      (degreePolynomialMapProfile (exitLiftAddBase base) (refinedExitLiftPolynomial rows targets required)) degree =
      (Nat.card (ShiftedExitDegreeLift R T required base degree) : Int) := by
  rw [refined_exit_lift_core_degree_count, native_card_eq_nat_card]
  apply congrArg (fun n : Nat => (n : Int))
  apply Nat.card_congr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro graph
    refine ⟨graph.val.val, graph.val.property.1, graph.val.property.2, fun t => ?_⟩
    exact (congrArg (fun n => base t+n) (lift_degree_card rows graph.val.val t)).symm.trans
      (congrFun graph.property t)
  · intro edges
    refine ⟨⟨edges.val, edges.property.1, edges.property.2.1⟩, funext (fun t => ?_)⟩
    exact (congrArg (fun n => base t+n) (lift_degree_card rows edges.val t)).trans (edges.property.2.2 t)
  · intro graph; rfl
  · intro edges; rfl

theorem refined_lift_escape_count {F : Type v} (frees : FiniteListing F)
    (internal : F → Nat) (chosen : Nat) :
    Nat.card (LiftEscapeChoices F internal chosen) =
      if Nat.card {f // internal f = 0} ≤ chosen then
        (frees.elements.length - Nat.card {f // internal f = 0}).choose
          (chosen - Nat.card {f // internal f = 0}) else 0 := by
  let labels : LiftEscapeChoices F internal chosen ≃ DegreeCover frees (fun f => internal f = 0) chosen := {
    toFun := fun escape => ⟨⟨fun f => escape.val f = true, escape.property.1⟩,
      (lift_selected_card frees _).trans escape.property.2⟩
    invFun := fun cover => ⟨fun f => decide (cover.val.val f),
      (fun f zero => by simp [cover.val.property f zero]), by
        have same : (fun f => decide (cover.val.val f) = true) = cover.val.val :=
          funext (fun f => propext (by simp))
        rw [same]
        exact (lift_selected_card frees _).symm.trans cover.property⟩
    left_inv := by
      intro escape
      apply Subtype.ext
      funext f
      cases shape : escape.val f <;> simp [shape]
    right_inv := by
      intro cover
      apply Subtype.ext
      apply Subtype.ext
      funext f
      exact propext (by simp)
  }
  rw [Nat.card_congr labels, ← native_card_eq_nat_card ⟨degreeCoverListing frees _ chosen⟩,
    degree_cover_count]
  simp only [lift_selected_card, native_binomial_eq_choose]

theorem refined_lift_package : RefinedLiftSpecification.{u, v, w} := by
  refine ⟨refined_row_lift_count, refined_exit_lift_count, refined_shifted_exit_lift_count, ?_, ?_, ?_,
    refined_lift_escape_count⟩
  · intro R T rows t needed degree
    simpa only [TargetColumnProfileSupport, native_binomial_eq_choose] using
      required_target_column_binomial_coefficient rows t needed degree
  · intro R F M rows free mandatory degree r large
    apply displayed_refined_lift_polynomial_coefficient_above_bound rows free mandatory degree r
    simpa only [sumListing, List.length_append, List.length_map] using large
  · intro R F M free mandatory edges r
    simpa only [lift_degree_card] using bipartite_out_degree_disjoint_targets free mandatory edges r

#print axioms refined_lift_package
end ReducibleFlow.Statement
