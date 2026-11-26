module
public import UEEModels
public import WeightedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem uee_isomorphism (V : Type) (first second : {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E}) :
    (ueeSetoid V).r first second ↔ Nonempty (GraphIso first.val second.val) := Iff.rfl
theorem quotient_zero (den num : RationalSeries) : sQuotient den num 0=num 0 := by rw [sQuotient]
theorem quotient_succ (den num : RationalSeries) (n : Nat) : sQuotient den num (n+1)=
    num (n+1)-((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))).sum := by rw [sQuotient]
theorem log_zero (content : RationalSeries) : sLog content 0=0 := by rw [sLog]
theorem log_succ (content : RationalSeries) (n : Nat) : sLog content (n+1)=
    content (n+1)-mkRat 1 (n+1)*((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))).sum := by rw [sLog]
theorem quotient_eq_native (den num : RationalSeries) : sQuotient den num=rationalUnitQuotient den num := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [sQuotient,rationalUnitQuotient]
    | succ n =>
      rw [sQuotient,rationalUnitQuotient]
      apply congrArg (fun value : Rat => num (n+1)-value)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (n-i.val) (by omega)]
theorem log_eq_native (content : RationalSeries) : sLog content=rationalSeriesLog content := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [sLog,rationalSeriesLog]
    | succ n =>
      rw [sLog,rationalSeriesLog]
      apply congrArg (fun value : Rat => content (n+1)-mkRat 1 (n+1)*value)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (i.val+1) (by omega)]
theorem trace_eq_native (content : RationalSeries) : eulerTrace content=rationalEulerLogTrace content := by rfl
theorem phi_eq_native (n : Nat) : phi n=electionAVBlockPhi n := by rfl
theorem adams_eq_native (period : Nat) (content : RationalSeries) :
    adams period content=electionUEEAdamsSeries period content := by rfl
theorem oneMinus_eq_native (rooted : RationalSeries) : oneMinus rooted=electionUEERootedOneMinusShift rooted := by
  funext n
  cases n <;> simp only [oneMinus,sOne,sShift,electionUEERootedOneMinusShift,
    Nat.succ_ne_zero,ite_false,ite_true,sub_zero,zero_sub]
theorem rooted_operator_eq_native (rooted : RationalSeries) :
    rootedUEEOperator rooted=rationalEulerSeries (electionUEERootedBranchOperator rooted) := by
  unfold rootedUEEOperator rationalEulerSeries electionUEERootedBranchOperator
    electionUEERootedWordFactor
  simp only [exp_eq_native,trace_eq_native,product_eq_native,shift_eq_native,quotient_eq_native,
    oneMinus_eq_native,one_eq_native]
theorem unrooted_operator_eq_native (rooted : RationalSeries) :
    unrootedUEEOperator rooted=electionUEEOriginalDisplayedUnrootedTransform rooted := by
  unfold unrootedUEEOperator electionUEEOriginalDisplayedUnrootedTransform RatPrefixSum
  simp only [shift_eq_native,phi_eq_native,log_eq_native,quotient_eq_native,adams_eq_native,
    one_eq_native,product_eq_native]
theorem uee_rooted_coefficients : ueeRooted=electionUEEOriginalRootedRationalSeries := by
  funext n
  apply congrArg (fun value : Nat => (value : Rat))
  exact (native_card_eq_nat_card _).symm
theorem uee_unrooted_coefficients : ueeUnrooted=electionUEEOriginalNonemptyUnrootedRationalSeries := by
  funext n
  apply congrArg (fun value : Nat => (value : Rat))
  exact (native_card_eq_nat_card _).symm
theorem uee_package : ueeRooted=rootedUEEOperator ueeRooted ∧
    ueeUnrooted=unrootedUEEOperator ueeRooted ∧
    ∀ a b : RationalSeries, a=rootedUEEOperator a → b=unrootedUEEOperator a → a=ueeRooted ∧ b=ueeUnrooted := by
  constructor
  · rw [uee_rooted_coefficients,rooted_operator_eq_native]
    exact election_UEE_ENTIRE_original_ROOTED_rational_graph_count_series_satisfies_WHOLE_MSET_SEQUENCE_fixed_point
  constructor
  · rw [uee_unrooted_coefficients,uee_rooted_coefficients,unrooted_operator_eq_native]
    exact election_UEE_ENTIRE_original_UNROOTED_GRAPH_CLASS_series_IS_EXACT_manuscript_inside_SUBSTITUTION_PHI_LOG_minus_B_SQUARED_OVER_ONE_MINUS_B
  · intro a b rooted unrooted
    rw [rooted_operator_eq_native] at rooted
    rw [unrooted_operator_eq_native] at unrooted
    simpa only [uee_rooted_coefficients,uee_unrooted_coefficients] using
      election_UEE_ENTIRE_original_displayed_ROOTED_and_UNROOTED_equations_HAVE_UNIQUE_ALL_ORDER_rational_solution a b rooted unrooted

#print axioms uee_package
end ReducibleFlow.Statement
