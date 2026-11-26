module
public import TowerNumericModels
public import TowerLevelPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem tower_words_native {A : Type} (alphabet : List A) (length : Nat) :
    towerWords alphabet length=fixedWordCandidates alphabet length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    rw [fixedWordCandidates]
    exact congrArg (fun prior : List (List A) => alphabet.flatMap (fun a => prior.map (fun rest => a::rest))) ih

theorem tower_signature_lift_native {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (depth : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) (i : Fin loop.children.length) :
    towerSignatureLift loop depth inputs signatures i=markedTowerNumericWChildSignatureLift loop depth inputs signatures i := rfl

theorem tower_signature_convolution_native {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) :
    towerSignatureConvolution table loop free proper depth hist hard inputs=
      markedTowerNumericWRemainingPoolChildConvolution table loop free proper depth hist hard inputs := by
  unfold towerSignatureConvolution markedTowerNumericWRemainingPoolChildConvolution
  rw [listing_sum (markedTowerOrderedNumericChildFullSignaturesListing loop depth)]
  simp only [tower_signature_lift_native]

theorem tower_numeric_key_native {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) :
    towerNumericKeyCoefficient table loop free proper depth hist=
      markedTowerNumericWRemainingPoolFULLKeyCoefficient table loop free proper depth hist := by
  unfold towerNumericKeyCoefficient markedTowerNumericWRemainingPoolFULLKeyCoefficient
  rw [listing_sum (markedTowerOrderedNumericFullKeyListing loop)]
  simp only [markedTowerOrderedNumericFullKeyNativeCoefficient,tower_level_coefficient_native,tower_signature_convolution_native]

theorem tower_numeric_term_native (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop (size-marks-bitValue (!entry)+1) (marks-bitValue entry))
    (depth : Nat) (hist : Fin depth → Nat) :
    towerNumericTerm table size marks entry loop depth hist=
      markedTowerNumericWRemainingPoolFULLSignatureTerm table size marks entry loop depth hist := by
  simp only [towerNumericTerm,markedTowerNumericWRemainingPoolFULLSignatureTerm,tower_numeric_key_native]

theorem tower_numeric_raw_native (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (code : Nat×Nat×List MarkedTowerNumericChildRow) (depth : Nat) (hist : Fin depth → Nat) :
    towerNumericRawTerm table size marks entry code depth hist=
      markedTowerNumericWRemainingPoolRawFULLSignatureTerm table size marks entry code depth hist := by
  simp only [towerNumericRawTerm,markedTowerNumericWRemainingPoolRawFULLSignatureTerm,tower_numeric_term_native]

theorem tower_numeric_numerator_native (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (sigma arity sing depth : Nat) (hist : Fin depth → Nat) :
    towerNumericNumerator table size marks entry sigma arity sing depth hist=
      markedTowerNumericWRemainingPoolOrderedRowNumerator table size marks entry sigma arity sing depth hist := by
  simp only [towerNumericNumerator,markedTowerNumericWRemainingPoolOrderedRowNumerator,tower_numeric_raw_native,tower_words_native]

theorem tower_numeric_step_native (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (depth : Nat) (hist : Fin depth → Nat) :
    towerNumericStep table size marks entry depth hist=
      markedTowerNumericWRemainingPoolStep table size marks entry depth hist := by
  simp only [towerNumericStep,markedTowerNumericWRemainingPoolStep,tower_numeric_numerator_native,native_factorial_eq]

theorem tower_numeric_fuel_native (fuel : Nat) : towerNumericFuel fuel=markedTowerNumericWFuelEvaluator fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [markedTowerNumericWFuelEvaluator]
    change towerNumericStep (towerNumericFuel fuel)=markedTowerNumericWRemainingPoolStep (markedTowerNumericWFuelEvaluator fuel)
    rw [ih]
    funext size marks entry depth hist
    exact tower_numeric_step_native _ size marks entry depth hist

theorem tower_numeric_W_native (size marks : Nat) (entry : Bool) (depth : Nat) (hist : Fin depth → Nat) :
    towerNumericW size marks entry depth hist=markedTowerNumericWSizeEvaluator size marks entry depth hist := by
  simp only [towerNumericW,markedTowerNumericWSizeEvaluator,tower_numeric_fuel_native]

theorem tower_numeric_W_actual : towerNumericW=markedTowerNumericEntryDesignatedWCensus := by
  funext size marks entry depth hist
  exact (tower_numeric_W_native size marks entry depth hist).trans
    (marked_tower_numeric_W_ENTIRE_physical_size_evaluator_exact size marks entry depth hist)

theorem tower_numeric_sparse_sum {A : Type} (rows : List (A×Nat)) (weight : A → Nat) :
    ((rows.filter (fun row => decide (row.2≠0))).map (fun row => row.2*weight row.1)).sum=
      (rows.map (fun row => row.2*weight row.1)).sum := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    by_cases zero : row.2=0
    · simp only [List.filter_cons,zero,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,
        List.map_cons,List.sum_cons,Nat.zero_mul,Nat.zero_add,ih]
    · simp only [List.filter_cons,zero,ne_eq,not_false_eq_true,decide_true,ite_true,
        List.map_cons,List.sum_cons,ih]

theorem tower_root_signature_native {plain proper : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain proper) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) :
    towerRootSignatureConvolution loop depth hist hard inputs table=
      markedTowerOrderedNumericWSignatureConvolution loop depth hist hard inputs table := by
  unfold towerRootSignatureConvolution markedTowerOrderedNumericWSignatureConvolution
  rw [listing_sum (markedTowerOrderedNumericChildFullSignaturesListing loop depth)]
  rfl

theorem tower_numeric_root_coefficient_native {plain proper : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain proper) :
    towerNumericRootCoefficient loop=markedTowerOrderedNumericRootWRCoefficient loop
      (fun size marks entry depth hist => (markedTowerNumericWSizeEvaluator size marks entry depth hist : Int)) := by
  unfold towerNumericRootCoefficient markedTowerOrderedNumericRootWRCoefficient levelRootNativeSparseTable
  rw [listing_sum (levelRootNativeDegreeWordListing (markedTowerOrderedNumericParentSize loop) loop.children.length)]
  simp only [tower_root_signature_native]
  let weight := fun degrees : Fin loop.children.length → Fin (markedTowerOrderedNumericParentSize loop-1+1) =>
    (if ∀ row ∈ loop.children,0<row.2.1 then
      markedTowerOrderedNumericWSignatureConvolution loop 0 (fun i => Fin.elim0 i) 0
        (fun i => ((degrees i).val,false))
        (fun size marks entry depth hist => (markedTowerNumericWSizeEvaluator size marks entry depth hist : Int)) else 0).toNat
  change _ = (((levelRootNativeTable (markedTowerOrderedNumericParentSize loop) loop.children.length loop.sigma).filter
    (fun row => decide (row.2≠0))).map (fun row => row.2*weight row.1)).sum
  rw [tower_numeric_sparse_sum _ weight]
  simp only [levelRootNativeTable,List.map_map,Function.comp_def,tower_root_coefficient_native,tower_numeric_W_native,weight]

theorem tower_numeric_root_numerator_native (plain proper sigma arity sing : Nat) :
    towerNumericRootNumerator plain proper sigma arity sing=
      markedTowerOrderedNumericRootWRowAccumulator plain proper
        (fun size marks entry depth hist => (markedTowerNumericWSizeEvaluator size marks entry depth hist : Int)) sigma arity sing := by
  simp only [towerNumericRootNumerator,markedTowerOrderedNumericRootWRowAccumulator,
    markedTowerOrderedNumericRootWTerm,tower_numeric_root_coefficient_native,tower_words_native]

theorem tower_numeric_core_native (plain proper : Nat) :
    towerNumericCore plain proper=markedTowerOrderedNumericRootWCensus plain proper
      (fun size marks entry depth hist => (markedTowerNumericWSizeEvaluator size marks entry depth hist : Int)) := by
  simp only [towerNumericCore,markedTowerOrderedNumericRootWCensus,tower_numeric_root_numerator_native,native_factorial_eq]

theorem tower_numeric_package : TowerNumericSpecification := by
  constructor
  · intro size marks entry depth hist
    rw [tower_numeric_W_actual,tower_numeric_step_native]
    exact marked_tower_numeric_W_ENTIRE_remaining_pool_recursive_equation size marks entry depth hist
  · intro fuel size marks entry depth hist enough
    rw [tower_numeric_fuel_native,tower_numeric_W_actual]
    exact marked_tower_numeric_W_ENTIRE_fuel_evaluator_exact fuel size marks entry depth hist enough
  · intro size marks entry valid loop row member
    exact marked_tower_numeric_W_ENTIRE_strict_physical_child_size_descent size marks entry valid loop row member
  · intro C vertices entry marks depth hist
    rw [tower_numeric_W_native]
    exact (native_card_eq_nat_card
      ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth hist⟩).symm.trans
      (marked_tower_original_ENTIRE_mixed_entry_and_pointed_SOURCE_both_inverses_W_size_evaluation
        vertices entry marks depth hist).2.2.2.2
  · intro C vertices header marks
    rw [tower_numeric_core_native]
    exact (listing_nat_card (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)).trans
      (marked_tower_original_root_ENTIRE_ordered_numeric_W_R_census vertices header marks)
  · intro C vertices header marks sigma arity sing
    dsimp only
    intro sigmaBound arityBound singBound
    rw [tower_numeric_root_numerator_native,←native_factorial_eq]
    exact (marked_tower_original_root_ENTIRE_ordered_numeric_W_R_group_divmod vertices header marks
      sigma arity sing sigmaBound (by omega) singBound).1

end ReducibleFlow.Statement
