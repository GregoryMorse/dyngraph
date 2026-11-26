module
public import DyngraphFormal

@[expose] public section
namespace ReducibleFlow.Formal

/- The independent Challenge repeats this arithmetic specification verbatim,
but supplies graph counts directly as finite graph populations. These are
fully constrained intermediate tables, not free counting-function holes. -/
structure LabeledRecurrenceSpecification
    (B D : Nat → Nat → Nat) (A : Nat → Nat → Nat → Nat)
    (G : Nat → Nat → Nat → Int) (H : Nat → Nat → Nat → Nat → Int) : Prop where
  blockEmpty : ∀ k, B 0 k = if k = 0 then 1 else 0
  blockZero : ∀ n, B (n+1) 0 = 0
  blockStep : ∀ n k, B (n+1) (k+1) = NatPrefixSum (n+1) (fun i =>
    Binomial n i * (i+1) * StrongRootNumber (i+1) * B (n-i) k)
  dagZero : ∀ n, (D n 0 : Int) = if n = 0 then 1 else 0
  dagAbove : ∀ n k, n < k → D n k = 0
  dagStep : ∀ n k, 0 < k → k ≤ n → (D n k : Int) =
    IntPrefixSum k (fun j => AlternatingSign (j+2) * IntPrefixSum (n-k+1) (fun i =>
      (Binomial n (j+1+i) : Int) * B (j+1+i) (j+1) *
      (2^((j+1+i)*(k-(j+1))) : Nat) * D (n-(j+1+i)) (k-(j+1))))
  reachZero : ∀ a n, (A a n 0 : Int) = if n = 0 then 1 else 0
  reachStep : ∀ a n k, (A a n k : Int) = (2^(a*k) : Nat) * (D n k : Int) -
    IntPrefixSum k (fun m => IntPrefixSum (n+1) (fun s =>
      (Binomial n s : Int) * A a s m * (2^((n-s)*m) : Nat) * D (n-s) (k-m)))
  marked : ∀ u v k, G u v k = IntPrefixSum (k+1) (fun m => AlternatingSign m *
    (D u (k-m) : Int) * B v m * (2^(u*m) : Nat))
  markedReachZero : ∀ a u v, H a u v 0 = if u = 0 ∧ v = 0 then 1 else 0
  markedReachStep : ∀ a u v k, H a u v k = (2^(a*k) : Nat) * G u v k -
    IntPrefixSum k (fun m => IntPrefixSum (u+1) (fun i => IntPrefixSum (v+1) (fun j =>
      (Binomial u i : Int) * Binomial v j * H a i j m *
        (2^((u-i)*m) : Nat) * G (u-i) (v-j) (k-m))))
  sourceCount : ∀ n (h : Fin n), (simpleLabeledCount (finListing n) (RootedSource h) : Int) =
    IntPrefixSum n (fun k => (A 1 (n-1) k : Int))
  rootedCount : ∀ n (h : Fin n), (simpleLabeledCount (finListing n) (RootedReducible h) : Int) =
    IntPrefixSum n (fun m => (Binomial (n-1) m : Int) *
      ((StrongRootNumber (m+1) : Int) * IntPrefixSum (n-(m+1)+1)
        (fun k => (A (m+1) (n-(m+1)) k : Int))))
  rootSeed : StrongRootNumber 1 = 1
  strongCount : ∀ n, 0 < n → (StrongRootNumber (n+1) : Int) =
    IntPrefixSum (n+1) (fun m => (Binomial n m : Int) * (2^(n-m) : Nat) *
      IntPrefixSum (n+1) (fun k => H 1 (n-m) m k))

theorem publication_actual_labeled_recurrence_specification :
    LabeledRecurrenceSpecification RegionBlockNumber RegionAcyclicAssemblyNumber RegionReachablePoolAssemblyNumber
      (markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber) MarkedReachableAssemblyNumber := by
  constructor
  · intro k
    cases k with
    | zero => exact region_block_number_empty
    | succ k => exact region_block_number_empty_positive k
  · exact region_block_number_nonempty_zero
  · intro n k
    simpa only [NatPrefixSum, ←region_block_number_weighted] using
      weighted_block_number_recurrence StrongRootNumber n k
  · exact region_acyclic_assembly_zero_column
  · exact region_acyclic_assembly_number_above_size
  · intro n k positive bounded
    exact region_acyclic_assembly_number_recurrence n k positive bounded
  · exact region_reachable_pool_zero_column_integer
  · exact region_reachable_pool_assembly_recurrence_all_sizes
  · intro u v k
    rfl
  · exact marked_reachable_assembly_number_zero_column
  · exact marked_reachable_assembly_number_recurrence_all_sizes
  · exact fun _ h => labeled_single_source_table_formula h
  · exact fun _ h => labeled_rooted_table_formula h
  · exact strong_root_number_one
  · exact strong_root_marked_table_formula

theorem labeled_recurrence_specification_exists :
    ∃ B D A G H, LabeledRecurrenceSpecification B D A G H := by
  refine ⟨RegionBlockNumber, RegionAcyclicAssemblyNumber, RegionReachablePoolAssemblyNumber,
    markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber,
    MarkedReachableAssemblyNumber, ?_⟩
  constructor
  · intro k
    cases k with
    | zero => exact region_block_number_empty
    | succ k => exact region_block_number_empty_positive k
  · exact region_block_number_nonempty_zero
  · intro n k
    simpa only [NatPrefixSum, ←region_block_number_weighted] using
      weighted_block_number_recurrence StrongRootNumber n k
  · exact region_acyclic_assembly_zero_column
  · exact region_acyclic_assembly_number_above_size
  · intro n k positive bounded
    exact region_acyclic_assembly_number_recurrence n k positive bounded
  · exact region_reachable_pool_zero_column_integer
  · exact region_reachable_pool_assembly_recurrence_all_sizes
  · intro u v k
    rfl
  · exact marked_reachable_assembly_number_zero_column
  · exact marked_reachable_assembly_number_recurrence_all_sizes
  · exact fun _ h => labeled_single_source_table_formula h
  · exact fun _ h => labeled_rooted_table_formula h
  · exact strong_root_number_one
  · exact strong_root_marked_table_formula

theorem labeled_rooted_expression_zero_spec  : labeledRootedExpression 0 = .literal 0 := by rfl

theorem labeled_rooted_expression_succ_spec (n : Nat) : labeledRootedExpression (n+1) = .mul (.read (.dyadic n)) (.read (.source (n+1))) := by rfl

theorem labeled_source_expression_zero_spec  : labeledSourceExpression 0 = .literal 0 := by rfl

theorem labeled_source_expression_succ_spec (n : Nat) : labeledSourceExpression (n+1) = cachedPrefixSum (n+1) (fun k => .read (.reachable 1 n k)) := by rfl


universe u w
variable {V : Type u}

theorem publication_edge_population_finite (vertices : FiniteListing V) (E : V → V → Prop) :
    Nonempty (FiniteListing (DirectedEdge E)) := ⟨edgeListing vertices E⟩
noncomputable def publicationDirectedEdgeNumber (vertices : FiniteListing V) (E : V → V → Prop) : Nat :=
  finiteCardinality (publication_edge_population_finite vertices E)
theorem publication_everywhere_edge_bound {E : V → V → Prop}
    (vertices : FiniteListing V) (strong : Strong E) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ root, T1T2Collapse E root) :
    publicationDirectedEdgeNumber vertices E ≤ 2 * (vertices.elements.length - 1) := by
  unfold publicationDirectedEdgeNumber
  rw [cardinality_from_listing _ (edgeListing vertices E)]
  exact everywhere_directed_edge_bound vertices strong loopless everywhere
theorem publication_doubled_tree_edge_number {h : V} (tree : RootedParentTree V h) (vertices : FiniteListing V) :
    publicationDirectedEdgeNumber vertices (doubledTree tree) = 2 * (vertices.elements.length - 1) := by
  unfold publicationDirectedEdgeNumber
  rw [cardinality_from_listing _ (edgeListing vertices (doubledTree tree))]
  exact doubled_tree_edge_number tree vertices

theorem publication_fin_listing_elements (n : Nat) : (finListing n).elements = List.finRange n := by rfl

theorem publication_rooted_setoid_relation (root : V) (P : (V → V → Prop) → Prop) (a b : {E // P E}) : (rootedFamilySetoid root P).r a b ↔ RootedIsomorphic root a.val b.val := by rfl

theorem publication_encode_family_value (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) (graph : SimpleReducible root) : (encodeFamily vertices complete root graph).val = encodeEntryLoops graph.val root := by rfl

theorem publication_decode_family_value (vertices : List V) (complete : ∀ v, v ∈ vertices) (root : V) (graph : LoopySourceReducible root) : (decodeFamily vertices complete root graph).val = decodeEntryLoops graph.val root := by rfl

theorem listed_subtype_finite (listing : FiniteListing V) (P : V → Prop) :
    Nonempty (FiniteListing {v // P v}) := ⟨subtypeListing listing P⟩
theorem somewhere_population_finite (m : Nat) :
    Nonempty (FiniteListing (SomewhereStrongGraph (Fin m))) := ⟨somewhereStrongGraphListing (finListing m)⟩
theorem publication_valid_header_number_spec (listing : FiniteListing V) (E : V → V → Prop) : ValidHeaderNumber listing E = finiteCardinality (listed_subtype_finite listing (T1T2Collapse E)) := by rfl
theorem publication_root_subset_number_spec (listing : FiniteListing V) (selected : V → Prop) : RootSubsetNumber listing selected = finiteCardinality (graph_family_finite listing (fun E => Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h)) := by rfl
theorem publication_header_distribution_spec (m j : Nat) : HeaderDistribution m j = finiteCardinality (graph_family_finite (finListing m) (fun E => Strong E ∧ Loopless E ∧ ValidHeaderNumber (finListing m) E = j)) := by rfl
theorem publication_strong_simple_number_spec (m : Nat) : StrongSimpleNumber m = finiteCardinality (graph_family_finite (finListing m) (fun E => Strong E ∧ Loopless E)) := by rfl
theorem publication_somewhere_strong_number_spec (m : Nat) : SomewhereStrongNumber m = finiteCardinality (somewhere_population_finite m) := by rfl
theorem publication_strong_root_number_zero_spec  : StrongRootNumber 0 = 0 := by rfl
theorem publication_strong_root_number_succ_spec (n : Nat) : StrongRootNumber (n+1) = finiteCardinality (graph_family_finite (finListing (n+1)) (fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E ⟨0,Nat.zero_lt_succ n⟩)) := by rfl

theorem publication_address_decision_correct (a b : LabeledTableAddress) : decide (a = b) = true ↔ a = b := by simp only [decide_eq_true_eq]

theorem publication_fresh_source_sink_population_finite (n : Nat) :
    Nonempty (FiniteListing (FreshSourceSinkGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩)) :=
  ⟨freshSourceSinkGraphListing (finListing (n+1)) ⟨0,Nat.zero_lt_succ n⟩⟩
structure SinkExitRecurrenceSpecification (A T : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a, T a 0 0 = 1
  step : ∀ a n k, (T a n k : Int) = (2^n : Nat) * (A a n k : Int) -
    IntPrefixSum n (fun s => (Binomial n s : Int) * IntPrefixSum k (fun m =>
      (T a s m : Int) * (A (a+s) (n-s) (k-m) : Int)))
  one : SourceSinkNumber 1 = 1
  two : SourceSinkNumber 2 = 1
  count : ∀ n, (SourceSinkNumber (n+3) : Int) =
    2 * IntPrefixSum (n+2) (fun k => (T 1 (n+1) k : Int))
  above : ∀ a n k, n < k → T a n k = 0
structure PointedExitRecurrenceSpecification (A F : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a k, F a 0 k = 0
  step : ∀ a n k, (F a (n+1) k : Int) = (A a (n+1) k : Int) -
    IntPrefixSum n (fun s => (Binomial n s : Int) * IntPrefixSum (k+1) (fun m =>
      (F a (s+1) m : Int) * (A (a+(s+1)) (n-s) (k-m) : Int)))
  one : RootedExitNumber 1 = 1
  count : ∀ n, (RootedExitNumber (n+2) : Int) = (StrongRootNumber (n+2) : Int) +
    IntPrefixSum (n+1) (fun m => (Binomial n m : Int) * (StrongRootNumber (m+1) : Int) *
      IntPrefixSum (n+2-(m+1)+1) (fun k => (F (m+1) (n+2-(m+1)) k : Int)))
  above : ∀ a n k, n < k → F a n k = 0
theorem publication_labeled_endpoint_recurrences : ∃ B D A G H T F,
    LabeledRecurrenceSpecification B D A G H ∧ SinkExitRecurrenceSpecification A T ∧
      PointedExitRecurrenceSpecification A F := by
  refine ⟨RegionBlockNumber, RegionAcyclicAssemblyNumber, RegionReachablePoolAssemblyNumber,
    markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber,
    MarkedReachableAssemblyNumber, RegionCoReachSinkAssemblyNumber, RegionCoReachPointedAssemblyNumber,
    publication_actual_labeled_recurrence_specification, ?_, ?_⟩
  · exact ⟨region_co_reach_sink_number_empty, region_co_reach_sink_assembly_number_recurrence,
      source_sink_number_one, source_sink_number_two, source_sink_number_co_reach_sum,
      region_co_reach_sink_number_above_size⟩
  · exact ⟨region_co_reach_pointed_number_empty, region_co_reach_pointed_recurrence_full_blocks,
      rooted_exit_number_one, rooted_exit_number_table_formula, region_co_reach_pointed_number_above_size⟩
theorem publication_source_sink_zero_spec : SourceSinkNumber 0 = 0 := by rfl
theorem publication_source_sink_one_spec : SourceSinkNumber 1 =
    simpleLabeledCount (finListing 1) (RootedSourceSink ⟨0,Nat.zero_lt_succ 0⟩ ⟨0,Nat.zero_lt_succ 0⟩) := by rfl
theorem publication_source_sink_succ_spec (n : Nat) : SourceSinkNumber (n+2) =
    finiteCardinality (publication_fresh_source_sink_population_finite n) := by rfl
theorem publication_rooted_exit_zero_spec : RootedExitNumber 0 = 0 := by rfl
theorem publication_rooted_exit_one_spec : RootedExitNumber 1 =
    simpleLabeledCount (finListing 1) (RootedExit ⟨0,Nat.zero_lt_succ 0⟩ ⟨0,Nat.zero_lt_succ 0⟩) := by rfl
theorem publication_rooted_exit_succ_spec (n : Nat) : RootedExitNumber (n+2) =
    simpleLabeledCount (finListing (n+2))
      (RootedExit ⟨0,Nat.lt.step (Nat.zero_lt_succ n)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) := by rfl

theorem publication_intermediates_literal {Address : Type u} (values : Address → Int) (value : Int) :
    CachedIntExpr.intermediates values (.literal value) = [value] := by rfl
theorem publication_intermediates_read {Address : Type u} (values : Address → Int) (address : Address) :
    CachedIntExpr.intermediates values (.read address) = [values address] := by rfl
theorem publication_intermediates_add {Address : Type u} (values : Address → Int) (first second : CachedIntExpr Address) :
    CachedIntExpr.intermediates values (.add first second) = (first.eval values + second.eval values) :: (first.intermediates values ++ second.intermediates values) := by rfl
theorem publication_intermediates_sub {Address : Type u} (values : Address → Int) (first second : CachedIntExpr Address) :
    CachedIntExpr.intermediates values (.sub first second) = (first.eval values - second.eval values) :: (first.intermediates values ++ second.intermediates values) := by rfl
theorem publication_intermediates_mul {Address : Type u} (values : Address → Int) (first second : CachedIntExpr Address) :
    CachedIntExpr.intermediates values (.mul first second) = (first.eval values * second.eval values) :: (first.intermediates values ++ second.intermediates values) := by rfl
theorem publication_bit_work_literal {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (value : Int) :
    CachedIntExpr.bitWork model values (.literal value) = model.literal value := by rfl
theorem publication_bit_work_read {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (address : Address) :
    CachedIntExpr.bitWork model values (.read address) = model.read address (values address) := by rfl
theorem publication_bit_work_add {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (first second : CachedIntExpr Address) :
    CachedIntExpr.bitWork model values (.add first second) = first.bitWork model values + second.bitWork model values + model.add (first.eval values) (second.eval values) := by rfl
theorem publication_bit_work_sub {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (first second : CachedIntExpr Address) :
    CachedIntExpr.bitWork model values (.sub first second) = first.bitWork model values + second.bitWork model values + model.sub (first.eval values) (second.eval values) := by rfl
theorem publication_bit_work_mul {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) (first second : CachedIntExpr Address) :
    CachedIntExpr.bitWork model values (.mul first second) = first.bitWork model values + second.bitWork model values + model.mul (first.eval values) (second.eval values) := by rfl
theorem publication_execution_intermediates_nil {Address : Type u} [DecidableEq Address] (expression : Address → CachedIntExpr Address) (values : Address → Int) :
    cachedExecutionIntermediates expression [] values = [] := by rfl
theorem publication_execution_intermediates_cons {Address : Type u} [DecidableEq Address] (expression : Address → CachedIntExpr Address) (values : Address → Int) (target : Address) (rest : List Address) :
    cachedExecutionIntermediates expression (target :: rest) values = (expression target).intermediates values ++ cachedExecutionIntermediates expression rest (cachedStore values target ((expression target).eval values)) := by rfl
theorem publication_program_bit_work_nil {Address : Type u} [DecidableEq Address] (model : CachedBitCostModel Address) (expression : Address → CachedIntExpr Address) (values : Address → Int) :
    cachedProgramBitWork model expression [] values = 0 := by rfl
theorem publication_program_bit_work_cons {Address : Type u} [DecidableEq Address] (model : CachedBitCostModel Address) (expression : Address → CachedIntExpr Address) (values : Address → Int) (target : Address) (rest : List Address) :
    cachedProgramBitWork model expression (target :: rest) values = (expression target).bitWork model values + model.store target ((expression target).eval values) + cachedProgramBitWork model expression rest (cachedStore values target ((expression target).eval values)) := by rfl

noncomputable def publicationFlatNumber (n : Nat) : Nat :=
  finiteCardinality (valid_flat_graphs_finite (finListing (n+1)) ⟨0,Nat.zero_lt_succ n⟩)
noncomputable def publicationReturnNumber (n : Nat) : Nat :=
  finiteCardinality (return_leaf_graphs_finite (finListing (n+1)) ⟨0,Nat.zero_lt_succ n⟩)
noncomputable def publicationBlockNumber (n : Nat) : Nat := finiteCardinality (sese_block_structures_finite (finListing n))
noncomputable def publicationFlatCoefficients : RationalSeries := fun n => mkRat (publicationFlatNumber n : Int) (Factorial n)
noncomputable def publicationReturnCoefficients : RationalSeries := fun n => mkRat (publicationReturnNumber n : Int) (Factorial n)
abbrev publicationReturnDenominator (tau : RationalSeries) : RationalSeries :=
  fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n - 2 * rationalSeriesProduct tau (rationalSeriesExp tau) n
abbrev publicationReturnNumerator (tau : RationalSeries) : RationalSeries :=
  rationalSeriesProduct (rationalSeriesProduct tau (rationalSeriesExp tau)) (fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n)
structure PublicationEverywhereSeriesSystem (tau marked blocks : RationalSeries) : Prop where
  tauZero : tau 0 = 0
  flat : publicationFlatCoefficients = rationalSeriesExp tau
  tauEquation : tau = rationalSeriesShift (rationalSeriesProduct
    (fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n)
    (fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n - tau n))
  denominatorUnit : publicationReturnDenominator tau 0 = 1
  markedEquation : rationalSeriesProduct (publicationReturnDenominator tau) marked = publicationReturnNumerator tau
  returns : publicationReturnCoefficients = fun n => rationalSeriesExp tau n + marked n
  blockZero : blocks 0 = 0
  blockEquation : blocks = rationalSeriesShift (rationalSeriesCompose publicationReturnCoefficients blocks)

theorem publication_everywhere_series_system : ∃ tau marked blocks,
    PublicationEverywhereSeriesSystem tau marked blocks ∧
    (∀ n, blocks n = mkRat (publicationBlockNumber n : Int) (Factorial n)) ∧
    (∀ n, mkRat (EverywhereStrongNumber (n+1) : Int) (Factorial n) =
      rationalSeriesCompose publicationFlatCoefficients blocks n) ∧
    (∀ t p c, PublicationEverywhereSeriesSystem t p c → t = tau ∧ p = marked ∧ c = blocks) := by
  have flatActual : publicationFlatCoefficients = actualRationalFlatCounts := by rfl
  have returnActual : publicationReturnCoefficients = actualRationalReturnLeaf := by rfl
  have flatNative : seseRationalFlat = publicationFlatCoefficients := by
    exact congrArg normalizeExponentialSeries actual_flat_series_unique.2.symm
  refine ⟨actualRationalFlatTau, actualRationalMarkedFlat, seseNativeRationalBlock, ?_, ?_, ?_, ?_⟩
  · refine ⟨actual_rational_flat_system.1, ?_, actual_rational_flat_system.2.2,
      actual_rational_return_denominator_unit, actual_rational_marked_denominator_identity, ?_,
      sese_native_rational_block_zero, ?_⟩
    · exact flatActual.trans actual_rational_flat_system.2.1
    · exact returnActual.trans actual_rational_return_closed_form |>.trans
        (funext (fun n => congrArg (fun value => rationalSeriesExp actualRationalFlatTau n + value)
          (congrFun actual_rational_marked_closed_form.symm n)))
    · rw [returnActual, ← sese_rational_phi_actual]
      exact sese_native_rational_block_equation
  · exact sese_rational_block_whole_count
  · intro n
    have equation := sese_native_rational_vall_equation
    rw [flatNative] at equation
    exact (sese_rational_vall_whole_count n).symm.trans (congrFun equation n)
  · intro t p c system
    have tSame := (actual_rational_flat_unique t actualRationalFlatCounts
      ⟨system.tauZero, flatActual.symm.trans system.flat, system.tauEquation⟩).1
    subst t
    have pSame : p = actualRationalMarkedFlat :=
      (rational_unit_quotient_unique _ _ p system.denominatorUnit system.markedEquation).trans
        actual_rational_marked_closed_form.symm
    have equation := system.blockEquation
    rw [returnActual, ← sese_rational_phi_actual] at equation
    exact ⟨rfl, pSame, sese_rational_block_unique c equation⟩

theorem publication_factorial_zero : Factorial 0 = 1 := by rfl
theorem publication_factorial_succ (n : Nat) : Factorial (n+1) = (n+1) * Factorial n := by rfl
theorem publication_shift_zero (series : RationalSeries) : rationalSeriesShift series 0 = 0 := by rfl
theorem publication_shift_succ (series : RationalSeries) (n : Nat) : rationalSeriesShift series (n+1) = series n := by rfl
theorem publication_power_zero (content : RationalSeries) : rationalSeriesPower content 0 = rationalSeriesOne := by rfl
theorem publication_power_succ (content : RationalSeries) (k : Nat) : rationalSeriesPower content (k+1) =
    rationalSeriesProduct (rationalSeriesPower content k) content := by rfl
theorem publication_attach_old (E : V → V → Prop) (u h a b : V) : attachReturn E u h (some a) (some b) ↔ E a b := by rfl
theorem publication_attach_in (E : V → V → Prop) (u h a : V) : attachReturn E u h (some a) none ↔ a = u := by rfl
theorem publication_attach_out (E : V → V → Prop) (u h b : V) : attachReturn E u h none (some b) ↔ b = h := by rfl
theorem publication_attach_none (E : V → V → Prop) (u h : V) : ¬ attachReturn E u h none none := by exact id

noncomputable def publicationElectionNumber (mode : ElectionMode) (n : Nat) : Nat := simpleLabeledCount (finListing n) (ElectionModeValid mode)
noncomputable def publicationElectionStrongNumber (mode : ElectionMode) (n : Nat) : Nat :=
  match mode with | .some => SomewhereStrongNumber n | .every => EverywhereStrongNumber n
noncomputable def publicationOrdinaryKernel (n : Nat) : Int := (n * StrongRootNumber n : Nat)
noncomputable def publicationCorrectionKernel (mode : ElectionMode) (n : Nat) : Int :=
  (publicationElectionStrongNumber mode n : Int) - publicationOrdinaryKernel n
structure PublicationElectionRecurrence (mode : ElectionMode) (B D : Nat → Nat → Nat → Int) : Prop where
  blockEmpty : ∀ ku km, B 0 ku km = if ku = 0 ∧ km = 0 then 1 else 0
  blockAbove : ∀ n ku km, n < ku+km → B n ku km = 0
  blockZero : ∀ n, B (n+1) 0 0 = 0
  blockStep : ∀ n ku km, B (n+1) ku km = IntPrefixSum (n+1) (fun i => (Binomial n i : Int) *
    ((if 0 < ku then publicationOrdinaryKernel (i+1) * B (n-i) (ku-1) km else 0) +
     (if 0 < km then publicationCorrectionKernel mode (i+1) * B (n-i) ku (km-1) else 0)))
  dagEmpty : ∀ ku km, D 0 ku km = if ku = 0 ∧ km = 0 then 1 else 0
  dagAbove : ∀ n ku km, n < ku+km → D n ku km = 0
  dagZero : ∀ n, D (n+1) 0 0 = 0
  dagStep : ∀ n ku km, ku ≤ n+1 → km ≤ n+1 → D (n+1) ku km =
    IntPrefixSum (ku+1) (fun a => IntPrefixSum (km+1) (fun b => IntPrefixSum (n+1) (fun i =>
      (if a+b = 0 then 0 else AlternatingSign (a+b+1)) * (Binomial (n+1) (i+1) : Int) *
      B (i+1) a b * (2^((i+1)*(ku-a)) : Nat) * D (n-i) (ku-a) (km-b))))
  graphCount : ∀ n, (publicationElectionNumber mode n : Int) =
    IntPrefixSum (n+1) (fun ku => IntPrefixSum (n+1) (fun km => D n ku km))

theorem publication_election_recurrence (mode : ElectionMode) : ∃ B D, PublicationElectionRecurrence mode B D := by
  have kernel : publicationCorrectionKernel mode = electionMarkedBlockKernel mode := by
    funext n
    cases mode with
    | some => rw [publicationCorrectionKernel, publicationElectionStrongNumber,
        electionMarkedBlockKernel, strong_election_some_kernel]; rfl
    | every => rw [publicationCorrectionKernel, publicationElectionStrongNumber,
        electionMarkedBlockKernel, strong_election_every_kernel]; rfl
  refine ⟨ElectionBlockInventoryNumber mode, ElectionAcyclicInventoryNumber mode, ?_⟩
  refine ⟨election_block_inventory_empty mode, election_block_inventory_above_bound mode,
    ?_, ?_, election_acyclic_inventory_empty mode, election_acyclic_inventory_above_bound mode, ?_, ?_, ?_⟩
  · intro n; exact election_block_inventory_nonempty_no_blocks mode (n+1) (Nat.zero_lt_succ n)
  · intro n ku km
    rw [kernel]
    exact election_block_inventory_recurrence mode n ku km
  · intro n; exact election_acyclic_inventory_nonempty_no_blocks mode (n+1) (Nat.zero_lt_succ n)
  · intro n ku km first second
    exact signed_colored_acyclic_inventory_number_recurrence electionUnmarkedBlockKernel
      (electionMarkedBlockKernel mode) n ku km first second
  · intro n
    have actual : publicationElectionNumber mode n = ElectionGraphNumber mode n := by rfl
    rw [actual]
    exact actual_election_acyclic_inventory_numeric_sum mode n

theorem publication_scc_relation (E : V → V → Prop) (a b : V) : (sccSetoid E).r a b ↔ SameSCC E a b := by rfl
theorem publication_election_none (E : V → V → Prop) (election : HeaderElection E) : ¬ electionRelation E election none none := by exact id
theorem publication_election_source (E : V → V → Prop) (election : HeaderElection E) (v : V) :
    electionRelation E election none (some v) ↔ ∃ C : SourceComponent E, (election C).val = v := by rfl
theorem publication_election_no_return (E : V → V → Prop) (election : HeaderElection E) (v : V) : ¬ electionRelation E election (some v) none := by exact id
theorem publication_election_old (E : V → V → Prop) (election : HeaderElection E) (a b : V) :
    electionRelation E election (some a) (some b) ↔ E a b := by rfl
theorem publication_election_some_kernel (n : Nat) : publicationElectionStrongNumber .some n = SomewhereStrongNumber n := by rfl
theorem publication_election_every_kernel (n : Nat) : publicationElectionStrongNumber .every n = EverywhereStrongNumber n := by rfl

theorem publication_return_internal (E : V → V → Prop) (S : V → Prop) (b a d : {w // S w}) :
    returnRelation E S b (some a) (some d) ↔ E a.val d.val := by rfl
theorem publication_return_exit (E : V → V → Prop) (S : V → Prop) (b a : {w // S w}) :
    returnRelation E S b (some a) none ↔ ∃ w, ¬ S w ∧ E a.val w := by rfl
theorem publication_return_entry (E : V → V → Prop) (S : V → Prop) (b d : {w // S w}) :
    returnRelation E S b none (some d) ↔ d = b := by rfl
theorem publication_return_none (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) : ¬ returnRelation E S b none none := by exact id

theorem publication_source_some (E : V → V → Prop) (C : SourceComponent E) :
    SourceElectionModeValid .some E C ↔ ∃ h : {v : V // componentOf E v = C.val}, T1T2Collapse (componentRelation E C.val) h := by rfl
theorem publication_source_every (E : V → V → Prop) (C : SourceComponent E) :
    SourceElectionModeValid .every E C ↔ ∀ h : {v : V // componentOf E v = C.val}, T1T2Collapse (componentRelation E C.val) h := by rfl

theorem publication_subtypes_finite {A : Type u} (listing : FiniteListing A) (P : A → Prop) : Nonempty (FiniteListing {a // P a}) := ⟨subtypeListing listing P⟩
theorem publication_quotients_finite {A : Type u} (listing : FiniteListing A) (setoid : Setoid A) : Nonempty (FiniteListing (Quotient setoid)) := ⟨quotientListing listing setoid⟩
theorem publication_predicates_finite {A : Type u} (vertices : List A) (complete : ∀ a, a ∈ vertices) : Nonempty (FiniteListing (A → Prop)) := ⟨predicateListing vertices complete⟩
theorem publication_partitions_finite (vertices : FiniteListing V) : Nonempty (FiniteListing (Setoid V)) := ⟨unrootedPartitionListing vertices⟩
theorem publication_mass_vectors_finite (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) :
    Nonempty (FiniteListing (PartitionMassVector vertices partition mass)) := ⟨partitionMassVectorListing vertices partition mass⟩
theorem publication_somewhere_finite (vertices : FiniteListing V) : Nonempty (FiniteListing (SomewhereStrongGraph V)) := ⟨somewhereStrongGraphListing vertices⟩
theorem publication_edges_finite (vertices : FiniteListing V) (E : V → V → Prop) : Nonempty (FiniteListing (DirectedEdge E)) := ⟨edgeListing vertices E⟩
theorem publication_listing_permutation {A : Type u} (first second : FiniteListing A) : first.elements.Perm second.elements := by
  exact (List.perm_ext_iff_of_nodup first.nodup second.nodup).mpr
    (fun a => ⟨fun _ => second.complete a, fun _ => first.complete a⟩)
theorem publication_listing_observations {A : Type u} (first second : FiniteListing A) :
    (∀ w : A → Nat, (first.elements.map w).sum = (second.elements.map w).sum ∧ (first.elements.map w).prod = (second.elements.map w).prod) ∧
    (∀ w : A → Int, (first.elements.map w).sum = (second.elements.map w).sum) ∧ first.elements.length = second.elements.length := by
  have perm := publication_listing_permutation first second
  refine ⟨?_, ?_, perm.length_eq⟩
  · intro weight
    exact ⟨permutation_sum_nat (perm.map weight), permutation_product_nat (perm.map weight)⟩
  · intro weight
    exact permutation_sum_integer (perm.map weight)
theorem publication_mass_decreases (vertices : FiniteListing V) (partition : Setoid V) (nonzero : partitionSieveSign vertices partition ≠ 0) :
    (quotientListing vertices partition).elements.length < vertices.elements.length := by
  have bound := partition_block_count_bound vertices partition
  have different : (quotientListing vertices partition).elements.length ≠ vertices.elements.length := by
    intro equal
    exact nonzero (by simp only [partitionSieveSign, if_pos equal])
  omega

theorem publication_subtype_enumerator {A : Type u} (listing : FiniteListing A) (P : A → Prop) :
    (subtypeListing listing P).elements.Nodup ∧ ∀ a, a ∈ (subtypeListing listing P).elements := ⟨(subtypeListing listing P).nodup, (subtypeListing listing P).complete⟩
theorem publication_quotient_enumerator {A : Type u} (listing : FiniteListing A) (setoid : Setoid A) :
    (quotientListing listing setoid).elements.Nodup ∧ ∀ q, q ∈ (quotientListing listing setoid).elements := ⟨(quotientListing listing setoid).nodup, (quotientListing listing setoid).complete⟩
theorem publication_predicate_enumerator {A : Type u} (vertices : List A) (complete : ∀ a, a ∈ vertices) :
    (predicateListing vertices complete).elements.Nodup ∧ ∀ P, P ∈ (predicateListing vertices complete).elements := ⟨(predicateListing vertices complete).nodup, (predicateListing vertices complete).complete⟩
theorem publication_partition_enumerator (vertices : FiniteListing V) :
    (unrootedPartitionListing vertices).elements.Nodup ∧ ∀ P, P ∈ (unrootedPartitionListing vertices).elements := ⟨(unrootedPartitionListing vertices).nodup, (unrootedPartitionListing vertices).complete⟩
theorem publication_vector_enumerator (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) :
    (partitionMassVectorListing vertices partition mass).elements.Nodup ∧ ∀ vector, vector ∈ (partitionMassVectorListing vertices partition mass).elements := ⟨(partitionMassVectorListing vertices partition mass).nodup, (partitionMassVectorListing vertices partition mass).complete⟩
theorem publication_somewhere_enumerator (vertices : FiniteListing V) :
    (somewhereStrongGraphListing vertices).elements.Nodup ∧ ∀ graph, graph ∈ (somewhereStrongGraphListing vertices).elements := ⟨(somewhereStrongGraphListing vertices).nodup, (somewhereStrongGraphListing vertices).complete⟩
theorem publication_edge_enumerator (vertices : FiniteListing V) (E : V → V → Prop) :
    (edgeListing vertices E).elements.Nodup ∧ ∀ edge, edge ∈ (edgeListing vertices E).elements := ⟨(edgeListing vertices E).nodup, (edgeListing vertices E).complete⟩

/- Complete arithmetic equations also fix implementation metadata-neutral values. -/
theorem publication_partition_block_listing (vertices : FiniteListing V) (partition : Setoid V) (block : Quotient partition) : partitionBlockListing vertices
    partition block = subtypeListing vertices (fun v => Quotient.mk partition v = block) := by rfl
theorem publication_outdegree_equation (vertices : FiniteListing V) (E : V → V → Prop) (v : V) : graphOutDegree vertices E v = ((edgeListing vertices
    E).elements.filter (fun edge => @decide (edge.val.1 = v) (Classical.propDecidable _))).length := by rfl
theorem publication_graph_mass_equation (vertices : FiniteListing V) (capacity : V → Nat) (E : V → V → Prop) : graphMassWeight vertices capacity E =
    (vertices.elements.map (fun v => capacity v ^ graphOutDegree vertices E v)).prod := by rfl
theorem publication_header_mass_equation (vertices : FiniteListing V) (capacity : V → Nat) : unpointedHeaderMass vertices capacity =
    ((somewhereStrongGraphListing vertices).elements.map (fun graph => graphMassWeight vertices capacity graph.val.val)).sum := by rfl
theorem publication_retained_mass_equation (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) : retainedBlockTotalMass vertices mass allowed =
    ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum := by rfl
theorem publication_unsigned_factor_equation (vertices : FiniteListing V) (mass : V → Nat) (allowed : V → Prop) : blockUnsignedMassFactor vertices mass allowed
    = if vertices.elements.length = 1 then selectionSize vertices.elements allowed else (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass
    v.val - 1)).sum ^ (vertices.elements.length - 2)) * (((subtypeListing vertices allowed).elements.map (fun r => (2 ^ mass r.val - 1) * 2 ^
    (retainedBlockTotalMass vertices mass allowed - mass r.val))).sum) := by rfl
theorem publication_vector_header_mass_equation (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (vector : PartitionMassVector vertices
    partition mass) : partitionVectorHeaderMass vertices partition mass vector = unpointedHeaderMass (quotientListing vertices partition) (fun block => 2 ^
    (vector block).val - 1) := by rfl

theorem publication_merge_relation (R : Setoid V) (p v x y : V) : (mergePartition R p v).r x y ↔ MergeRelation R p v x y := by rfl
theorem publication_discrete_relation (x y : V) : (discretePartition V).r x y ↔ x = y := by rfl
theorem publication_mass_total_bound (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (vector : PartitionMassVector vertices partition mass) :
    ((quotientListing vertices partition).elements.map (fun block => (vector block).val)).sum ≤ (vertices.elements.map mass).sum := by
  have bound := recursive_sorted_state_total_bound vertices partition mass vector
  simpa only [partitionSortedMassState, sorted_mass_list_total] using bound

def PublicationCoveragePopulation (t a b : Nat) :=
  {E : Fin t → Sum (Fin a) (Fin b) → Prop // (∀ r, ∃ c, E r c) ∧ ∀ m, ∃ r, E r (.inr m)}
theorem publication_coverage_finite (t a b : Nat) : Nonempty (FiniteListing (PublicationCoveragePopulation t a b)) :=
  ⟨subtypeListing (matrixListing (finListing t) (sumListing (finListing a) (finListing b))) _⟩
noncomputable def publicationCoverageNumber (t a b : Nat) : Nat := finiteCardinality (publication_coverage_finite t a b)
theorem publication_coverage_original (t a b : Nat) : publicationCoverageNumber t a b = CoverageLiftNumber t a b := by
  let target := fullHitListing (requiredColumnsListing (finListing t)
    (sumListing (finListing a) (finListing b)) MandatoryTarget) (finListing t) RowHit
  let f : PublicationCoveragePopulation t a b → _ := fun graph =>
    (show {edges : RequiredColumns (Fin t) (Sum (Fin a) (Fin b)) MandatoryTarget //
       AllHit (finListing t).elements (RowHit edges)} from
    ⟨⟨graph.val, fun column required => by
      cases column with
      | inl _ => exact False.elim required
      | inr m => exact graph.property.2 m⟩, fun row _ => graph.property.1 row⟩)
  let g : {edges : RequiredColumns (Fin t) (Sum (Fin a) (Fin b)) MandatoryTarget //
       AllHit (finListing t).elements (RowHit edges)} → PublicationCoveragePopulation t a b := fun graph =>
    (show PublicationCoveragePopulation t a b from
      ⟨graph.val.val, (fun row => graph.property row ((finListing t).complete row)),
        fun m => graph.val.property (.inr m) True.intro⟩)
  exact cardinality_bijection (publication_coverage_finite t a b) ⟨target⟩ f g
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext (Subtype.ext rfl))
theorem publication_coverage_source_sieve (t a b : Nat) : (publicationCoverageNumber t a b : Int) =
    IntPrefixSum (t+1) (fun z => AlternatingSign (t-z) * (Binomial t z : Int) * (2^(z*a) : Nat) * ((2^z-1)^b : Nat)) := by
  rw [publication_coverage_original]
  exact coverage_lift_formula t a b
theorem publication_coverage_target_sieve (p m r : Nat) : (publicationCoverageNumber p r m : Int) =
    IntPrefixSum (m+1) (fun z => AlternatingSign (m-z) * (Binomial m z : Int) * ((2^(z+r)-1)^p : Nat)) := by
  rw [publication_coverage_original]
  exact onto_mandatory_free_targets_formula p m r

def PublicationDAGSourceSinkPopulation (n k l : Nat) := {dag : {E : Fin n → Fin n → Prop // Acyclic E} //
  selectionSize (finListing n).elements (Source dag.val) = k ∧ selectionSize (finListing n).elements (Sink dag.val) = l}
theorem publication_dag_source_sink_finite (n k l : Nat) : Nonempty (FiniteListing (PublicationDAGSourceSinkPopulation n k l)) :=
  ⟨subtypeListing (dagraphListing (finListing n)) _⟩
noncomputable def publicationDAGSourceSinkNumber (n k l : Nat) : Nat := finiteCardinality (publication_dag_source_sink_finite n k l)
theorem publication_flat_strong_finite (n : Nat) : Nonempty (FiniteListing {E : Option (Fin n) → Option (Fin n) → Prop //
    Strong E ∧ Acyclic (deleteVertex E none) ∧ Loopless E}) :=
  ⟨flatStrongGraphListing (optionVertexListing (finListing n)) none⟩
noncomputable def publicationFlatStrongNumber (n : Nat) : Nat := finiteCardinality (publication_flat_strong_finite n)
theorem publication_flat_strong_count (n : Nat) : publicationFlatStrongNumber n = NatPrefixSum (n+1) (fun k => NatPrefixSum (n+1)
    (fun l => publicationDAGSourceSinkNumber n k l * 2^(n-k) * 2^(n-l))) := by
  exact flat_strong_number_formula n

theorem publication_root_source_core_finite (vertices : FiniteListing V) (h : V) :
    Nonempty (FiniteListing (RootSourceCore V h)) := ⟨rootSourceCoreListing vertices h⟩
noncomputable def publicationRootSourceCoreListing (vertices : FiniteListing V) (h : V) : FiniteListing (RootSourceCore V h) :=
  Classical.choice (publication_root_source_core_finite vertices h)
noncomputable def publicationSinkListing (vertices : FiniteListing V) (E : V → V → Prop) : FiniteListing {c : Component E // SinkComponent E c} :=
  subtypeListing (quotientListing vertices (sccSetoid E)) _
noncomputable def publicationComponentSize (vertices : FiniteListing V) {E : V → V → Prop} (c : Component E) : Nat :=
  (subtypeListing vertices (fun v => componentOf E v = c)).elements.length
noncomputable def publicationCoreReturnWeight (vertices : FiniteListing V) {h : V} (core : RootSourceCore V h) : Nat :=
  ((publicationSinkListing vertices core.val).elements.map (fun c => 2 ^ publicationComponentSize vertices c.val - 1)).prod *
    2 ^ (vertices.elements.length - 1 - ((publicationSinkListing vertices core.val).elements.map (fun c => publicationComponentSize vertices c.val)).sum)
theorem publication_region_count (vertices : FiniteListing V) (h : V) (nontrivial : ∃ v, v ≠ h) :
    StrongRootNumber vertices.elements.length =
      ((publicationRootSourceCoreListing vertices h).elements.map (publicationCoreReturnWeight vertices)).sum := by
  rw [root_region_count_formula vertices h nontrivial]
  exact weighted_sum_relabel (rootSourceCoreListing vertices h) (publicationRootSourceCoreListing vertices h)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ (coreReturnWeight vertices) (publicationCoreReturnWeight vertices) (fun _ => rfl)
theorem publication_return_attachment {E : V → V → Prop} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E) (everywhere : ∀ root, T1T2Collapse E root) :
    (∀ root, T1T2Collapse (attachReturn E h h) root) ∧ ∀ u, (∀ root, T1T2Collapse (attachReturn E u h) root) ↔
      ∀ x, x ≠ h → Dominates E h x u → ∀ p q, DominatorCone E h x p → ¬ DominatorCone E h x q → E p q → q = h := by
  let escapes := canonicalConeEscapes vertices complete strong flat everywhere
  refine ⟨attach_at_root_valid vertices complete strong flat escapes, fun u => ?_⟩
  rw [attach_return_valid_iff vertices complete strong flat escapes]
  constructor
  · intro chain x different ancestor p q inside outside edge
    exact (escapes.unique x different p q inside outside edge).trans (chain x different ancestor)
  · intro rule x different ancestor
    obtain ⟨p, inside, edge⟩ := escapes.carrier x different
    exact rule x different ancestor p (escapes.target x) inside (escapes.outside x different) edge

theorem publication_sink_listing_spec (vertices : FiniteListing V) (E : V → V → Prop) : publicationSinkListing vertices E = subtypeListing (quotientListing vertices (sccSetoid E))
    (SinkComponent E) := by rfl
theorem publication_component_size_spec (vertices : FiniteListing V) {E : V → V → Prop} (c : Component E) : publicationComponentSize vertices c = (subtypeListing vertices (fun v =>
    componentOf E v = c)).elements.length := by rfl
theorem publication_core_return_weight_spec (vertices : FiniteListing V) {h : V} (core : RootSourceCore V h) : publicationCoreReturnWeight vertices core = ((publicationSinkListing
    vertices core.val).elements.map (fun c => 2 ^ publicationComponentSize vertices c.val - 1)).prod * 2 ^ (vertices.elements.length - 1 - ((publicationSinkListing vertices
    core.val).elements.map (fun c => publicationComponentSize vertices c.val)).sum) := by rfl

theorem publication_grammar_bijection {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) :
    ∃ build : FlatGrammarData V h → ValidFlatGraph V h,
      (∀ data, ∃ resolved : ResolvedTreeFocus data.tree data.focus, (build data).val = grammarRelation data resolved) ∧
      (∀ first second, build first = build second → first = second) ∧ ∀ graph, ∃ data, build data = graph := by
  have inverse := flat_grammar_bijection (h := h) vertices complete
  refine ⟨grammarToFlatGraph vertices complete, ?_, ?_, ?_⟩
  · intro data
    exact ⟨resolveTreeFocus data.tree vertices complete data.focus, rfl⟩
  · intro first second same
    exact (inverse.1 first).symm.trans ((congrArg (flatGraphToGrammar vertices complete) same).trans (inverse.1 second))
  · intro graph
    exact ⟨flatGraphToGrammar vertices complete graph, inverse.2 graph⟩
theorem publication_longest_path_layers (vertices : FiniteListing V) {E : V → V → Prop} (acyclic : Acyclic E) {root : V} (flow : Flow E root) :
    ∃ rank : V → Nat, rank root = 0 ∧ (∀ a b, E a b → rank a < rank b) ∧
      (∀ v, v ≠ root → ∃ u, E u v ∧ rank v = rank u + 1) ∧
      (∀ v, (∀ xs, Path E root xs v → xs.length ≤ rank v) ∧ ∃ xs, Path E root xs v ∧ xs.length = rank v) ∧
      ∀ other : V → Nat, (∀ v xs, Path E root xs v → xs.length ≤ other v) →
        (∀ v, ∃ xs, Path E root xs v ∧ xs.length = other v) → other = rank := by
  have layers := dag_longest_path_layers vertices acyclic flow
  exact ⟨DAGDepth vertices acyclic, layers.1, layers.2.1, layers.2.2.1, layers.2.2.2,
    fun other bounds attained => dag_longest_path_rank_unique vertices acyclic flow other bounds attained⟩

theorem publication_option_listing_elements (vertices : FiniteListing V) :
    (optionVertexListing vertices).elements = none :: vertices.elements.map some := by
  change uniqueList (none :: vertices.elements.map some) = _
  apply uniqueList_eq_of_nodup
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro member
    obtain ⟨v, _, impossible⟩ := List.mem_map.mp member
    cases impossible
  · exact nodup_map_on vertices.nodup (fun _ _ _ _ same => Option.some.inj same)
theorem publication_split_forward (a v : V) : (splitRootLabels a).forward v = splitRootForward a v := by rfl
theorem publication_split_backward (a : V) (v : Option (RootComplement a)) : (splitRootLabels a).backward v = splitRootBackward a v := by rfl
theorem publication_terminal_count (vertices : FiniteListing V) {a b : V} (different : b ≠ a) :
    finiteCardinality (graph_family_finite vertices (fun E => TwoRootTerminal E a b)) =
      Factorial (vertices.elements.length - 2) * 3 ^ (vertices.elements.length - 2) := by
  exact two_root_terminal_graph_factorial vertices different

theorem publication_hub_none (E : V → V → Prop) (shoot drain : V → Prop) : ¬ hubRelation E shoot drain none none := by exact id
theorem publication_hub_shoot (E : V → V → Prop) (shoot drain : V → Prop) (v : V) : hubRelation E shoot drain none (some v) ↔ shoot v := by rfl
theorem publication_hub_drain (E : V → V → Prop) (shoot drain : V → Prop) (v : V) : hubRelation E shoot drain (some v) none ↔ drain v := by rfl
theorem publication_hub_old (E : V → V → Prop) (shoot drain : V → Prop) (a b : V) : hubRelation E shoot drain (some a) (some b) ↔ E a b := by rfl
theorem publication_flat_terminal_fan_spec (vertices : FiniteListing V) (E : V → V → Prop) (a b : V) : FlatTerminalFan vertices E a b ↔
  ∃ (away : b ≠ a), ∃ z xs, Path (rootComplementRelation E a) ⟨b, away⟩ xs z ∧
    (xs ++ [z]).Perm (subtypeListing vertices (fun v => v ≠ a)).elements ∧
    ∀ p q, E p q ↔ fanRelation xs z ((splitRootLabels a).forward p) ((splitRootLabels a).forward q) := by rfl

theorem publication_dominator_parents_exist {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E h) : Nonempty (DominatorParents E h) :=
  ⟨canonicalDominatorParents vertices complete flow⟩

open Classical
theorem publication_two_header_population_finite (vertices : FiniteListing V) (a b : V) : Nonempty (FiniteListing (TwoHeaderStrongGraph V a b)) := ⟨twoHeaderStrongGraphListing vertices a b⟩
theorem publication_terminal_population_finite (vertices : FiniteListing V) (a b : V) : Nonempty (FiniteListing (TwoRootTerminalGraph V a b)) := ⟨twoRootTerminalGraphListing vertices a b⟩
theorem publication_two_header_enumeration (vertices : FiniteListing V) (a b : V) :
    (twoHeaderStrongGraphListing vertices a b).elements.Nodup ∧ ∀ graph, graph ∈ (twoHeaderStrongGraphListing vertices a b).elements :=
  ⟨(twoHeaderStrongGraphListing vertices a b).nodup, (twoHeaderStrongGraphListing vertices a b).complete⟩
theorem publication_terminal_enumeration (vertices : FiniteListing V) (a b : V) :
    (twoRootTerminalGraphListing vertices a b).elements.Nodup ∧ ∀ graph, graph ∈ (twoRootTerminalGraphListing vertices a b).elements :=
  ⟨(twoRootTerminalGraphListing vertices a b).nodup, (twoRootTerminalGraphListing vertices a b).complete⟩
noncomputable def publicationProtectedCoefficient (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (a b : V) (assigned : Quotient partition → Nat) : Int := by
  classical
  exact ((quotientListing vertices partition).elements.map (fun block =>
    if block = Quotient.mk partition a then fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition a)) (fun v => mass v.val) ⟨a, rfl⟩ (assigned block)
    else if block = Quotient.mk partition b then fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition b)) (fun v => mass v.val) ⟨b, rfl⟩ (assigned block)
    else blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val) (assigned block))).prod
theorem publication_two_header_mass_recurrence (vertices : FiniteListing V) (mass : V → Nat) (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) = (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
      ((separatedPartitionListing vertices a b).elements.map (fun partition => partitionSieveSign vertices partition.val *
        ((partitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
          publicationProtectedCoefficient vertices partition.val mass a b (fun block => (vector block).val) *
            (twoHeaderGraphMass (quotientListing vertices partition.val) (fun block => 2 ^ (vector block).val - 1)
              (Quotient.mk partition.val a) (Quotient.mk partition.val b) : Int))).sum)).sum := by
  rw [two_header_separated_partition_mass_recurrence vertices mass a b different]
  apply congrArg (fun value => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg (fun value => partitionSieveSign vertices partition.val * value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [protected_partition_kernel_assigned vertices partition.val mass a b vector partition.property]
  rfl

noncomputable def publicationCard (A : Type u) : Nat := by
  classical
  exact if finite : Nonempty (FiniteListing A) then finiteCardinality finite else 0
theorem publication_card_from_listing {A : Type u} (listing : FiniteListing A) : publicationCard A = finiteCardinality ⟨listing⟩ := by
  unfold publicationCard
  rw [dif_pos ⟨listing⟩]
def publicationUEEUnrootedSetoid (V : Type) : Setoid {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨(fun graph => ⟨GraphIso.refl graph.val⟩),
    (fun ⟨iso⟩ => ⟨iso.symm⟩), (fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩)⟩
theorem publication_uee_unrooted_isomorphism (V : Type) (first second : {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E}) :
    (publicationUEEUnrootedSetoid V).r first second ↔ Nonempty (GraphIso first.val second.val) := by rfl
def publicationUEERootedOperator (rooted : RationalSeries) : RationalSeries := rationalEulerSeries (electionUEERootedBranchOperator rooted)
theorem publication_uee_series : ∃ rooted unrooted : RationalSeries,
    (∀ n, rooted n = (publicationCard (Quotient (rootedFamilySetoid (Sum.inl () : Sum Unit (Fin n))
      (fun E => Loopless E ∧ ElectionOriginalUniqueEntryEdge E))) : Rat)) ∧
    (∀ n, unrooted n = (publicationCard {graph : Quotient (publicationUEEUnrootedSetoid (Fin n)) // Nonempty (Fin n)} : Rat)) ∧
    rooted = publicationUEERootedOperator rooted ∧ unrooted = electionUEEOriginalDisplayedUnrootedTransform rooted ∧
    ∀ a b : RationalSeries, a = publicationUEERootedOperator a → b = electionUEEOriginalDisplayedUnrootedTransform a → a = rooted ∧ b = unrooted := by
  refine ⟨electionUEEOriginalRootedRationalSeries, electionUEEOriginalNonemptyUnrootedRationalSeries, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply congrArg (fun value : Nat => (value : Rat))
    exact (publication_card_from_listing (quotientListing (electionUEEOriginalRootedGraphListing (finListing n))
      (electionUEEOriginalRootedIsomorphismSetoid (Fin n)))).symm
  · intro n
    apply congrArg (fun value : Nat => (value : Rat))
    exact (publication_card_from_listing (electionUEENonemptyOriginalUnmarkedClassesListing (finListing n))).symm
  · exact election_UEE_ENTIRE_original_ROOTED_rational_graph_count_series_satisfies_WHOLE_MSET_SEQUENCE_fixed_point
  · exact election_UEE_ENTIRE_original_UNROOTED_GRAPH_CLASS_series_IS_EXACT_manuscript_inside_SUBSTITUTION_PHI_LOG_minus_B_SQUARED_OVER_ONE_MINUS_B
  · intro a b first second
    exact election_UEE_ENTIRE_original_displayed_ROOTED_and_UNROOTED_equations_HAVE_UNIQUE_ALL_ORDER_rational_solution a b first second

theorem publication_unit_quotient_zero (denominator numerator : RationalSeries) : rationalUnitQuotient denominator numerator 0 = numerator 0 := by rw [rationalUnitQuotient]
theorem publication_unit_quotient_succ (denominator numerator : RationalSeries) (n : Nat) : rationalUnitQuotient denominator numerator (n+1) =
    numerator (n+1) - ((List.finRange (n+1)).map (fun i => denominator (i.val+1) * rationalUnitQuotient denominator numerator (n-i.val))).sum := by rw [rationalUnitQuotient]
theorem publication_log_zero (content : RationalSeries) : rationalSeriesLog content 0 = 0 := by rw [rationalSeriesLog]
theorem publication_log_succ (content : RationalSeries) (n : Nat) : rationalSeriesLog content (n+1) = content (n+1) - mkRat 1 (n+1) *
    ((List.finRange n).map (fun i => (i.val+1 : Nat) * rationalSeriesLog content (i.val+1) * content (n-i.val))).sum := by rw [rationalSeriesLog]
theorem publication_euler_value (content : RationalSeries) : rationalEulerSeries content = rationalSeriesExp (rationalEulerLogTrace content) := by rfl
theorem publication_uee_one_minus_zero (rooted : RationalSeries) : electionUEERootedOneMinusShift rooted 0 = 1 := by rfl
theorem publication_uee_one_minus_succ (rooted : RationalSeries) (n : Nat) : electionUEERootedOneMinusShift rooted (n+1) = -rooted n := by rfl
section PublicationRefinedLifts
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {M : Type q} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_refined_lift_coefficients (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (degree : T → Nat) :
    degreePolynomialCoefficient (refinedExitLiftPolynomial rows targets required) degree =
      (publicationCard {edges : ExitLiftEdges R T required // bipartiteOutDegree rows edges.val = degree} : Int) := by
  rw [publication_card_from_listing (subtypeListing (exitLiftEdgesListing rows targets required) _)]
  exact refined_exit_lift_polynomial_degree_count rows targets required degree
theorem publication_refined_lift_add_base (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) (base degree : T → Nat) :
    degreePolynomialCoefficient (degreePolynomialMapProfile (exitLiftAddBase base) (refinedExitLiftPolynomial rows targets required)) degree =
      (publicationCard {edges : ExitLiftEdges R T required // exitLiftAddBase base (bipartiteOutDegree rows edges.val) = degree} : Int) := by
  rw [publication_card_from_listing (subtypeListing (exitLiftEdgesListing rows targets required) _)]
  exact refined_exit_lift_core_degree_count rows targets required base degree
theorem publication_displayed_source_lift (rows : FiniteListing R) (free : FiniteListing F) (mandatory : FiniteListing M) (degree : R → Nat) :
    degreePolynomialCoefficient (displayedRefinedLiftPolynomial rows free mandatory) degree =
      (publicationCard {graph : {edges : RequiredColumns R (Sum F M) MandatoryTarget // AllHit rows.elements (RowHit edges)} //
        ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val.val r = degree r} : Int) := by
  rw [publication_card_from_listing (subtypeListing (fullHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit) _)]
  exact displayed_refined_lift_polynomial_coefficient_count rows free mandatory degree
theorem publication_level_exit_resolved_degree_with_escape (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : FiniteListing I) (targets : ∀ i, FiniteListing (Targets i))
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F)
    (external : F → ∀ i, Targets i → Prop) (f : F) :
    levelExitResolvedDegree cones frees layers targets data escape ret external f =
      levelNonReturnDegree cones frees data ret f + bitValue (escape f) +
        (layers.elements.map (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum := by apply level_exit_resolved_degree_with_escape <;> assumption
theorem publication_level_exit_degree_accumulation (beforeLayers afterLayers : List I) (targets : ∀ i, FiniteListing (Targets i))
    (external : F → ∀ i, Targets i → Prop) (base : F → Nat) (f : F) :
    base f + ((beforeLayers ++ afterLayers).map
      (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum =
      (base f + (beforeLayers.map
        (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum) +
        (afterLayers.map (fun i => bipartiteOutDegree (targets i) (fun s t => external s i t) f)).sum := by apply level_exit_degree_accumulation <;> assumption
theorem publication_exit_chain_minimum_degree {depth : Nat} {targets : Fin depth → Type u}
    (listing : ∀ i, FiniteListing (targets i)) (chain : LevelExitChain F depth targets)
    (f : F) (i : Fin depth) :
    chain.minimum f = some i ↔
      0 < bipartiteOutDegree (listing i) (fun s t => chain.edges s i t) f ∧
        ∀ j, j.val < i.val → bipartiteOutDegree (listing j) (fun s t => chain.edges s j t) f = 0 := by apply exit_chain_minimum_degree <;> assumption
end PublicationRefinedLifts

theorem publication_peel_return_strong (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) : Strong (returnRelation state.relation block.region block.entry) := by apply marked_peel_return_strong
theorem publication_return_state_fields (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    (block.returnState state).carrier = Option {v // block.region v} ∧
    HEq (block.returnState state).vertices (optionListing (subtypeListing state.vertices block.region)) ∧
    HEq (block.returnState state).relation (returnRelation state.relation block.region block.entry) ∧
    HEq (block.returnState state).header (some block.entry) ∧
    HEq (block.returnState state).marks ((fun q => q.elim False (fun x => state.marks x.val ∧ x ≠ block.entry)) : Option {v // block.region v} → Prop) := by refine ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_⟩; apply heq_of_eq; funext q; cases q <;> rfl
theorem publication_level_child_fields (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) :
    (markedLevelChildBlock state q different).region = (fun a => markedLevelLabel state a = q) ∧
    (markedLevelChildBlock state q different).entry.val = markedLevelEntry state q := by exact ⟨rfl,rfl⟩
theorem publication_marked_level_entry_spec (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    markedLevelLabel state (markedLevelEntry state q) = q ∧
      (∀ a d, ¬ (markedLevelLabel state a = q) → markedLevelLabel state d = q →
        state.relation a d → d = markedLevelEntry state q) ∧
      HUreducible (inside state.relation (fun a => markedLevelLabel state a = q)) (markedLevelEntry state q) := by apply marked_level_entry_spec <;> assumption
theorem publication_marked_level_root_fiber (state : MarkedStrongState.{u}) (a : state.carrier) :
    markedLevelLabel state a = markedLevelLabel state state.header ↔ a = state.header := by apply marked_level_root_fiber <;> assumption
theorem publication_marked_level_joint_conjunction (state : MarkedStrongState.{u}) :
    state.AllMarksValid ↔
      (∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q) ∧
        ∀ q, ∀ different : q ≠ markedLevelLabel state state.header,
          MarkedLevelFatChild state q → ((markedLevelChildBlock state q different).returnState state).AllMarksValid := by apply marked_level_joint_conjunction <;> assumption
theorem publication_marked_level_return_child_rank_lt (state : MarkedStrongState.{u})
    (context : MarkedReturnContext state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header) (fat : MarkedLevelFatChild state q) :
    ((markedLevelChildBlock state q different).returnState state).vertices.elements.length - 1 <
      state.vertices.elements.length - 1 := by apply marked_level_return_child_rank_lt <;> assumption
theorem publication_marked_level_tree_conjunction_iff (state : MarkedStrongState.{u}) :
    state.AllMarksValid ↔ MarkedLevelTreeConditions state := by apply marked_level_tree_conjunction_iff <;> assumption

theorem publication_dag_table (n k l : Nat) : dagSourceSinkTable n k l =
    (publicationCard {graph : DAGraph (Fin n) // selectionSize (finListing n).elements (Source graph.val) = k ∧ selectionSize (finListing n).elements (Sink graph.val) = l} : Int) := by rw [publication_card_from_listing (subtypeListing (dagraphListing (finListing n)) _)]; exact dag_source_sink_table_exact n k l
theorem publication_unique_source_table (n d l : Nat) : singleSourceSinkTable (n+1) d l =
    (publicationCard {graph : FixedSingleSourceDAG (Fin n) //
      selectionSize (sumListing unitListing (finListing n)).elements (fun v => graph.val.val (.inl ()) v) = d ∧
      selectionSize (sumListing unitListing (finListing n)).elements (Sink graph.val.val) = l} : Int) := by rw [publication_card_from_listing (subtypeListing (fixedSingleSourceDAGListing (finListing n)) _)]; exact single_source_sink_table_exact (n+1) d l
theorem publication_marked_sink_table (n k l d o : Nat) : markedDAGSourceSinkTable (n+1) k l d o =
    (publicationCard {graph : {graph : DAGraph (Option (Fin n)) // Sink graph.val none} //
      selectionSize (optionListing (finListing n)).elements (Source graph.val.val) = k ∧
      selectionSize (optionListing (finListing n)).elements (Sink graph.val.val) = l ∧
      graphInDegree (optionListing (finListing n)) graph.val.val none = d ∧
      graphMonopolyCount (optionListing (finListing n)) graph.val.val none = o} : Int) := by rw [publication_card_from_listing (subtypeListing (markedSinkDAGListing (optionListing (finListing n)) none) _)]; exact marked_dag_source_sink_table_exact (n+1) k l d o
theorem publication_combined_source_sink_table (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    markedSingleSourceTable (n+2) d l e s o q =
      (publicationCard {graph : FixedSourceMarkedSinkDAG (Option (Fin n)) none //
        markedSingleSourceKey (optionListing (finListing n)) none d l e s o q graph} : Int) := by rw [publication_card_from_listing (subtypeListing (fixedSourceMarkedSinkDAGListing (optionListing (finListing n)) none) _)]; exact marked_single_source_table_exact (n+2) d l e s o q
theorem publication_dag_table_boundary (k l : Nat) : dagSourceSinkTable 0 k l = if k=0 ∧ l=0 then 1 else 0 := by apply dag_source_sink_table_zero
theorem publication_unique_source_empty (d l : Nat) : singleSourceSinkTable 0 d l = 0 := by rfl
theorem publication_marked_sink_empty (k l d o : Nat) : markedDAGSourceSinkTable 0 k l d o = 0 := by apply marked_dag_source_sink_table_zero
theorem publication_combined_small (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    markedSingleSourceTable 0 d l e s o q = 0 ∧ markedSingleSourceTable 1 d l e s o q = 0 := by exact ⟨rfl,rfl⟩

section PublicationFocusOrbits
universe v
variable {W : Type w} {C : Type u} {F : Type w}
open Classical
theorem publication_finite_forestListing (listing : FiniteListing V) : Nonempty (FiniteListing (RootedFocusForest V)) := by exact ⟨forestListing listing⟩
theorem publication_complete_forestListing (listing : FiniteListing V) : (forestListing listing).elements.Nodup ∧ ∀ a, a ∈ (forestListing listing).elements := by exact ⟨(forestListing listing).nodup, (forestListing listing).complete⟩
theorem publication_finite_graftedTreeAutomorphismListing (vertices : FiniteListing V) (forest : RootedFocusForest V) : Nonempty (FiniteListing (GraftedTreeAutomorphismFamily vertices forest)) := by exact ⟨graftedTreeAutomorphismListing vertices forest⟩
theorem publication_complete_graftedTreeAutomorphismListing (vertices : FiniteListing V) (forest : RootedFocusForest V) : (graftedTreeAutomorphismListing vertices forest).elements.Nodup ∧ ∀ a, a ∈ (graftedTreeAutomorphismListing vertices forest).elements := by exact ⟨(graftedTreeAutomorphismListing vertices forest).nodup, (graftedTreeAutomorphismListing vertices forest).complete⟩
theorem publication_finite_focusChartClassListing  : Nonempty (FiniteListing (Bool × Bool)) := by exact ⟨focusChartClassListing ⟩
theorem publication_complete_focusChartClassListing  : (focusChartClassListing ).elements.Nodup ∧ ∀ a, a ∈ (focusChartClassListing ).elements := by exact ⟨(focusChartClassListing ).nodup, (focusChartClassListing ).complete⟩
theorem publication_finite_tagFiberListing {A : Type u} {Index : Type w} (listing : FiniteListing A) (tag : A → Index) (i : Index) : Nonempty (FiniteListing (TagFiber tag i)) := by exact ⟨tagFiberListing listing tag i⟩
theorem publication_complete_tagFiberListing {A : Type u} {Index : Type w} (listing : FiniteListing A) (tag : A → Index) (i : Index) : (tagFiberListing listing tag i).elements.Nodup ∧ ∀ a, a ∈ (tagFiberListing listing tag i).elements := by exact ⟨(tagFiberListing listing tag i).nodup, (tagFiberListing listing tag i).complete⟩
theorem publication_finite_focusMarkedShapeListing (target : FiniteListing W) (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) : Nonempty (FiniteListing (FocusMarkedShapeFamily shape targetTag)) := by exact ⟨focusMarkedShapeListing target shape targetTag⟩
theorem publication_complete_focusMarkedShapeListing (target : FiniteListing W) (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) : (focusMarkedShapeListing target shape targetTag).elements.Nodup ∧ ∀ a, a ∈ (focusMarkedShapeListing target shape targetTag).elements := by exact ⟨(focusMarkedShapeListing target shape targetTag).nodup, (focusMarkedShapeListing target shape targetTag).complete⟩
theorem publication_finite_finiteTagImageListing {X : Type u} {A : Type v} (source : FiniteListing X) (tag : X → A) : Nonempty (FiniteListing (FiniteTagImage tag)) := by exact ⟨finiteTagImageListing source tag⟩
theorem publication_complete_finiteTagImageListing {X : Type u} {A : Type v} (source : FiniteListing X) (tag : X → A) : (finiteTagImageListing source tag).elements.Nodup ∧ ∀ a, a ∈ (finiteTagImageListing source tag).elements := by exact ⟨(finiteTagImageListing source tag).nodup, (finiteTagImageListing source tag).complete⟩
theorem publication_finite_fixedFocusEscapeAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) : Nonempty (FiniteListing (FixedFocusEscapeAssembly cones frees forest allowed ret)) := by exact ⟨fixedFocusEscapeAssemblyListing cones frees forest allowed ret⟩
theorem publication_complete_fixedFocusEscapeAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) : (fixedFocusEscapeAssemblyListing cones frees forest allowed ret).elements.Nodup ∧ ∀ a, a ∈ (fixedFocusEscapeAssemblyListing cones frees forest allowed ret).elements := by exact ⟨(fixedFocusEscapeAssemblyListing cones frees forest allowed ret).nodup, (fixedFocusEscapeAssemblyListing cones frees forest allowed ret).complete⟩
theorem publication_finite_portalTargetSetListing (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) : Nonempty (FiniteListing (PortalTargetSet vertices up portals inside outside)) := by exact ⟨portalTargetSetListing vertices up portals inside outside⟩
theorem publication_complete_portalTargetSetListing (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) : (portalTargetSetListing vertices up portals inside outside).elements.Nodup ∧ ∀ a, a ∈ (portalTargetSetListing vertices up portals inside outside).elements := by exact ⟨(portalTargetSetListing vertices up portals inside outside).nodup, (portalTargetSetListing vertices up portals inside outside).complete⟩
theorem publication_focus_transport_value (iso : LabelIso V W) (forest : RootedFocusForest V) : (transportForest iso forest).val = transportedFocus iso forest := by rfl
theorem publication_focus_graft_parent (vertices : FiniteListing V) (forest : RootedFocusForest V) : (focusTreeGraft vertices forest).parent = focusGraftParent forest := by rfl
theorem publication_deleted_focus_value (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) : (deletedTreeFocus tree).val = deletedTreeFocusValue tree := by rfl
theorem publication_focus_shape_relation (first second : RootedFocusForest C) : (focusShapeSetoid C).r first second ↔ ∃ labels : LabelIso C C, transportForest labels first = second := by rfl
theorem publication_level_orbit_key_fields (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) :
    (levelAssemblyOrbitKey cones frees data ret).up = (fun c => data.focus c = none) ∧
    (levelAssemblyOrbitKey cones frees data ret).directSize = selectionSize (sumListing cones frees).elements data.direct ∧
    (levelAssemblyOrbitKey cones frees data ret).returnIndegree = ret.elim 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r))) ∧
    (levelAssemblyOrbitKey cones frees data ret).returnDirect = ret.elim false (fun r => decide (data.direct (.inr r))) := by cases ret <;> exact ⟨rfl,rfl,rfl,rfl⟩
theorem publication_portal_population (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) :
    PortalTargetSet vertices up portals inside outside =
      {targeted : V → Prop // (∀ v, portals v → targeted v) ∧
        selectionSize (subtypeListing vertices up).elements (fun v => targeted v.val) = inside ∧
        selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => targeted v.val) = outside} := by rfl
theorem publication_graft_root (forest : RootedFocusForest V) : focusGraftParent forest (.inl ()) = .inl () := by rfl
theorem publication_graft_nonroot (forest : RootedFocusForest V) (v : V) :
    focusGraftParent forest (.inr v) = (forest.val v).elim (.inl ()) Sum.inr := by rw [focus_graft_parent_encoded]; cases forest.val v <;> rfl
theorem publication_deleted_focus_parent (tree : RootedParentTree (Sum Unit V) (Sum.inl ())) (v : V) :
    deletedTreeFocusValue tree v = Sum.elim (fun _ : Unit => none) some (tree.parent (.inr v)) := by unfold deletedTreeFocusValue; cases found : tree.parent (.inr v) <;> rfl
theorem publication_internal_cones (data : LevelAssemblyData C F) (a b : C) :
    levelInternalRelation data (.inl a) (.inl b) ↔ data.focus a = some b := by rfl
theorem publication_internal_cone_free (data : LevelAssemblyData C F) (a : C) (b : F) :
    levelInternalRelation data (.inl a) (.inr b) ↔ False := by rfl
theorem publication_internal_free (data : LevelAssemblyData C F) (a : F) (b : Sum C F) :
    levelInternalRelation data (.inr a) b ↔ data.freeEdges a b := by rfl
theorem publication_value_LevelFreeEscapeRule (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool) : LevelFreeEscapeRule cones frees data ret escape = (
∀ f, levelNonReturnDegree cones frees data ret f = 0 → escape f = true
) := by rfl
theorem publication_value_levelFreeBaseDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) : levelFreeBaseDegree cones frees data escape ret f = (
bipartiteOutDegree (optionListing (levelPhysicalNodeListing cones frees ret))
    (levelFreePhysicalEdges data escape ret) f
) := by rfl
theorem publication_value_levelFreeRefinedKey (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) : levelFreeRefinedKey cones frees data escape ret f = (
(levelFreeBaseDegree cones frees data escape ret f, levelReturnShot data ret f)
) := by rfl
theorem publication_value_focusShapeLabelMultiplicity (cones : FiniteListing C) (shape : RootedFocusForest C) : focusShapeLabelMultiplicity cones shape = (
(focusChartClassListing.elements.map (fun i => Factorial
    (tagFiberListing cones (focusChartTag shape) i).elements.length)).prod /
      (graftedTreeAutomorphismListing cones shape).elements.length
) := by rfl
theorem publication_value_fixedFocusLevelRefinedMass (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : fixedFocusLevelRefinedMass cones frees forest allowed ret weight = (
((fixedFocusEscapeAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
    weight (levelAssemblyOrbitKey cones frees assembly.val.1.val.val ret,
      levelFreeRefinedMultiset cones frees assembly.val.1.val.val assembly.val.2 ret))).sum
) := by rfl
theorem publication_value_levelFreeRefinedMultiset (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) : levelFreeRefinedMultiset cones frees data escape ret = (
frees.elements.map (levelFreeRefinedKey cones frees data escape ret)
) := by rfl
theorem publication_value_focusOrbitTag (forest : RootedFocusForest C) : focusOrbitTag forest = (
(focusShapeClass forest, focusChartTag forest)
) := by rfl
end PublicationFocusOrbits

section PublicationLayerSieve
universe q
variable {C : Type u} {F : Type w} {Index : Type q}
open Classical
theorem publication_finite_layerIncomingRegimeListing  : Nonempty (FiniteListing (LayerIncomingRegime)) := by exact ⟨layerIncomingRegimeListing ⟩
theorem publication_complete_layerIncomingRegimeListing  : (layerIncomingRegimeListing ).elements.Nodup ∧ ∀ a, a ∈ (layerIncomingRegimeListing ).elements := by exact ⟨(layerIncomingRegimeListing ).nodup, (layerIncomingRegimeListing ).complete⟩
theorem publication_finite_layerEnabledRegimeAssignmentListing (vertices : FiniteListing Index) (profiles : Index → LayerIncomingProfile C F) : Nonempty (FiniteListing ({regimes : Index → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes})) := by exact ⟨layerEnabledRegimeAssignmentListing vertices profiles⟩
theorem publication_complete_layerEnabledRegimeAssignmentListing (vertices : FiniteListing Index) (profiles : Index → LayerIncomingProfile C F) : (layerEnabledRegimeAssignmentListing vertices profiles).elements.Nodup ∧ ∀ a, a ∈ (layerEnabledRegimeAssignmentListing vertices profiles).elements := by exact ⟨(layerEnabledRegimeAssignmentListing vertices profiles).nodup, (layerEnabledRegimeAssignmentListing vertices profiles).complete⟩
theorem publication_finite_layerRegimeConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) (regimes : Index → LayerIncomingRegime) : Nonempty (FiniteListing ({config : LayerIncomingConfiguration profiles // LayerRegimeConfigurationCompatible profiles regimes config})) := by exact ⟨layerRegimeConfigurationListing vertices frees profiles regimes⟩
theorem publication_complete_layerRegimeConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) (regimes : Index → LayerIncomingRegime) : (layerRegimeConfigurationListing vertices frees profiles regimes).elements.Nodup ∧ ∀ a, a ∈ (layerRegimeConfigurationListing vertices frees profiles regimes).elements := by exact ⟨(layerRegimeConfigurationListing vertices frees profiles regimes).nodup, (layerRegimeConfigurationListing vertices frees profiles regimes).complete⟩
theorem publication_finite_layerGoodConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) : Nonempty (FiniteListing ({config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config})) := by exact ⟨layerGoodConfigurationListing vertices frees profiles⟩
theorem publication_complete_layerGoodConfigurationListing (vertices : FiniteListing Index) (frees : FiniteListing F) (profiles : Index → LayerIncomingProfile C F) : (layerGoodConfigurationListing vertices frees profiles).elements.Nodup ∧ ∀ a, a ∈ (layerGoodConfigurationListing vertices frees profiles).elements := by exact ⟨(layerGoodConfigurationListing vertices frees profiles).nodup, (layerGoodConfigurationListing vertices frees profiles).complete⟩
theorem publication_finite_layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : Nonempty (FiniteListing (LayerPlacedNode plan)) := by exact ⟨layerPlacedNodeListing cones frees plan⟩
theorem publication_complete_layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : (layerPlacedNodeListing cones frees plan).elements.Nodup ∧ ∀ a, a ∈ (layerPlacedNodeListing cones frees plan).elements := by exact ⟨(layerPlacedNodeListing cones frees plan).nodup, (layerPlacedNodeListing cones frees plan).complete⟩
theorem publication_finite_layerGoodPrefixGraphListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : Nonempty (FiniteListing ({graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val})) := by exact ⟨layerGoodPrefixGraphListing cones frees plan⟩
theorem publication_complete_layerGoodPrefixGraphListing (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F) : (layerGoodPrefixGraphListing cones frees plan).elements.Nodup ∧ ∀ a, a ∈ (layerGoodPrefixGraphListing cones frees plan).elements := by exact ⟨(layerGoodPrefixGraphListing cones frees plan).nodup, (layerGoodPrefixGraphListing cones frees plan).complete⟩
theorem publication_layer_optional_forward (profiles : Index → LayerIncomingProfile C F) (config : LayerIncomingConfiguration profiles) :
    ((layerIncomingOptionalEdgeLabels profiles).forward config).val.freeEdges = (fun f i => (config i).val.freeSources f) ∧
    ((layerIncomingOptionalEdgeLabels profiles).forward config).val.direct = (fun i => (config i).val.direct) := by exact ⟨rfl,rfl⟩
theorem publication_layer_optional_backward (profiles : Index → LayerIncomingProfile C F) (data : LayerEligibleOptionalEdges profiles) (i : Index) :
    ((layerIncomingOptionalEdgeLabels profiles).backward data i).val.direct = data.val.direct i ∧
    ((layerIncomingOptionalEdgeLabels profiles).backward data i).val.freeSources = (fun f => data.val.freeEdges f i) := by exact ⟨rfl,rfl⟩
theorem publication_layer_prefix_profile (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) :
    layerPrefixProfile plan target = LayerIncomingProfile.mk
      (layerPrefixForced plan target)
      (fun c => 0 < plan.position (.inl c) ∧ plan.position (.inl c)+1 = plan.position target.val)
      (fun f => 0 < plan.position (.inr f) ∧ plan.position (.inr f)+1 = plan.position target.val)
      (fun f => 0 < plan.position (.inr f) ∧ plan.position (.inr f) < plan.position target.val ∧ plan.ret ≠ some f)
      (decide (plan.position target.val = 1)) := by rfl
theorem publication_prefix_forced_cone (plan : LayerPrefixPlan C F) (c a : C) (active : 0 < plan.position (.inl c)) :
    layerPrefixForced plan ⟨.inl c,active⟩ a ↔ plan.focus a = some c := by rfl
theorem publication_prefix_forced_free (plan : LayerPrefixPlan C F) (f : F) (a : C) (active : 0 < plan.position (.inr f)) :
    layerPrefixForced plan ⟨.inr f,active⟩ a ↔ False := by rfl
theorem publication_prefix_graph_no_root (plan : LayerPrefixPlan C F) (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (source : Option (LayerPlacedNode plan)) :
    layerPrefixGraphFromOptional plan data source none ↔ False := by rfl
theorem publication_prefix_graph_root (plan : LayerPrefixPlan C F) (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (target : LayerPlacedNode plan) :
    layerPrefixGraphFromOptional plan data none (some target) ↔ data.val.direct target = true := by rfl
theorem publication_prefix_graph_cone (plan : LayerPrefixPlan C F) (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (c : C) (active : 0 < plan.position (.inl c)) (target : LayerPlacedNode plan) :
    layerPrefixGraphFromOptional plan data (some ⟨.inl c,active⟩) (some target) ↔ layerPrefixForced plan target c := by rfl
theorem publication_prefix_graph_free (plan : LayerPrefixPlan C F) (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (f : F) (active : 0 < plan.position (.inr f)) (target : LayerPlacedNode plan) :
    layerPrefixGraphFromOptional plan data (some ⟨.inr f,active⟩) (some target) ↔ data.val.freeEdges f target := by rfl
theorem publication_prefix_graph_spec (plan : LayerPrefixPlan C F) (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) :
    LayerPrefixGraphSpec plan E ↔
      (∀ source, ¬ E source none) ∧
      (∀ c (active : 0 < plan.position (.inl c)) target, E (some ⟨.inl c,active⟩) (some target) ↔ layerPrefixForced plan target c) ∧
      (∀ f (active : 0 < plan.position (.inr f)) target, E (some ⟨.inr f,active⟩) (some target) → (layerPrefixProfile plan target).eligibleFrees f) := by
  constructor
  · rintro ⟨noRoot,edges⟩
    exact ⟨noRoot, fun c active target => edges ⟨.inl c,active⟩ target,
      fun f active target => edges ⟨.inr f,active⟩ target⟩
  · rintro ⟨noRoot,cones,frees⟩
    refine ⟨noRoot,?_⟩
    rintro ⟨source,active⟩ target
    cases source with
    | inl c => exact cones c active target
    | inr f => exact frees f active target
end PublicationLayerSieve

section PublicationOrbitStructure
variable {W : Type w}
def publicationIterate (f : V → V) : Nat → V → V
  | 0, x => x
  | n+1, x => f (publicationIterate f n x)
def publicationCanonicalRegionOwners (E : V → V → Prop) (root : V) (owner : V → V) : Prop :=
  owner root = root ∧
  (∀ v, componentOf E (owner v) = componentOf E v) ∧
  (∀ a b, owner a = owner b ↔ SameSCC E a b) ∧
  ∀ a b, E a b → componentOf E a ≠ componentOf E b → b = owner b

theorem publication_native_graph_iteration {E : V → V → Prop} (iso : GraphIso E E) (n : Nat) (v : V) :
    (iso.power n).forward v = publicationIterate iso.forward n v := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg iso.forward ih
theorem publication_region_orbit_structure {root : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible root)) :
    ∃ owner : V → V, publicationCanonicalRegionOwners graph.val root owner ∧
      ∀ iso : GraphIso graph.val graph.val, iso.forward root = root →
        (∀ v, iso.forward (owner v) = owner (iso.forward v)) ∧
        ∃ action : GraphIso (Condensation graph.val) (Condensation graph.val),
          (∀ v, action.forward (componentOf graph.val v) = componentOf graph.val (iso.forward v)) ∧
          (∀ a b, componentOf graph.val a ≠ componentOf graph.val b →
            SamePermutationOrbit action.labels (componentOf graph.val a) (componentOf graph.val b) → ¬ graph.val a b) ∧
          (Acyclic (PermutationOrbitRelation (Condensation graph.val) action.labels) ↔ Acyclic (Condensation graph.val)) ∧
          (∀ region, Reach (PermutationOrbitRelation (Condensation graph.val) action.labels)
            (permutationOrbitOf action.labels (componentOf graph.val root)) (permutationOrbitOf action.labels region) ↔
              Reach (Condensation graph.val) (componentOf graph.val root) region) ∧
          ∀ n t, SameSCC graph.val t (publicationIterate iso.forward n t) →
            (∀ x, SameSCC graph.val t x → SameSCC graph.val t (publicationIterate iso.forward n x)) ∧
            (∀ x y, SameSCC graph.val t x → SameSCC graph.val t y →
              (graph.val x y ↔ graph.val (publicationIterate iso.forward n x) (publicationIterate iso.forward n y))) ∧
            (∀ y, SameSCC graph.val t y → ∃ x, SameSCC graph.val t x ∧ publicationIterate iso.forward n x = y) ∧
            publicationIterate iso.forward n (owner t) = owner t := by
  let owner := (rootedGraphHeaderPartition vertices graph).owner
  refine ⟨owner, ?_, ?_⟩
  · refine ⟨(rootedGraphHeaderPartition vertices graph).root,
      rooted_graph_header_owner_component vertices graph,
      rooted_graph_header_partition_scc_iff vertices graph, ?_⟩
    intro a b edge different
    exact (rooted_graph_canonical_assembly vertices graph).entry a b edge different
  · intro iso fixed
    refine ⟨rooted_graph_header_automorphism vertices graph iso fixed,
      iso.condensation, (fun _ => rfl),
      (fun _ _ different same => region_orbit_no_cross_edge vertices iso different same),
      condensation_orbit_acyclic_iff vertices iso,
      condensation_orbit_reachable_iff iso fixed, ?_⟩
    intro n t returns
    have returned : SameSCC graph.val t ((iso.power n).forward t) := by
      rw [publication_native_graph_iteration]
      exact returns
    let rho := sccReturnAutomorphism (iso.power n) returned
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x member
      have inside := (rho.forward ⟨x, member⟩).property
      change SameSCC graph.val t ((iso.power n).forward x) at inside
      rw [publication_native_graph_iteration] at inside
      exact inside
    · intro x y first second
      have edges := rho.edge_iff ⟨x,first⟩ ⟨y,second⟩
      change (graph.val x y ↔ graph.val ((iso.power n).forward x) ((iso.power n).forward y)) at edges
      simpa only [publication_native_graph_iteration] using edges
    · intro y member
      let before := rho.backward ⟨y,member⟩
      refine ⟨before.val, before.property, ?_⟩
      have inverse := congrArg Subtype.val (rho.right_inverse ⟨y,member⟩)
      change (iso.power n).forward before.val = y at inverse
      simpa only [publication_native_graph_iteration] using inverse
    · have header := assembly_return_header_fixed vertices
        (rooted_graph_canonical_assembly vertices graph) (iso.power n)
        (automorphism_power_root_fixed iso fixed n) returned
      change (iso.power n).forward (owner t) = owner t at header
      simpa only [publication_native_graph_iteration] using header
theorem publication_permutation_orbit_relation (permutation : LabelIso V V) (a b : V) :
    (permutationOrbitSetoid permutation).r a b ↔ SamePermutationOrbit permutation a b := by rfl
theorem publication_iteration_zero (f : V → V) (x : V) : publicationIterate f 0 x = x := by rfl
theorem publication_iteration_succ (f : V → V) (n : Nat) (x : V) : publicationIterate f (n+1) x = f (publicationIterate f n x) := by rfl
end PublicationOrbitStructure
section PublicationOrbitCounts
variable {W : Type w} {I : Type u}
theorem publication_label_power_zero (permutation : LabelIso V V) (v : V) : (permutation.power 0).forward v = v := by rfl
theorem publication_label_power_succ (permutation : LabelIso V V) (n : Nat) (v : V) :
    (permutation.power (n+1)).forward v = permutation.forward ((permutation.power n).forward v) := by rfl
theorem publication_atlas_forward (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (v : CyclicAtlasVertex sizes) :
    (cyclicAtlasPermutation sizes positive).forward v = ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩ := by rfl
theorem publication_pointed_transport (labels : LabelIso V W) (target : FiniteListing W) (region : PointedRegion V) :
    (transportPointedRegion labels target region).fst = labels.forward region.fst ∧
    (∀ a b, (transportPointedRegion labels target region).snd.val a b ↔ region.snd.val (labels.backward a) (labels.backward b)) := by exact ⟨rfl,fun _ _ => Iff.rfl⟩
theorem publication_assigned_step {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length+1)) (v : OrbitAssignedRegion assignment k) :
    ((orbitAssignedStep assignment k).forward v).val = permutation.forward v.val := by rfl
theorem publication_finite_orbitAssignedRegionListing (vertices : FiniteListing V) {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length+1)) : Nonempty (FiniteListing (OrbitAssignedRegion assignment k)) := by exact ⟨orbitAssignedRegionListing vertices assignment k⟩
theorem publication_complete_orbitAssignedRegionListing (vertices : FiniteListing V) {permutation : LabelIso V V} {length : Nat} {anchor : V} (assignment : OrbitRegionAssignment permutation length anchor) (k : Fin (length+1)) : (orbitAssignedRegionListing vertices assignment k).elements.Nodup ∧ ∀ a, a ∈ (orbitAssignedRegionListing vertices assignment k).elements := by exact ⟨(orbitAssignedRegionListing vertices assignment k).nodup, (orbitAssignedRegionListing vertices assignment k).complete⟩
theorem publication_partition_assignment {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (v : V) :
    partition.val.r ((permutation.power ((singleOrbitPartitionAssignment partition).val v).val).forward anchor) v := by exact single_orbit_partition_position_member partition v
theorem publication_orbit_configuration_type (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    UnlabeledOrbitRegionConfiguration vertices permutation length anchor =
      Sigma (fun partition : SingleOrbitPartition permutation length anchor =>
        EquivariantOrbitRegionFamily vertices (singleOrbitPartitionAssignment partition)) := by rfl
theorem publication_finite_equivariantStrongRootedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V) : Nonempty (FiniteListing (EquivariantStrongRootedGraph permutation h)) := by exact ⟨equivariantStrongRootedGraphListing vertices permutation h⟩
theorem publication_complete_equivariantStrongRootedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V) : (equivariantStrongRootedGraphListing vertices permutation h).elements.Nodup ∧ ∀ a, a ∈ (equivariantStrongRootedGraphListing vertices permutation h).elements := by exact ⟨(equivariantStrongRootedGraphListing vertices permutation h).nodup, (equivariantStrongRootedGraphListing vertices permutation h).complete⟩
theorem publication_finite_pointedEquivariantRegionListing (vertices : FiniteListing V) (permutation : LabelIso V V) : Nonempty (FiniteListing (PointedEquivariantRegion permutation)) := by exact ⟨pointedEquivariantRegionListing vertices permutation⟩
theorem publication_complete_pointedEquivariantRegionListing (vertices : FiniteListing V) (permutation : LabelIso V V) : (pointedEquivariantRegionListing vertices permutation).elements.Nodup ∧ ∀ a, a ∈ (pointedEquivariantRegionListing vertices permutation).elements := by exact ⟨(pointedEquivariantRegionListing vertices permutation).nodup, (pointedEquivariantRegionListing vertices permutation).complete⟩
theorem publication_finite_returnCycleVertexListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : Nonempty (FiniteListing (ReturnCycleVertex sizes)) := by exact ⟨returnCycleVertexListing sizes⟩
theorem publication_complete_returnCycleVertexListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : (returnCycleVertexListing sizes).elements.Nodup ∧ ∀ a, a ∈ (returnCycleVertexListing sizes).elements := by exact ⟨(returnCycleVertexListing sizes).nodup, (returnCycleVertexListing sizes).complete⟩
theorem publication_finite_returnFixedCycleListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : Nonempty (FiniteListing (ReturnFixedCycle sizes)) := by exact ⟨returnFixedCycleListing sizes⟩
theorem publication_complete_returnFixedCycleListing {slots : Nat} (sizes : Fin (slots+1) → Nat) : (returnFixedCycleListing sizes).elements.Nodup ∧ ∀ a, a ∈ (returnFixedCycleListing sizes).elements := by exact ⟨(returnFixedCycleListing sizes).nodup, (returnFixedCycleListing sizes).complete⟩
theorem publication_finite_singleOrbitPartitionListing {slots : Nat} (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : Nonempty (FiniteListing (SingleOrbitPartition permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))) := by exact ⟨singleOrbitPartitionListing permutation length sizes atlas⟩
theorem publication_complete_singleOrbitPartitionListing {slots : Nat} (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : (singleOrbitPartitionListing permutation length sizes atlas).elements.Nodup ∧ ∀ a, a ∈ (singleOrbitPartitionListing permutation length sizes atlas).elements := by exact ⟨(singleOrbitPartitionListing permutation length sizes atlas).nodup, (singleOrbitPartitionListing permutation length sizes atlas).complete⟩
theorem publication_finite_unlabeledOrbitRegionConfigurationListing {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : Nonempty (FiniteListing (UnlabeledOrbitRegionConfiguration vertices permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))) := by exact ⟨unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩
theorem publication_complete_unlabeledOrbitRegionConfigurationListing {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) : (unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas).elements.Nodup ∧ ∀ a, a ∈ (unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas).elements := by exact ⟨(unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas).nodup, (unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas).complete⟩
theorem publication_orbit_region_no_fixed_header {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots+1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (noSingleton : ∀ i, sizes i ≠ 0) :
    finiteCardinality ⟨unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩ = 0 := by
  rw [unlabeled_orbit_region_configuration_count]
  have empty := pointed_equivariant_region_no_fixed_points (returnCycleVertexListing sizes) (returnCyclePermutation sizes)
    (fun v same => noSingleton v.fst ((return_cycle_fixed_iff sizes v).mp same))
  rw [empty, Nat.mul_zero]
theorem publication_exact_period (permutation : LabelIso V V) (v : V) (period : Nat) :
    ExactPermutationPeriod permutation v period ↔
      0 < period ∧ (permutation.power period).forward v = v ∧
        ∀ n, 0 < n → n < period → (permutation.power n).forward v ≠ v := by rfl
theorem publication_return_cycle_permutation {slots : Nat} (sizes : Fin (slots+1) → Nat) :
    returnCyclePermutation sizes = cyclicAtlasPermutation (fun i => sizes i+1) (fun i => Nat.zero_lt_succ (sizes i)) := by rfl
theorem publication_assigned_return {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (v : OrbitAssignedRegion assignment 0) :
    ((orbitAssignedReturn assignment).forward v).val = (permutation.power (length+1)).forward v.val := by rfl
theorem publication_orbit_return_cycle_profiles {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (vertices : FiniteListing V) (assignment : OrbitRegionAssignment permutation length anchor)
    {sizes : I → Nat} {positive : ∀ i, 0 < sizes i} (indices : FiniteListing I)
    (atlas : PermutationCycleAtlas (orbitAssignedReturn assignment) sizes positive) :
    ∃ labels : LabelIso (PermutationOrbit permutation) I,
      (∀ v : OrbitAssignedRegion assignment 0,
        labels.forward (permutationOrbitOf permutation v.val) = (atlas.labels.forward v).fst ∧
        ExactPermutationPeriod permutation v.val ((length+1)*sizes (labels.forward (permutationOrbitOf permutation v.val)))) ∧
      publicationCard (PermutationOrbit permutation) = indices.elements.length := by
  refine ⟨orbitReturnCycleIndexLabels assignment atlas, ?_, ?_⟩
  · intro v
    exact ⟨orbit_return_cycle_index_on_region assignment atlas v, orbit_return_cycle_exact_lengths assignment atlas v⟩
  · change publicationCard (Quotient (permutationOrbitSetoid permutation)) = indices.elements.length
    rw [publication_card_from_listing (quotientListing vertices (permutationOrbitSetoid permutation))]
    exact orbit_return_cycle_count vertices assignment indices atlas
end PublicationOrbitCounts

section PublicationVallCycleIndex
variable {I : Type u}
open Classical
theorem publication_finite_orbitVertexFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : Nonempty (FiniteListing (OrbitVertexFiber permutation orbit)) := by exact ⟨orbitVertexFiberListing vertices permutation orbit⟩
theorem publication_complete_orbitVertexFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : (orbitVertexFiberListing vertices permutation orbit).elements.Nodup ∧ ∀ a, a ∈ (orbitVertexFiberListing vertices permutation orbit).elements := by exact ⟨(orbitVertexFiberListing vertices permutation orbit).nodup,(orbitVertexFiberListing vertices permutation orbit).complete⟩
theorem publication_finite_permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) : Nonempty (FiniteListing (PermutationOrbit permutation)) := by exact ⟨permutationOrbitListing vertices permutation⟩
theorem publication_complete_permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) : (permutationOrbitListing vertices permutation).elements.Nodup ∧ ∀ a, a ∈ (permutationOrbitListing vertices permutation).elements := by exact ⟨(permutationOrbitListing vertices permutation).nodup,(permutationOrbitListing vertices permutation).complete⟩
theorem publication_finite_rootSubsetGraphListing (vertices : FiniteListing V) (selected : V → Prop) : Nonempty (FiniteListing (RootSubsetGraph V selected)) := by exact ⟨rootSubsetGraphListing vertices selected⟩
theorem publication_complete_rootSubsetGraphListing (vertices : FiniteListing V) (selected : V → Prop) : (rootSubsetGraphListing vertices selected).elements.Nodup ∧ ∀ a, a ∈ (rootSubsetGraphListing vertices selected).elements := by exact ⟨(rootSubsetGraphListing vertices selected).nodup,(rootSubsetGraphListing vertices selected).complete⟩
theorem publication_finite_numericCycleProfileVertexListing (profile : NumericCycleProfile) : Nonempty (FiniteListing (NumericCycleProfileVertex profile)) := by exact ⟨numericCycleProfileVertexListing profile⟩
theorem publication_complete_numericCycleProfileVertexListing (profile : NumericCycleProfile) : (numericCycleProfileVertexListing profile).elements.Nodup ∧ ∀ a, a ∈ (numericCycleProfileVertexListing profile).elements := by exact ⟨(numericCycleProfileVertexListing profile).nodup,(numericCycleProfileVertexListing profile).complete⟩
theorem publication_finite_oeisArithmeticCyclePartitionListing (n : Nat) : Nonempty (FiniteListing (CyclePartition n)) := by exact ⟨oeisArithmeticCyclePartitionListing n⟩
theorem publication_complete_oeisArithmeticCyclePartitionListing (n : Nat) : (oeisArithmeticCyclePartitionListing n).elements.Nodup ∧ ∀ a, a ∈ (oeisArithmeticCyclePartitionListing n).elements := by exact ⟨(oeisArithmeticCyclePartitionListing n).nodup,(oeisArithmeticCyclePartitionListing n).complete⟩
theorem publication_cycle_value_PermutationOrbitInventory (vertices : FiniteListing V) (permutation : LabelIso V V) : PermutationOrbitInventory vertices permutation = (
fun length => ((permutationOrbitListing vertices permutation).elements.map
    (fun orbit => if PermutationOrbitLength vertices permutation orbit = length then 1 else 0)).sum
) := by rfl
theorem publication_cycle_value_electionNumericAllValidStrongCount (profile : NumericCycleProfile) : electionNumericAllValidStrongCount profile = (
actualAllValidStrongFixedNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
) := by rfl
theorem publication_cycle_value_electionNumericRootedAllValidFixedNumber (profile : NumericCycleProfile) : electionNumericRootedAllValidFixedNumber profile = (
electionRootedAllValidFixedNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
) := by rfl
theorem publication_cycle_value_electionOriginalRootedCycleCoefficient (profile : NumericCycleProfile) : electionOriginalRootedCycleCoefficient profile = (
mkRat (electionNumericRootedAllValidFixedNumber profile : Int) (numericCycleCentralizerFactor profile)
) := by rfl
theorem publication_cycle_value_electionOriginalUnrootedCycleCoefficient (profile : NumericCycleProfile) : electionOriginalUnrootedCycleCoefficient profile = (
mkRat (electionNumericAllValidStrongCount profile : Int) (numericCycleCentralizerFactor profile)
) := by rfl
theorem publication_cycle_value_electionRootedAllValidFixedNumber (vertices : FiniteListing V) (permutation : LabelIso V V) : electionRootedAllValidFixedNumber vertices permutation = (
actualAllValidStrongFixedNumber (optionListing vertices) (protectedOptionLabels permutation)
) := by rfl
theorem publication_cycle_value_numericCycleProfilePermutation (profile : NumericCycleProfile) : numericCycleProfilePermutation profile = (
cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
) := by rfl
theorem publication_cycle_electionRationalCycleExp0State_zero (bound : Nat) (content : ElectionRationalCycleTable) : electionRationalCycleExp0State bound content 0 = ((electionRationalCycleOne,electionRationalCycleOne)) := by rfl
theorem publication_cycle_electionRationalCycleExp0State_succ (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) : electionRationalCycleExp0State bound content (steps+1) = (electionRationalCycleExp0Step bound content (electionRationalCycleExp0State bound content steps) steps) := by rfl
theorem publication_cycle_electionRationalCycleTreeIteration_zero (bound : Nat) : electionRationalCycleTreeIteration bound 0 = ([]) := by rfl
theorem publication_cycle_electionRationalCycleTreeIteration_succ (bound : Nat) (steps : Nat) : electionRationalCycleTreeIteration bound (steps+1) = (electionRationalCycleTreeStep bound (electionRationalCycleTreeIteration bound steps)) := by rfl
theorem publication_cycle_electionRationalCycleMarkedIteration_zero (bound : Nat) : electionRationalCycleMarkedIteration bound 0 = ([]) := by rfl
theorem publication_cycle_electionRationalCycleMarkedIteration_succ (bound : Nat) (steps : Nat) : electionRationalCycleMarkedIteration bound (steps+1) = (electionRationalCycleMarkedStep bound (electionRationalCycleMarkedIteration bound steps)) := by rfl
theorem publication_cycle_electionRationalCycleMsetExponentState_zero (bound : Nat) (content : ElectionRationalCycleTable) : electionRationalCycleMsetExponentState bound content 0 = ([]) := by rfl
theorem publication_cycle_electionRationalCycleMsetExponentState_succ (bound : Nat) (content : ElectionRationalCycleTable) (steps : Nat) : electionRationalCycleMsetExponentState bound content (steps+1) = (electionRationalCycleAdd bound
      [electionRationalCycleMsetExponentState bound content steps,
       electionRationalCycleScale bound (electionRationalCycleAdams bound content (steps+1)) (mkRat 1 (steps+1))]) := by rfl
theorem publication_cycle_electionRationalCycleSeseIteration_zero (bound : Nat) : electionRationalCycleSeseIteration bound 0 = ([]) := by rfl
theorem publication_cycle_electionRationalCycleSeseIteration_succ (bound : Nat) (steps : Nat) : electionRationalCycleSeseIteration bound (steps+1) = (electionRationalCycleSeseStep bound (electionRationalCycleSeseIteration bound steps)) := by rfl
end PublicationVallCycleIndex

section PublicationEquivariantSystem
universe p z v q c d
open Classical
section
variable {V : Type u} {A : Type w}
theorem publication_finite_equivariantAcyclicInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantAcyclicInventoryConfiguration vertices permutation inventory))) := by exact ⟨equivariantAcyclicInventoryConfigurationListing vertices permutation inventory⟩
theorem publication_complete_equivariantAcyclicInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : (equivariantAcyclicInventoryConfigurationListing vertices permutation inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantAcyclicInventoryConfigurationListing vertices permutation inventory).elements := by exact ⟨(equivariantAcyclicInventoryConfigurationListing vertices permutation inventory).nodup,(equivariantAcyclicInventoryConfigurationListing vertices permutation inventory).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_equivariantDecoratedInventoryListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantDecoratedInventory vertices permutation inventory))) := by exact ⟨equivariantDecoratedInventoryListing vertices permutation inventory⟩
theorem publication_complete_equivariantDecoratedInventoryListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : (equivariantDecoratedInventoryListing vertices permutation inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantDecoratedInventoryListing vertices permutation inventory).elements := by exact ⟨(equivariantDecoratedInventoryListing vertices permutation inventory).nodup,(equivariantDecoratedInventoryListing vertices permutation inventory).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_equivariantFixedMarkedSinkInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantFixedMarkedSinkInventoryConfiguration vertices permutation selected inventory))) := by exact ⟨equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory⟩
theorem publication_complete_equivariantFixedMarkedSinkInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : (equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).elements := by exact ⟨(equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).nodup,(equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_equivariantPartitionBlockOrbitListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nonempty (FiniteListing ((PermutationOrbit (equivariantPartitionBlockPermutation partition)))) := by exact ⟨equivariantPartitionBlockOrbitListing vertices partition⟩
theorem publication_complete_equivariantPartitionBlockOrbitListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : (equivariantPartitionBlockOrbitListing vertices partition).elements.Nodup ∧ ∀ a, a ∈ (equivariantPartitionBlockOrbitListing vertices partition).elements := by exact ⟨(equivariantPartitionBlockOrbitListing vertices partition).nodup,(equivariantPartitionBlockOrbitListing vertices partition).complete⟩
end
section

theorem publication_finite_numericMarkedProfileVertexListing (unmarked marked : NumericCycleProfile) : Nonempty (FiniteListing ((NumericMarkedProfileVertex unmarked marked))) := by exact ⟨numericMarkedProfileVertexListing unmarked marked⟩
theorem publication_complete_numericMarkedProfileVertexListing (unmarked marked : NumericCycleProfile) : (numericMarkedProfileVertexListing unmarked marked).elements.Nodup ∧ ∀ a, a ∈ (numericMarkedProfileVertexListing unmarked marked).elements := by exact ⟨(numericMarkedProfileVertexListing unmarked marked).nodup,(numericMarkedProfileVertexListing unmarked marked).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_equivariantSignedMarkedInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantSignedMarkedInventoryConfiguration vertices permutation selected headers inventory))) := by exact ⟨equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory⟩
theorem publication_complete_equivariantSignedMarkedInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) : (equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).elements := by exact ⟨(equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).nodup,(equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).complete⟩
end
section
variable {V : Type u} {P : Type p}
theorem publication_finite_equivariantSaturatedReachableMarkedPoolGraphListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) : Nonempty (FiniteListing ((EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation))) := by exact ⟨equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices partition⟩
theorem publication_complete_equivariantSaturatedReachableMarkedPoolGraphListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) : (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices partition).elements.Nodup ∧ ∀ a, a ∈ (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices partition).elements := by exact ⟨(equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices partition).nodup,(equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices partition).complete⟩
end
section
variable {V : Type u} {P : Type p}
theorem publication_finite_equivariantReachableInventoryConfigurationListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantReachableInventoryConfiguration vertices permutation poolPermutation inventory))) := by exact ⟨equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory⟩
theorem publication_complete_equivariantReachableInventoryConfigurationListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : (equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory).elements := by exact ⟨(equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory).nodup,(equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory).complete⟩
end
section
variable {V : Type}
theorem publication_finite_numericInventorySupportListing (profile : NumericCycleProfile) : Nonempty (FiniteListing ((NumericInventorySupport profile))) := by exact ⟨numericInventorySupportListing profile⟩
theorem publication_complete_numericInventorySupportListing (profile : NumericCycleProfile) : (numericInventorySupportListing profile).elements.Nodup ∧ ∀ a, a ∈ (numericInventorySupportListing profile).elements := by exact ⟨(numericInventorySupportListing profile).nodup,(numericInventorySupportListing profile).complete⟩
end
section
variable {V : Type}
theorem publication_finite_numericMarkedSaturatedInventorySupportListing (unmarked marked : NumericCycleProfile) : Nonempty (FiniteListing ((NumericMarkedSaturatedInventorySupport unmarked marked))) := by exact ⟨numericMarkedSaturatedInventorySupportListing unmarked marked⟩
theorem publication_complete_numericMarkedSaturatedInventorySupportListing (unmarked marked : NumericCycleProfile) : (numericMarkedSaturatedInventorySupportListing unmarked marked).elements.Nodup ∧ ∀ a, a ∈ (numericMarkedSaturatedInventorySupportListing unmarked marked).elements := by exact ⟨(numericMarkedSaturatedInventorySupportListing unmarked marked).nodup,(numericMarkedSaturatedInventorySupportListing unmarked marked).complete⟩
end
theorem publication_anchor_selection_value (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) (index : Fin (profile.bound+1)) :
    (numericCycleAnchorSelection profile length present index).val = (if length = index.val then 1 else 0) := by
  classical
  unfold numericCycleAnchorSelection
  split <;> rfl
section
variable {A : Type u} {B : Type w} {V : Type u}
theorem publication_equivariant_value_PartitionBlockOrbitInventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : PartitionBlockOrbitInventory vertices partition = (
PermutationOrbitInventory (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
) := by rfl
end
section
variable {V : Type u}
theorem publication_equivariant_value_EquivariantFixedMarkedSinkInventoryNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory = (
((equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).elements.map
    (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)).sum
) := by rfl
end
section
variable {V : Type u} {P : Type p}
theorem publication_equivariant_value_EquivariantMarkedReachableInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation selected inventory = (
EquivariantSignedMarkedInventoryNumber vertices permutation selected
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices) inventory
) := by rfl
end
section
variable {V : Type u}
theorem publication_equivariant_value_EquivariantSignedMarkedInventoryNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) : EquivariantSignedMarkedInventoryNumber vertices permutation selected headers headerListings inventory = (
((equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).elements.map
    (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)).sum
) := by rfl
end
section
variable {V : Type u}
theorem publication_equivariant_value_equivariantPartitionRegionStep (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (block : Quotient partition.val) : equivariantPartitionRegionStep vertices partition block = (
transportPointedRegion (equivariantPartitionFiberStep partition block)
    (partitionBlockListing vertices partition.val ((equivariantPartitionBlockPermutation partition).forward block))
) := by rfl
end
section
variable {V : Type} {X : Type u}
theorem publication_equivariant_value_numericEquivariantAcyclicTable (profile : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantAcyclicTable profile inventory = (
EquivariantAcyclicInventoryNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory
) := by rfl
end
section
variable {V : Type} {X : Type u}
theorem publication_equivariant_value_numericEquivariantBlockTable (profile : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantBlockTable profile inventory = (
EquivariantDecoratedInventoryNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory
) := by rfl
end
section
variable {V : Type}
theorem publication_equivariant_value_numericEquivariantMarkedAcyclicTable (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantMarkedAcyclicTable unmarked marked inventory = (
EquivariantFixedMarkedSinkInventoryNumber (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked) inventory
) := by rfl
end
section
variable {V : Type}
theorem publication_equivariant_value_numericEquivariantMarkedReachableTable (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantMarkedReachableTable unmarked marked inventory = (
EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation
    (numericMarkedProfileVertexListing unmarked marked) (numericMarkedProfilePermutation unmarked marked)
    (numericMarkedProfileMarks unmarked marked) inventory
) := by rfl
end
section
variable {V : Type} {X : Type u}
theorem publication_equivariant_value_numericEquivariantReachableTable (pools profile : NumericCycleProfile) (inventory : Nat → Nat) : numericEquivariantReachableTable pools profile inventory = (
EquivariantReachableInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory
) := by rfl
end
section
variable {V : Type} {X : Type u}
theorem publication_equivariant_value_numericFixedHeaderTable (profile : NumericCycleProfile) : numericFixedHeaderTable profile = (
ActualFixedHeaderRegionNumber (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
) := by rfl
end
section

theorem publication_equivariant_value_numericMarkedProfilePermutation (unmarked marked : NumericCycleProfile) : numericMarkedProfilePermutation unmarked marked = (
(numericCycleProfilePermutation marked).sum (numericCycleProfilePermutation unmarked)
) := by rfl
end
section
variable {V : Type}
theorem publication_equivariant_value_numericInventorySum (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int) : numericInventorySum profile weight = (
((numericInventorySupportListing profile).elements.map (fun inventory => weight inventory.val)).sum
) := by rfl
end
section
variable {V : Type}
theorem publication_equivariant_value_numericMarkedReachedInventoryConvolution
    (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile) (inventory : Nat → Nat) : numericMarkedReachedInventoryConvolution leftUnmarked leftMarked rightUnmarked rightMarked inventory = (
numericMarkedSaturatedInventorySum leftUnmarked leftMarked (fun leftInventory =>
    numericMarkedSaturatedInventorySum rightUnmarked rightMarked (fun rightInventory =>
      numericEquivariantMarkedReachableTable leftUnmarked leftMarked leftInventory *
        numericEquivariantMarkedAcyclicTable rightUnmarked rightMarked rightInventory *
          numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked rightMarked
            inventory leftInventory rightInventory))
) := by rfl
end
section
variable {V : Type}
theorem publication_equivariant_value_numericMarkedReturnCoreTable (unmarked marked : NumericCycleProfile) : numericMarkedReturnCoreTable unmarked marked = (
numericMarkedSaturatedInventorySum unmarked marked (numericEquivariantMarkedReachableTable unmarked marked)
) := by rfl
end
section
variable {V : Type}
theorem publication_equivariant_value_numericMarkedSaturatedInventorySum (unmarked marked : NumericCycleProfile)
    (weight : (Nat → Nat) → Int) : numericMarkedSaturatedInventorySum unmarked marked weight = (
((numericMarkedSaturatedInventorySupportListing unmarked marked).elements.map
    (fun inventory => weight inventory.val)).sum
) := by rfl
end
section
variable {V : Type}
theorem publication_equivariant_value_numericMarkedSinkInventoryConvolution (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) : numericMarkedSinkInventoryConvolution unmarked marked inventory = (
numericInventorySum marked (fun markedInventory => numericInventorySum unmarked (fun unmarkedInventory =>
    (numericEquivariantBlockTable marked markedInventory : Int) *
      (numericEquivariantAcyclicTable unmarked unmarkedInventory : Int) *
        numericMarkedSinkInventoryCoefficient unmarked marked inventory markedInventory unmarkedInventory))
) := by rfl
end
section
variable {V : Type} {P : Type p}
theorem publication_equivariant_value_numericReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : numericReachedInventoryConvolution pools selected remainder inventory = (
numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantReachableTable pools selected leftInventory : Int) *
      (numericEquivariantAcyclicTable remainder rightInventory : Int) *
      numericReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))
) := by rfl
end
section
variable {V : Type}
theorem publication_equivariant_value_numericSourceInventoryConvolution (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : numericSourceInventoryConvolution selected remainder inventory = (
numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantBlockTable selected leftInventory : Int) *
      (numericEquivariantAcyclicTable remainder rightInventory : Int) *
      numericSourceInventoryCoefficient selected remainder inventory leftInventory rightInventory))
) := by rfl
end
theorem publication_actual_profile_fields (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (actualPermutationNumericProfile vertices permutation).bound = vertices.elements.length ∧
    (actualPermutationNumericProfile vertices permutation).multiplicity = PermutationOrbitInventory vertices permutation := by exact ⟨rfl,rfl⟩
theorem publication_remove_cycle_fields (profile : NumericCycleProfile) (length : Nat) (positive : 0 < length) :
    (numericInventoryRemoveCycle profile length positive).bound = profile.bound ∧
    (numericInventoryRemoveCycle profile length positive).multiplicity = removeOrbitInventory profile.multiplicity length := by exact ⟨rfl,rfl⟩
theorem publication_remove_unit_fields (profile : NumericCycleProfile) :
    (numericCycleProfileRemoveUnit profile).bound = profile.bound ∧
    (numericCycleProfileRemoveUnit profile).multiplicity = removeOrbitInventory profile.multiplicity 1 := by exact ⟨rfl,rfl⟩
theorem publication_unit_pool_fields : unitPoolNumericProfile.bound = 1 ∧ unitPoolNumericProfile.multiplicity = singletonOrbitInventory 1 := by exact ⟨rfl,rfl⟩
theorem publication_marked_profile_left (unmarked marked : NumericCycleProfile) (v : NumericCycleProfileVertex marked) :
    (numericMarkedProfileMarks unmarked marked).val (.inl v) ↔ True := by rfl
theorem publication_marked_profile_right (unmarked marked : NumericCycleProfile) (v : NumericCycleProfileVertex unmarked) :
    (numericMarkedProfileMarks unmarked marked).val (.inr v) ↔ False := by rfl
section
variable {P : Type p}
theorem publication_saturated_reachable_pool_type {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) (poolPermutation : LabelIso P P) :
    EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation =
      EquivariantReachableMarkedPoolHeaderGraph (Quotient.mk partition.val.val)
        (equivariantPartitionBlockSelection partition.val selected partition.property).val
        permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation := by rfl
end
theorem publication_inventory_vector_zero : ArithmeticPartitionVector 0 = Unit := by rfl
theorem publication_inventory_vector_succ (n : Nat) : ArithmeticPartitionVector (n+1) = (ArithmeticPartitionVector n × Nat) := by rfl
theorem publication_numericTableRequestStage_block (profile output : NumericCycleProfile) : numericTableRequestStage (.block profile output) = (0) := by rfl
theorem publication_numericTableRequestStage_acyclic (profile output : NumericCycleProfile) : numericTableRequestStage (.acyclic profile output) = (1) := by rfl
theorem publication_numericTableRequestStage_reachable (pools profile output : NumericCycleProfile) : numericTableRequestStage (.reachable pools profile output) = (2) := by rfl
theorem publication_numericTableRequestStage_markedAcyclic (unmarked marked output : NumericCycleProfile) : numericTableRequestStage (.markedAcyclic unmarked marked output) = (3) := by rfl
theorem publication_numericTableRequestStage_markedReachable (unmarked marked output : NumericCycleProfile) : numericTableRequestStage (.markedReachable unmarked marked output) = (4) := by rfl
theorem publication_numericTableRequestStage_fixedHeader (profile : NumericCycleProfile) : numericTableRequestStage (.fixedHeader profile) = (5) := by rfl
theorem publication_numericTableRequestWeight_block (profile output : NumericCycleProfile) : numericTableRequestWeight (.block profile output) = (numericCycleProfileWeight profile) := by rfl
theorem publication_numericTableRequestWeight_acyclic (profile output : NumericCycleProfile) : numericTableRequestWeight (.acyclic profile output) = (numericCycleProfileWeight profile) := by rfl
theorem publication_numericTableRequestWeight_reachable (pools profile output : NumericCycleProfile) : numericTableRequestWeight (.reachable pools profile output) = (numericCycleProfileWeight profile) := by rfl
theorem publication_numericTableRequestWeight_markedAcyclic (unmarked marked output : NumericCycleProfile) : numericTableRequestWeight (.markedAcyclic unmarked marked output) = (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked) := by rfl
theorem publication_numericTableRequestWeight_markedReachable (unmarked marked output : NumericCycleProfile) : numericTableRequestWeight (.markedReachable unmarked marked output) = (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked) := by rfl
theorem publication_numericTableRequestWeight_fixedHeader (profile : NumericCycleProfile) : numericTableRequestWeight (.fixedHeader profile) = (numericCycleProfileWeight profile) := by rfl
theorem publication_numericTableRequestSemantic_block (profile output : NumericCycleProfile) : numericTableRequestSemantic (.block profile output) = (numericEquivariantBlockTable profile output.multiplicity) := by rfl
theorem publication_numericTableRequestSemantic_acyclic (profile output : NumericCycleProfile) : numericTableRequestSemantic (.acyclic profile output) = (numericEquivariantAcyclicTable profile output.multiplicity) := by rfl
theorem publication_numericTableRequestSemantic_reachable (pools profile output : NumericCycleProfile) : numericTableRequestSemantic (.reachable pools profile output) = (numericEquivariantReachableTable pools profile output.multiplicity) := by rfl
theorem publication_numericTableRequestSemantic_markedAcyclic (unmarked marked output : NumericCycleProfile) : numericTableRequestSemantic (.markedAcyclic unmarked marked output) = (numericEquivariantMarkedAcyclicTable unmarked marked output.multiplicity) := by rfl
theorem publication_numericTableRequestSemantic_markedReachable (unmarked marked output : NumericCycleProfile) : numericTableRequestSemantic (.markedReachable unmarked marked output) = (numericEquivariantMarkedReachableTable unmarked marked output.multiplicity) := by rfl
theorem publication_numericTableRequestSemantic_fixedHeader (profile : NumericCycleProfile) : numericTableRequestSemantic (.fixedHeader profile) = (numericFixedHeaderTable profile) := by rfl
end PublicationEquivariantSystem

section PublicationEquivariantBurnside
universe p z v q c d e f r s t
open Classical
section
variable {V : Type u}
theorem publication_finite_markedComplementListing (vertices : FiniteListing V) (marked : V → Prop) : Nonempty (FiniteListing ({vertex // ¬ marked vertex})) := by exact ⟨markedComplementListing vertices marked⟩
theorem publication_complete_markedComplementListing (vertices : FiniteListing V) (marked : V → Prop) : (markedComplementListing vertices marked).elements.Nodup ∧ ∀ a, a ∈ (markedComplementListing vertices marked).elements := by exact ⟨(markedComplementListing vertices marked).nodup,(markedComplementListing vertices marked).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_labelIsoListing (vertices : FiniteListing V) : Nonempty (FiniteListing ((LabelIso V V))) := by exact ⟨labelIsoListing vertices⟩
theorem publication_complete_labelIsoListing (vertices : FiniteListing V) : (labelIsoListing vertices).elements.Nodup ∧ ∀ a, a ∈ (labelIsoListing vertices).elements := by exact ⟨(labelIsoListing vertices).nodup,(labelIsoListing vertices).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_rootedGraphInvariantListing (vertices : FiniteListing V)
    (family : (V → V → Prop) → Prop) (labels : LabelIso V V) : Nonempty (FiniteListing ({graph : {edges // family edges} // PermutationInvariant labels graph.val})) := by exact ⟨rootedGraphInvariantListing vertices family labels⟩
theorem publication_complete_rootedGraphInvariantListing (vertices : FiniteListing V)
    (family : (V → V → Prop) → Prop) (labels : LabelIso V V) : (rootedGraphInvariantListing vertices family labels).elements.Nodup ∧ ∀ a, a ∈ (rootedGraphInvariantListing vertices family labels).elements := by exact ⟨(rootedGraphInvariantListing vertices family labels).nodup,(rootedGraphInvariantListing vertices family labels).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_rootFixingCyclePartitionListing (vertices : FiniteListing V) (root : V) : Nonempty (FiniteListing ((CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length))) := by exact ⟨rootFixingCyclePartitionListing vertices root⟩
theorem publication_complete_rootFixingCyclePartitionListing (vertices : FiniteListing V) (root : V) : (rootFixingCyclePartitionListing vertices root).elements.Nodup ∧ ∀ a, a ∈ (rootFixingCyclePartitionListing vertices root).elements := by exact ⟨(rootFixingCyclePartitionListing vertices root).nodup,(rootFixingCyclePartitionListing vertices root).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_rootedGraphFamilyOrbitListing (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) : Nonempty (FiniteListing ((Quotient (rootedFamilySetoid root family)))) := by exact ⟨rootedGraphFamilyOrbitListing vertices root family⟩
theorem publication_complete_rootedGraphFamilyOrbitListing (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) : (rootedGraphFamilyOrbitListing vertices root family).elements.Nodup ∧ ∀ a, a ∈ (rootedGraphFamilyOrbitListing vertices root family).elements := by exact ⟨(rootedGraphFamilyOrbitListing vertices root family).nodup,(rootedGraphFamilyOrbitListing vertices root family).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_rootExitFixingCyclePartitionListing (vertices : FiniteListing V) (root exit : V) : Nonempty (FiniteListing ((CyclePartition
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length))) := by exact ⟨rootExitFixingCyclePartitionListing vertices root exit⟩
theorem publication_complete_rootExitFixingCyclePartitionListing (vertices : FiniteListing V) (root exit : V) : (rootExitFixingCyclePartitionListing vertices root exit).elements.Nodup ∧ ∀ a, a ∈ (rootExitFixingCyclePartitionListing vertices root exit).elements := by exact ⟨(rootExitFixingCyclePartitionListing vertices root exit).nodup,(rootExitFixingCyclePartitionListing vertices root exit).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_rootExitGraphFamilyOrbitListing (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) : Nonempty (FiniteListing ((Quotient (rootExitFamilySetoid root exit family)))) := by exact ⟨rootExitGraphFamilyOrbitListing vertices root exit family⟩
theorem publication_complete_rootExitGraphFamilyOrbitListing (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) : (rootExitGraphFamilyOrbitListing vertices root exit family).elements.Nodup ∧ ∀ a, a ∈ (rootExitGraphFamilyOrbitListing vertices root exit family).elements := by exact ⟨(rootExitGraphFamilyOrbitListing vertices root exit family).nodup,(rootExitGraphFamilyOrbitListing vertices root exit family).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_rootFixingLabelIsoListing (vertices : FiniteListing V) (root : V) : Nonempty (FiniteListing ((RootFixingLabelIso root))) := by exact ⟨rootFixingLabelIsoListing vertices root⟩
theorem publication_complete_rootFixingLabelIsoListing (vertices : FiniteListing V) (root : V) : (rootFixingLabelIsoListing vertices root).elements.Nodup ∧ ∀ a, a ∈ (rootFixingLabelIsoListing vertices root).elements := by exact ⟨(rootFixingLabelIsoListing vertices root).nodup,(rootFixingLabelIsoListing vertices root).complete⟩
end
section
variable {V : Type u} {W : Type w}
theorem publication_finite_graphFamilyPlainOrbitListing (vertices : FiniteListing V)
    (family : (V → V → Prop) → Prop) : Nonempty (FiniteListing ((Quotient (graphFamilyPlainSetoid family)))) := by exact ⟨graphFamilyPlainOrbitListing vertices family⟩
theorem publication_complete_graphFamilyPlainOrbitListing (vertices : FiniteListing V)
    (family : (V → V → Prop) → Prop) : (graphFamilyPlainOrbitListing vertices family).elements.Nodup ∧ ∀ a, a ∈ (graphFamilyPlainOrbitListing vertices family).elements := by exact ⟨(graphFamilyPlainOrbitListing vertices family).nodup,(graphFamilyPlainOrbitListing vertices family).complete⟩
end
section
variable {V : Type u}
theorem publication_finite_rootExitFixingLabelIsoListing (vertices : FiniteListing V) (root exit : V) : Nonempty (FiniteListing ((RootExitFixingLabelIso root exit))) := by exact ⟨rootExitFixingLabelIsoListing vertices root exit⟩
theorem publication_complete_rootExitFixingLabelIsoListing (vertices : FiniteListing V) (root exit : V) : (rootExitFixingLabelIsoListing vertices root exit).elements.Nodup ∧ ∀ a, a ∈ (rootExitFixingLabelIsoListing vertices root exit).elements := by exact ⟨(rootExitFixingLabelIsoListing vertices root exit).nodup,(rootExitFixingLabelIsoListing vertices root exit).complete⟩
end
section

theorem publication_finite_numericCycleSelectionVectorListing (profile : NumericCycleProfile) : Nonempty (FiniteListing ((NumericCycleSelectionVector profile))) := by exact ⟨numericCycleSelectionVectorListing profile⟩
theorem publication_complete_numericCycleSelectionVectorListing (profile : NumericCycleProfile) : (numericCycleSelectionVectorListing profile).elements.Nodup ∧ ∀ a, a ∈ (numericCycleSelectionVectorListing profile).elements := by exact ⟨(numericCycleSelectionVectorListing profile).nodup,(numericCycleSelectionVectorListing profile).complete⟩
end
section
variable {V : Type u} {P : Type p}
theorem publication_finite_equivariantCoReachSinkInventoryConfigurationListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (poolPermutation : LabelIso P P)
    (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantCoReachSinkInventoryConfiguration vertices permutation poolPermutation inventory))) := by exact ⟨equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory⟩
theorem publication_complete_equivariantCoReachSinkInventoryConfigurationListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (poolPermutation : LabelIso P P)
    (inventory : Nat → Nat) : (equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory).elements := by exact ⟨(equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory).nodup,(equivariantCoReachSinkInventoryConfigurationListing pools vertices permutation poolPermutation inventory).complete⟩
end
section
variable {V : Type u} {P : Type p}
theorem publication_finite_equivariantCoReachPointedInventoryConfigurationListing (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) : Nonempty (FiniteListing ((EquivariantCoReachPointedInventoryConfiguration vertices permutation pool exit inventory))) := by exact ⟨equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory⟩
theorem publication_complete_equivariantCoReachPointedInventoryConfigurationListing (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) : (equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory).elements.Nodup ∧ ∀ a, a ∈ (equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory).elements := by exact ⟨(equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory).nodup,(equivariantCoReachPointedInventoryConfigurationListing pools pool vertices permutation exit inventory).complete⟩
end
section
variable {V : Type u}
theorem publication_burnside_value_actualCyclePartition (vertices : FiniteListing V) (permutation : LabelIso V V) : actualCyclePartition vertices permutation = (
let profile := actualPermutationNumericProfile vertices permutation;
  ⟨profile.multiplicity, profile.zero, profile.outside,
    actual_permutation_numeric_profile_weight vertices permutation⟩
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_markedPermutationInventory (vertices : FiniteListing V) (marked : V → Prop)
    (permutation : LabelIso V V) (fixed : ∀ vertex, marked vertex → permutation.forward vertex = vertex) : markedPermutationInventory vertices marked permutation fixed = (
PermutationOrbitInventory (markedComplementListing vertices marked)
    (markedComplementPermutation permutation marked fixed)
) := by rfl
end
section
variable {V : Type} {P : Type p}
theorem publication_burnside_value_numericCoReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : numericCoReachedInventoryConvolution pools selected remainder inventory = (
numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantCoReachSinkTable pools selected leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder rightInventory : Int) *
      numericCoReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))
) := by rfl
end
section
variable {V : Type} {P : Type p}
theorem publication_burnside_value_numericEquivariantCoReachSinkTable (pools profile : NumericCycleProfile)
    (inventory : Nat → Nat) : numericEquivariantCoReachSinkTable pools profile inventory = (
EquivariantCoReachSinkInventoryNumber (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory
) := by rfl
end
section
variable {V : Type} {P : Type p}
theorem publication_burnside_value_numericPointedCoReachTable (pools unmarked : NumericCycleProfile)
    (inventory : Nat → Nat) : numericPointedCoReachTable pools unmarked inventory = (
EquivariantCoReachPointedInventoryNumber (numericCycleProfileVertexListing pools)
    (numericCycleProfilePermutation pools) (optionListing (numericCycleProfileVertexListing unmarked))
    (protectedOptionLabels (numericCycleProfilePermutation unmarked)) none inventory
) := by rfl
end
section
variable {V : Type} {P : Type p}
theorem publication_burnside_value_numericPointedCoReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : numericPointedCoReachedInventoryConvolution pools selected remainder inventory = (
numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericPointedCoReachTable pools (numericCycleProfileRemoveUnit selected) leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder rightInventory : Int) *
      numericPointedCoReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))
) := by rfl
end
section

theorem publication_burnside_value_numericRootedExitArithmeticCount (profile : NumericCycleProfile) : numericRootedExitArithmeticCount profile = (
(numericFixedHeaderTable (numericRootPoolProfile profile) : Int) +
    ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
      numericCycleSelectionBinomial profile selected *
        ((numericFixedHeaderTable (numericCycleSelectedProfile profile selected) : Int) *
          numericInventorySum (numericRootPoolProfile (numericCycleRemainderProfile profile selected))
            (fun inventory => (numericPointedCoReachTable
              (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
              (numericCycleRemainderProfile profile selected) inventory : Int))))).sum
) := by rfl
end
section

theorem publication_burnside_value_numericRootedFixedProfileTerm (selected remainder : NumericCycleProfile) : numericRootedFixedProfileTerm selected remainder = (
(numericFixedHeaderTable selected : Int) *
    numericInventorySum remainder (fun inventory =>
      (numericEquivariantReachableTable (numericRootPoolProfile selected) remainder inventory : Int))
) := by rfl
end
section

theorem publication_burnside_value_numericRootedFixedTable (profile : NumericCycleProfile) : numericRootedFixedTable profile = (
((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    numericCycleSelectionBinomial profile selected *
      numericRootedFixedProfileTerm (numericCycleSelectedProfile profile selected)
        (numericCycleRemainderProfile profile selected))).sum
) := by rfl
end
section
variable {V : Type}
theorem publication_burnside_value_numericSourceSinkMiddleInventoryExpression (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root sink : V) (away : sink ≠ root)
    (rootFixed : permutation.forward root = root) (sinkFixed : permutation.forward sink = sink) : numericSourceSinkMiddleInventoryExpression vertices permutation root sink away rootFixed sinkFixed = (
let old := subtypeListing vertices (fun v => v ≠ sink);
  let oldPermutation := fixedRootComplementPermutation permutation sink sinkFixed;
  let oldRoot : RootComplement sink := ⟨root, Ne.symm away⟩;
  let middle := subtypeListing old (fun v => v ≠ oldRoot);
  let middlePermutation := fixedRootComplementPermutation oldPermutation oldRoot (Subtype.ext rootFixed);
  let profile := actualPermutationNumericProfile middle middlePermutation;
  numericInventorySum profile (fun inventory => (numericEquivariantCoReachSinkTable unitPoolNumericProfile profile inventory : Int))
) := by rfl
end
section
variable {V : Type u} {W : Type w} {A : Type z}
theorem publication_burnside_value_permutationCycleInventoryWeight (vertices : FiniteListing V) (inventory : Nat → Nat) : permutationCycleInventoryWeight vertices inventory = (
(tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) inventory).elements.length
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_realizeCycleProfile (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = vertices.elements.length) : realizeCycleProfile vertices profile size = (
(cycleProfileCoordinates vertices profile size).trans
    ((numericCycleProfilePermutation profile).trans (cycleProfileCoordinates vertices profile size).symm)
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_realizeMarkedCycleProfile (vertices : FiniteListing V) (marked : V → Prop)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices marked).elements.length) : realizeMarkedCycleProfile vertices marked profile size = (
extendMarkedComplementLabels marked (realizeCycleProfile (markedComplementListing vertices marked) profile size)
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_realizeRootExitFixingCycleProfile (vertices : FiniteListing V) (root exit : V)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile =
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) : realizeRootExitFixingCycleProfile vertices root exit profile size = (
⟨realizeMarkedCycleProfile vertices (fun vertex => vertex = root ∨ vertex = exit) profile size,
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root ∨ vertex = exit)
      profile size root (Or.inl rfl),
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root ∨ vertex = exit)
      profile size exit (Or.inr rfl)⟩
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_realizeRootFixingCycleProfile (vertices : FiniteListing V) (root : V)
    (profile : NumericCycleProfile)
    (size : numericCycleProfileWeight profile = (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) : realizeRootFixingCycleProfile vertices root profile size = (
⟨realizeMarkedCycleProfile vertices (fun vertex => vertex = root) profile size,
    realized_marked_cycle_profile_fixed vertices (fun vertex => vertex = root) profile size root rfl⟩
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_rootExitFixingCycleClassFixedCount (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (cycleClass : RootExitFixingCycleClass vertices root exit) : rootExitFixingCycleClassFixedCount vertices root exit family cycleClass = (
(rootedGraphInvariantListing vertices family
    (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass).val).elements.length
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_rootExitFixingCycleInventory (vertices : FiniteListing V) (root exit : V)
    (labels : RootExitFixingLabelIso root exit) : rootExitFixingCycleInventory vertices root exit labels = (
markedPermutationInventory vertices (fun vertex => vertex = root ∨ vertex = exit)
    labels.val (rootExitFixingMarkedPoints root exit labels)
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_rootExitFixingCyclePartitionFixedCount (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop)
    (partition : CyclePartition
      (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit)).elements.length) : rootExitFixingCyclePartitionFixedCount vertices root exit family partition = (
rootExitFixingCycleClassFixedCount vertices root exit family
    ((rootExitFixingCycleClassPartitionLabels vertices root exit).backward partition)
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_rootFixingCycleClassFixedCount (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (cycleClass : RootFixingCycleClass vertices root) : rootFixingCycleClassFixedCount vertices root family cycleClass = (
(rootedGraphInvariantListing vertices family
    (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass).val).elements.length
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_rootFixingCycleInventory (vertices : FiniteListing V) (root : V)
    (labels : RootFixingLabelIso root) : rootFixingCycleInventory vertices root labels = (
markedPermutationInventory vertices (fun vertex => vertex = root) labels.val (rootFixingMarkedPoints root labels)
) := by rfl
end
section
variable {V : Type u}
theorem publication_burnside_value_rootFixingCyclePartitionFixedCount (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop)
    (partition : CyclePartition (markedComplementListing vertices (fun vertex => vertex = root)).elements.length) : rootFixingCyclePartitionFixedCount vertices root family partition = (
rootFixingCycleClassFixedCount vertices root family
    ((rootFixingCycleClassPartitionLabels vertices root).backward partition)
) := by rfl
end
theorem publication_burnside_forward_rootFixingCycleClassPartitionLabels (vertices : FiniteListing V) (root : V) (cycleClass : RootFixingCycleClass vertices root) : (rootFixingCycleClassPartitionLabels vertices root).forward cycleClass = (actualCyclePartition (markedComplementListing vertices (fun vertex => vertex = root))
    (markedComplementPermutation
      (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass).val
      (fun vertex => vertex = root)
      (rootFixingMarkedPoints root
        (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass)))) := by rfl
theorem publication_burnside_forward_rootExitFixingCycleClassPartitionLabels (vertices : FiniteListing V) (root exit : V) (cycleClass : RootExitFixingCycleClass vertices root exit) : (rootExitFixingCycleClassPartitionLabels vertices root exit).forward cycleClass = (actualCyclePartition
    (markedComplementListing vertices (fun vertex => vertex = root ∨ vertex = exit))
    (markedComplementPermutation
      (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass).val
      (fun vertex => vertex = root ∨ vertex = exit)
      (rootExitFixingMarkedPoints root exit
        (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass)))) := by rfl
end PublicationEquivariantBurnside

section PublicationFinalAllValid
universe p z v q c d e f r s t
open Classical
section
variable {L R : Type}
theorem publication_final_value_electionMSOGlueSetFilter (series : Bool) (mobile sets rank : Nat) (slot : Fin sets)
    (left right : ElectionMSOFiniteType 2 mobile sets rank) : electionMSOGlueSetFilter series mobile sets rank slot left right = (
  let leftAtoms := electionMSOTypeAtoms 2 mobile sets rank left
  let rightAtoms := electionMSOTypeAtoms 2 mobile sets rank right
  if series=true then decide
    (leftAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true)
  else decide ((leftAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true) ∧
    (leftAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true))
) := by rfl
end
section
variable {L R : Type}
theorem publication_final_value_electionMSOGlueRoleLeft (series : Bool) (role : Fin 5) : electionMSOGlueRoleLeft series role = (
  if role.val=3 then none else
    if series=true then some (if role.val=0 then 0 else 1) else some (if role.val=1 then 1 else 0)
) := by rfl
end
section
variable {L R : Type}
theorem publication_final_value_electionMSOGlueRoleRight (series : Bool) (role : Fin 5) : electionMSOGlueRoleRight series role = (
  if role.val=4 then none else
    if series=true then some (if role.val=2 then 1 else 0) else some (if role.val=1 then 1 else 0)
) := by rfl
end
section
variable {C V L R : Type}
theorem publication_final_value_electionMSOExecutablePoleAtomicMap (mobile sets : Nat) (forward backward : Bool)
    (code : ElectionMSOAtomicBits 2 mobile sets) : electionMSOExecutablePoleAtomicMap mobile sets forward backward code = (
  (code.1,(fun first second => decide (code.2.1 first second=true ∨
    (forward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 0)=true ∧ code.1 second (electionMSOPoleIndex mobile 2 1)=true) ∨
    (backward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 1)=true ∧ code.1 second (electionMSOPoleIndex mobile 2 0)=true))),code.2.2)
) := by rfl
end
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rap : electionOriginalElevenResidualLiteralKey .rap = ((2,0,some ("P",0))) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_ras0 : electionOriginalElevenResidualLiteralKey .ras0 = ((2,0,some ("S",0))) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_ras1 : electionOriginalElevenResidualLiteralKey .ras1 = ((2,0,some ("S",1))) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_ra1 : electionOriginalElevenResidualLiteralKey .ra1 = ((2,1,none)) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rbp : electionOriginalElevenResidualLiteralKey .rbp = ((4,0,some ("P",0))) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rbs0 : electionOriginalElevenResidualLiteralKey .rbs0 = ((4,0,some ("S",0))) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rbs1 : electionOriginalElevenResidualLiteralKey .rbs1 = ((4,0,some ("S",1))) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rb1 : electionOriginalElevenResidualLiteralKey .rb1 = ((4,1,none)) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_c : electionOriginalElevenResidualLiteralKey .c = ((10,0,none)) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_d : electionOriginalElevenResidualLiteralKey .d = ((12,0,none)) := by rfl
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_e : electionOriginalElevenResidualLiteralKey .e = ((14,0,none)) := by rfl
section
variable {V W A : Type}
theorem publication_final_case_ElectionMSOFiniteType_zero (poles mobile sets : Nat) : ElectionMSOFiniteType poles mobile sets 0 = (
  ElectionMSOAtomicBits poles mobile sets
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_ElectionMSOFiniteType_succ (poles mobile sets : Nat) (rank : Nat) : ElectionMSOFiniteType poles mobile sets (rank+1) = (
  ElectionMSOAtomicBits poles mobile sets ×
      ((Fin mobile → ElectionMSOFiniteType poles mobile sets rank → Bool) ×
        (Fin sets → ElectionMSOFiniteType poles mobile sets rank → Bool))
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOEffectiveType_zero (poles mobile sets : Nat) : electionMSOEffectiveType poles mobile sets 0 = (
  electionMSOEffectiveAtoms poles mobile sets
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOEffectiveType_succ (poles mobile sets : Nat) (rank : Nat) : electionMSOEffectiveType poles mobile sets (rank+1) = (
  let lower := electionMSOEffectiveType poles mobile sets rank
  let row := electionMSOEffectiveFunction lower electionMSOEffectiveBool false
  let vertices := electionMSOEffectiveFunction (electionMSOEffectiveFin mobile) row (fun _ => false)
  let regions := electionMSOEffectiveFunction (electionMSOEffectiveFin sets) row (fun _ => false)
  electionMSOEffectiveProduct (electionMSOEffectiveAtoms poles mobile sets) (electionMSOEffectiveProduct vertices regions)
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteTypeListing_zero (poles mobile sets : Nat) : electionMSOFiniteTypeListing poles mobile sets 0 = (
  electionMSOAtomicBitsListing poles mobile sets
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteTypeListing_succ (poles mobile sets : Nat) (rank : Nat) : electionMSOFiniteTypeListing poles mobile sets (rank+1) = (
  productListing (electionMSOAtomicBitsListing poles mobile sets)
      (productListing
        (generalPiListing (finListing mobile) (fun _ => electionMSOBoolFunctionListing (electionMSOFiniteTypeListing poles mobile sets rank)))
        (generalPiListing (finListing sets) (fun _ => electionMSOBoolFunctionListing (electionMSOFiniteTypeListing poles mobile sets rank))))
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionFiniteClosureStage_zero [DecidableEq A] (seeds : List A) (successors : List A → List A) : electionFiniteClosureStage seeds successors 0 = (
  electionFiniteClosureUnique seeds
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionFiniteClosureStage_succ [DecidableEq A] (seeds : List A) (successors : List A → List A) (stage : Nat) : electionFiniteClosureStage seeds successors (stage+1) = (
  let previous := electionFiniteClosureStage seeds successors stage
  electionFiniteClosureUnique (previous ++ seeds ++ successors previous)
) := by rfl
end
section
variable {U : Type}
variable {U W Z : Type}
theorem publication_final_case_electionSPOrbitPoleParity_zero (exchange : Bool) : electionSPOrbitPoleParity exchange 0 = (
  false
) := by rfl
end
section
variable {U : Type}
variable {U W Z : Type}
theorem publication_final_case_electionSPOrbitPoleParity_succ (exchange : Bool) (n : Nat) : electionSPOrbitPoleParity exchange (n+1) = (
  Bool.xor (electionSPOrbitPoleParity exchange n) exchange
) := by rfl
end
section

theorem publication_final_case_electionVallFullStateRootedIteration_zero (bound : Nat) : electionVallFullStateRootedIteration bound 0 = (
  []
) := by rfl
end
section

theorem publication_final_case_electionVallFullStateRootedIteration_succ (bound : Nat) (steps : Nat) : electionVallFullStateRootedIteration bound (steps+1) = (
  electionVallFullStateRootedStep bound (electionVallFullStateRootedIteration bound steps)
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_unit  : ElectionSPNetworkInterior .unit = (
Fin 0
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_edge (state : Fin 3) : ElectionSPNetworkInterior (.edge state) = (
Fin 0
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_parallel (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.parallel first second) = (
Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_series (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.series first second) = (
Sum (Fin 1) (Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.add forward backward body) = (
ElectionSPNetworkInterior body
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_exchange (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.exchange body) = (
ElectionSPNetworkInterior body
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_unit  : electionSPExecutableNetworkState .unit = (
  electionSPExecutableSeedState none
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_edge (state : Fin 3) : electionSPExecutableNetworkState (.edge state) = (
  electionSPExecutableSeedState (some state)
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_parallel (first second : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.parallel first second) = (
  electionOriginalExecutableGlueState false (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second)
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_series (first second : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.series first second) = (
  electionOriginalExecutableGlueState true (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second)
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.add forward backward body) = (
  electionOriginalExecutablePoleClosureMap forward backward (electionSPExecutableNetworkState body)
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_exchange (body : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.exchange body) = (
  electionOriginalExecutablePoleSwap (electionSPExecutableNetworkState body)
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_unit  : electionSPNetworkGraph .unit = (
  fun first second => electionSPSeedBoolRelation none first second=true
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_edge (state : Fin 3) : electionSPNetworkGraph (.edge state) = (
  fun first second => electionSPSeedBoolRelation (some state) first second=true
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_parallel (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.parallel first second) = (
  electionMSOParallelUnion 2 (electionSPNetworkGraph first) (electionSPNetworkGraph second)
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_series (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.series first second) = (
  transportedRelation
        (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
        (electionMSOSeriesUnion (electionSPNetworkGraph first) (electionSPNetworkGraph second))
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.add forward backward body) = (
  electionOriginalPoleClosure (electionSPNetworkGraph body) (Sum.inl 0) (Sum.inl 1) forward backward
) := by rfl
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_exchange (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.exchange body) = (
  transportedRelation (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body)
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_truth (poles mobile sets : Nat)  (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.truth) (rank) code = (
  true
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_eq (poles mobile sets : Nat) (first : Nat) (second : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.eq first second) (rank) code = (
  if fits : first<mobile+poles ∧ second<mobile+poles then
        (electionMSOTypeAtoms poles mobile sets rank code).1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_edge (poles mobile sets : Nat) (first : Nat) (second : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.edge first second) (rank) code = (
  if fits : first<mobile+poles ∧ second<mobile+poles then
        (electionMSOTypeAtoms poles mobile sets rank code).2.1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_member (poles mobile sets : Nat) (vertex : Nat) (region : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.member vertex region) (rank) code = (
  if fits : vertex<mobile+poles ∧ region<sets then
        (electionMSOTypeAtoms poles mobile sets rank code).2.2 ⟨vertex,fits.1⟩ ⟨region,fits.2⟩ else false
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_neg (poles mobile sets : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.neg body) (rank) code = (
  decide (electionMSOExecutableFiniteEval poles mobile sets body rank code≠true)
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_conj (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.conj first second) (rank) code = (
  decide (electionMSOExecutableFiniteEval poles mobile sets first rank code=true ∧
        electionMSOExecutableFiniteEval poles mobile sets second rank code=true)
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_disj (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.disj first second) (rank) code = (
  decide (electionMSOExecutableFiniteEval poles mobile sets first rank code=true ∨
        electionMSOExecutableFiniteEval poles mobile sets second rank code=true)
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_impl (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.impl first second) (rank) code = (
  decide (electionMSOExecutableFiniteEval poles mobile sets first rank code=true →
        electionMSOExecutableFiniteEval poles mobile sets second rank code=true)
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_allV_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOExecutableFiniteEval poles mobile sets (.allV slot body) (0) code = (
  false
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_someV_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOExecutableFiniteEval poles mobile sets (.someV slot body) (0) code = (
  false
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_allS_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOExecutableFiniteEval poles mobile sets (.allS slot body) (0) code = (
  false
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_allV_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOExecutableFiniteEval poles mobile sets (.allV slot body) (rank+1) code = (
  if fits : slot<mobile then
        (electionMSOEffectiveType poles mobile sets rank).listing.elements.all (fun child =>
          if code.2.1 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets body rank child else true) else false
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_someV_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOExecutableFiniteEval poles mobile sets (.someV slot body) (rank+1) code = (
  if fits : slot<mobile then
        (electionMSOEffectiveType poles mobile sets rank).listing.elements.any (fun child =>
          if code.2.1 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets body rank child else false) else false
) := by rfl
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_allS_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOExecutableFiniteEval poles mobile sets (.allS slot body) (rank+1) code = (
  if fits : slot<sets then
        (electionMSOEffectiveType poles mobile sets rank).listing.elements.all (fun child =>
          if code.2.2 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets body rank child else true) else false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_truth (poles mobile sets : Nat)  (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.truth) (rank) code = (
  true
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_eq (poles mobile sets : Nat) (first : Nat) (second : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.eq first second) (rank) code = (
  if fits : first<mobile+poles ∧ second<mobile+poles then
        (electionMSOTypeAtoms poles mobile sets rank code).1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_edge (poles mobile sets : Nat) (first : Nat) (second : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.edge first second) (rank) code = (
  if fits : first<mobile+poles ∧ second<mobile+poles then
        (electionMSOTypeAtoms poles mobile sets rank code).2.1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_member (poles mobile sets : Nat) (vertex : Nat) (region : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.member vertex region) (rank) code = (
  if fits : vertex<mobile+poles ∧ region<sets then
        (electionMSOTypeAtoms poles mobile sets rank code).2.2 ⟨vertex,fits.1⟩ ⟨region,fits.2⟩ else false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_neg (poles mobile sets : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.neg body) (rank) code = (
  decide (electionMSOFiniteEval poles mobile sets body rank code≠true)
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_conj (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.conj first second) (rank) code = (
  decide (electionMSOFiniteEval poles mobile sets first rank code=true ∧
        electionMSOFiniteEval poles mobile sets second rank code=true)
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_disj (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.disj first second) (rank) code = (
  decide (electionMSOFiniteEval poles mobile sets first rank code=true ∨
        electionMSOFiniteEval poles mobile sets second rank code=true)
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_impl (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.impl first second) (rank) code = (
  decide (electionMSOFiniteEval poles mobile sets first rank code=true →
        electionMSOFiniteEval poles mobile sets second rank code=true)
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_allV_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOFiniteEval poles mobile sets (.allV slot body) (0) code = (
  false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_someV_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOFiniteEval poles mobile sets (.someV slot body) (0) code = (
  false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_allS_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOFiniteEval poles mobile sets (.allS slot body) (0) code = (
  false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_allV_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOFiniteEval poles mobile sets (.allV slot body) (rank+1) code = (
  if fits : slot<mobile then
        (electionMSOFiniteTypeListing poles mobile sets rank).elements.all (fun child =>
          if code.2.1 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else true) else false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_someV_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOFiniteEval poles mobile sets (.someV slot body) (rank+1) code = (
  if fits : slot<mobile then
        (electionMSOFiniteTypeListing poles mobile sets rank).elements.any (fun child =>
          if code.2.1 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else false) else false
) := by rfl
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_allS_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOFiniteEval poles mobile sets (.allS slot body) (rank+1) code = (
  if fits : slot<sets then
        (electionMSOFiniteTypeListing poles mobile sets rank).elements.all (fun child =>
          if code.2.2 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else true) else false
) := by rfl
end
section
variable {C V L R : Type}
theorem publication_final_case_electionMSOExecutableContextMap_zero (poles mobile sets : Nat) (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles mobile sets) (next : C → Fin mobile → C) (context : C) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOExecutableContextMap poles mobile sets atomic next (0) context code = (
  atomic context code
) := by rfl
end
section
variable {C V L R : Type}
theorem publication_final_case_electionMSOExecutableContextMap_succ (poles mobile sets : Nat) (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles mobile sets) (next : C → Fin mobile → C) (rank : Nat) (context : C) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOExecutableContextMap poles mobile sets atomic next (rank+1) context code = (
  (atomic context code.1,
        (fun slot target => electionMSOExecutableRowImage poles mobile sets rank (code.2.1 slot)
          (electionMSOExecutableContextMap poles mobile sets atomic next rank (next context slot)) target),
        fun slot target => electionMSOExecutableRowImage poles mobile sets rank (code.2.2 slot)
          (electionMSOExecutableContextMap poles mobile sets atomic next rank context) target)
) := by rfl
end
section
variable {V C : Type}
theorem publication_final_case_electionMSOTypeContextMap_zero (poles mobile sets : Nat) (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles mobile sets) (next : C → Fin mobile → C) (context : C) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOTypeContextMap poles mobile sets atomic next (0) context code = (
  atomic context code
) := by rfl
end
section
variable {V C : Type}
theorem publication_final_case_electionMSOTypeContextMap_succ (poles mobile sets : Nat) (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles mobile sets) (next : C → Fin mobile → C) (rank : Nat) (context : C) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOTypeContextMap poles mobile sets atomic next (rank+1) context code = (
  (atomic context code.1,
        (fun slot target => electionMSOTypeRowImage poles mobile sets rank (code.2.1 slot)
          (electionMSOTypeContextMap poles mobile sets atomic next rank (next context slot)) target),
        fun slot target => electionMSOTypeRowImage poles mobile sets rank (code.2.2 slot)
          (electionMSOTypeContextMap poles mobile sets atomic next rank context) target)
) := by rfl
end
section
variable {U : Type}
variable {I J U : Type}
theorem publication_final_case_electionSPFiniteParallelFold_nil (state : I→ElectionSPFiniteNetworkState) : electionSPFiniteParallelFold state []=electionSPFiniteUnit := by rfl
theorem publication_final_case_electionSPFiniteParallelFold_cons (state : I→ElectionSPFiniteNetworkState) (head : I) (tail : List I) : electionSPFiniteParallelFold state (head::tail)=electionSPFiniteParallel (state head) (electionSPFiniteParallelFold state tail) := by rfl
end
theorem publication_final_case_electionMSOGlueClassTest_some (mobile sets rank : Nat) (slot : Fin mobile) (bound : slot.val < mobile+2) (pole : Fin 2) (code : ElectionMSOFiniteType 2 mobile sets rank) : electionMSOGlueClassTest mobile sets rank slot (some pole) code = (electionMSOTypeAtoms 2 mobile sets rank code).1 ⟨slot.val,bound⟩ (electionMSOPoleIndex mobile 2 pole) := by rfl
theorem publication_final_case_electionMSOGlueClassTest_none (mobile sets rank : Nat) (slot : Fin mobile) (bound : slot.val < mobile+2) (code : ElectionMSOFiniteType 2 mobile sets rank) : electionMSOGlueClassTest mobile sets rank slot none code = decide ((electionMSOTypeAtoms 2 mobile sets rank code).1 ⟨slot.val,bound⟩ (electionMSOPoleIndex mobile 2 0)≠true ∧ (electionMSOTypeAtoms 2 mobile sets rank code).1 ⟨slot.val,bound⟩ (electionMSOPoleIndex mobile 2 1)≠true) := by rfl
theorem publication_final_case_electionMSOSeriesLeftEmbedding_pole {L R : Type} (pole : Fin 2) : electionMSOSeriesLeftEmbedding (L:=L) (R:=R) (Sum.inl pole) = (if pole.val=0 then Sum.inl 0 else Sum.inl 1) := by rfl
theorem publication_final_case_electionMSOSeriesLeftEmbedding_vertex {L R : Type} (vertex : L) : electionMSOSeriesLeftEmbedding (L:=L) (R:=R) (Sum.inr vertex) = Sum.inr (Sum.inl vertex) := by rfl
theorem publication_final_case_electionMSOSeriesRightEmbedding_pole {L R : Type} (pole : Fin 2) : electionMSOSeriesRightEmbedding (L:=L) (R:=R) (Sum.inl pole) = (if pole.val=0 then Sum.inl 1 else Sum.inl 2) := by rfl
theorem publication_final_case_electionMSOSeriesRightEmbedding_vertex {L R : Type} (vertex : R) : electionMSOSeriesRightEmbedding (L:=L) (R:=R) (Sum.inr vertex) = Sum.inr (Sum.inr vertex) := by rfl
end PublicationFinalAllValid

section PublicationFinalElections
universe p z v q c d e f r s t
open Classical
end PublicationFinalElections

section PublicationFinalMarkedCore
universe p z v q c d e f r s t
open Classical
end PublicationFinalMarkedCore

section PublicationFinalTowers
universe p z v q c d e f r s t
open Classical
end PublicationFinalTowers

section PublicationFinalLayerDP
universe p z v q c d e f r s t
open Classical
theorem publication_final_ancestor_children_complete
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (a : {a // frame.region (d+1) a}) : a ∈ (towerAncestorPhysicalChildren state d frame).elements := by exact (towerAncestorPhysicalChildren state d frame).complete a
theorem publication_final_ancestor_children_nodup
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) :
    (towerAncestorPhysicalChildren state d frame).elements.Nodup := by exact (towerAncestorPhysicalChildren state d frame).nodup
theorem publication_final_ancestor_parent_value
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (a : {a // frame.region (d+1) a}) :
    @Subtype.val state.carrier (frame.region d) (towerAncestorParentSource state d frame a) = a.val := by rfl
theorem publication_final_ancestor_node_region
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    (markedTowerOriginalAncestorNode state d frame positive).region = frame.region d := by rfl
theorem publication_final_ancestor_node_entry
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    @Subtype.val state.carrier (frame.region d) (markedTowerOriginalAncestorNode state d frame positive).entry = frame.header d := by rfl
theorem publication_final_ancestor_numeric_parent
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    MarkedTowerOriginalAncestorNumericParent state d frame positive =
      OriginalTowerReturnNode.returnState state (markedTowerOriginalAncestorNode state d frame positive) := by rfl
theorem publication_final_ancestor_return_child_none
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1)) :
    towerAncestorReturnChild state d frame none ↔ False := by rfl
theorem publication_final_ancestor_return_child_some
    (state : MarkedStrongState.{u}) (d : Nat) (frame : TowerPhysicalAncestorFrame state (d+1))
    (a : {a // frame.region d a}) : towerAncestorReturnChild state d frame (some a) ↔ frame.region (d+1) a.val := by rfl
section
variable (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
theorem publication_final_return_state_carrier :
    (OriginalTowerReturnNode.returnState state node).carrier = Option {v // node.region v} := by rfl
theorem publication_final_return_state_vertices :
    @Eq (FiniteListing (Option {v // node.region v})) (OriginalTowerReturnNode.returnState state node).vertices
      (optionListing (subtypeListing state.vertices node.region)) := by rfl
theorem publication_final_return_state_relation (a b : Option {v // node.region v}) :
    (OriginalTowerReturnNode.returnState state node).relation a b ↔ returnRelation state.relation node.region node.entry a b := by rfl
theorem publication_final_return_state_header :
    @Eq (Option {v // node.region v}) (OriginalTowerReturnNode.returnState state node).header (some node.entry) := by rfl
theorem publication_final_return_state_marks_none : (OriginalTowerReturnNode.returnState state node).marks none ↔ False := by rfl
theorem publication_final_return_state_marks_some (a : {v // node.region v}) :
    (OriginalTowerReturnNode.returnState state node).marks (some a) ↔ state.marks a.val ∧ a.val ≠ node.entry.val := by
  change (state.marks a.val ∧ a ≠ node.entry) ↔ _
  constructor
  · rintro ⟨marked,different⟩
    exact ⟨marked,fun same => different (Subtype.ext same)⟩
  · rintro ⟨marked,different⟩
    exact ⟨marked,fun same => different (congrArg Subtype.val same)⟩

end
section
variable {C : Type u}
variable (frame : MarkedTowerPhysicalLevelFrame C)
variable (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
  {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
variable (children : ∀ q, MarkedTowerPhysicalCellFat frame q →
  MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
theorem publication_final_tree_independent_node (marks : C → Prop) :
    MarkedTowerPhysicalTreeIndependentCoreCells (.node frame sources children) marks ↔
      ((∀ q,q≠frame.root → ∀ S e,
        HierarchyDescent (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q) (frame.entry q) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ∧
       ∀ q fat,MarkedTowerPhysicalTreeIndependentCoreCells (children q fat)
         (markedTowerFiniteNativeChildMarks frame marks q)) := by rfl
theorem publication_final_tree_native_node (marks : C → Prop) (ret : Option C) :
    MarkedTowerPhysicalTreeNativeLevels (.node frame sources children) marks ret ↔
      (LevelMarkedFlatSpec frame.outer.val frame.root
        (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
        (ret.map frame.owner) ∧
       ∀ q fat,MarkedTowerPhysicalTreeNativeLevels (children q fat)
         (markedTowerFiniteNativeChildMarks frame marks q) (some none)) := by rfl
theorem publication_final_tree_pins_node (header : C) (marks : C → Prop)
    (entries : ∀ q : frame.quotient, frame.owner (frame.entry q)=q) :
    markedTowerPhysicalTreePins (.node frame sources children) header marks ↔
      (frame.entry frame.root=header ∧
       ∀ q fat,markedTowerPhysicalTreePins (children q fat)
         (some (⟨frame.entry q,entries q⟩ : SelfcoreTowerCell frame.owner q))
         (markedTowerFiniteNativeChildMarks frame marks q)) := by rfl
theorem publication_final_tree_body_node
    (entries : ∀ q : frame.quotient, frame.owner (frame.entry q)=q) :
    MarkedTowerPhysicalTreeBodyAdmissible (.node frame sources children) ↔
      (∀ q fat,
        (Strong (fun a b : SelfcoreTowerCell frame.owner q =>
          markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
         Loopless (fun a b : SelfcoreTowerCell frame.owner q =>
          markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
         T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
          markedTowerPhysicalTreeRelation (children q fat) (some a) (some b))
            (⟨frame.entry q,entries q⟩ : SelfcoreTowerCell frame.owner q)) ∧
        MarkedTowerPhysicalTreeBodyAdmissible (children q fat)) := by rfl
theorem publication_final_tree_returns_node
    (entries : ∀ q : frame.quotient, frame.owner (frame.entry q)=q) :
    MarkedTowerPhysicalTreeFaithfulReturns (.node frame sources children) ↔
      (∀ q fat,
        markedTowerPhysicalTreeRelation (children q fat) =
          returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
            (fun a => frame.owner a=q) (⟨frame.entry q,entries q⟩ : SelfcoreTowerCell frame.owner q) ∧
        MarkedTowerPhysicalTreeFaithfulReturns (children q fat)) := by rfl
end
theorem publication_final_relation_population {A : Type u} (vertices : List A)
    (complete : ∀ a, a ∈ vertices) (E : A → A → Prop) :
    E ∈ (relationListing vertices complete).elements := by exact (relationListing vertices complete).complete E
theorem publication_final_relation_nodup {A : Type u} (vertices : List A)
    (complete : ∀ a, a ∈ vertices) : (relationListing vertices complete).elements.Nodup := by exact (relationListing vertices complete).nodup
section
variable {V : Type u}
theorem publication_final_actual_return_degree_none (listing : FiniteListing V) (E : V → V → Prop) :
    levelActualReturnInDegree listing E none = 0 := by rfl
theorem publication_final_actual_return_degree_some (listing : FiniteListing V) (E : V → V → Prop) (r : V) :
    levelActualReturnInDegree listing E (some r) = graphInDegree listing E r := by rfl
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem publication_final_root_scalar_fat (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer children q =
      standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val none q) 0
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements.length := by rw [markedTowerFiniteRootCellScalarLift, dite_eq_left fat]
theorem publication_final_root_scalar_thin (q : frame.quotient) (thin : ¬ MarkedTowerPhysicalCellFat frame q) :
    markedTowerFiniteRootCellScalarLift fuel vertices frame marks outer children q = 1 := by rw [markedTowerFiniteRootCellScalarLift, dite_eq_right thin]
theorem publication_final_root_shooters (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat =
      subtypeListing (subtypeListing vertices (fun a => frame.owner a=q))
        (fun a => markedTowerPhysicalTreeRelation
          (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none) := by rfl
theorem publication_final_root_decoded_children (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat =
      markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (@Subtype.val
          (MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q))))
          (fun code =>
            let physical := markedTowerFinitePhysicalCodesDecode fuel
              (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) code
            MarkedTowerPhysicalTreeNativeLevels physical (markedTowerFiniteNativeChildMarks frame marks q) (some none) ∧
            MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
            markedTowerPhysicalTreePins physical (some ⟨frame.entry q,frame.entryIn q⟩)
              (markedTowerFiniteNativeChildMarks frame marks q) ∧
            MarkedTowerPhysicalTreeIndependentCoreCells physical (markedTowerFiniteNativeChildMarks frame marks q))
          (children ⟨q,fat⟩)) := by rfl
theorem publication_final_child_marks_none (q : frame.quotient) :
    markedTowerFiniteNativeChildMarks frame marks q none ↔ False := by rfl
theorem publication_final_child_marks_some (q : frame.quotient) (a : SelfcoreTowerCell frame.owner q) :
    markedTowerFiniteNativeChildMarks frame marks q (some a) ↔ marks a.val ∧ a.val ≠ frame.entry q := by
  change (marks a.val ∧ a ≠ ⟨frame.entry q,frame.entryIn q⟩) ↔ _
  constructor
  · rintro ⟨marked,different⟩
    exact ⟨marked,fun same => different (Subtype.ext same)⟩
  · rintro ⟨marked,different⟩
    exact ⟨marked,fun same => different (congrArg Subtype.val same)⟩

theorem publication_final_native_children_type (entries : ∀ q : frame.quotient, frame.owner (frame.entry q)=q) :
    MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks =
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        MarkedTowerFiniteIndependentNativePopulation fuel
          (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
          (some (⟨frame.entry q.val,entries q.val⟩ : SelfcoreTowerCell frame.owner q.val))
          (markedTowerFiniteNativeChildMarks frame marks q.val) (some none)) := by rfl
end
section
variable {C : Type u}
theorem publication_final_physical_codes_zero (vertices : FiniteListing C) :
    MarkedTowerFinitePhysicalCodes 0 vertices = PEmpty := by rfl
theorem publication_final_physical_codes_succ (fuel : Nat) (vertices : FiniteListing C) :
    MarkedTowerFinitePhysicalCodes (fuel+1) vertices = Sigma (fun level : MarkedTowerFiniteEntryLevel C =>
      let frame := markedTowerFiniteEntryLevelFrame vertices level
      (∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}) ×
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))))) := by rfl
theorem publication_final_physical_decode_zero (vertices : FiniteListing C)
    (code : MarkedTowerFinitePhysicalCodes 0 vertices) :
    markedTowerFinitePhysicalCodesDecode 0 vertices code = PEmpty.elim code := by rfl
theorem publication_final_physical_decode_succ (fuel : Nat) (vertices : FiniteListing C)
    (code : MarkedTowerFinitePhysicalCodes (fuel+1) vertices) :
    markedTowerFinitePhysicalCodesDecode (fuel+1) vertices code =
      (let frame := markedTowerFiniteEntryLevelFrame vertices code.fst
       MarkedTowerPhysicalTreeCode.node frame code.snd.1 (fun q fat => markedTowerFinitePhysicalCodesDecode fuel
         (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (code.snd.2 ⟨q,fat⟩))) := by rfl
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem publication_final_root_targets_complete (q : frame.quotient) (input : MarkedTowerFiniteRootSourceTargets frame marks outer q) : input ∈ (markedTowerFiniteRootSourceTargetsListing frame marks outer q).elements := by exact (markedTowerFiniteRootSourceTargetsListing frame marks outer q).complete input
theorem publication_final_root_targets_nodup (q : frame.quotient) : (markedTowerFiniteRootSourceTargetsListing frame marks outer q).elements.Nodup := by exact (markedTowerFiniteRootSourceTargetsListing frame marks outer q).nodup
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem publication_final_root_cell_sources_complete (q : frame.quotient) (input : MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q) : input ∈ (markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q).elements := by exact (markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q).complete input
theorem publication_final_root_cell_sources_nodup (q : frame.quotient) : (markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q).elements.Nodup := by exact (markedTowerFiniteRootCellSourcesListing fuel vertices frame marks outer children q).nodup
end
section
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (outer : MarkedTowerPhysicalNativeOuter frame marks none)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
theorem publication_final_root_cell_product_complete  (input : ∀ q : frame.quotient, MarkedTowerFiniteRootCellSources fuel vertices frame marks outer children q) : input ∈ (markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer children).elements := by exact (markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer children).complete input
theorem publication_final_root_cell_product_nodup  : (markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer children).elements.Nodup := by exact (markedTowerFiniteRootCoveredCellProductListing fuel vertices frame marks outer children).nodup
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_levelFreePlainClass (data : LevelAssemblyData C F) (ret : Option F) (f : F) : levelFreePlainClass data ret f = (
  decide (∃ v, LevelPhysicalNode ret v ∧ data.freeEdges f v)
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_levelPlainTerminalWeight (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : levelPlainTerminalWeight frees data ret = (
  2 ^ selectionSize frees.elements (fun f => levelFreePlainClass data ret f = true)
) := by rfl
end
section
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}
theorem publication_final_value_levelMarkedFlatGraphListing (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V) : levelMarkedFlatGraphListing listing h seeds ret = (
  subtypeListing (relationListing listing.elements listing.complete) (fun E => LevelMarkedFlatSpec E h seeds ret)
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_value_markedTowerFiniteEntryLevelFrame (vertices : FiniteListing C)
    (level : MarkedTowerFiniteEntryLevel C) : markedTowerFiniteEntryLevelFrame vertices level = (
  {
    quotient := MarkedTowerFiniteEntrySlot level.fst
    vertices := subtypeListing vertices (fun a => level.fst.val a=a)
    root := level.snd.fst
    owner a := ⟨level.fst.val a,level.fst.property a⟩
    entry a := a.val
    entryIn a := Subtype.ext a.property
    outer := level.snd.snd.val
    flat := level.snd.snd.property.1
    singletonRoot a same := level.snd.snd.property.2 a (congrArg Subtype.val same)
  }
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_value_MarkedTowerFiniteIndependentNativePopulation (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret = (
  {code : MarkedTowerFinitePhysicalCodes fuel vertices //
    let physical := markedTowerFinitePhysicalCodesDecode fuel vertices code
    MarkedTowerPhysicalTreeNativeLevels physical marks ret ∧
      MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
        markedTowerPhysicalTreePins physical header marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells physical marks}
) := by rfl
end
section

theorem publication_final_value_towerPhysicalMinimumExit (state : MarkedStrongState.{u}) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame state depth) (a : state.carrier) : towerPhysicalMinimumExit state frame a = (
  firstExitLayer depth (towerPhysicalLayerHit state frame a)
) := by rfl
end
section

theorem publication_final_value_layerProductionSourceRawRecordListing (size : Nat) (cache : LayerPlainProductionCacheData (Fin size)) : layerProductionSourceRawRecordListing size cache = (
  productListing (productListing (layerProductionSourceMaskListing size) boolListing)
    (finListing (cache.unplacedPhysical + 1))
) := by rfl
end
section

theorem publication_final_value_layerProductionSourceRecordListing (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) : layerProductionSourceRecordListing size focus cache = (
  nativeTagFiberListing (layerProductionSourceRawRecordListing size cache)
    (layerProductionSourceRecordCheck size focus cache) true
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_levelFreeEscapeBitsListing (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : levelFreeEscapeBitsListing cones frees data ret = (
  subtypeListing (functionListing frees boolListing false) (LevelFreeEscapeRule cones frees data ret)
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_levelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) : levelAssemblyListing cones frees allowed ret = (
  subtypeListing (levelAssemblyDataListing cones frees) (fun data => LevelAssemblySpec data allowed ret)
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusLevelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) : fixedFocusLevelAssemblyListing cones frees forest allowed ret = (
  subtypeListing (levelAssemblyListing cones frees allowed ret) (fun assembly => assembly.val.focus = forest.val)
) := by rfl
end
section
variable {C : Type u} {F : Type v}
theorem publication_final_value_rawFocusLevelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F) : rawFocusLevelAssemblyListing cones frees focus allowed ret = (
  subtypeListing (levelAssemblyListing cones frees allowed ret) (fun assembly => assembly.val.focus = focus)
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyPlainWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (assembly : FixedFocusLevelAssembly forest allowed ret) : fixedFocusAssemblyPlainWeight cones frees forest allowed ret key assembly = (
  if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
    (levelPlainTerminalWeight frees assembly.val.val ret : Int) else 0
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyPlainTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (key : Nat × Nat × Bool) : fixedFocusAssemblyPlainTable cones frees forest allowed ret key = (
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
    (fixedFocusAssemblyPlainWeight cones frees forest allowed ret key)).sum
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyFullRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (assembly : FixedFocusLevelAssembly forest allowed ret) : fixedFocusAssemblyFullRefinedWeight cones frees forest allowed ret key histogram assembly = (
  if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
    levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0
) := by rfl
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem publication_final_value_levelAssemblyFullHistogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) : levelAssemblyFullHistogram cones frees data ret escape = (
  fun tag => selectionSize frees.elements
    (fun f => levelFreeRefinedKey cones frees data escape.val ret f = tag)
) := by rfl
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem publication_final_value_levelAssemblyPhysicalHistogram (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) : levelAssemblyPhysicalHistogram cones frees data ret escape = (
  fun tag => selectionSize frees.elements
    (fun f => ret ≠ some f ∧ levelFreeRefinedKey cones frees data escape.val ret f = tag)
) := by rfl
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem publication_final_value_levelAssemblyFullRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) : levelAssemblyFullRefinedWeight cones frees data ret histogram = (
  ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun escape =>
    if levelAssemblyFullHistogram cones frees data ret escape = histogram then (1 : Int) else 0)).sum
) := by rfl
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem publication_final_value_levelAssemblyPhysicalRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) : levelAssemblyPhysicalRefinedWeight cones frees data ret histogram = (
  ((levelFreeEscapeBitsListing cones frees data ret).elements.map (fun escape =>
    if levelAssemblyPhysicalHistogram cones frees data ret escape = histogram then (1 : Int) else 0)).sum
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyFullRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram = (
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
    (fixedFocusAssemblyFullRefinedWeight cones frees forest allowed ret key histogram)).sum
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_value_fixedFocusAssemblyPhysicalRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram = (
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyPhysicalRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
) := by rfl
end
section
variable {C : Type u} {F : Type v}
theorem publication_final_value_rawFocusAssemblyFullRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : rawFocusAssemblyFullRefinedTable cones frees focus allowed ret key histogram = (
  by
   classical
   exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
     if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
       levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
) := by rfl
end
section
variable {C : Type u} {F : Type v}
theorem publication_final_value_rawFocusAssemblyPhysicalRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : rawFocusAssemblyPhysicalRefinedTable cones frees focus allowed ret key histogram = (
  by
   classical
   exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
     if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
       levelAssemblyPhysicalRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum
) := by rfl
end
section
variable {C : Type u} {F : Type w}
theorem publication_final_plain_key_none (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) : levelAssemblyPlainKey cones frees data (none : Option F) =
      (selectionSize (sumListing cones frees).elements data.direct, 0, false) := by rfl
theorem publication_final_plain_key_some (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (r : F) : levelAssemblyPlainKey cones frees data (some r) =
      (selectionSize (sumListing cones frees).elements data.direct,
       selectionSize frees.elements (fun f => data.freeEdges f (.inr r)), decide (data.direct (.inr r))) := by rfl
theorem publication_final_return_shot_none (data : LevelAssemblyData C F) (f : F) :
    levelReturnShot data none f = false := by rfl
theorem publication_final_return_shot_some (data : LevelAssemblyData C F) (r f : F) :
    levelReturnShot data (some r) f = decide (data.freeEdges f (.inr r)) := by rfl
end
theorem publication_final_full_child_feasible {parentSize chi : Nat}
    (key : LevelFiniteRefinedKey parentSize chi) (tag : LevelBoundedDegreeShot parentSize)
    (feasible : bitValue tag.2 ≤ tag.1.val)
    (bound : tag.1.val - bitValue tag.2 < parentSize+1) :
    levelFiniteFullChildHistogram key tag =
      (key.2.1 (⟨tag.1.val - bitValue tag.2, bound⟩, tag.2)).val := by rw [levelFiniteFullChildHistogram, dite_eq_left feasible]
theorem publication_final_full_child_infeasible {parentSize chi : Nat}
    (key : LevelFiniteRefinedKey parentSize chi) (tag : LevelBoundedDegreeShot parentSize)
    (impossible : ¬ bitValue tag.2 ≤ tag.1.val) :
    levelFiniteFullChildHistogram key tag = 0 := by rw [levelFiniteFullChildHistogram, dite_eq_right impossible]
theorem publication_final_return_coordinate_first {parentSize chi : Nat}
    (key : LevelFiniteRefinedKey parentSize chi) : (levelFiniteFullReturnCoordinateKey key).1 = key.1 := by rfl
theorem publication_final_return_coordinate_histogram {parentSize chi : Nat}
    (key : LevelFiniteRefinedKey parentSize chi) (tag : LevelBoundedDegreeShot parentSize) :
    ((levelFiniteFullReturnCoordinateKey key).2.1 tag).val = levelFiniteFullChildHistogram key tag := by rfl
theorem publication_final_return_coordinate_last {parentSize chi : Nat}
    (key : LevelFiniteRefinedKey parentSize chi) : (levelFiniteFullReturnCoordinateKey key).2.2 = key.2.2 := by rfl
theorem publication_final_root_choice_mark (m x z : Nat) : levelSlotRootChoiceCount .mark m x z = m := by rfl
theorem publication_final_root_choice_child (m x z : Nat) : levelSlotRootChoiceCount .child m x z = x := by rfl
theorem publication_final_root_choice_filler (m x z : Nat) : levelSlotRootChoiceCount .filler m x z = z := by rfl
theorem publication_final_slot_coordinates_forward (k : Nat)
    (cell : LevelBoundedSlotSignatureCoordinates k) :
    ((levelBoundedSlotSignatureCoordinatesLabels k).forward cell).val =
      ⟨cell.1.val, cell.2.1.val, cell.2.2.1.val, cell.2.2.2.1, cell.2.2.2.2⟩ := by rfl
theorem publication_final_slot_coordinates_backward (k : Nat)
    (signature : LevelBoundedSlotSignature k) :
    (((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).1.val,
     ((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).2.1.val,
     ((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).2.2.1.val,
     ((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).2.2.2.1,
     ((levelBoundedSlotSignatureCoordinatesLabels k).backward signature).2.2.2.2) =
      (signature.val.size, signature.val.markCount, signature.val.childCount,
       signature.val.absorbed, signature.val.rootColor) := by rfl
theorem publication_final_slot_signature_elements (k : Nat) :
    (levelBoundedSlotSignatureExecutableListing k).elements =
      (levelBoundedSlotSignatureCoordinatesListing k).elements.map
        (levelBoundedSlotSignatureCoordinatesLabels k).forward := by rfl
theorem publication_final_slot_color_elements : levelSlotRootColorListing.elements = [.mark,.child,.filler] := by rfl
theorem publication_final_source_read_at {A : Type u} (size : Nat) (word : List A)
    (width : word.length = size) (index : Fin size) (bound : index.val < word.length) :
    layerProductionReadWord size word width index = word[index.val]'bound := by rfl
theorem publication_final_source_mask_forward (size : Nat) (word : LayerProductionSourceMask size) :
    (layerProductionSourceMaskLabels size).forward word = layerProductionReadWord size word.val word.property := by rfl
theorem publication_final_source_mask_backward (size : Nat) (mask : Fin size → Bool) :
    ((layerProductionSourceMaskLabels size).backward mask).val = List.ofFn mask := by rfl
theorem publication_final_source_raw_forward (size : Nat) (cache : LayerPlainProductionCacheData (Fin size))
    (record : LayerProductionSourceRawRecord size cache) :
    (layerProductionSourceRawRecordLabels size cache).forward record =
      (((layerProductionSourceMaskLabels size).forward record.fst.fst, record.fst.snd), record.snd) := by rfl
theorem publication_final_source_raw_backward (size : Nat) (cache : LayerPlainProductionCacheData (Fin size))
    (record : LayerPlainProductionRawRecord cache) :
    (layerProductionSourceRawRecordLabels size cache).backward record =
      (((layerProductionSourceMaskLabels size).backward record.fst.fst, record.fst.snd), record.snd) := by rfl
theorem publication_final_source_record_forward (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) (record : LayerProductionSourceRecord size focus cache) :
    ((layerProductionSourceRecordLabels size focus cache).forward record).val =
      (layerProductionSourceRawRecordLabels size cache).forward record.val := by rfl
theorem publication_final_source_record_backward (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size))
    (record : LayerPlainProductionRecord (finListing size) focus cache) :
    ((layerProductionSourceRecordLabels size focus cache).backward record).val =
      (layerProductionSourceRawRecordLabels size cache).backward record.val := by rfl
theorem publication_final_source_mask_elements (size : Nat) :
    (layerProductionSourceMaskListing size).elements.map Subtype.val = layerProductionBooleanWords size := by
  unfold layerProductionSourceMaskListing LayerProductionSourceMask
  rw [List.map_map]
  change (layerProductionBooleanWords size).attach.map Subtype.val = _
  rw [List.attach_map_subtype_val]

section
variable {A B : Type}
theorem publication_final_effective_function_elements
    (domain : ElectionMSOEffectiveFinite A) (codomain : ElectionMSOEffectiveFinite B) (defaultValue : B) :
    (electionMSOEffectiveFunction domain codomain defaultValue).listing.elements =
      @piCandidates A (fun _ => B) domain.equality (fun _ => codomain.listing.elements)
        (fun _ => defaultValue) domain.listing.elements := by rfl
theorem publication_final_effective_function_equality
    (domain : ElectionMSOEffectiveFinite A) (codomain : ElectionMSOEffectiveFinite B) (defaultValue : B) :
    (electionMSOEffectiveFunction domain codomain defaultValue).equality =
      electionMSOEffectiveFunctionEquality domain.listing codomain.equality := by rfl
theorem publication_final_function_equality_unique (domain : FiniteListing A) (equality : DecidableEq B)
    (other : DecidableEq (A → B)) : electionMSOEffectiveFunctionEquality domain equality = other := by exact Subsingleton.elim _ _
end
section
variable {A : Type u} {B : A → Type w}
theorem publication_final_pi_set_at [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) :
    piSet g a b a = b := by exact pi_set_at g a b
theorem publication_final_pi_set_other [DecidableEq A] (g : ∀ a, B a) (a : A) (b : B a) (x : A)
    (different : x ≠ a) : piSet g a b x = g x := by exact pi_set_other g a b x different
theorem publication_final_pi_listing_elements (domain : FiniteListing A) (fibers : ∀ a, FiniteListing (B a))
    (defaultValue : ∀ a, B a) : (piListing domain fibers defaultValue).elements =
      piCandidates (fun a => (fibers a).elements) defaultValue domain.elements := by rfl

theorem publication_final_computable_pi_listing_elements [DecidableEq A] (domain : FiniteListing A)
    (fibers : ∀ a, FiniteListing (B a)) (fallback : ∀ a, B a) :
    (computablePiListing domain fibers fallback).elements =
      piCandidates (fun a => (fibers a).elements) fallback domain.elements := by rfl
end
theorem publication_final_mso_boolean_elements : electionMSOBoolListing.elements = [false,true] := by rfl
section
variable {I : Type u}
theorem publication_final_composition_vector_value [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) (i : I) (bound : classes.elements.idxOf i < row.val.length) :
    (numericCompositionVector total classes row i).val = row.val[classes.elements.idxOf i]'bound := by rfl
theorem publication_final_composition_population_value [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) :
    (numericCompositionPopulation total classes row).val = numericCompositionVector total classes row := by rfl
end
theorem publication_final_product_elements {A : Type u} {B : Type w}
    (first : FiniteListing A) (second : FiniteListing B) :
    (productListing first second).elements = listProduct first.elements second.elements := by rfl
theorem publication_final_boolean_elements : boolListing.elements = [false,true] := by rfl
section
variable {V : Type u} {W : Type v} {I : Type w}
theorem publication_final_native_listing_forward [DecidableEq V] (vertices : FiniteListing V) (vertex : V) :
    ((nativeListingLabels vertices).forward vertex).val = vertices.elements.idxOf vertex := by rfl
theorem publication_final_native_listing_backward [DecidableEq V] (vertices : FiniteListing V)
    (index : Fin vertices.elements.length) (bound : index.val < vertices.elements.length) :
    (nativeListingLabels vertices).backward index = vertices.elements[index.val]'bound := by rfl
theorem publication_final_native_equal_size_value [DecidableEq V] [DecidableEq W]
    (source : FiniteListing V) (target : FiniteListing W) (same : source.elements.length=target.elements.length) :
    nativeEqualSizeLabels source target same =
      (nativeListingLabels source).trans ((finLabelIso same).trans (nativeListingLabels target).symm) := by rfl
theorem publication_final_native_tag_fiber_values [DecidableEq I] (vertices : FiniteListing V) (tag : V → I) (color : I) :
    (nativeTagFiberListing vertices tag color).elements.map Subtype.val =
      vertices.elements.filter (fun vertex => decide (tag vertex=color)) := by
  unfold nativeTagFiberListing TagFiber
  rw [List.map_map]
  change (vertices.elements.filter (fun vertex => decide (tag vertex=color))).attach.map Subtype.val = _
  rw [List.attach_map_subtype_val]

end
section
variable {I : Type u} {C : Type w}
theorem publication_final_tag_coordinates_color (tag : I → C) (vertex : I) :
    ((tagFiberCoordinates tag).forward vertex).fst = tag vertex := by rfl
theorem publication_final_tag_coordinates_vertex (tag : I → C) (vertex : I) :
    ((tagFiberCoordinates tag).forward vertex).snd.val = vertex := by rfl
theorem publication_final_tag_coordinates_backward (tag : I → C) (point : Sigma (TagFiber tag)) :
    (tagFiberCoordinates tag).backward point = point.snd.val := by rfl
end
section
variable {C : Type w} {A : C → Type u} {B : C → Type z}
theorem publication_final_fiberwise_forward (labels : ∀ c, LabelIso (A c) (B c)) (point : Sigma A) :
    (fiberwiseLabelIso labels).forward point = ⟨point.fst,(labels point.fst).forward point.snd⟩ := by rfl
theorem publication_final_fiberwise_backward (labels : ∀ c, LabelIso (A c) (B c)) (point : Sigma B) :
    (fiberwiseLabelIso labels).backward point = ⟨point.fst,(labels point.fst).backward point.snd⟩ := by rfl
end
theorem publication_final_fin_cast_forward {first second : Nat} (same : first=second) (point : Fin first) :
    ((finLabelIso same).forward point).val = point.val := by rfl
theorem publication_final_fin_cast_backward {first second : Nat} (same : first=second) (point : Fin second) :
    ((finLabelIso same).backward point).val = point.val := by rfl
section

theorem publication_final_case_firstExitLayer_zero  (hit : Fin 0 → Bool) : firstExitLayer  0 hit = (
  none
) := by rfl
end
section

theorem publication_final_case_firstExitLayer_succ  (depth : Nat) (hit : Fin (depth+1) → Bool) : firstExitLayer  (depth+1) hit = (
  if hit 0 = true then some 0 else
        (firstExitLayer depth (fun i => hit i.succ)).map Fin.succ
) := by rfl
end
section

theorem publication_final_case_levelSlotRootMarkFlag_mark   : levelSlotRootMarkFlag  .mark = (
  true
) := by rfl
end
section

theorem publication_final_case_levelSlotRootMarkFlag_child   : levelSlotRootMarkFlag  .child = (
  false
) := by rfl
end
section

theorem publication_final_case_levelSlotRootMarkFlag_filler   : levelSlotRootMarkFlag  .filler = (
  false
) := by rfl
end
section

theorem publication_final_case_levelSlotRootChildFlag_mark   : levelSlotRootChildFlag  .mark = (
  false
) := by rfl
end
section

theorem publication_final_case_levelSlotRootChildFlag_child   : levelSlotRootChildFlag  .child = (
  true
) := by rfl
end
section

theorem publication_final_case_levelSlotRootChildFlag_filler   : levelSlotRootChildFlag  .filler = (
  false
) := by rfl
end
section
variable {V : Type u}
theorem publication_final_case_levelSequentialSlotLabelFactor_nil (mu chi phi : Nat) (present : Bool)  : levelSequentialSlotLabelFactor mu chi phi present [] = (
  1
) := by rfl
end
section
variable {V : Type u}
theorem publication_final_case_levelSequentialSlotLabelFactor_cons (mu chi phi : Nat) (present : Bool) (signature : LevelSlotSignature) (rest : List LevelSlotSignature) : levelSequentialSlotLabelFactor mu chi phi present (signature::rest) = (
  levelSlotMasterLabelFactor mu chi phi signature.size signature.markCount signature.childCount
    signature.absorbed present signature.rootColor *
  levelSequentialSlotLabelFactor (mu - signature.markCount) (chi - signature.childCount)
    (phi - levelSlotSignatureFiller signature) present rest
) := by rfl
end
section
variable {A : Type u} {B : Type w}
theorem publication_final_case_functionCandidates_nil [DecidableEq A] (values : List B) (defaultValue : B)  : functionCandidates values defaultValue ([] : List A) = (
  [fun _ => defaultValue]
) := by rfl
end
section
variable {A : Type u} {B : Type w}
theorem publication_final_case_functionCandidates_cons [DecidableEq A] (values : List B) (defaultValue : B) (a : A) (xs : List A) : functionCandidates values defaultValue (a::xs) = (
  (functionCandidates values defaultValue xs).flatMap
        (fun g => values.map (fun b x => if x = a then b else g x))
) := by rfl
end
section
variable {A : Type u} {B : A → Type w}
theorem publication_final_case_piCandidates_nil [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a)  : piCandidates values defaultValue [] = (
  [defaultValue]
) := by rfl
end
section
variable {A : Type u} {B : A → Type w}
theorem publication_final_case_piCandidates_cons [DecidableEq A] (values : ∀ a, List (B a)) (defaultValue : ∀ a, B a) (a : A) (xs : List A) : piCandidates values defaultValue (a::xs) = (
  (piCandidates values defaultValue xs).flatMap
        (fun g => (values a).map (fun b => piSet g a b))
) := by rfl
end
section

theorem publication_final_case_numericWeakCompositions_zero  (total : Nat) : numericWeakCompositions  0 total = (
  if total = 0 then [[]] else []
) := by rfl
end
section

theorem publication_final_case_numericWeakCompositions_one  (total : Nat) : numericWeakCompositions  1 total = (
  [[total]]
) := by rfl
end
section

theorem publication_final_case_numericWeakCompositions_step  (arity total : Nat) : numericWeakCompositions  (arity+2) total = (
  (List.range (total + 1)).flatMap (fun first =>
        (numericWeakCompositions (arity + 1) (total - first)).map (fun rest => first :: rest))
) := by rfl
end
section
variable {V : Type u}
theorem publication_final_case_listNatMaximum_nil   : listNatMaximum  [] = (
  0
) := by rfl
end
section
variable {V : Type u}
theorem publication_final_case_listNatMaximum_cons  (n : Nat) (ns : List Nat) : listNatMaximum  (n::ns) = (
  max n (listNatMaximum ns)
) := by rfl
end
section

theorem publication_final_case_layerConePickerFold_nil   : layerConePickerFold  [] = (
  [((0, 0, 0), 1)]
) := by rfl
end
section

theorem publication_final_case_layerConePickerFold_cons  (kind : LayerConePickerKind) (rest : List LayerConePickerKind) : layerConePickerFold  (kind::rest) = (
  layerConePickerConvolve (layerConePickerFold rest) (layerConePickerCells kind)
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_case_layerPlainProductionChildRequests_nil (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : LayerPlainProductionDescendingChild cones focus parent →
      LayerPlainProductionMemo focus → FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus) (memo : LayerPlainProductionMemo focus) : layerPlainProductionChildRequests cones focus parent query [] memo = (
  ([], memo)
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_case_layerPlainProductionChildRequests_cons (cones : FiniteListing C)
    (focus : C → Option C) (parent : LayerPlainProductionCacheData C)
    (query : LayerPlainProductionDescendingChild cones focus parent →
      LayerPlainProductionMemo focus → FiniteWeightedTable (Nat × Nat × Bool) × LayerPlainProductionMemo focus) (entry : LayerPlainProductionDescendingChild cones focus parent × Int) (rest : FiniteWeightedTable (LayerPlainProductionDescendingChild cones focus parent)) (memo : LayerPlainProductionMemo focus) : layerPlainProductionChildRequests cones focus parent query (entry::rest) memo = (
  let queried := query entry.fst memo
  let suffix := layerPlainProductionChildRequests cones focus parent query rest queried.snd
  (weightedTableScale entry.snd (weightedTablePushforward (layerPlainKeyShift entry.fst.val.snd) queried.fst) ++
    suffix.fst, suffix.snd)
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_case_layerPlainProductionMemoFind_nil (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C)  : layerPlainProductionMemoFind cones focus cache [] = (
  none
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_case_layerPlainProductionMemoFind_cons (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (entry : LayerPlainProductionMemoEntry focus) (rest : LayerPlainProductionMemo focus) : layerPlainProductionMemoFind cones focus cache (entry::rest) = (
  if layerPlainProductionEncodeCache cones entry.cache = layerPlainProductionEncodeCache cones cache then
    some entry.table
  else layerPlainProductionMemoFind cones focus cache rest
) := by rfl
end
section

theorem publication_final_case_layerRefinedProductionClassesRawTable_nil (targets : Nat) (eligible : Bool)  : layerRefinedProductionClassesRawTable targets eligible [] = (
  [(([], 0), 1)]
) := by rfl
end
section

theorem publication_final_case_layerRefinedProductionClassesRawTable_cons (targets : Nat) (eligible : Bool) (entry : (Nat × Bool) × Nat) (rest : LayerRefinedProductionClasses) : layerRefinedProductionClassesRawTable targets eligible (entry::rest) = (
  weightedTableBind
    (layerRefinedProductionDegreeClassTable entry.fst.fst entry.snd targets entry.fst.snd eligible)
    (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first)
      (layerRefinedProductionClassesRawTable targets eligible rest))
) := by rfl
end
section

theorem publication_final_case_layerRefinedProductionEscapeRawTable_nil   : layerRefinedProductionEscapeRawTable  [] = (
  [(([], 0), 1)]
) := by rfl
end
section

theorem publication_final_case_layerRefinedProductionEscapeRawTable_cons  (head : (Nat × Bool) × Nat) (tail : LayerRefinedProductionClasses) : layerRefinedProductionEscapeRawTable  (head::tail) = (
  weightedTableBind
        (layerRefinedProductionEscapeClassTable head.fst.fst head.snd head.fst.snd)
        (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first)
          (layerRefinedProductionEscapeRawTable tail))
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_case_layerRefinedProductionChildRequests_nil (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (query : LayerRefinedProductionDescendingChild cones focus ownerWidth parent →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth) (memo : LayerRefinedProductionMemo cones focus ownerWidth) : layerRefinedProductionChildRequests cones focus ownerWidth parent query [] memo = (
  ([], memo)
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_case_layerRefinedProductionChildRequests_cons (cones : FiniteListing C)
    (focus : C → Option C) (ownerWidth : Nat) (parent : LayerRefinedProductionCacheData C)
    (query : LayerRefinedProductionDescendingChild cones focus ownerWidth parent →
      LayerRefinedProductionMemo cones focus ownerWidth →
        FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth) (entry : LayerRefinedProductionDescendingChild cones focus ownerWidth parent × Int) (rest : FiniteWeightedTable (LayerRefinedProductionDescendingChild cones focus ownerWidth parent)) (memo : LayerRefinedProductionMemo cones focus ownerWidth) : layerRefinedProductionChildRequests cones focus ownerWidth parent query (entry::rest) memo = (
  let queried := query entry.fst memo
  let suffix := layerRefinedProductionChildRequests cones focus ownerWidth parent query rest queried.snd
  (weightedTableScale entry.snd
    (weightedTablePushforward (layerRefinedProductionOutputShift entry.fst.val.snd) queried.fst) ++
      suffix.fst, suffix.snd)
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_case_layerRefinedProductionMemoFind_nil (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)  : layerRefinedProductionMemoFind cones focus ownerWidth cache [] = (
  none
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_case_layerRefinedProductionMemoFind_cons (cones : FiniteListing C) (focus : C → Option C)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C) (entry : LayerRefinedProductionMemoEntry cones focus ownerWidth) (rest : LayerRefinedProductionMemo cones focus ownerWidth) : layerRefinedProductionMemoFind cones focus ownerWidth cache (entry::rest) = (
  if layerRefinedProductionEncodeCache cones entry.cache = layerRefinedProductionEncodeCache cones cache then
    some entry.table
  else layerRefinedProductionMemoFind cones focus ownerWidth cache rest
) := by rfl
end
section

theorem publication_final_case_layerProductionBooleanWords_zero   : layerProductionBooleanWords  0 = (
  [[]]
) := by rfl
end
section

theorem publication_final_case_layerProductionBooleanWords_succ  (size : Nat) : layerProductionBooleanWords  (size+1) = (
  boolListing.elements.flatMap (fun head =>
        (layerProductionBooleanWords size).map (List.cons head))
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_unfold_layerPlainProductionMemoEvaluate_hit [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (memo : LayerPlainProductionMemo focus) (table : FiniteWeightedTable (Nat × Nat × Bool)) (found : layerPlainProductionMemoFind cones focus cache memo=some table) : layerPlainProductionMemoEvaluate cones focus cache valid memo = (table,memo) := by rw [layerPlainProductionMemoEvaluate, found] <;> rfl
theorem publication_final_unfold_layerPlainProductionMemoEvaluate_miss [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (memo : LayerPlainProductionMemo focus) (missing : layerPlainProductionMemoFind cones focus cache memo=none) : layerPlainProductionMemoEvaluate cones focus cache valid memo = (
  let queried := layerPlainProductionChildRequests cones focus cache
    (fun child nextMemo => layerPlainProductionMemoEvaluate cones focus child.val.fst child.property.1 nextMemo)
    (layerPlainProductionCompactChildTable cones focus cache valid) memo
  let table := weightedTableCompact (layerPlainProductionZeroTable cones cache ++ queried.fst)
  (table, ⟨cache, valid, table⟩ :: queried.snd)
) := by rw [layerPlainProductionMemoEvaluate, missing] <;> rfl
end
section
variable {C : Type u}
theorem publication_final_unfold_layerPlainProductionRecursiveLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) : layerPlainProductionRecursiveLookup cones focus cache valid key = (
  layerPlainProductionZeroLookup cones cache key +
    layerPlainProductionPrunedLookupStep cones focus cache valid
      (fun child childValid leaf =>
        if smaller : layerPlainProductionCacheRemaining cones child <
            layerPlainProductionCacheRemaining cones cache then
          layerPlainProductionRecursiveLookup cones focus child childValid leaf
        else 0) key
) := by rw [layerPlainProductionRecursiveLookup]
end
section
variable {C : Type u} {F : Type}
theorem publication_final_unfold_layerRefinedProductionRecursiveTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) : layerRefinedProductionRecursiveTable cones focus ownerWidth cache valid = (
  weightedTableCompact
    (layerRefinedProductionZeroTable cones cache ++
      weightedTableBind (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid)
        (fun child => weightedTablePushforward (layerRefinedProductionOutputShift child.val.snd)
          (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst child.property.1)))
) := by rw [layerRefinedProductionRecursiveTable]
end
section
variable {C : Type u}
theorem publication_final_unfold_layerRefinedProductionPrunedMemoEvaluate_hit [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth) (table : FiniteWeightedTable LayerRefinedProductionOutputKey) (found : layerRefinedProductionMemoFind cones focus ownerWidth cache memo=some table) : layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo = (table,memo) := by rw [layerRefinedProductionPrunedMemoEvaluate, found] <;> rfl
theorem publication_final_unfold_layerRefinedProductionPrunedMemoEvaluate_miss [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth) (missing : layerRefinedProductionMemoFind cones focus ownerWidth cache memo=none) : layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo = (
  let queried := layerRefinedProductionChildRequests cones focus ownerWidth cache
    (fun child nextMemo => layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth
      child.val.fst child.property.1 nextMemo)
    (layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid) memo
  let table := weightedTableCompact (layerRefinedProductionZeroTable cones cache ++ queried.fst)
  (table, ⟨cache, valid, table⟩ :: queried.snd)
) := by rw [layerRefinedProductionPrunedMemoEvaluate, missing] <;> rfl
end
section
variable {V : Type u} {W : Type v} {I : Type w}
theorem publication_final_native_tag_labels_value [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (source : FiniteListing V) (target : FiniteListing W) (sourceTag : V → I) (targetTag : W → I)
    (same : ∀ color, (source.elements.filter (fun vertex => decide (sourceTag vertex = color))).length =
      (target.elements.filter (fun vertex => decide (targetTag vertex = color))).length)
    (buckets : ∀ color, (nativeTagFiberListing source sourceTag color).elements.length =
      (nativeTagFiberListing target targetTag color).elements.length) :
    (nativeEqualTagLabels source target sourceTag targetTag same).val =
      (tagFiberCoordinates sourceTag).trans
        ((fiberwiseLabelIso (fun color => nativeEqualSizeLabels
          (nativeTagFiberListing source sourceTag color) (nativeTagFiberListing target targetTag color)
          (buckets color))).trans (tagFiberCoordinates targetTag).symm) := by
  dsimp only [nativeEqualTagLabels]
  congr 20
  funext color
  congr 20 <;> exact Subsingleton.elim _ _

end
theorem publication_final_distinct_children_nil :
    layerFocusShapeDistinctChildren [] = [] := by rfl
theorem publication_final_distinct_children_present (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode)
    (present : child ∈ layerFocusShapeDistinctChildren children) :
    layerFocusShapeDistinctChildren (child::children) = layerFocusShapeDistinctChildren children := by simp [layerFocusShapeDistinctChildren, present]
theorem publication_final_distinct_children_absent (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode)
    (absent : child ∉ layerFocusShapeDistinctChildren children) :
    layerFocusShapeDistinctChildren (child::children) = child::layerFocusShapeDistinctChildren children := by simp [layerFocusShapeDistinctChildren, absent]
section
variable {C : Type u}
theorem publication_final_value_layerRefinedProductionRecursiveChildObservation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat)
    (child : LayerRefinedProductionDescendingChild cones focus ownerWidth parent) : layerRefinedProductionRecursiveChildObservation cones focus ownerWidth parent key histogram child = (
  layerPlainProductionShiftLookup child.val.snd key
    (fun leaf => weightedTableObservation
      (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst child.property.1)
      (layerRefinedProductionOutputTest leaf histogram))
) := by rfl
end
section
variable {C : Type u}
theorem publication_final_value_layerPlainProductionChildObservation (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool)
    (child : LayerPlainProductionDescendingChild cones focus cache) : layerPlainProductionChildObservation cones focus cache lookup key child = (
  layerPlainProductionShiftLookup child.val.snd key (lookup child.val.fst child.property.1)
) := by rfl
end
section

theorem publication_final_value_layerFocusShapeChildPermutationWeight (children : List LayerFocusShapeCode)
                (equal : LayerFocusShapeCode → LayerFocusShapeCode → Bool)
                (correct : ∀ first second, equal first second = true ↔ first = second) :
                layerFocusShapeChildPermutationWeight children =
                  ((layerFocusShapeDistinctChildren children).map (fun code =>
                    Factorial (children.countP (fun child => equal child code)))).prod := by
  classical
  have agree (first second : LayerFocusShapeCode) : equal first second = decide (first = second) := by
    by_cases same : first = second
    · have yes := (correct first second).mpr same
      rw [yes]
      simp [same]
    · have no : equal first second = false := by
        cases result : equal first second with
        | false => rfl
        | true => exact False.elim (same ((correct first second).mp result))
      simp [no, same]
  simp only [layerFocusShapeChildPermutationWeight, agree]

end
section
variable {C : Type u}
theorem publication_final_value_layerFocusShapeLabelAllocation [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) : layerFocusShapeLabelAllocation code cones targetTag same = (
  nativeEqualTagLabels (layerFocusShapeVertexListing code) cones (layerFocusShapeClassTag code) targetTag same
) := by rfl
end
theorem publication_final_case_layerConePickerRegimeKey_first  : layerConePickerRegimeKey .first = ((0,0,1)) := by rfl
theorem publication_final_case_layerConePickerRegimeKey_unconstrained (direct : Bool) : layerConePickerRegimeKey (.unconstrained direct) = ((1,0,bitValue direct)) := by rfl
theorem publication_final_case_layerConePickerRegimeKey_pinned (direct : Bool) : layerConePickerRegimeKey (.pinned direct) = ((0,1,bitValue direct)) := by rfl
theorem publication_final_case_layerConePickerRegimeKey_singleton  : layerConePickerRegimeKey .singleton = ((0,0,0)) := by rfl
theorem publication_final_case_layerFocusShapeCodes_zero  : layerFocusShapeCodes 0 = (([] : List LayerFocusShapeCode)) := by rfl
theorem publication_final_case_layerFocusShapeCodes_succ (size : Nat) : layerFocusShapeCodes (size+1) = ((layerFocusShapeChildMultisets (layerFocusShapePool size) size).map LayerFocusShapeCode.node) := by rfl
theorem publication_final_case_layerFocusShapeNonrootAddresses_node (children : List LayerFocusShapeCode) : layerFocusShapeNonrootAddresses (.node children) = (layerFocusShapeChildAddresses 0 children) := by rfl
theorem publication_final_case_layerFocusShapePool_zero  : layerFocusShapePool 0 = (([] : List LayerFocusShapeCode)) := by rfl
theorem publication_final_case_layerFocusShapePool_succ (size : Nat) : layerFocusShapePool (size+1) = (layerFocusShapePool size ++ (layerFocusShapeChildMultisets (layerFocusShapePool size) size).map LayerFocusShapeCode.node) := by rfl
theorem publication_final_case_layerFocusShapeChildMultisets_nil (budget : Nat) : layerFocusShapeChildMultisets [] budget = (if budget=0 then [[]] else []) := by rfl
theorem publication_final_case_layerFocusShapeChildMultisets_cons (child : LayerFocusShapeCode) (pool : List LayerFocusShapeCode) (budget : Nat) : layerFocusShapeChildMultisets (child::pool) budget = ((List.range (budget / layerFocusShapeSize child + 1)).flatMap (fun count => (layerFocusShapeChildMultisets pool (budget-count*layerFocusShapeSize child)).map (fun rest => List.replicate count child ++ rest))) := by rfl
theorem publication_final_case_layerFocusShapeSize_node (children : List LayerFocusShapeCode) : layerFocusShapeSize (.node children) = (1+layerFocusShapeChildrenSize children) := by rfl
theorem publication_final_case_layerFocusShapeChildrenSize_nil  : layerFocusShapeChildrenSize [] = (0) := by rfl
theorem publication_final_case_layerFocusShapeChildrenSize_cons (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode) : layerFocusShapeChildrenSize (child::children) = (layerFocusShapeSize child+layerFocusShapeChildrenSize children) := by rfl
theorem publication_final_case_layerFocusShapeAddresses_node (children : List LayerFocusShapeCode) : layerFocusShapeAddresses (.node children) = ([] :: layerFocusShapeChildAddresses 0 children) := by rfl
theorem publication_final_case_layerFocusShapeChildAddresses_nil (next : Nat) : layerFocusShapeChildAddresses next [] = (([] : List (List Nat))) := by rfl
theorem publication_final_case_layerFocusShapeChildAddresses_cons (next : Nat) (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode) : layerFocusShapeChildAddresses next (child::children) = ((layerFocusShapeAddresses child).map (fun path => next::path) ++ layerFocusShapeChildAddresses (next+1) children) := by rfl
theorem publication_final_case_layerFocusShapeAutomorphismWeight_node (children : List LayerFocusShapeCode) : layerFocusShapeAutomorphismWeight (.node children) = (layerFocusShapeChildPermutationWeight children * layerFocusShapeChildAutomorphismProduct children) := by rfl
theorem publication_final_case_layerFocusShapeChildAutomorphismProduct_nil  : layerFocusShapeChildAutomorphismProduct [] = (1) := by rfl
theorem publication_final_case_layerFocusShapeChildAutomorphismProduct_cons (child : LayerFocusShapeCode) (children : List LayerFocusShapeCode) : layerFocusShapeChildAutomorphismProduct (child::children) = (layerFocusShapeAutomorphismWeight child * layerFocusShapeChildAutomorphismProduct children) := by rfl
theorem publication_final_first_cell_value (targets : Nat) (oldClass eligible : Bool) :
          (layerPlainProductionFirstCell targets oldClass eligible).val = (oldClass,false) := by rfl
theorem publication_final_fallback_row_value (total targets : Nat) (oldClass eligible : Bool)
          (cell : LayerPlainProductionCell targets oldClass eligible) :
          ((layerPlainPrunedRowFallback total targets oldClass eligible).val cell).val =
            (if cell = layerPlainProductionFirstCell targets oldClass eligible then total else 0) := by rfl
theorem publication_final_bareiss_select_read_none (size pivot : Nat) (array : List (List Int))
    (read : electionT2BareissSourceRead array pivot pivot = none) :
    electionT2BareissSourceSelect size pivot array = none := by simp [electionT2BareissSourceSelect, read]
theorem publication_final_bareiss_select_diagonal (size pivot : Nat) (array : List (List Int))
    (diagonal : Int) (read : electionT2BareissSourceRead array pivot pivot = some diagonal) (nonzero : diagonal≠0) :
    electionT2BareissSourceSelect size pivot array = some (some (array,1)) := by simp [electionT2BareissSourceSelect, read, nonzero]
theorem publication_final_bareiss_select_find_none (size pivot : Nat) (array : List (List Int))
    (read : electionT2BareissSourceRead array pivot pivot = some 0) (find : electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array = none) :
    electionT2BareissSourceSelect size pivot array = none := by simp [electionT2BareissSourceSelect, read, find]
theorem publication_final_bareiss_select_no_pivot (size pivot : Nat) (array : List (List Int))
    (read : electionT2BareissSourceRead array pivot pivot = some 0) (find : electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array = some none) :
    electionT2BareissSourceSelect size pivot array = some none := by simp [electionT2BareissSourceSelect, read, find]
theorem publication_final_bareiss_select_swap_none (size pivot : Nat) (array : List (List Int))
    (row : Nat) (read : electionT2BareissSourceRead array pivot pivot = some 0) (find : electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array = some (some row)) (swap : electionT2BareissSourceSwap array pivot row = none) :
    electionT2BareissSourceSelect size pivot array = none := by simp [electionT2BareissSourceSelect, read, find, swap]
theorem publication_final_bareiss_select_swap_some (size pivot : Nat) (array : List (List Int))
    (row : Nat) (selected : List (List Int)) (read : electionT2BareissSourceRead array pivot pivot = some 0) (find : electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array = some (some row)) (swap : electionT2BareissSourceSwap array pivot row = some selected) :
    electionT2BareissSourceSelect size pivot array = some (some (selected,-1)) := by simp [electionT2BareissSourceSelect, read, find, swap]
theorem publication_final_scc_word_every (word : List Nat) :
    electionSCCSourceWordCount .every word = electionAllValidSourceWordCount word := by rfl
theorem publication_final_scc_word_some (word : List Nat) :
    electionSCCSourceWordCount .some word = electionSomeSourceWordCount word := by rfl
theorem publication_final_block_counter_row (word : List (Nat × List Nat)) :
    electionT2EqSourceBlockCounterRow word =
      if word.length=1 then [(word.headD (0,[]),1)] else
        if electionT2EqSourceUnitBlockGuard word then
          weightedTablePushforward electionT2UnitPayloadNode (standaloneValidHeaderBlockRow (electionT2EqFixedMasses word))
        else electionT2EqSourceGenericBlockOutputTable (finListing word.length) (fun i => word[i.val]'i.isLt) := by rfl
theorem publication_final_zero_histogram_index {U : Type} (vertices : FiniteListing U) : 0 < vertices.elements.length+1 := by omega
theorem publication_final_literal_level_zero_bound (size : Nat) : 0 < size+3 := by omega
theorem publication_final_literal_level_one_bound (size : Nat) : 1 < size+3 := by omega
theorem publication_final_literal_level_two_bound (size : Nat) : 2 < size+3 := by omega
theorem publication_final_marked_step_skip {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (skip : standaloneValidHeaderFMMMarkedSkip n k i) :
    standaloneValidHeaderFMMMarkedStep dag marked n k i current = (
        current
    ) := by simp [standaloneValidHeaderFMMMarkedStep, skip]
theorem publication_final_marked_step_neither {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (skip : ¬standaloneValidHeaderFMMMarkedSkip n k i) (isolate : ¬1≤i) (lower : ¬k<n) :
    standaloneValidHeaderFMMMarkedStep dag marked n k i current = (
        current
    ) := by simp [standaloneValidHeaderFMMMarkedStep, skip, isolate, lower]
theorem publication_final_marked_step_isolated {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (skip : ¬standaloneValidHeaderFMMMarkedSkip n k i) (isolate : 1≤i) (lower : ¬k<n) :
    standaloneValidHeaderFMMMarkedStep dag marked n k i current = (
        let child := dag (n-k) current.2
        (standaloneValidHeaderFMMMarkedIsolatedRows n k i child.1 current.1,child.2)
    ) := by simp [standaloneValidHeaderFMMMarkedStep, skip, isolate, lower]
theorem publication_final_marked_step_remainder {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (skip : ¬standaloneValidHeaderFMMMarkedSkip n k i) (isolate : ¬1≤i) (lower : k<n) :
    standaloneValidHeaderFMMMarkedStep dag marked n k i current = (
        let child := marked (n-k) current.2
        (standaloneValidHeaderFMMMarkedRemainderRows n k i child.1 current.1,child.2)
    ) := by simp [standaloneValidHeaderFMMMarkedStep, skip, isolate, lower]
theorem publication_final_marked_step_both {S : Type} (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S)
    (skip : ¬standaloneValidHeaderFMMMarkedSkip n k i) (isolate : 1≤i) (lower : k<n) :
    standaloneValidHeaderFMMMarkedStep dag marked n k i current = (
        let child := dag (n-k) current.2
        let isolated := (standaloneValidHeaderFMMMarkedIsolatedRows n k i child.1 current.1,child.2)
        let tail := marked (n-k) isolated.2
        (standaloneValidHeaderFMMMarkedRemainderRows n k i tail.1 isolated.1,tail.2)
    ) := by simp [standaloneValidHeaderFMMMarkedStep, skip, isolate, lower]
theorem publication_final_a_row_nil (n c : Nat) (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMARowQuery n ([],c) table state = (table,state) := by rfl
theorem publication_final_a_row_cons (n k g c : Nat) (rest : List (Nat × Nat))
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMARowQuery n ((k,g)::rest,c) table state =
      let labels := (flatMarkedLabelsNative (n-2) (flatMarkedLabelGroups ((k,g)::rest) c)).getD 0
      let core := standaloneEverywhereFlatStrongQuery c state.dag
      let shells := standaloneValidHeaderFMMShellQuery ((k,g)::rest) c 0 true ⟨core.2,state.ssd⟩
      let base := labels*core.1.toNat*shells.1
      let cone := standaloneValidHeaderFMMConeDegreeQuery (1+k) shells.2
      (standaloneValidHeaderFMMAMerge base cone.1 table,cone.2) := by rfl
theorem publication_final_ssd_query_hit (n : Nat) (state : StandaloneValidHeaderFMMSSDState)
    (table : StandaloneEverywhereDAGTable) (hit : state.ssd.lookup n = some table) :
    standaloneValidHeaderFMMSSDQuery n state = (table,state) := by simp [standaloneValidHeaderFMMSSDQuery, hit]
theorem publication_final_ssd_query_miss (n : Nat) (state : StandaloneValidHeaderFMMSSDState)
    (miss : state.ssd.lookup n = none) :
    standaloneValidHeaderFMMSSDQuery n state =
      let fresh := standaloneValidHeaderFMMSSDFresh n state.dag
      (fresh.1,standaloneValidHeaderFMMSSDStore n fresh.1 ⟨fresh.2,state.ssd⟩) := by simp [standaloneValidHeaderFMMSSDQuery, miss]
section
variable {Other : Type}
theorem publication_final_last_shape_nil (n : Nat) (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (empty : shape.1.reverse = []) :
    standaloneValidHeaderFMMIsLastShapeQuery n shape table cache = (table,cache) := by simp [standaloneValidHeaderFMMIsLastShapeQuery, empty]
theorem publication_final_last_shape_positive (n k g : Nat) (shape : List (Nat × Nat) × Nat) (front : List (Nat × Nat))
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (reversed : shape.1.reverse = (k,g)::front) (positive : 1≤k) :
    standaloneValidHeaderFMMIsLastShapeQuery n shape table cache =
      let core := lastCoreQuery shape.2 cache
      standaloneValidHeaderFMMIsLastRowsQuery shape.1 shape.2 (1+k)
        ((flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups front.reverse k g shape.2)).getD 0*core.1) table core.2 := by simp [standaloneValidHeaderFMMIsLastShapeQuery, reversed, positive]
theorem publication_final_last_shape_zero (n k g : Nat) (shape : List (Nat × Nat) × Nat) (front : List (Nat × Nat))
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (reversed : shape.1.reverse = (k,g)::front) (absent : ¬1≤k) :
    standaloneValidHeaderFMMIsLastShapeQuery n shape table cache = (table,cache) := by simp [standaloneValidHeaderFMMIsLastShapeQuery, reversed, absent]
theorem publication_final_m_shape_item_nil (n c : Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMMShapeItemQuery n ([],c) table cache = (table,cache) := by rfl
theorem publication_final_m_shape_item_cons (n k g c : Nat) (rest : List (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMMShapeItemQuery n ((k,g)::rest,c) table cache = standaloneValidHeaderFMMMShapeQuery n k g rest c table cache := by rfl
theorem publication_final_m_shape_nil (n k g c : Nat) (rest : List (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (empty : rest.reverse = []) :
    standaloneValidHeaderFMMMShapeQuery n k g rest c table cache =
      let prepared := standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache
      if 1≤k then standaloneValidHeaderFMMMSingleRowsQuery n k g c prepared.2.1 prepared.2.2 else prepared.2 := by simp [standaloneValidHeaderFMMMShapeQuery, empty]
theorem publication_final_m_shape_cons (n k g c lastK lastG : Nat) (rest front : List (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (reversed : rest.reverse = (lastK,lastG)::front) :
    standaloneValidHeaderFMMMShapeQuery n k g rest c table cache =
      let prepared := standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache
      standaloneValidHeaderFMMMLastSharedShapeQuery n k g front.reverse lastK lastG c prepared.1 prepared.2.1 prepared.2.2 := by simp [standaloneValidHeaderFMMMShapeQuery, reversed]
end
theorem publication_final_shell_factor_nil (c : Nat) : flatMarkedManuscriptShellFactorWord c [] = [] := by rfl
theorem publication_final_shell_factor_cons (c k g : Nat) (rest : List (Nat × Nat)) :
    flatMarkedManuscriptShellFactorWord c ((k,g)::rest) =
      let pool := c+(rest.map Prod.snd).sum
      ((flatMarkedConeNative (1+k)).toNat * flatMarkedLimboNative g pool * (2^pool-(if g=0 then 1 else 0))) ::
        flatMarkedManuscriptShellFactorWord c rest := by rfl
theorem publication_final_shape_source_zero (prefixKg : List (Nat × Nat)) : flatMarkedShapeSourceRec 0 prefixKg = [] := by rw [flatMarkedShapeSourceRec]
theorem publication_final_shape_source_succ (rem : Nat) (prefixKg : List (Nat × Nat)) :
    flatMarkedShapeSourceRec (rem+1) prefixKg =
      (if prefixKg.isEmpty then [] else [(prefixKg,rem+1)]) ++
        ((List.range rem).flatMap (fun k => (List.range (rem-k)).flatMap (fun g =>
          flatMarkedShapeSourceRec (rem-k-g) (prefixKg++[(k,g)])))) := by rw [flatMarkedShapeSourceRec]
section
variable {V : Type u}
theorem publication_final_fresh_sink_none (edges : V → V → Prop) (marks : V → Prop) (b : Option V) :
    freshSinkRelation edges marks none b = False := by rfl
theorem publication_final_fresh_sink_some_none (edges : V → V → Prop) (marks : V → Prop) (a : V) :
    freshSinkRelation edges marks (some a) none = marks a := by rfl
theorem publication_final_fresh_sink_some_some (edges : V → V → Prop) (marks : V → Prop) (a b : V) :
    freshSinkRelation edges marks (some a) (some b) = edges a b := by rfl
end
theorem publication_final_counter_subsets_nil : standaloneUnlabeledCounterSubsets [] = [[]] := by rfl
theorem publication_final_counter_subsets_cons (length available : Nat) (rows : List (Nat × Nat)) :
    standaloneUnlabeledCounterSubsets ((length,available)::rows) =
      (standaloneUnlabeledCounterSubsets rows).flatMap (fun rest => (List.finRange (available+1)).map
        (fun selected => List.replicate selected.val length ++ rest)) := by rfl
theorem publication_final_last_loop_nil (c lastIndex sufg w : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMMLastLoopQuery [] c lastIndex sufg w state = (w,state) := by rfl
theorem publication_final_last_loop_cons (cell : (Nat × Nat) × Nat) (rest : List ((Nat × Nat) × Nat))
    (c lastIndex sufg w : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMMLastLoopQuery (cell::rest) c lastIndex sufg w state =
      let factor := standaloneValidHeaderFMMMLastFactorQuery c lastIndex sufg cell state
      standaloneValidHeaderFMMMLastLoopQuery rest c lastIndex (sufg+cell.1.2) (w*factor.1) factor.2 := by rfl
theorem publication_final_last_rows_nil (mult w : Nat) (cone : FiniteWeightedTable Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) :
    standaloneValidHeaderFMMMLastRows mult w cone [] table = table := by rfl
theorem publication_final_last_rows_cons (mult w : Nat) (cone : FiniteWeightedTable Nat) (entry : Nat × Int)
    (rest : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) :
    standaloneValidHeaderFMMMLastRows mult w cone (entry::rest) table =
      standaloneValidHeaderFMMMLastRows mult w cone rest
        (standaloneValidHeaderFMMMCoreDegreeRows entry.1 ((mult:Int)*(w:Int)*entry.2) cone table) := by rfl
section
variable {Other : Type u}
theorem publication_final_marked_cache_nil : standaloneValidHeaderFMMMarkedCacheView ([] : StandaloneValidHeaderFMMMarkedSharedCache Other) = [] := by rfl
theorem publication_final_marked_cache_dag (key : String × Nat) (table : StandaloneEverywhereDAGTable)
    (rest : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView ((key,.inl table)::rest) = standaloneValidHeaderFMMMarkedCacheView rest := by rfl
theorem publication_final_marked_cache_keep (n : Nat) (table : StandaloneValidHeaderFMMMarkedTable)
    (rest : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView ((("m3",n),.inr (.inl table))::rest) = (n,table)::standaloneValidHeaderFMMMarkedCacheView rest := by rfl
theorem publication_final_marked_cache_drop (key : String × Nat) (table : StandaloneValidHeaderFMMMarkedTable)
    (rest : StandaloneValidHeaderFMMMarkedSharedCache Other) (different : key.1≠"m3") :
    standaloneValidHeaderFMMMarkedCacheView ((key,.inr (.inl table))::rest) = standaloneValidHeaderFMMMarkedCacheView rest := by simp [standaloneValidHeaderFMMMarkedCacheView, different]
theorem publication_final_marked_cache_other (key : String × Nat) (payload : Other)
    (rest : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView ((key,.inr (.inr payload))::rest) = standaloneValidHeaderFMMMarkedCacheView rest := by rfl
end
section
variable {Other : Type}
theorem publication_final_sm_query_hit (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (hit : cache.lookup ("sm3",n)=some (.inr (.inr (.inl table)))) :
    standaloneValidHeaderFMMSMQuery n cache = (table,cache) := by simp [standaloneValidHeaderFMMSMQuery, hit]
theorem publication_final_sm_query_miss (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (absent : ∀ table : StandaloneValidHeaderFMMSingleSourceMarkedTable, cache.lookup ("sm3",n)≠some (.inr (.inr (.inl table)))) :
    standaloneValidHeaderFMMSMQuery n cache =
      let fresh := standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache
      (fresh.1,standaloneValidHeaderFMMSMStore n fresh.1 fresh.2) := by
  unfold standaloneValidHeaderFMMSMQuery
  split
  · rename_i table found
    exact False.elim (absent table found)
  · rfl
end
theorem publication_final_sigma_reindex_forward {I : Type u} {J : Type w}
    (labels : LabelIso I J) (fiber : J → Type z) (data : Sigma (fun i => fiber (labels.forward i))) :
    (dependentSigmaReindexLabels labels fiber).forward data = ⟨labels.forward data.fst,data.snd⟩ := by rfl
theorem publication_final_actual_branch_graph {U : Type}
    (graph : {G : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionSPActualNonemptyParallelBranch G}) :
    (electionSPActualBranchConnectedGraph graph).val = graph.val := by rfl
theorem publication_final_physical_phase_neg {degree : Nat} (phase : Fin degree) :
    (electionRMTPhysicalPhaseNeg phase).val = (degree-phase.val)%degree := by rfl
theorem publication_final_stage_bounded_equal (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass)
    (next : NumericCycleProfile) (bounded : numericCycleProfileWeight next ≤ numericCycleProfileWeight profile)
    (equal : numericCycleProfileWeight next=mass) (mode : Bool) (state : ElectionOriginalBlockFiniteState) :
    electionSPNumericStageBoundedSeries mass previous profile same next bounded mode state =
      electionSPNumericStageSeries mass previous next equal mode state := by simp [electionSPNumericStageBoundedSeries, equal]
theorem publication_final_stage_bounded_lower (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass)
    (next : NumericCycleProfile) (bounded : numericCycleProfileWeight next ≤ numericCycleProfileWeight profile)
    (below : numericCycleProfileWeight next < mass) (mode : Bool) (state : ElectionOriginalBlockFiniteState) :
    electionSPNumericStageBoundedSeries mass previous profile same next bounded mode state =
      (previous (numericCycleProfileWeight next) below).series next rfl mode state := by simp [electionSPNumericStageBoundedSeries, Nat.ne_of_lt below]
theorem publication_final_stage_series (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass) (exchange : Bool) (state : ElectionOriginalBlockFiniteState) :
    electionSPNumericStageSeries mass previous profile same exchange state =
      electionSPNumericGuardedSeriesOperator profile
        (fun next smaller mode native => (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode native)
        exchange state := by rfl
theorem publication_final_stage_sets (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass) (exchange : Bool) (code : ElectionSPFiniteNetworkState) :
    electionSPNumericStageSets mass previous profile same exchange code =
      electionSPNumericGuardedSetOperator profile (electionSPNumericStageBoundedSeries mass previous profile same)
        (fun next smaller mode native => (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).sets next rfl mode native)
        exchange code := by rfl
theorem publication_final_stage_gamma (mass : Nat) (previous : ElectionSPNumericPriorStages mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile=mass) (exchange : Bool) (code : ElectionSPFiniteNetworkState) :
    electionSPNumericStageGamma mass previous profile same exchange code =
      ((electionSPFixedPoleFlagsListing exchange).elements.map (fun flags =>
        ((electionSPGammaFlagAcceptedNativeListing flags code.val).elements.map (fun native =>
          electionSPNumericStageSets mass previous profile same exchange native.val)).sum)).sum -
        electionSPNumericStageSeries mass previous profile same exchange code.val - electionSPNumericUnitNativeBase profile code.val := by rfl
theorem publication_final_mass_step_series (mass : Nat) (previous : ElectionSPNumericPriorStages mass) :
    (electionSPNumericMassStageStep mass previous).series = electionSPNumericStageSeries mass previous := by rfl
theorem publication_final_mass_step_sets (mass : Nat) (previous : ElectionSPNumericPriorStages mass) :
    (electionSPNumericMassStageStep mass previous).sets = electionSPNumericStageSets mass previous := by rfl
theorem publication_final_mass_step_gamma (mass : Nat) (previous : ElectionSPNumericPriorStages mass) :
    (electionSPNumericMassStageStep mass previous).gamma = electionSPNumericStageGamma mass previous := by rfl
section
variable {V : Type u} {Q : Type v}
theorem publication_final_inflation_graph_data_internal {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q)
    (graph : SingleEntryInflationGraph outer label entry) (a b : V) :
    (singleEntryInflationGraphToData entryIn graph).internal a b = (label a=label b ∧ graph.val a b) := by rfl
theorem publication_final_inflation_graph_data_outgoing {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q)
    (graph : SingleEntryInflationGraph outer label entry) (a : V) (q : Q) :
    (singleEntryInflationGraphToData entryIn graph).outgoing a q = (label a≠q ∧ graph.val a (entry q)) := by rfl
end
theorem publication_final_pole_index (mobile poles : Nat) (pole : Fin poles) :
    (electionMSOPoleIndex mobile poles pole).val = mobile+pole.val := by rfl
section
variable {V : Type u}
theorem publication_final_focus_iterate_zero (E : V → V → Prop) (h x : V) : FocusIterate E h 0 x = some x := by rfl
theorem publication_final_focus_iterate_succ (E : V → V → Prop) (h x : V) (n : Nat) :
    FocusIterate E h (n+1) x = (FocusIterate E h n x).bind (FocusNext E h) := by rfl
end
section
variable {K : Type u} [DecidableEq K]
theorem publication_final_unique_keys_nil : uniqueTermKeys ([] : List K) = [] := by rfl
theorem publication_final_unique_keys_cons (key : K) (keys : List K) :
    uniqueTermKeys (key::keys) = if key ∈ uniqueTermKeys keys then uniqueTermKeys keys else key::uniqueTermKeys keys := by rfl
end
section
variable {U : Type}
theorem publication_final_spine_evaluate_atom (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPPhysicalSeriesSpineEvaluate (.atom factor) = factor.val := by rfl
theorem publication_final_spine_evaluate_snoc (frame : ElectionSPSeriesSpineFrame U)
    (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame))
    (last : ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) :
    electionSPPhysicalSeriesSpineEvaluate (.snoc frame initial last) =
      electionSPSeriesSpineJoin frame (electionSPPhysicalSeriesSpineEvaluate initial) last.val := by rfl
theorem publication_final_spine_reverse_atom (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPPhysicalSpineReverse (.atom factor) = .atom (electionSPSeriesFactorPoleSwap factor) := by rfl
theorem publication_final_spine_reverse_snoc (frame : ElectionSPSeriesSpineFrame U)
    (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame))
    (last : ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) :
    electionSPPhysicalSpineReverse (.snoc frame initial last) =
      electionSPPhysicalSpineConcat (electionSPPhysicalSpineReverse initial) (electionSPSeriesReverseFrame frame)
        (.atom (electionSPSeriesFactorPoleSwap last)) (electionSPSeriesReverseFirstLabels frame) (electionSPSeriesReverseLastLabels frame) := by rfl
theorem publication_final_spine_word_atom (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPSeriesSpineFactorWord (.atom factor) = [electionOriginalBlockFiniteCode factor.val (.inl 0) (.inl 1)] := by rfl
theorem publication_final_spine_word_snoc (frame : ElectionSPSeriesSpineFrame U)
    (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame))
    (last : ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) :
    electionSPSeriesSpineFactorWord (.snoc frame initial last) =
      electionSPSeriesSpineFactorWord initial ++ [electionOriginalBlockFiniteCode last.val (.inl 0) (.inl 1)] := by rfl
theorem publication_final_spine_native_atom (factor : ElectionSPTerminalIrreducibleFactor U) :
    electionSPSeriesSpineNative (.atom factor) = electionOriginalBlockFiniteCode factor.val (.inl 0) (.inl 1) := by rfl
theorem publication_final_spine_native_snoc (frame : ElectionSPSeriesSpineFrame U)
    (initial : ElectionSPPhysicalSeriesSpine (ElectionSPSeriesSpinePrefixInterior frame))
    (last : ElectionSPTerminalIrreducibleFactor (ElectionSPSeriesSpineFinalInterior frame)) :
    electionSPSeriesSpineNative (.snoc frame initial last) =
      electionOriginalExecutableGlueState true (electionSPSeriesSpineNative initial) (electionOriginalBlockFiniteCode last.val (.inl 0) (.inl 1)) := by rfl
theorem publication_final_canonical_factor_tags (frame : ElectionSPCanonicalNodeFrame U)
    (first : (C : Quotient frame.partition) → ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalFirstInterior frame C))
    (second : (C : Quotient frame.partition) → ElectionSPCanonicalPhysicalCode (ElectionSPCanonicalSecondInterior frame C)) :
    electionSPCanonicalAllOriginalFactorTags (.node frame first second) = (∀ C,
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionSPCanonicalSeriesAssemble frame C
          (electionSPCanonicalPhysicalEvaluate (first C)) (electionSPCanonicalPhysicalEvaluate (second C))) (.inl 0) (.inl 1))) ∈ [2,4,10,12,14] ∧
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (first C)) (.inl 0) (.inl 1))) ∈ [2,4,10,12,14] ∧
      electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature
        (electionOriginalBlockFiniteCode (electionSPCanonicalPhysicalEvaluate (second C)) (.inl 0) (.inl 1))) ∈ [2,4,10,12,14] ∧
      electionSPCanonicalAllOriginalFactorTags (first C) ∧ electionSPCanonicalAllOriginalFactorTags (second C)) := by rfl
end
theorem publication_final_network_state_unit :
    electionSPExecutableNetworkState .unit = electionSPExecutableSeedState none := by rfl
theorem publication_final_network_state_edge (state : Fin 3) :
    electionSPExecutableNetworkState (.edge state) = electionSPExecutableSeedState (some state) := by rfl
theorem publication_final_network_state_parallel (first second : ElectionSPNetworkExpression) :
    electionSPExecutableNetworkState (.parallel first second) =
      electionOriginalExecutableGlueState false (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second) := by rfl
theorem publication_final_network_state_series (first second : ElectionSPNetworkExpression) :
    electionSPExecutableNetworkState (.series first second) =
      electionOriginalExecutableGlueState true (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second) := by rfl
theorem publication_final_network_state_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    electionSPExecutableNetworkState (.add forward backward body) =
      electionOriginalExecutablePoleClosureMap forward backward (electionSPExecutableNetworkState body) := by rfl
theorem publication_final_network_state_exchange (body : ElectionSPNetworkExpression) :
    electionSPExecutableNetworkState (.exchange body) = electionOriginalExecutablePoleSwap (electionSPExecutableNetworkState body) := by rfl
theorem publication_final_network_interior_unit : ElectionSPNetworkInterior .unit = Fin 0 := by rfl
theorem publication_final_network_interior_edge (state : Fin 3) : ElectionSPNetworkInterior (.edge state) = Fin 0 := by rfl
theorem publication_final_network_interior_parallel (first second : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.parallel first second) = Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second) := by rfl
theorem publication_final_network_interior_series (first second : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.series first second) = Sum (Fin 1) (Sum (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) := by rfl
theorem publication_final_network_interior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.add forward backward body) = ElectionSPNetworkInterior body := by rfl
theorem publication_final_network_interior_exchange (body : ElectionSPNetworkExpression) :
    ElectionSPNetworkInterior (.exchange body) = ElectionSPNetworkInterior body := by rfl
theorem publication_final_network_graph_unit :
    electionSPNetworkGraph .unit = (fun first second => electionSPSeedBoolRelation none first second=true) := by rfl
theorem publication_final_network_graph_edge (state : Fin 3) :
    electionSPNetworkGraph (.edge state) = (fun first second => electionSPSeedBoolRelation (some state) first second=true) := by rfl
theorem publication_final_network_graph_parallel (first second : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.parallel first second) = electionMSOParallelUnion 2 (electionSPNetworkGraph first) (electionSPNetworkGraph second) := by rfl
theorem publication_final_network_graph_series (first second : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.series first second) =
      transportedRelation (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second))
        (electionMSOSeriesUnion (electionSPNetworkGraph first) (electionSPNetworkGraph second)) := by rfl
theorem publication_final_network_graph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.add forward backward body) = electionOriginalPoleClosure (electionSPNetworkGraph body) (.inl 0) (.inl 1) forward backward := by rfl
theorem publication_final_network_graph_exchange (body : ElectionSPNetworkExpression) :
    electionSPNetworkGraph (.exchange body) = transportedRelation (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body) := by rfl
theorem publication_final_glue_role_left (series : Bool) (role : Fin 5) :
    electionMSOGlueRoleLeft series role =
      if role.val=3 then none else
        if series=true then some (if role.val=0 then 0 else 1) else some (if role.val=1 then 1 else 0) := by rfl
theorem publication_final_pole_atomic_map (mobile sets : Nat) (forward backward : Bool) (code : ElectionMSOAtomicBits 2 mobile sets) :
    electionMSOExecutablePoleAtomicMap mobile sets forward backward code =
      (code.1,(fun first second => decide (code.2.1 first second=true ∨
        (forward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 0)=true ∧ code.1 second (electionMSOPoleIndex mobile 2 1)=true) ∨
        (backward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 1)=true ∧ code.1 second (electionMSOPoleIndex mobile 2 0)=true))),code.2.2) := by rfl
section
variable {L R : Type}
theorem publication_final_mso_left_pole (pole : Fin 2) :
    @electionMSOSeriesLeftEmbedding L R (.inl pole) = if pole.val=0 then .inl 0 else .inl 1 := by rfl
theorem publication_final_mso_left_value (value : L) :
    @electionMSOSeriesLeftEmbedding L R (.inr value) = .inr (.inl value) := by rfl
theorem publication_final_mso_right_pole (pole : Fin 2) :
    @electionMSOSeriesRightEmbedding L R (.inl pole) = if pole.val=0 then .inl 1 else .inl 2 := by rfl
theorem publication_final_mso_right_value (value : R) :
    @electionMSOSeriesRightEmbedding L R (.inr value) = .inr (.inr value) := by rfl
end
section
variable {U : Type}
theorem publication_final_canonical_first_pole (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) (pole : Fin 2) :
    electionSPCanonicalFirstEmbedding frame C (.inl pole) = if pole.val=0 then .inl 0 else .inr (frame.joint C) := by rfl
theorem publication_final_canonical_first_value (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition)
    (value : ElectionSPCanonicalFirstInterior frame C) :
    electionSPCanonicalFirstEmbedding frame C (.inr value) = .inr value.val := by rfl
theorem publication_final_canonical_second_pole (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition) (pole : Fin 2) :
    electionSPCanonicalSecondEmbedding frame C (.inl pole) = if pole.val=0 then .inr (frame.joint C) else .inl 1 := by rfl
theorem publication_final_canonical_second_value (frame : ElectionSPCanonicalNodeFrame U) (C : Quotient frame.partition)
    (value : ElectionSPCanonicalSecondInterior frame C) :
    electionSPCanonicalSecondEmbedding frame C (.inr value) = .inr value.val := by rfl
theorem publication_final_spine_first_pole (frame : ElectionSPSeriesSpineFrame U) (pole : Fin 2) :
    electionSPSeriesSpineFirstEmbedding frame (.inl pole) = if pole.val=0 then .inl 0 else .inr frame.joint := by rfl
theorem publication_final_spine_first_value (frame : ElectionSPSeriesSpineFrame U) (value : ElectionSPSeriesSpinePrefixInterior frame) :
    electionSPSeriesSpineFirstEmbedding frame (.inr value) = .inr value.val := by rfl
theorem publication_final_spine_last_pole (frame : ElectionSPSeriesSpineFrame U) (pole : Fin 2) :
    electionSPSeriesSpineLastEmbedding frame (.inl pole) = if pole.val=0 then .inr frame.joint else .inl 1 := by rfl
theorem publication_final_spine_last_value (frame : ElectionSPSeriesSpineFrame U) (value : ElectionSPSeriesSpineFinalInterior frame) :
    electionSPSeriesSpineLastEmbedding frame (.inr value) = .inr value.val := by rfl
theorem publication_final_physical_first_pole {joint : U} (data : ElectionPhysicalSeriesCutData U joint) (pole : Fin 2) :
    electionPhysicalSeriesLeftEmbedding data (.inl pole) = if pole.val=0 then .inl 0 else .inr joint := by rfl
theorem publication_final_physical_first_value {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
    (value : ElectionPhysicalSeriesLeftInterior data) :
    electionPhysicalSeriesLeftEmbedding data (.inr value) = .inr value.val := by rfl
theorem publication_final_physical_second_pole {joint : U} (data : ElectionPhysicalSeriesCutData U joint) (pole : Fin 2) :
    electionPhysicalSeriesRightEmbedding data (.inl pole) = if pole.val=0 then .inr joint else .inl 1 := by rfl
theorem publication_final_physical_second_value {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
    (value : ElectionPhysicalSeriesRightInterior data) :
    electionPhysicalSeriesRightEmbedding data (.inr value) = .inr value.val := by rfl
end
theorem publication_final_executable_seed (state : Option (Fin 3)) :
    electionSPExecutableSeedState state =
      electionMSOExecutableTypeCode 2 8 8
        (electionMSOEffectiveSum (electionMSOEffectiveFin 2) (electionMSOEffectiveFin 0)) 8
        (electionSPSeedBoolRelation state)
        (@electionMSOActualPoleValues (Sum (Fin 2) (Fin 0)) (Sum.inl 0) (Sum.inl 1)) (fun _ _ => false) := by rfl
theorem publication_final_generated_seeds : electionSPGeneratedSeeds =
    [electionSPExecutableSeedState none,electionSPExecutableSeedState (some 0),
     electionSPExecutableSeedState (some 1),electionSPExecutableSeedState (some 2)] := by rfl
section
variable {A : Type}
theorem publication_final_pole_swap_pole (pole : Fin 2) :
    @electionSPPoleSwapCoordinate A (Sum.inl pole) = if pole.val=0 then Sum.inl 1 else Sum.inl 0 := by rfl
theorem publication_final_pole_swap_value (value : A) :
    electionSPPoleSwapCoordinate (Sum.inr value) = Sum.inr value := by rfl
end
section
variable {U W : Type}
theorem publication_final_spine_action_false (spine : ElectionSPPhysicalSeriesSpine U) (labels : LabelIso U W) :
    electionSPPhysicalSpineAction false spine labels = electionSPPhysicalSeriesSpineRelabel spine labels := by rfl
theorem publication_final_spine_action_true (spine : ElectionSPPhysicalSeriesSpine U) (labels : LabelIso U W) :
    electionSPPhysicalSpineAction true spine labels = electionSPPhysicalSeriesSpineRelabel (electionSPPhysicalSpineReverse spine) labels := by rfl
end
theorem publication_final_gamma_index_bounds (n : Nat) : 0 < n+2 ∧ ∀ i : Fin (n+1), i.val+1 < n+2 := by exact ⟨Nat.zero_lt_succ (n+1), fun i => Nat.succ_lt_succ i.isLt⟩
theorem publication_final_gamma_native_word {n : Nat} (codes : Fin (n+2) → ElectionSPFiniteNetworkState)
    (positive : 0 < n+2) (step : ∀ i : Fin (n+1), i.val+1 < n+2) :
    electionRMTCompleteWordGammaNativeWordResult codes =
      (electionSPNativeSeriesWord ((List.finRange (n+1)).map (fun i => (codes ⟨i.val+1,step i⟩).val))).map
        (fun inner => electionOriginalExecutableGlueState false inner (codes ⟨0,positive⟩).val) := by rfl
theorem publication_final_residual_query_rap (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .rap = (tag=2 ∧ promoteA=false ∧ series=false ∧ survival=false) := by rfl
theorem publication_final_residual_query_ras0 (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .ras0 = (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=false) := by rfl
theorem publication_final_residual_query_ras1 (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .ras1 = (tag=2 ∧ promoteA=false ∧ series=true ∧ survival=true) := by rfl
theorem publication_final_residual_query_ra1 (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .ra1 = (tag=2 ∧ promoteA=true) := by rfl
theorem publication_final_residual_query_rbp (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .rbp = (tag=4 ∧ promoteB=false ∧ series=false ∧ survival=false) := by rfl
theorem publication_final_residual_query_rbs0 (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .rbs0 = (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=false) := by rfl
theorem publication_final_residual_query_rbs1 (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .rbs1 = (tag=4 ∧ promoteB=false ∧ series=true ∧ survival=true) := by rfl
theorem publication_final_residual_query_rb1 (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .rb1 = (tag=4 ∧ promoteB=true) := by rfl
theorem publication_final_residual_query_c (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .c = (tag=10) := by rfl
theorem publication_final_residual_query_d (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .d = (tag=12) := by rfl
theorem publication_final_residual_query_e (tag : Nat) (series promoteA promoteB survival : Bool) :
  ElectionOriginalElevenResidualQueriesMatch tag series promoteA promoteB survival .e = (tag=14) := by rfl
section
variable {V : Type}
theorem publication_final_bare_prefix_none_none (mode : Fin 3) (network : V → V → Prop) (first : V) :
    electionOriginalBareEdgePrefix mode network first none none = False := by rfl
theorem publication_final_bare_prefix_none_some (mode : Fin 3) (network : V → V → Prop) (first v : V) :
    electionOriginalBareEdgePrefix mode network first none (some v) = (v=first ∧ (mode.val=0 ∨ mode.val=2)) := by rfl
theorem publication_final_bare_prefix_some_none (mode : Fin 3) (network : V → V → Prop) (first v : V) :
    electionOriginalBareEdgePrefix mode network first (some v) none = (v=first ∧ (mode.val=1 ∨ mode.val=2)) := by rfl
theorem publication_final_bare_prefix_some_some (mode : Fin 3) (network : V → V → Prop) (first a b : V) :
    electionOriginalBareEdgePrefix mode network first (some a) (some b) = network a b := by rfl
theorem publication_final_parallel_poles (forward backward : Bool) (a b : Fin 2) :
    @electionPhysicalParallelPoleArcs V forward backward (.inl a) (.inl b) =
      ((a=0 ∧ b=1 ∧ forward=true) ∨ (a=1 ∧ b=0 ∧ backward=true)) := by rfl
theorem publication_final_parallel_pole_value (forward backward : Bool) (a : Fin 2) (b : V) :
    electionPhysicalParallelPoleArcs forward backward (.inl a) (.inr b) = False := by rfl
theorem publication_final_parallel_value_pole (forward backward : Bool) (a : V) (b : Fin 2) :
    electionPhysicalParallelPoleArcs forward backward (.inr a) (.inl b) = False := by rfl
theorem publication_final_parallel_values (forward backward : Bool) (a b : V) :
    electionPhysicalParallelPoleArcs forward backward (.inr a) (.inr b) = False := by rfl
end
theorem publication_final_rooted_body_series (residual : ElectionOriginalElevenResidual) (profile : NumericCycleProfile) :
    electionNetworkOriginalRootedBodySourceCount (.series residual) profile = electionOriginalNumericSResidualSourceEvaluator residual profile := by rfl
theorem publication_final_rooted_body_d (profile : NumericCycleProfile) :
    electionNetworkOriginalRootedBodySourceCount .dAssembly profile = electionOriginalNumericDAssemblyCount profile := by rfl
theorem publication_final_rooted_body_pointed_sd (profile : NumericCycleProfile) :
    electionNetworkOriginalRootedBodySourceCount .pointedSD profile = electionOriginalNumericPointedSDSourceCount profile := by rfl
theorem publication_final_rooted_body_pointed_d (profile : NumericCycleProfile) :
    electionNetworkOriginalRootedBodySourceCount .pointedD profile = electionOriginalNumericPointedDAssemblyCount profile := by rfl
theorem publication_final_flat_strong_zero : FlatStrongNumber 0 = 0 := by rfl
theorem publication_final_flat_strong_succ (n : Nat) :
    FlatStrongNumber (n+1) = finiteCardinality ⟨flatStrongGraphListing (optionVertexListing (finListing n)) none⟩ := by rfl
section
variable {U : Type}
theorem publication_final_canonical_frame_partition (data : ElectionSPCanonicalNodeData U) :
    (electionSPCanonicalNodeFrame data).partition = data.parallel.partition := by rfl
theorem publication_final_canonical_frame_forward (data : ElectionSPCanonicalNodeData U) :
    (electionSPCanonicalNodeFrame data).forward = data.parallel.forward := by rfl
theorem publication_final_canonical_frame_backward (data : ElectionSPCanonicalNodeData U) :
    (electionSPCanonicalNodeFrame data).backward = data.parallel.backward := by rfl
theorem publication_final_canonical_frame_joint (data : ElectionSPCanonicalNodeData U) (C : Quotient data.parallel.partition) :
    ((electionSPCanonicalNodeFrame data).joint C).val = (data.split C).fst.val := by rfl
theorem publication_final_canonical_frame_left (data : ElectionSPCanonicalNodeData U) (C : Quotient data.parallel.partition)
    (v : Sum (Fin 2) (PartitionBlock data.parallel.partition C)) :
    (electionSPCanonicalNodeFrame data).left C v = (data.split C).snd.left v := by rfl
theorem publication_final_rotate_outer_joint (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) :
    (electionSPSeriesRotateOuter first second).joint = second.joint.val := by rfl
theorem publication_final_rotate_outer_left (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) (v : Sum (Fin 2) U) :
    (electionSPSeriesRotateOuter first second).left v =
      (first.left v ∨ v=Sum.inr first.joint ∨ ∃ x : ElectionSPSeriesSpineFinalInterior first, v=Sum.inr x.val ∧ second.left (Sum.inr x)) := by rfl
theorem publication_final_rotate_inner_joint (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) :
    (electionSPSeriesRotateInner first second).joint.val = first.joint := by rfl
theorem publication_final_rotate_inner_left_pole (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first)) (pole : Fin 2) :
    (electionSPSeriesRotateInner first second).left (Sum.inl pole) = (pole=0) := by rfl
theorem publication_final_rotate_inner_left_value (first : ElectionSPSeriesSpineFrame U)
    (second : ElectionSPSeriesSpineFrame (ElectionSPSeriesSpineFinalInterior first))
    (value : ElectionSPSeriesSpinePrefixInterior (electionSPSeriesRotateOuter first second)) :
    (electionSPSeriesRotateInner first second).left (Sum.inr value) = first.left (Sum.inr value.val) := by rfl
theorem publication_final_reverse_frame_joint (frame : ElectionSPSeriesSpineFrame U) :
    (electionSPSeriesReverseFrame frame).joint = frame.joint := by rfl
theorem publication_final_reverse_frame_left_pole (frame : ElectionSPSeriesSpineFrame U) (pole : Fin 2) :
    (electionSPSeriesReverseFrame frame).left (Sum.inl pole) = (pole=0) := by rfl
theorem publication_final_reverse_frame_left_value (frame : ElectionSPSeriesSpineFrame U) (value : U) :
    (electionSPSeriesReverseFrame frame).left (Sum.inr value) = (value≠frame.joint ∧ ¬frame.left (Sum.inr value)) := by rfl
end
theorem publication_final_series_normalization_pole_zero (L R : Type) :
    (electionSPSeriesNormalization L R).forward (Sum.inl 0) = Sum.inl 0 := by rfl
theorem publication_final_series_normalization_pole_one (L R : Type) :
    (electionSPSeriesNormalization L R).forward (Sum.inl 1) = Sum.inr (Sum.inl 0) := by rfl
theorem publication_final_series_normalization_pole_two (L R : Type) :
    (electionSPSeriesNormalization L R).forward (Sum.inl 2) = Sum.inl 1 := by rfl
theorem publication_final_series_normalization_left (L R : Type) (value : L) :
    (electionSPSeriesNormalization L R).forward (Sum.inr (Sum.inl value)) = Sum.inr (Sum.inr (Sum.inl value)) := by rfl
theorem publication_final_series_normalization_right (L R : Type) (value : R) :
    (electionSPSeriesNormalization L R).forward (Sum.inr (Sum.inr value)) = Sum.inr (Sum.inr (Sum.inr value)) := by rfl
section
variable {V : Type u}
theorem publication_final_frame_portal_allocation (vertices : FiniteListing V) (h x : V) (groups : List Nat)
    (frame : FlatMarkedLabelFrame vertices h x groups) (v : V) :
    (flatMarkedFrameToPortalAllocation vertices h x groups frame).val.tag v = flatMarkedFrameRootTag frame v := by rfl
end
section
variable {C : Type u}
theorem publication_final_singleton_relation_none_none (point : C) : singletonReturnRelation point none none = False := by rfl
theorem publication_final_singleton_relation_none_some (point a : C) : singletonReturnRelation point none (some a) = (a=point) := by rfl
theorem publication_final_singleton_relation_some_none (point a : C) : singletonReturnRelation point (some a) none = True := by rfl
theorem publication_final_singleton_relation_some_some (point a b : C) : singletonReturnRelation point (some a) (some b) = False := by rfl
theorem publication_final_lift_region_none (P : C → Prop) : liftRegion P none = False := by rfl
theorem publication_final_lift_region_some (P : C → Prop) (a : C) : liftRegion P (some a) = P a := by rfl
end
section
variable {V : Type u} {Q : Type v}
theorem publication_final_singleton_return_graph (vertices : FiniteListing V)
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q)
    (q : Q) (singleton : ∀ a, label a=q → a=entry q) :
    (singletonReturn vertices entryIn q singleton).graph.val = singletonReturnRelation ⟨entry q,entryIn q⟩ := by rfl
theorem publication_final_one_child_returns_child (vertices : FiniteListing V)
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q)
    (child : Q) (singleton : ∀ q, q≠child → ∀ a, label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩) :
    selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph child = childGraph := by simp [selfcoreIndependentOneChildReturns]
theorem publication_final_one_child_returns_other (vertices : FiniteListing V)
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q)
    (child : Q) (singleton : ∀ q, q≠child → ∀ a, label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (q : Q) (different : q≠child) :
    (selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph q).graph.val =
      singletonReturnRelation ⟨entry q,entryIn q⟩ := by simp [selfcoreIndependentOneChildReturns, different, singletonReturn]
theorem publication_final_one_child_frame_returns (vertices : FiniteListing V)
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q)
    (ret : Option Q) (child : Q) (singleton : ∀ q, q≠child → ∀ a, label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop) (eligible : ∀ a : SelfcoreTowerCell label child, above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child, above a.val) (q : Q) :
    (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard).returns q =
      selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph q := by rfl
theorem publication_final_one_child_frame_above (vertices : FiniteListing V)
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q)=q)
    (ret : Option Q) (child : Q) (singleton : ∀ q, q≠child → ∀ a, label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop) (eligible : ∀ a : SelfcoreTowerCell label child, above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child, above a.val)
    (q : Q) (a : SelfcoreTowerCell label q) :
    (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard).above q a =
      if q=child then above a.val else ∃ r, ret=some r ∧ outer q r := by rfl
end
section
variable {V : Type u}
theorem publication_final_allocation_shell_cone (tag : V → Option Nat) (c : FlatMarkedAllocationCone tag) :
    (flatMarkedAllocationShellLabels tag).forward (.inl c) = c.val := by rfl
theorem publication_final_allocation_shell_limbo (tag : V → Option Nat) (l : FlatMarkedAllocationLimbo tag) :
    (flatMarkedAllocationShellLabels tag).forward (.inr (.inl l)) = l.val := by rfl
theorem publication_final_allocation_shell_core (tag : V → Option Nat) (p : FlatMarkedAllocationCore tag) :
    (flatMarkedAllocationShellLabels tag).forward (.inr (.inr p)) = p.val := by rfl
end
theorem publication_final_sigma_fiberwise_forward {A : Type u} (first second : A → Type z)
    (labels : ∀ a, LabelIso (first a) (second a)) (data : Sigma first) :
    (sigmaFiberwiseLabels first second labels).forward data = ⟨data.fst, (labels data.fst).forward data.snd⟩ := by rfl
abbrev publicationCyclicPosition {slots length : Nat} [positive : NeZero (length+1)]
    {sizes : Fin (slots+1) → Nat} (slot_bound : 0 < slots+1) (assignment : CyclicOrbitAssignment length sizes) :
    OrbitCycleVertex length sizes → Fin (length+1) :=
  @Subtype.val (OrbitCycleVertex length sizes → Fin (length+1))
    (fun position => (∀ v, position ((orbitCyclePermutation length sizes).forward v) = position v + 1) ∧
      position (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) = 0) assignment
theorem publication_final_assignment_chart_forward {slots length : Nat} [positive : NeZero (length+1)]
    {sizes : Fin (slots+1) → Nat} (slot_bound : 0 < slots+1) (length_bound : 0 < length+1)
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length+1)) (v : AssignmentZeroRegion assignment) :
    @Subtype.val (OrbitCycleVertex length sizes) (fun x => publicationCyclicPosition slot_bound assignment x = k)
      ((assignmentRegionChart assignment k).forward v) =
      ((orbitCyclePermutation length sizes).power k.val).forward
        (@Subtype.val (OrbitCycleVertex length sizes)
          (fun x => publicationCyclicPosition slot_bound assignment x = ⟨0,length_bound⟩) v) := by rfl
theorem publication_final_cyclic_family_from_sequence {slots length : Nat} {sizes : Fin (slots+1) → Nat}
    [positive : NeZero (length+1)] (assignment : CyclicOrbitAssignment length sizes) (loops : Bool)
    (sequence : CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length+1) (Nat.zero_lt_succ length))
    (k : Fin (length+1)) :
    (@Subtype.val ((k : Fin (length+1)) → StrongSetAtom (AssignmentRegion assignment k) loops)
      (fun atoms => ∀ k, strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k+1))
      (cyclicAssignedStrongFromSequence assignment loops sequence)) k =
      strongSetTransportAtom (assignmentRegionChart assignment k) (sequence.val k) := by rfl
theorem publication_final_cyclic_family_to_sequence {slots length : Nat} {sizes : Fin (slots+1) → Nat}
    [positive : NeZero (length+1)] (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) (family : CyclicAssignedStrongFamily assignment loops)
    (k : Fin (length+1)) :
    (cyclicAssignedStrongToSequence assignment loops family).val k =
      strongSetTransportAtom (assignmentRegionChart assignment k).symm
        ((@Subtype.val ((k : Fin (length+1)) → StrongSetAtom (AssignmentRegion assignment k) loops)
          (fun atoms => ∀ k, strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k+1)) family) k) := by rfl
theorem publication_final_pair_first_orbit {R : Type} (action : LabelIso R R) (pair : R × R) :
    electionT2RootedPairFirstOrbit action (permutationOrbitOf (action.product action) pair) =
      permutationOrbitOf action pair.fst := by rfl
theorem publication_final_boundary_index_forward (n : Nat) (phase : Fin (n+2) × Bool) (positive : 0 < n+2) (i : Fin (n+2)) :
    (electionRMTBoundaryCompensatedIndexLabels n phase).forward i =
      (electionRMTBoundaryIndexPhaseLabels (n+2) positive (electionRMTPhysicalDihedralPhaseInverse phase)).forward i := by rfl
theorem publication_final_natural_owner_index_forward (n power : Nat) (sign : Bool) (positive : 0 < n+2) (i : Fin (n+2)) :
    (electionRMTNaturalOwnerIndexLabels n power sign).forward i =
      ((if sign then (electionSPFlatPositionAction true (n+2)).trans (cyclicPermutation (n+2) positive)
        else LabelIso.identity _).trans ((cyclicPermutation (n+2) positive).power power)).forward i := by rfl
theorem publication_final_open_histogram_false {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    electionRMTOpenGammaDegreeNumericHistogram vertices permutation false degree state =
      electionRMTOpenOrdinaryDegreeNumericHistogram vertices permutation degree state := by rfl
theorem publication_final_open_histogram_true {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (degree : Nat) (state : ElectionOriginalBlockFiniteState) :
    electionRMTOpenGammaDegreeNumericHistogram vertices permutation true degree state =
      electionRMTOpenReversingDegreeNumericHistogram vertices permutation degree state := by rfl
theorem publication_final_physical_core_numeric_coordinates_nil (row : List Nat) :
    physicalCoreNumericCellCoordinates row [] = [] := by rfl
theorem publication_final_physical_core_numeric_coordinates_none (row : List Nat) (degree : Nat) (rest : List (Option Nat × Nat)) :
    physicalCoreNumericCellCoordinates row ((none,degree)::rest) =
      (1,degree)::physicalCoreNumericCellCoordinates row rest := by rfl
theorem publication_final_physical_core_numeric_coordinates_some (row : List Nat) (i degree : Nat) (rest : List (Option Nat × Nat)) :
    physicalCoreNumericCellCoordinates row ((some i,degree)::rest) =
      (1+row.getD i 0,degree)::physicalCoreNumericCellCoordinates row rest := by rfl
theorem publication_final_label_groups_nil (c : Nat) :
    flatMarkedLabelGroups [] c = [c-1] := by rfl
theorem publication_final_label_groups_cons (k g c : Nat) (rest : List (Nat × Nat)) :
    flatMarkedLabelGroups ((k,g)::rest) c = [k,g] ++ rest.flatMap (fun pair => [1,pair.1,pair.2]) ++ [c-1] := by rfl
theorem publication_final_core_return_groups_nil (c : Nat) :
    flatMarkedCoreReturnLabelGroups [] c = [c-2] := by rfl
theorem publication_final_core_return_groups_cons (k g c : Nat) (rest : List (Nat × Nat)) :
    flatMarkedCoreReturnLabelGroups ((k,g)::rest) c = [k,g] ++ rest.flatMap (fun pair => [1,pair.1,pair.2]) ++ [c-2] := by rfl
theorem publication_final_shape_tails_zero : flatMarkedShapeTails 0 = [] := by rw [flatMarkedShapeTails]
theorem publication_final_shape_tails_succ (rem : Nat) :
    flatMarkedShapeTails (rem+1) = ([],rem+1) :: ((List.range rem).flatMap (fun k =>
      (List.range (rem-k)).flatMap (fun g =>
        (flatMarkedShapeTails (rem-k-g)).map (fun shape => ((k,g)::shape.1,shape.2))))) := by rw [flatMarkedShapeTails]
section
theorem publication_final_unrestricted_column_bound {U I : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (slots : LabelIso I I)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source slots)
    (color : PermutationOrbit slots) (period : Nat) (positive : 0 < period) :
    (electionRMTUnrestrictedOwnerHistogramColumnProfile vertices source slots matrix color period positive).bound = vertices.elements.length := by rfl
theorem publication_final_unrestricted_column_multiplicity {U I : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (slots : LabelIso I I)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source slots)
    (color : PermutationOrbit slots) (period : Nat) (positive : 0 < period) (q : Nat) :
    (electionRMTUnrestrictedOwnerHistogramColumnProfile vertices source slots matrix color period positive).multiplicity q =
      if within : period*q ≤ vertices.elements.length then
        (matrix ⟨period*q, Nat.lt_succ_of_le within⟩ color).val else 0 := by rfl
theorem publication_final_tail_counter_stock (word : List (Nat × List Nat)) :
    electionT2EqSourceTailCounterStock word =
      (electionT2SourcePayloadCounterKeyListing (finListing word.length) (fun i => word[i.val]'i.isLt)).elements.map
        (fun key => (key.val, word.count key.val)) := by rfl
theorem publication_final_marked_single_source_zero (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    MarkedSingleSourceNumber 0 d l e s o q = 0 := by rfl
theorem publication_final_marked_single_source_one (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    MarkedSingleSourceNumber 1 d l e s o q = 0 := by rfl
theorem publication_final_marked_single_source_succ (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    MarkedSingleSourceNumber (n+2) d l e s o q =
      MarkedSingleSourceCount (optionListing (finListing n)) none d l e s o q := by rfl
end
section
variable {V : Type u}
theorem publication_final_independent_tail_allocation (vertices : FiniteListing V) (h : V)
    (k g : Nat) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups))
    (p : FlatMarkedAllocationCore allocation.tag) :
    (flatMarkedIndependentFrameTailAllocation vertices h k g groups allocation).tag p =
      flatMarkedAllocationCoreTag allocation.tag p := by rfl
theorem publication_final_root_allocation_label_code (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (a : SelfcoreChainOrdinary h x) :
    (flatMarkedRootAllocationToLabelCode vertices h x groups allocation firstPortal).val a =
      flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal a := by rfl
end
section
variable {V : Type u}
theorem publication_final_label_code_frame_owner (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) (code : FlatMarkedLabelCode vertices h m groups) (v : V) :
    (flatMarkedLabelCodeToFrame vertices different groups code).owner v =
      if root : v = h then .inl false else if mark : v = m then .inl true else .inr (code.val ⟨v, root, mark⟩) := by rfl
theorem publication_final_label_frame_code_tag (vertices : FiniteListing V) {h m : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h m groups) (a : SelfcoreChainOrdinary h m) :
    (flatMarkedLabelFrameToCode vertices frame).val a = flatMarkedLabelFrameTag vertices frame a := by rfl
theorem publication_final_label_frame_code_forward (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) (frame : FlatMarkedLabelFrame vertices h m groups) :
    (flatMarkedLabelFrameCodeLabels vertices different groups).forward frame = flatMarkedLabelFrameToCode vertices frame := by rfl
theorem publication_final_root_allocation_frame (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    flatMarkedRootAllocationToFrame vertices different groups allocation firstPortal =
      flatMarkedLabelCodeToFrame vertices different groups (flatMarkedRootAllocationToLabelCode vertices h x groups allocation firstPortal) := by rfl
theorem publication_final_portal_allocation_frame (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedPortalAllocation vertices h x groups) :
    flatMarkedPortalAllocationToFrame vertices different groups allocation =
      flatMarkedRootAllocationToFrame vertices different groups allocation.val allocation.property := by rfl
theorem publication_final_portal_frame_forward (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedPortalAllocation vertices h x groups) :
    (flatMarkedPortalAllocationFrameLabels vertices different groups).forward allocation =
      flatMarkedPortalAllocationToFrame vertices different groups allocation := by rfl
theorem publication_final_whole_portal_forward_allocation (vertices : FiniteListing V) (h x : V)
    (k g c : Nat) (rest : List (Nat × Nat))
    (code : FlatMarkedWholeMarkedCode vertices h x ((k, g) :: rest) c) :
    ((flatMarkedWholeMarkedPortalCodeLabels vertices h x k g c rest).forward code).fst.val = code.val.fst := by rfl
theorem publication_final_whole_portal_forward_child (vertices : FiniteListing V) (h x : V)
    (k g c : Nat) (rest : List (Nat × Nat))
    (code : FlatMarkedWholeMarkedCode vertices h x ((k, g) :: rest) c) :
    HEq ((flatMarkedWholeMarkedPortalCodeLabels vertices h x k g c rest).forward code).snd code.val.snd := by rfl
end
section
variable {V : Type u}
theorem publication_final_core_presentation_graph {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    (physicalCorePresentationGraph presentation).val = (presentation.frame.inflated presentation.cells).relation := by rfl
theorem publication_final_core_presentation_from_code {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (code : PhysicalCorePresentationCode vertices h marks) :
    physicalCorePresentationFromCode code = ⟨code.fst, physicalCoreOwnerFrame code.fst code.snd.fst, rfl, rfl, code.snd.snd⟩ := by rfl
theorem publication_final_core_frame_owner {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    (physicalCoreFrameOwner presentation).val = presentation.frame.label := by rfl
theorem publication_final_original_core_code_forward (vertices : FiniteListing V) (h : V) (marks : V → Prop)
    (graph : OriginalMarkedStrongGraph V h marks) :
    (originalMarkedStrongCoreCodeLabels vertices h marks).forward graph =
      physicalCorePresentationToCode (originalPhysicalCorePresentation vertices h marks graph) := by rfl
theorem publication_final_original_core_fiber_code_forward {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) (graph : OriginalMarkedStrongCoreFiber core) :
    ((originalMarkedStrongCoreFiberCodeLabels core).forward graph).val =
      (originalMarkedStrongCoreCodeLabels vertices h marks).forward graph.val := by rfl
theorem publication_final_physical_core_fiber_forward {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) (code : {code : PhysicalCorePresentationCode vertices h marks // code.fst = core}) :
    (physicalCoreFiberCodeLabels core).forward code = code.property ▸ code.val.snd := by rfl
theorem publication_final_original_core_fiber_labels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    originalMarkedStrongCoreFiberLabels core = (originalMarkedStrongCoreFiberCodeLabels core).trans (physicalCoreFiberCodeLabels core) := by rfl
theorem publication_final_physical_core_numeric_slots {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : physicalCoreNumericCellSlots core = (by
      classical
      letI : BEq {q // CanonicalInflatablePosition core.state q} := instBEqOfDecidableEq
      exact core.state.vertices.elements.map (fun q =>
        (if position : CanonicalInflatablePosition core.state q then
          some ((inflationPositionListing core.state).elements.idxOf ⟨q, position⟩) else none,
          graphOutDegree core.state.vertices core.state.relation q))) := by rfl
end
section
variable {U : Type}
theorem publication_final_ordinary_owner_length_tag (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n)
    (orbit : PermutationOrbit (electionSPOrdinaryRemainingPermutation permutation joints)) :
    (electionSPOrdinaryOwnerLengthTag vertices permutation joints orbit).val =
      finiteOrbitPeriod (electionSPOrdinaryRemainingListing vertices joints)
        (electionSPOrdinaryRemainingPermutation permutation joints) orbit := by rfl
theorem publication_final_after_ordinary_bound (vertices : FiniteListing U) (permutation : LabelIso U U) (n : Nat) :
    (electionSPAfterOrdinaryJointsProfile vertices permutation n).bound = vertices.elements.length := by rfl
theorem publication_final_after_ordinary_multiplicity (vertices : FiniteListing U) (permutation : LabelIso U U) (n length : Nat) :
    (electionSPAfterOrdinaryJointsProfile vertices permutation n).multiplicity length =
      (actualPermutationNumericProfile vertices permutation).multiplicity length - (if length = 1 then n else 0) := by rfl
theorem publication_final_after_reversing_bound (vertices : FiniteListing U) (permutation : LabelIso U U) (n : Nat) :
    (electionSPAfterReversingJointsProfile vertices permutation n).bound = vertices.elements.length := by rfl
theorem publication_final_after_reversing_multiplicity (vertices : FiniteListing U) (permutation : LabelIso U U) (n length : Nat) :
    (electionSPAfterReversingJointsProfile vertices permutation n).multiplicity length =
      PermutationOrbitInventory vertices permutation length - ((if length = 2 then n/2 else 0) + (if length = 1 then n%2 else 0)) := by rfl
theorem publication_final_ordinary_column_bound (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n) (matrix : ElectionSPOrdinaryOwnerHistogram vertices permutation joints)
    (realized : ∃ owners, electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners = matrix) (i : Fin (n+1)) :
    (electionSPOrdinaryHistogramColumnProfile vertices permutation joints matrix realized i).bound =
      (electionSPOrdinaryRemainingListing vertices joints).elements.length := by rfl
theorem publication_final_ordinary_column_multiplicity (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n) (matrix : ElectionSPOrdinaryOwnerHistogram vertices permutation joints)
    (realized : ∃ owners, electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners = matrix) (i : Fin (n+1)) (length : Nat) :
    (electionSPOrdinaryHistogramColumnProfile vertices permutation joints matrix realized i).multiplicity length =
      if within : length ≤ (electionSPOrdinaryRemainingListing vertices joints).elements.length then
        (matrix ⟨length, Nat.lt_succ_of_le within⟩ i).val else 0 := by rfl
theorem publication_final_reflected_column_bound (vertices : FiniteListing U) (source : LabelIso U U) (m : Nat)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionSPFlatPositionAction true m))
    (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) :
    (electionSPReflectedHistogramColumnProfile vertices source m matrix orbit).bound = vertices.elements.length := by rfl
theorem publication_final_reflected_column_multiplicity (vertices : FiniteListing U) (source : LabelIso U U) (m : Nat)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionSPFlatPositionAction true m))
    (orbit : PermutationOrbit (electionSPFlatPositionAction true m)) (q : Nat) :
    (electionSPReflectedHistogramColumnProfile vertices source m matrix orbit).multiplicity q =
      if q = 0 then 0 else if within : electionSPReflectedOwnerCyclePeriod m orbit*q ≤ vertices.elements.length then
        (matrix ⟨electionSPReflectedOwnerCyclePeriod m orbit*q, Nat.lt_succ_of_le within⟩ orbit).val else 0 := by rfl
theorem publication_final_nonempty_profile_anchor (profile : NumericCycleProfile) (positive : 0 < numericCycleProfileWeight profile) :
    (numericCycleProfileVertexListing profile).elements[0]? =
      some (electionSPNumericNonemptyProfileAnchor profile positive) := by
  have bound : 0 < (numericCycleProfileVertexListing profile).elements.length := by
    rw [numeric_cycle_profile_vertex_weight]
    exact positive
  change (numericCycleProfileVertexListing profile).elements[0]? =
    some ((numericCycleProfileVertexListing profile).elements[0]'bound)
  exact List.getElem?_eq_getElem bound
theorem publication_final_ordinary_owner_histogram (vertices : FiniteListing U) (permutation : LabelIso U U) {n : Nat}
    (joints : ElectionSPOrdinaryFixedJointTuple permutation n)
    (owners : PermutationOrbit (electionSPOrdinaryRemainingPermutation permutation joints) → Fin (n+1)) :
    electionSPOrdinaryOwnerLengthHistogram vertices permutation joints owners =
      fiberColorPopulationMatrix (electionSPOrdinaryOwnerOrbitListing vertices permutation joints)
        (electionSPOrdinaryOwnerLengthTag vertices permutation joints) (fun _ => Fin (n+1)) owners := by rfl
end
section
variable {V : Type u} {I : Type w}
theorem publication_final_color_population_vector (vertices : FiniteListing V) (tag : V → I) (i : I) :
    (colorPopulationVector vertices tag i).val = (tagFiberListing vertices tag i).elements.length := by rfl
end
section
variable {V : Type u} {C : Type w}
theorem publication_final_fiber_color_population_matrix (vertices : FiniteListing V) (tag : V → C)
    (cells : C → Type z) (values : ∀ v, cells (tag v)) (c : C) (i : cells c) :
    (fiberColorPopulationMatrix vertices tag cells values c i).val =
      (colorPopulationVector (tagFiberListing vertices tag c) (splitFiberFunction tag cells values c) i).val := by rfl
end
section
theorem publication_final_gamma_parity_zero {I : Type} (slots : LabelIso I I) (exchange : I → Bool) (i : I) :
    electionRMTGammaPowerPoleParity slots exchange 0 i = false := by rfl
theorem publication_final_gamma_parity_succ {I : Type} (slots : LabelIso I I) (exchange : I → Bool) (n : Nat) (i : I) :
    electionRMTGammaPowerPoleParity slots exchange (n+1) i =
      Bool.xor (electionRMTGammaPowerPoleParity slots exchange n i) (exchange ((slots.power n).forward i)) := by rfl
end
section
variable {V : Type u}
theorem publication_final_label_identity_forward (x : V) :
    (LabelIso.identity V).forward x = x := by rfl
theorem publication_final_block_power_forward {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (n : Nat) (C : Quotient partition.val)
    (v : PartitionBlock partition.val C) :
    ((strongSetBlockPower partition n C).forward v).val = (permutation.power n).forward v.val := by rfl
theorem publication_final_orbit_return_value (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (orbit : StrongSetBlockOrbit partition) :
    strongSetOrbitReturn vertices partition orbit =
      (strongSetBlockPower partition (StrongSetBlockCyclePeriod vertices partition orbit) (strongSetOrbitBase partition orbit)).trans
        (fiberEqualityLabels (PartitionBlock partition.val)
          (finite_orbit_period_exact (quotientListing vertices partition.val)
            (equivariantPartitionBlockPermutation partition) orbit).2.1) := by rfl
end
section
variable {I : Type u} (fiber : I → Type z)
theorem publication_final_fiber_equality_forward {a b : I} (same : a = b) (x : fiber a) :
    (fiberEqualityLabels fiber same).forward x = same ▸ x := by rfl
end
theorem publication_final_label_frame_index_bound (groups : List Nat) (i : Fin groups.length) :
    i.val < groups.length := by exact i.isLt
section
variable {V : Type u}
theorem publication_final_frame_interpreter_nil_code (c : Nat) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [] c)) :
    (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).Code = FlatStrongGraph V h := by rw [flatMarkedRecursiveFrameInterpreter]
theorem publication_final_frame_interpreter_nil_mark (c : Nat) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [] c)) :
    (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).mark = h := by rw [flatMarkedRecursiveFrameInterpreter]
theorem publication_final_frame_interpreter_nil_assemble (c : Nat) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [] c)) :
    HEq (fun code : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).Code =>
      ((flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble code).val)
      (fun graph : FlatStrongGraph V h => graph.val) := by rw [flatMarkedRecursiveFrameInterpreter]
theorem publication_final_frame_interpreter_cons_code (k g c : Nat) (rest : List (Nat × Nat))
    (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (x : V) (firstPortal : ∀ v,allocation.tag v = some 0 ↔ v = x) :
    (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code =
      (let remaining := flatMarkedRootLabelGroups rest c
       let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
       let child := flatMarkedRecursiveFrameInterpreter rest c cores (flatMarkedFrameEntry allocation)
         (flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation)
       Sigma (fun childCode : child.Code => FlatMarkedShellFactorCode
         (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
         (FlatMarkedCorePool (child.assemble childCode) child.mark) (flatMarkedFramePortal allocation firstPortal))) := by
  have same : Classical.choose (flat_marked_independent_allocation_singleton_portal vertices h
      (k :: g :: flatMarkedRootLabelGroups rest c) allocation) = x :=
    (firstPortal _).mp (Classical.choose_spec (flat_marked_independent_allocation_singleton_portal vertices h
      (k :: g :: flatMarkedRootLabelGroups rest c) allocation)).2.1
  subst x
  rw [flatMarkedRecursiveFrameInterpreter] <;> rfl

theorem publication_final_frame_interpreter_cons_mark (k g c : Nat) (rest : List (Nat × Nat))
    (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (x : V) (firstPortal : ∀ v,allocation.tag v = some 0 ↔ v = x) :
    (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark = x := by
  have same : Classical.choose (flat_marked_independent_allocation_singleton_portal vertices h
      (k :: g :: flatMarkedRootLabelGroups rest c) allocation) = x :=
    (firstPortal _).mp (Classical.choose_spec (flat_marked_independent_allocation_singleton_portal vertices h
      (k :: g :: flatMarkedRootLabelGroups rest c) allocation)).2.1
  subst x
  rw [flatMarkedRecursiveFrameInterpreter] <;> rfl

theorem publication_final_frame_interpreter_cons_assemble (k g c : Nat) (rest : List (Nat × Nat))
    (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    (x : V) (firstPortal : ∀ v,allocation.tag v = some 0 ↔ v = x) :
    HEq (fun code : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code =>
      ((flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code).val)
      (let remaining := flatMarkedRootLabelGroups rest c
       let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
       let child := flatMarkedRecursiveFrameInterpreter rest c cores (flatMarkedFrameEntry allocation)
         (flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation)
       fun code : Sigma (fun childCode : child.Code => FlatMarkedShellFactorCode
         (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
         (FlatMarkedCorePool (child.assemble childCode) child.mark) (flatMarkedFramePortal allocation firstPortal)) =>
         flatMarkedPhysicalFrameRelation
           (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val) := by
  have same : Classical.choose (flat_marked_independent_allocation_singleton_portal vertices h
      (k :: g :: flatMarkedRootLabelGroups rest c) allocation) = x :=
    (firstPortal _).mp (Classical.choose_spec (flat_marked_independent_allocation_singleton_portal vertices h
      (k :: g :: flatMarkedRootLabelGroups rest c) allocation)).2.1
  subst x
  rw [flatMarkedRecursiveFrameInterpreter] <;> rfl

theorem publication_final_whole_frame_mark {vertices : FiniteListing V} {h : V} {kg : List (Nat × Nat)} {c : Nat}
    (code : FlatMarkedWholeFrameCode vertices h kg c) :
    flatMarkedWholeFrameMark code = (flatMarkedRecursiveFrameInterpreter kg c vertices h code.1).mark := by rfl
theorem publication_final_whole_frame_graph {vertices : FiniteListing V} {h : V} {kg : List (Nat × Nat)} {c : Nat}
    (code : FlatMarkedWholeFrameCode vertices h kg c) :
    flatMarkedWholeFrameGraph code = (flatMarkedRecursiveFrameInterpreter kg c vertices h code.1).assemble code.2 := by rfl
theorem publication_final_physical_frame_graph_value (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1::k::g::groups)}
    {firstPortal : ∀ v,allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    (flatMarkedPhysicalFrameGraph vertices data).val = flatMarkedPhysicalFrameRelation data := by rfl
theorem publication_final_whole_code_graph_value (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (positive : 0 < c) (code : FlatMarkedWholeMarkedCode vertices h x kg c) :
    (flatMarkedWholeCodeToGraph vertices h x kg c positive code).val = flatMarkedWholeFrameGraph code.val := by rfl
theorem publication_final_whole_graph_code_available (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (graph : FlatMarkedWholeProfileGraph vertices h x kg c) :
    ∃ code : FlatMarkedWholeMarkedCode vertices h x kg c,flatMarkedWholeFrameGraph code.val = graph.val := by
  obtain ⟨allocation,code,mark,same⟩ := flat_marked_whole_original_profile_code graph.property
  exact ⟨⟨⟨allocation,code⟩,mark⟩,same⟩

theorem publication_final_whole_graph_code_value (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (graph : FlatMarkedWholeProfileGraph vertices h x kg c)
    (existsCode : ∃ code : FlatMarkedWholeMarkedCode vertices h x kg c,flatMarkedWholeFrameGraph code.val = graph.val) :
    flatMarkedWholeGraphToCode vertices h x kg c graph = Classical.choose existsCode := by rfl
theorem publication_final_whole_profile_labels_value (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (positive : 0 < c) (graph : FlatMarkedWholeProfileGraph vertices h x kg c) :
    (flatMarkedWholeProfileCodeLabels vertices h x kg c positive).forward graph =
      flatMarkedWholeGraphToCode vertices h x kg c graph := by rfl
theorem publication_final_manuscript_shell_labels_value (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    flatMarkedManuscriptWholeShellLabels vertices different =
      (flatMarkedWholeShapeGraphLabels vertices different).trans
        (sigmaFiberwiseLabels _ _ (fun shape => flatMarkedWholeProfileCodeLabels vertices h x
          shape.val.1 shape.val.2 shape.property.2.1)) := by rfl
end
section
variable {V : Type u} {vertices : FiniteListing V} {h : V} {marks : V → Prop}
theorem publication_final_core_owner_type (core : PhysicalCoreDescriptor vertices h marks) :
    PhysicalCoreOwner core =
      {owner : V → {a // core.survivors a} //
        (∀ q, owner q.val = q) ∧
        ∀ q, ¬ CanonicalInflatablePosition core.state q → ∀ a, owner a = q → a = q.val} := by rfl
theorem publication_final_core_owner_frame_vertices (core : PhysicalCoreDescriptor vertices h marks)
    (owner : PhysicalCoreOwner core) : (physicalCoreOwnerFrame core owner).vertices = vertices := by rfl
theorem publication_final_core_owner_frame_label (core : PhysicalCoreDescriptor vertices h marks)
    (owner : PhysicalCoreOwner core) (a : V) : (physicalCoreOwnerFrame core owner).label a = owner.val a := by rfl
theorem publication_final_core_owner_frame_entry (core : PhysicalCoreDescriptor vertices h marks)
    (owner : PhysicalCoreOwner core) (q : {a // core.survivors a}) :
    (physicalCoreOwnerFrame core owner).entry q = q.val := by rfl
theorem publication_final_core_fiber_type (core : PhysicalCoreDescriptor vertices h marks) :
    PhysicalCoreFiberCode core = Sigma (fun owner : PhysicalCoreOwner core =>
      SingleEntryInflationData core.state.relation (physicalCoreOwnerFrame core owner).label
        (physicalCoreOwnerFrame core owner).entry) := by rfl
theorem publication_final_core_presentation_type (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    PhysicalCorePresentationCode vertices h marks =
      Sigma (fun core : PhysicalCoreDescriptor vertices h marks => PhysicalCoreFiberCode core) := by rfl
theorem publication_final_core_descriptor_state_value (vertices : FiniteListing V) (h : V)
    (marks survivors : V → Prop) (headerIn : survivors h)
    (graph : StrongRootedGraph {a // survivors a} ⟨h,headerIn⟩) :
    physicalCoreDescriptorState vertices h marks survivors headerIn graph =
      {carrier := {a // survivors a}, vertices := subtypeListing vertices survivors,
       relation := graph.val, header := ⟨h,headerIn⟩, marks := fun a => marks a.val,
       strong := graph.property.1, headerValid := graph.property.2.2} := by rfl
theorem publication_final_core_state_value (core : PhysicalCoreDescriptor vertices h marks) :
    core.state = physicalCoreDescriptorState vertices h marks core.survivors core.headerIn core.graph := by rfl
end
section
theorem publication_final_canonical_clean_core_value (state : MarkedStrongState.{u}) :
    canonicalMarkedCleanCore state =
      {carrier := CanonicalMarkedCoreVertex state,
       vertices := quotientListing state.vertices (canonicalCleanSetoid state),
       relation := canonicalMarkedCoreRelation state,
       header := canonicalMarkedCoreVertex state state.header,
       marks := fun q => ∃ v, state.marks v ∧ canonicalMarkedCoreVertex state v = q,
       strong := canonical_marked_core_strong state,
       headerValid := canonical_marked_core_header_valid state} := by rfl
theorem publication_final_canonical_frame_vertices (state : MarkedStrongState.{u}) :
    (canonicalOriginalInflationFrame state).vertices = state.vertices := by rfl
theorem publication_final_canonical_frame_label (state : MarkedStrongState.{u}) (a : state.carrier) :
    (canonicalOriginalInflationFrame state).label a = canonicalMarkedCoreVertex state a := by rfl
theorem publication_final_canonical_frame_entry (state : MarkedStrongState.{u}) (q : CanonicalMarkedCoreVertex state) :
    (canonicalOriginalInflationFrame state).entry q = ((canonicalCoreEntryLabels state).forward q).val := by rfl
theorem publication_final_inflation_cell_present (core : MarkedStrongState.{u}) {A : Type v}
    (extras : FiniteListing A) (counts : ColorPopulationVector extras {q // CanonicalInflatablePosition core q})
    (q : core.carrier) (position : CanonicalInflatablePosition core q) :
    inflationProfileCellSize core extras counts q = 1 + (counts ⟨q,position⟩).val := by simp [inflationProfileCellSize, position]
theorem publication_final_inflation_cell_absent (core : MarkedStrongState.{u}) {A : Type v}
    (extras : FiniteListing A) (counts : ColorPopulationVector extras {q // CanonicalInflatablePosition core q})
    (q : core.carrier) (position : ¬ CanonicalInflatablePosition core q) :
    inflationProfileCellSize core extras counts q = 1 := by simp [inflationProfileCellSize, position]
theorem publication_final_canonical_profile_weight (core : MarkedStrongState.{u}) {A : Type v}
    (extras : FiniteListing A) (counts : ColorPopulationVector extras {q // CanonicalInflatablePosition core q}) :
    canonicalInflationProfileWeight core extras counts =
      (core.vertices.elements.map (fun q =>
        StrongRootNumber (inflationProfileCellSize core extras counts q) *
        (2 ^ inflationProfileCellSize core extras counts q - 1) ^
          graphOutDegree core.vertices core.relation q)).prod := by rfl
end
section
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
theorem publication_final_native_physical_contents_value
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret) :
    markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node =
      ⟨node.fst,node.snd.1,fun q =>
        @Subtype.val
          (MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))))
          (fun code =>
            let physical := markedTowerFinitePhysicalCodesDecode fuel
              (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) code
            MarkedTowerPhysicalTreeNativeLevels physical (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) ∧
            MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
            markedTowerPhysicalTreePins physical (some ⟨frame.entry q.val,frame.entryIn q.val⟩)
              (markedTowerFiniteNativeChildMarks frame marks q.val) ∧
            MarkedTowerPhysicalTreeIndependentCoreCells physical (markedTowerFiniteNativeChildMarks frame marks q.val))
          (node.snd.2 q)⟩ := by rfl
end
section
theorem publication_final_cyclic_assignment_type (slots length : Nat) (sizes : Fin (slots+1) → Nat)
    (slot_bound : 0 < slots+1) :
    CyclicOrbitAssignment length sizes =
      @OrbitRegionAssignment (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length
        (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) := by rfl
theorem publication_final_assignment_region_type {slots length : Nat} {sizes : Fin (slots+1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length+1)) (slot_bound : 0 < slots+1) :
    AssignmentRegion assignment k =
      @OrbitAssignedRegion (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length
        (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) assignment k := by rfl
theorem publication_final_assignment_zero_region_type {slots length : Nat} {sizes : Fin (slots+1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (slot_bound : 0 < slots+1) (length_bound : 0 < length+1) :
    AssignmentZeroRegion assignment =
      @OrbitAssignedRegion (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length
        (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) assignment ⟨0,length_bound⟩ := by rfl
theorem publication_final_assignment_step_value {slots length : Nat} {sizes : Fin (slots+1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length+1)) (slot_bound : 0 < slots+1) :
    assignmentRegionStep assignment k =
      @orbitAssignedStep (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length
        (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) assignment k := by apply label_iso_ext; intro a; apply Subtype.ext; rfl
theorem publication_final_assignment_return_value {slots length : Nat} {sizes : Fin (slots+1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (slot_bound : 0 < slots+1) :
    assignmentReturnPermutation assignment =
      @orbitAssignedReturn (OrbitCycleVertex length sizes) (orbitCyclePermutation length sizes) length
        (orbitCycleOrigin length sizes ⟨0,slot_bound⟩) assignment := by apply label_iso_ext; intro a; apply Subtype.ext; rfl
theorem publication_final_cyclic_strong_family_type {slots length : Nat} {sizes : Fin (slots+1) → Nat}
    [positive : NeZero (length+1)] (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) :
    CyclicAssignedStrongFamily assignment loops =
      {atoms : (k : Fin (length+1)) → StrongSetAtom (AssignmentRegion assignment k) loops //
        ∀ k, strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k+1)} := by rfl
theorem publication_final_cyclic_all_valid_family_type {slots length : Nat} {sizes : Fin (slots+1) → Nat}
    [positive : NeZero (length+1)] (assignment : CyclicOrbitAssignment length sizes) :
    AllValidCyclicAssignedStrongFamily assignment =
      {family : CyclicAssignedStrongFamily assignment false // ∀ k, strongAtomAllRootsValid
        ((@Subtype.val ((k : Fin (length+1)) → StrongSetAtom (AssignmentRegion assignment k) false)
          (fun atoms => ∀ k, strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k+1)) family) k)} := by rfl
end
section
variable {V : Type u} {h : V} {tree : RootedParentTree V h}
theorem publication_final_assembled_focus_root (inputs : TreeLocalData tree) :
    assembledFocus inputs h = none := by simp [assembledFocus]
theorem publication_final_assembled_focus_proper (inputs : TreeLocalData tree) (v : V) (different : v ≠ h) :
    assembledFocus inputs v = Option.map Subtype.val
      ((inputs.assemblies (tree.parent v)).val.fst.val ⟨v,different,rfl⟩) := by simp [assembledFocus, different]
theorem publication_final_assembled_direct_root (inputs : TreeLocalData tree) :
    assembledDirect inputs h ↔ False := by simp [assembledDirect]
theorem publication_final_assembled_direct_proper (inputs : TreeLocalData tree) (v : V) (different : v ≠ h) :
    assembledDirect inputs v ↔ (inputs.assemblies (tree.parent v)).val.snd.val ⟨v,different,rfl⟩ := by simp [assembledDirect, different]
theorem publication_final_assembled_grammar_tree (inputs : TreeLocalData tree) :
    (assembleTreeGrammar inputs).tree = tree := by rfl
theorem publication_final_assembled_grammar_focus (inputs : TreeLocalData tree) (v : V) :
    (assembleTreeGrammar inputs).focus v = assembledFocus inputs v := by rfl
theorem publication_final_assembled_grammar_direct (inputs : TreeLocalData tree) (v : V) :
    (assembleTreeGrammar inputs).direct v ↔ assembledDirect inputs v := by rfl
theorem publication_final_assembled_grammar_escape (inputs : TreeLocalData tree) (v : V) :
    (assembleTreeGrammar inputs).escape v ↔ inputs.escape v := by rfl
end
/-- The element type of an explicitly supplied finite-population witness. -/
abbrev publicationPopulationCarrier {A : Type u} (_witness : FiniteListing A) : Type u := A
theorem publication_final_population_selfcoreTowerExitTargetListing_complete :
∀ {Q : Type v} (vertices : ReducibleFlow.Formal.FiniteListing Q) (outer : Q → Q → Prop) (ret : Option Q) (q : Q) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.selfcoreTowerExitTargetListing vertices outer ret q)), List.Mem input (ReducibleFlow.Formal.selfcoreTowerExitTargetListing vertices outer ret q).elements := fun {Q} vertices outer ret q input => (ReducibleFlow.Formal.selfcoreTowerExitTargetListing vertices outer ret q).complete input
theorem publication_final_population_selfcoreTowerExitTargetListing_nodup :
∀ {Q : Type v} (vertices : ReducibleFlow.Formal.FiniteListing Q) (outer : Q → Q → Prop) (ret : Option Q) (q : Q), (ReducibleFlow.Formal.selfcoreTowerExitTargetListing vertices outer ret q).elements.Nodup := fun {Q} vertices outer ret q => (ReducibleFlow.Formal.selfcoreTowerExitTargetListing vertices outer ret q).nodup
theorem publication_final_population_selfcoreMHistogramRows_complete :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop) (child ret : V) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.selfcoreMHistogramRows vertices E child ret)), List.Mem input (ReducibleFlow.Formal.selfcoreMHistogramRows vertices E child ret).elements := fun {V} vertices E child ret input => (ReducibleFlow.Formal.selfcoreMHistogramRows vertices E child ret).complete input
theorem publication_final_population_selfcoreMHistogramRows_nodup :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop) (child ret : V), (ReducibleFlow.Formal.selfcoreMHistogramRows vertices E child ret).elements.Nodup := fun {V} vertices E child ret => (ReducibleFlow.Formal.selfcoreMHistogramRows vertices E child ret).nodup
theorem publication_final_population_colorPopulationAssignmentListing_complete :
∀ {V : Type u} {I : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V) (classes : ReducibleFlow.Formal.FiniteListing I) (reference : V → I) (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.colorPopulationAssignmentListing vertices classes reference)), List.Mem input (ReducibleFlow.Formal.colorPopulationAssignmentListing vertices classes reference).elements := fun {V} {I} vertices classes reference input => (ReducibleFlow.Formal.colorPopulationAssignmentListing vertices classes reference).complete input
theorem publication_final_population_colorPopulationAssignmentListing_nodup :
∀ {V : Type u} {I : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V) (classes : ReducibleFlow.Formal.FiniteListing I) (reference : V → I), (ReducibleFlow.Formal.colorPopulationAssignmentListing vertices classes reference).elements.Nodup := fun {V} {I} vertices classes reference => (ReducibleFlow.Formal.colorPopulationAssignmentListing vertices classes reference).nodup
theorem publication_final_population_markedTowerFiniteEntryLevelListing_complete :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteEntryLevelListing vertices)),
  List.Mem input (ReducibleFlow.Formal.markedTowerFiniteEntryLevelListing vertices).elements := fun {C} vertices input => (ReducibleFlow.Formal.markedTowerFiniteEntryLevelListing vertices).complete input
theorem publication_final_population_markedTowerFiniteEntryLevelListing_nodup :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C),
  (ReducibleFlow.Formal.markedTowerFiniteEntryLevelListing vertices).elements.Nodup := fun {C} vertices => (ReducibleFlow.Formal.markedTowerFiniteEntryLevelListing vertices).nodup
theorem publication_final_population_markedTowerFiniteEntryOwnerListing_complete :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteEntryOwnerListing vertices)),
  List.Mem input (ReducibleFlow.Formal.markedTowerFiniteEntryOwnerListing vertices).elements := fun {C} vertices input => (ReducibleFlow.Formal.markedTowerFiniteEntryOwnerListing vertices).complete input
theorem publication_final_population_markedTowerFiniteEntryOwnerListing_nodup :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C),
  (ReducibleFlow.Formal.markedTowerFiniteEntryOwnerListing vertices).elements.Nodup := fun {C} vertices => (ReducibleFlow.Formal.markedTowerFiniteEntryOwnerListing vertices).nodup
theorem publication_final_population_markedTowerFiniteIndependentNativePopulationListing_complete :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (ret : Option C)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks ret)),
  List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks ret).elements := fun {C} fuel vertices header marks ret input =>
  (ReducibleFlow.Formal.markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks ret).complete
    input
theorem publication_final_population_markedTowerFiniteIndependentNativePopulationListing_nodup :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (ret : Option C),
  (ReducibleFlow.Formal.markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks
        ret).elements.Nodup := fun {C} fuel vertices header marks ret =>
  (ReducibleFlow.Formal.markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks ret).nodup
theorem publication_final_population_markedTowerFiniteOriginalJointCoreGraphListing_complete :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)),
  List.Mem input (ReducibleFlow.Formal.markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements := fun {C} vertices header marks input =>
  (ReducibleFlow.Formal.markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).complete input
theorem publication_final_population_markedTowerFiniteOriginalJointCoreGraphListing_nodup :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop),
  (ReducibleFlow.Formal.markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.Nodup := fun {C} vertices header marks =>
  (ReducibleFlow.Formal.markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).nodup
theorem publication_final_population_markedTowerFinitePhysicalCodesListing_complete :
∀ (fuel : Nat) {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFinitePhysicalCodesListing fuel vertices)),
  List.Mem input (ReducibleFlow.Formal.markedTowerFinitePhysicalCodesListing fuel vertices).elements := fun fuel {C} vertices input => (ReducibleFlow.Formal.markedTowerFinitePhysicalCodesListing fuel vertices).complete input
theorem publication_final_population_markedTowerFinitePhysicalCodesListing_nodup :
∀ (fuel : Nat) {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C),
  (ReducibleFlow.Formal.markedTowerFinitePhysicalCodesListing fuel vertices).elements.Nodup := fun fuel {C} vertices => (ReducibleFlow.Formal.markedTowerFinitePhysicalCodesListing fuel vertices).nodup
theorem publication_final_population_markedTowerFiniteReturnedCellSourcesListing_complete :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children
        q)),
  List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children
        q).elements := fun {C} fuel vertices frame marks ret outer children q input =>
  (ReducibleFlow.Formal.markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children
        q).complete
    input
theorem publication_final_population_markedTowerFiniteReturnedCellSourcesListing_nodup :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient),
  (ReducibleFlow.Formal.markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children
        q).elements.Nodup := fun {C} fuel vertices frame marks ret outer children q =>
  (ReducibleFlow.Formal.markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children
      q).nodup
theorem publication_final_population_markedTowerFiniteReturnedNonReturnTargetsListing_complete :
∀ {C : Type u} (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (q : frame.quotient)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)),
  List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements := fun {C} frame marks ret outer q input =>
  (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).complete input
theorem publication_final_population_markedTowerFiniteReturnedNonReturnTargetsListing_nodup :
∀ {C : Type u} (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (q : frame.quotient),
  (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.Nodup := fun {C} frame marks ret outer q =>
  (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).nodup
theorem publication_final_population_markedTowerFiniteReturnedSourceTargetsListing_complete :
∀ {C : Type u} (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (q : frame.quotient)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q)),
  List.Mem input (ReducibleFlow.Formal.markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).elements := fun {C} frame marks ret outer q input =>
  (ReducibleFlow.Formal.markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).complete input
theorem publication_final_population_markedTowerFiniteReturnedSourceTargetsListing_nodup :
∀ {C : Type u} (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (q : frame.quotient),
  (ReducibleFlow.Formal.markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).elements.Nodup := fun {C} frame marks ret outer q =>
  (ReducibleFlow.Formal.markedTowerFiniteReturnedSourceTargetsListing frame marks ret outer q).nodup
theorem publication_final_population_markedTowerFiniteRoutedCellFixedSignatureSourcesListing_complete :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat)
  (signature :
    ReducibleFlow.Formal.ColorPopulationVector
      (ReducibleFlow.Formal.markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (Fin (depth + 1)))
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer
        children q fat depth signature)),
  List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer
        children q fat depth signature).elements := fun {C} fuel vertices frame marks ret outer children q fat depth signature input =>
  (ReducibleFlow.Formal.markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer
        children q fat depth signature).complete
    input
theorem publication_final_population_markedTowerFiniteRoutedCellFixedSignatureSourcesListing_nodup :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat)
  (signature :
    ReducibleFlow.Formal.ColorPopulationVector
      (ReducibleFlow.Formal.markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (Fin (depth + 1))),
  (ReducibleFlow.Formal.markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer
        children q fat depth signature).elements.Nodup := fun {C} fuel vertices frame marks ret outer children q fat depth signature =>
  (ReducibleFlow.Formal.markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer
      children q fat depth signature).nodup
theorem publication_final_population_markedTowerFiniteRoutedCellSourcesListing_complete :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat
        depth)),
  List.Mem input
    (ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat
        depth).elements := fun {C} fuel vertices frame marks ret outer children q fat depth input =>
  (ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat
        depth).complete
    input
theorem publication_final_population_markedTowerFiniteRoutedCellSourcesListing_nodup :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat),
  (ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat
        depth).elements.Nodup := fun {C} fuel vertices frame marks ret outer children q fat depth =>
  (ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat
      depth).nodup
theorem publication_final_population_markedTowerPhysicalLabelAllocationListing_complete :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationListing vertices frame marks)),
  List.Mem input (ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationListing vertices frame marks).elements := fun {C} vertices frame marks input =>
  (ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationListing vertices frame marks).complete input
theorem publication_final_population_markedTowerPhysicalLabelAllocationListing_nodup :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop),
  (ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationListing vertices frame marks).elements.Nodup := fun {C} vertices frame marks =>
  (ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationListing vertices frame marks).nodup
theorem publication_final_population_markedTowerPhysicalLabelChoicesListing_complete :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerPhysicalLabelChoicesListing vertices frame marks)),
  List.Mem input (ReducibleFlow.Formal.markedTowerPhysicalLabelChoicesListing vertices frame marks).elements := fun {C} vertices frame marks input =>
  (ReducibleFlow.Formal.markedTowerPhysicalLabelChoicesListing vertices frame marks).complete input
theorem publication_final_population_markedTowerPhysicalLabelChoicesListing_nodup :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop),
  (ReducibleFlow.Formal.markedTowerPhysicalLabelChoicesListing vertices frame marks).elements.Nodup := fun {C} vertices frame marks => (ReducibleFlow.Formal.markedTowerPhysicalLabelChoicesListing vertices frame marks).nodup
theorem publication_final_population_markedTowerPhysicalOwnerAssignmentsListing_complete :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerPhysicalOwnerAssignmentsListing vertices frame marks)),
  List.Mem input (ReducibleFlow.Formal.markedTowerPhysicalOwnerAssignmentsListing vertices frame marks).elements := fun {C} vertices frame marks input =>
  (ReducibleFlow.Formal.markedTowerPhysicalOwnerAssignmentsListing vertices frame marks).complete input
theorem publication_final_population_markedTowerPhysicalOwnerAssignmentsListing_nodup :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop),
  (ReducibleFlow.Formal.markedTowerPhysicalOwnerAssignmentsListing vertices frame marks).elements.Nodup := fun {C} vertices frame marks =>
  (ReducibleFlow.Formal.markedTowerPhysicalOwnerAssignmentsListing vertices frame marks).nodup
theorem publication_final_population_markedTowerPhysicalLabelPool_complete :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (color : Bool)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedTowerPhysicalLabelPool vertices frame marks color)),
  List.Mem input (ReducibleFlow.Formal.markedTowerPhysicalLabelPool vertices frame marks color).elements := fun {C} vertices frame marks color input =>
  (ReducibleFlow.Formal.markedTowerPhysicalLabelPool vertices frame marks color).complete input
theorem publication_final_population_markedTowerPhysicalLabelPool_nodup :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (color : Bool),
  (ReducibleFlow.Formal.markedTowerPhysicalLabelPool vertices frame marks color).elements.Nodup := fun {C} vertices frame marks color =>
  (ReducibleFlow.Formal.markedTowerPhysicalLabelPool vertices frame marks color).nodup
theorem publication_final_population_acyclicGraphListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.acyclicGraphListing vertices)),
  List.Mem input (ReducibleFlow.Formal.acyclicGraphListing vertices).elements := fun {V} vertices input => (ReducibleFlow.Formal.acyclicGraphListing vertices).complete input
theorem publication_final_population_acyclicGraphListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.acyclicGraphListing vertices).elements.Nodup := fun {V} vertices => (ReducibleFlow.Formal.acyclicGraphListing vertices).nodup
theorem publication_final_population_acyclicHeaderGraphListing_complete :
∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing C) (owner : V → C)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.acyclicHeaderGraphListing tails heads owner)),
  List.Mem input (ReducibleFlow.Formal.acyclicHeaderGraphListing tails heads owner).elements := fun {V} {C} tails heads owner input => (ReducibleFlow.Formal.acyclicHeaderGraphListing tails heads owner).complete input
theorem publication_final_population_acyclicHeaderGraphListing_nodup :
∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing C) (owner : V → C),
  (ReducibleFlow.Formal.acyclicHeaderGraphListing tails heads owner).elements.Nodup := fun {V} {C} tails heads owner => (ReducibleFlow.Formal.acyclicHeaderGraphListing tails heads owner).nodup
theorem publication_final_population_allValidCyclicAssignedStrongFamilyListing_complete :
∀ {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
  (assignment : ReducibleFlow.Formal.CyclicOrbitAssignment length sizes)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.allValidCyclicAssignedStrongFamilyListing assignment)),
  List.Mem input (ReducibleFlow.Formal.allValidCyclicAssignedStrongFamilyListing assignment).elements := fun {slots length} {sizes} assignment input =>
  (ReducibleFlow.Formal.allValidCyclicAssignedStrongFamilyListing assignment).complete input
theorem publication_final_population_allValidCyclicAssignedStrongFamilyListing_nodup :
∀ {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
  (assignment : ReducibleFlow.Formal.CyclicOrbitAssignment length sizes),
  (ReducibleFlow.Formal.allValidCyclicAssignedStrongFamilyListing assignment).elements.Nodup := fun {slots length} {sizes} assignment =>
  (ReducibleFlow.Formal.allValidCyclicAssignedStrongFamilyListing assignment).nodup
theorem publication_final_population_allValidStrongInvariantAtomListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.allValidStrongInvariantAtomListing vertices permutation)),
  List.Mem input (ReducibleFlow.Formal.allValidStrongInvariantAtomListing vertices permutation).elements := fun {V} vertices permutation input =>
  (ReducibleFlow.Formal.allValidStrongInvariantAtomListing vertices permutation).complete input
theorem publication_final_population_allValidStrongInvariantAtomListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V),
  (ReducibleFlow.Formal.allValidStrongInvariantAtomListing vertices permutation).elements.Nodup := fun {V} vertices permutation => (ReducibleFlow.Formal.allValidStrongInvariantAtomListing vertices permutation).nodup
theorem publication_final_population_anchoredInvariantSelectionListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (anchor : V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.anchoredInvariantSelectionListing vertices permutation anchor)),
  List.Mem input (ReducibleFlow.Formal.anchoredInvariantSelectionListing vertices permutation anchor).elements := fun {V} vertices permutation anchor input =>
  (ReducibleFlow.Formal.anchoredInvariantSelectionListing vertices permutation anchor).complete input
theorem publication_final_population_anchoredInvariantSelectionListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (anchor : V), (ReducibleFlow.Formal.anchoredInvariantSelectionListing vertices permutation anchor).elements.Nodup := fun {V} vertices permutation anchor =>
  (ReducibleFlow.Formal.anchoredInvariantSelectionListing vertices permutation anchor).nodup
theorem publication_final_population_assignmentZeroRegionListing_complete :
∀ {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
  (assignment : ReducibleFlow.Formal.CyclicOrbitAssignment length sizes)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.assignmentZeroRegionListing assignment)),
  List.Mem input (ReducibleFlow.Formal.assignmentZeroRegionListing assignment).elements := fun {slots length} {sizes} assignment input =>
  (ReducibleFlow.Formal.assignmentZeroRegionListing assignment).complete input
theorem publication_final_population_assignmentZeroRegionListing_nodup :
∀ {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
  (assignment : ReducibleFlow.Formal.CyclicOrbitAssignment length sizes),
  (ReducibleFlow.Formal.assignmentZeroRegionListing assignment).elements.Nodup := fun {slots length} {sizes} assignment => (ReducibleFlow.Formal.assignmentZeroRegionListing assignment).nodup
theorem publication_final_population_coverPredicateListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (required : V → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.coverPredicateListing vertices required)),
  List.Mem input (ReducibleFlow.Formal.coverPredicateListing vertices required).elements := fun {V} vertices required input => (ReducibleFlow.Formal.coverPredicateListing vertices required).complete input
theorem publication_final_population_coverPredicateListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (required : V → Prop),
  (ReducibleFlow.Formal.coverPredicateListing vertices required).elements.Nodup := fun {V} vertices required => (ReducibleFlow.Formal.coverPredicateListing vertices required).nodup
theorem publication_final_population_cyclicOrbitAssignmentListing_complete :
∀ {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.cyclicOrbitAssignmentListing length sizes)),
  List.Mem input (ReducibleFlow.Formal.cyclicOrbitAssignmentListing length sizes).elements := fun {slots} length sizes input => (ReducibleFlow.Formal.cyclicOrbitAssignmentListing length sizes).complete input
theorem publication_final_population_cyclicOrbitAssignmentListing_nodup :
∀ {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat),
  (ReducibleFlow.Formal.cyclicOrbitAssignmentListing length sizes).elements.Nodup := fun {slots} length sizes => (ReducibleFlow.Formal.cyclicOrbitAssignmentListing length sizes).nodup
theorem publication_final_population_dagraphListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.dagraphListing vertices)),
  List.Mem input (ReducibleFlow.Formal.dagraphListing vertices).elements := fun {V} vertices input => (ReducibleFlow.Formal.dagraphListing vertices).complete input
theorem publication_final_population_dagraphListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.dagraphListing vertices).elements.Nodup := fun {V} vertices => (ReducibleFlow.Formal.dagraphListing vertices).nodup
theorem publication_final_population_electionAcceptedHeaderListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (data : ReducibleFlow.Formal.ElectionSCCAssembly V)
  (C : Quotient data.partition)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionAcceptedHeaderListing vertices data C)),
  List.Mem input (ReducibleFlow.Formal.electionAcceptedHeaderListing vertices data C).elements := fun {V} vertices data C input => (ReducibleFlow.Formal.electionAcceptedHeaderListing vertices data C).complete input
theorem publication_final_population_electionAcceptedHeaderListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (data : ReducibleFlow.Formal.ElectionSCCAssembly V)
  (C : Quotient data.partition), (ReducibleFlow.Formal.electionAcceptedHeaderListing vertices data C).elements.Nodup := fun {V} vertices data C => (ReducibleFlow.Formal.electionAcceptedHeaderListing vertices data C).nodup
theorem publication_final_population_electionAssemblyListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionAssemblyListing vertices)),
  List.Mem input (ReducibleFlow.Formal.electionAssemblyListing vertices).elements := fun {V} vertices input => (ReducibleFlow.Formal.electionAssemblyListing vertices).complete input
theorem publication_final_population_electionAssemblyListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.electionAssemblyListing vertices).elements.Nodup := fun {V} vertices => (ReducibleFlow.Formal.electionAssemblyListing vertices).nodup
theorem publication_final_population_electionGraphListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (mode : ReducibleFlow.Formal.ElectionMode)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionGraphListing vertices mode)),
  List.Mem input (ReducibleFlow.Formal.electionGraphListing vertices mode).elements := fun {V} vertices mode input => (ReducibleFlow.Formal.electionGraphListing vertices mode).complete input
theorem publication_final_population_electionGraphListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (mode : ReducibleFlow.Formal.ElectionMode),
  (ReducibleFlow.Formal.electionGraphListing vertices mode).elements.Nodup := fun {V} vertices mode => (ReducibleFlow.Formal.electionGraphListing vertices mode).nodup
theorem publication_final_population_electionModeOriginalLoopedGraphListing_complete :
∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionModeOriginalLoopedGraphListing mode vertices)),
  List.Mem input (ReducibleFlow.Formal.electionModeOriginalLoopedGraphListing mode vertices).elements := fun mode {V} vertices input =>
  (ReducibleFlow.Formal.electionModeOriginalLoopedGraphListing mode vertices).complete input
theorem publication_final_population_electionModeOriginalLoopedGraphListing_nodup :
∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.electionModeOriginalLoopedGraphListing mode vertices).elements.Nodup := fun mode {V} vertices => (ReducibleFlow.Formal.electionModeOriginalLoopedGraphListing mode vertices).nodup
theorem publication_final_population_electionModeOriginalUnlabeledGraphListing_complete :
∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionModeOriginalUnlabeledGraphListing mode vertices)),
  List.Mem input (ReducibleFlow.Formal.electionModeOriginalUnlabeledGraphListing mode vertices).elements := fun mode {V} vertices input =>
  (ReducibleFlow.Formal.electionModeOriginalUnlabeledGraphListing mode vertices).complete input
theorem publication_final_population_electionModeOriginalUnlabeledGraphListing_nodup :
∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.electionModeOriginalUnlabeledGraphListing mode vertices).elements.Nodup := fun mode {V} vertices => (ReducibleFlow.Formal.electionModeOriginalUnlabeledGraphListing mode vertices).nodup
theorem publication_final_population_electionModeOriginalUnlabeledLoopedGraphListing_complete :
∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionModeOriginalUnlabeledLoopedGraphListing mode vertices)),
  List.Mem input (ReducibleFlow.Formal.electionModeOriginalUnlabeledLoopedGraphListing mode vertices).elements := fun mode {V} vertices input =>
  (ReducibleFlow.Formal.electionModeOriginalUnlabeledLoopedGraphListing mode vertices).complete input
theorem publication_final_population_electionModeOriginalUnlabeledLoopedGraphListing_nodup :
∀ (mode : ReducibleFlow.Formal.ElectionMode) {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.electionModeOriginalUnlabeledLoopedGraphListing mode vertices).elements.Nodup := fun mode {V} vertices => (ReducibleFlow.Formal.electionModeOriginalUnlabeledLoopedGraphListing mode vertices).nodup
theorem publication_final_population_electionRMTAllPhaseOwnerHistogramListing_complete :
∀ {U W : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (targets : ReducibleFlow.Formal.FiniteListing W)
  (source : ReducibleFlow.Formal.LabelIso U U) (target : ReducibleFlow.Formal.LabelIso W W)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramListing vertices targets source target)),
  List.Mem input (ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramListing vertices targets source target).elements := fun {U W} vertices targets source target input =>
  (ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramListing vertices targets source target).complete input
theorem publication_final_population_electionRMTAllPhaseOwnerHistogramListing_nodup :
∀ {U W : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (targets : ReducibleFlow.Formal.FiniteListing W)
  (source : ReducibleFlow.Formal.LabelIso U U) (target : ReducibleFlow.Formal.LabelIso W W),
  (ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramListing vertices targets source target).elements.Nodup := fun {U W} vertices targets source target =>
  (ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramListing vertices targets source target).nodup
theorem publication_final_population_electionSPFixedPoleFlagsListing_complete :
∀ (exchange : Bool)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionSPFixedPoleFlagsListing exchange)),
  List.Mem input (ReducibleFlow.Formal.electionSPFixedPoleFlagsListing exchange).elements := fun exchange input => (ReducibleFlow.Formal.electionSPFixedPoleFlagsListing exchange).complete input
theorem publication_final_population_electionSPFixedPoleFlagsListing_nodup :
∀ (exchange : Bool), (ReducibleFlow.Formal.electionSPFixedPoleFlagsListing exchange).elements.Nodup := fun exchange => (ReducibleFlow.Formal.electionSPFixedPoleFlagsListing exchange).nodup
theorem publication_final_population_electionSPFixedProfileFrameListing_complete :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  (exchange : Bool)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPFixedProfileFrameListing vertices permutation exchange)),
  List.Mem input (ReducibleFlow.Formal.electionSPFixedProfileFrameListing vertices permutation exchange).elements := fun {U} vertices permutation exchange input =>
  (ReducibleFlow.Formal.electionSPFixedProfileFrameListing vertices permutation exchange).complete input
theorem publication_final_population_electionSPFixedProfileFrameListing_nodup :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  (exchange : Bool),
  (ReducibleFlow.Formal.electionSPFixedProfileFrameListing vertices permutation exchange).elements.Nodup := fun {U} vertices permutation exchange =>
  (ReducibleFlow.Formal.electionSPFixedProfileFrameListing vertices permutation exchange).nodup
theorem publication_final_population_electionSPNumericJointPopulationListing_complete :
∀ (profile : ReducibleFlow.Formal.NumericCycleProfile) (n : Nat)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPNumericJointPopulationListing profile n)),
  List.Mem input (ReducibleFlow.Formal.electionSPNumericJointPopulationListing profile n).elements := fun profile n input => (ReducibleFlow.Formal.electionSPNumericJointPopulationListing profile n).complete input
theorem publication_final_population_electionSPNumericJointPopulationListing_nodup :
∀ (profile : ReducibleFlow.Formal.NumericCycleProfile) (n : Nat),
  (ReducibleFlow.Formal.electionSPNumericJointPopulationListing profile n).elements.Nodup := fun profile n => (ReducibleFlow.Formal.electionSPNumericJointPopulationListing profile n).nodup
theorem publication_final_population_electionSPOrdinaryCycleOwnerCellListing_complete :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  (pattern : ReducibleFlow.Formal.ElectionSPOrdinaryAllCycleOwners permutation) (i : Fin (pattern.fst + 1))
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i)),
  List.Mem input (ReducibleFlow.Formal.electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i).elements := fun {U} vertices permutation pattern i input =>
  (ReducibleFlow.Formal.electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i).complete input
theorem publication_final_population_electionSPOrdinaryCycleOwnerCellListing_nodup :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  (pattern : ReducibleFlow.Formal.ElectionSPOrdinaryAllCycleOwners permutation) (i : Fin (pattern.fst + 1)),
  (ReducibleFlow.Formal.electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i).elements.Nodup := fun {U} vertices permutation pattern i =>
  (ReducibleFlow.Formal.electionSPOrdinaryCycleOwnerCellListing vertices permutation pattern i).nodup
theorem publication_final_population_electionSPOrdinaryOwnerHistogramListing_complete :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramListing vertices permutation joints)),
  List.Mem input (ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramListing vertices permutation joints).elements := fun {U} vertices permutation {n} joints input =>
  (ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramListing vertices permutation joints).complete input
theorem publication_final_population_electionSPOrdinaryOwnerHistogramListing_nodup :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n),
  (ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramListing vertices permutation joints).elements.Nodup := fun {U} vertices permutation {n} joints =>
  (ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramListing vertices permutation joints).nodup
theorem publication_final_population_electionSPOrdinaryOwnerOrbitListing_complete :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPOrdinaryOwnerOrbitListing vertices permutation joints)),
  List.Mem input (ReducibleFlow.Formal.electionSPOrdinaryOwnerOrbitListing vertices permutation joints).elements := fun {U} vertices permutation {n} joints input =>
  (ReducibleFlow.Formal.electionSPOrdinaryOwnerOrbitListing vertices permutation joints).complete input
theorem publication_final_population_electionSPOrdinaryOwnerOrbitListing_nodup :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n),
  (ReducibleFlow.Formal.electionSPOrdinaryOwnerOrbitListing vertices permutation joints).elements.Nodup := fun {U} vertices permutation {n} joints =>
  (ReducibleFlow.Formal.electionSPOrdinaryOwnerOrbitListing vertices permutation joints).nodup
theorem publication_final_population_electionSPOrdinaryPositiveJointOrderListing_complete :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPOrdinaryPositiveJointOrderListing vertices permutation)),
  List.Mem input (ReducibleFlow.Formal.electionSPOrdinaryPositiveJointOrderListing vertices permutation).elements := fun {U} vertices permutation input =>
  (ReducibleFlow.Formal.electionSPOrdinaryPositiveJointOrderListing vertices permutation).complete input
theorem publication_final_population_electionSPOrdinaryPositiveJointOrderListing_nodup :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U),
  (ReducibleFlow.Formal.electionSPOrdinaryPositiveJointOrderListing vertices permutation).elements.Nodup := fun {U} vertices permutation =>
  (ReducibleFlow.Formal.electionSPOrdinaryPositiveJointOrderListing vertices permutation).nodup
theorem publication_final_population_electionSPOrdinaryRemainingListing_complete :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) {permutation : ReducibleFlow.Formal.LabelIso U U}
  {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPOrdinaryRemainingListing vertices joints)),
  List.Mem input (ReducibleFlow.Formal.electionSPOrdinaryRemainingListing vertices joints).elements := fun {U} vertices {permutation} {n} joints input =>
  (ReducibleFlow.Formal.electionSPOrdinaryRemainingListing vertices joints).complete input
theorem publication_final_population_electionSPOrdinaryRemainingListing_nodup :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) {permutation : ReducibleFlow.Formal.LabelIso U U}
  {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n),
  (ReducibleFlow.Formal.electionSPOrdinaryRemainingListing vertices joints).elements.Nodup := fun {U} vertices {permutation} {n} joints =>
  (ReducibleFlow.Formal.electionSPOrdinaryRemainingListing vertices joints).nodup
theorem publication_final_population_electionSPReflectedHistogramListing_complete :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (source : ReducibleFlow.Formal.LabelIso U U) (m : Nat)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPReflectedHistogramListing vertices source m)),
  List.Mem input (ReducibleFlow.Formal.electionSPReflectedHistogramListing vertices source m).elements := fun {U} vertices source m input =>
  (ReducibleFlow.Formal.electionSPReflectedHistogramListing vertices source m).complete input
theorem publication_final_population_electionSPReflectedHistogramListing_nodup :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (source : ReducibleFlow.Formal.LabelIso U U) (m : Nat),
  (ReducibleFlow.Formal.electionSPReflectedHistogramListing vertices source m).elements.Nodup := fun {U} vertices source m => (ReducibleFlow.Formal.electionSPReflectedHistogramListing vertices source m).nodup
theorem publication_final_population_electionSPReversingPositiveJointOrderListing_complete :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionSPReversingPositiveJointOrderListing vertices)),
  List.Mem input (ReducibleFlow.Formal.electionSPReversingPositiveJointOrderListing vertices).elements := fun {U} vertices input => (ReducibleFlow.Formal.electionSPReversingPositiveJointOrderListing vertices).complete input
theorem publication_final_population_electionSPReversingPositiveJointOrderListing_nodup :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U),
  (ReducibleFlow.Formal.electionSPReversingPositiveJointOrderListing vertices).elements.Nodup := fun {U} vertices => (ReducibleFlow.Formal.electionSPReversingPositiveJointOrderListing vertices).nodup
theorem publication_final_population_electionT2ActualLeafOrbitListing_complete :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : V → Prop) (selectedAction : ∀ (v : V), selected v ↔ selected (permutation.forward v))
  (forest : ReducibleFlow.Formal.ElectionT2EqParentForest permutation selected)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest)),
  List.Mem input
    (ReducibleFlow.Formal.electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements := fun {V} vertices permutation selected selectedAction forest input =>
  (ReducibleFlow.Formal.electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).complete
    input
theorem publication_final_population_electionT2ActualLeafOrbitListing_nodup :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : V → Prop) (selectedAction : ∀ (v : V), selected v ↔ selected (permutation.forward v))
  (forest : ReducibleFlow.Formal.ElectionT2EqParentForest permutation selected),
  (ReducibleFlow.Formal.electionT2ActualLeafOrbitListing vertices permutation selected selectedAction
        forest).elements.Nodup := fun {V} vertices permutation selected selectedAction forest =>
  (ReducibleFlow.Formal.electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).nodup
theorem publication_final_population_electionT2EqOriginalFixedSelectedSomeStrongListing_complete :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : V → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected)),
  List.Mem input
    (ReducibleFlow.Formal.electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected).elements := fun {V} vertices permutation selected input =>
  (ReducibleFlow.Formal.electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected).complete input
theorem publication_final_population_electionT2EqOriginalFixedSelectedSomeStrongListing_nodup :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : V → Prop),
  (ReducibleFlow.Formal.electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected).elements.Nodup := fun {V} vertices permutation selected =>
  (ReducibleFlow.Formal.electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected).nodup
theorem publication_final_population_electionT2EqOriginalFixedSomeStrongListing_complete :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionT2EqOriginalFixedSomeStrongListing vertices permutation)),
  List.Mem input (ReducibleFlow.Formal.electionT2EqOriginalFixedSomeStrongListing vertices permutation).elements := fun {V} vertices permutation input =>
  (ReducibleFlow.Formal.electionT2EqOriginalFixedSomeStrongListing vertices permutation).complete input
theorem publication_final_population_electionT2EqOriginalFixedSomeStrongListing_nodup :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V),
  (ReducibleFlow.Formal.electionT2EqOriginalFixedSomeStrongListing vertices permutation).elements.Nodup := fun {V} vertices permutation =>
  (ReducibleFlow.Formal.electionT2EqOriginalFixedSomeStrongListing vertices permutation).nodup
theorem publication_final_population_electionT2SourcePayloadCounterKeyListing_complete :
∀ {N : Type} (vertices : ReducibleFlow.Formal.FiniteListing N) (nodes : N → Nat × List Nat)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionT2SourcePayloadCounterKeyListing vertices nodes)),
  List.Mem input (ReducibleFlow.Formal.electionT2SourcePayloadCounterKeyListing vertices nodes).elements := fun {N} vertices nodes input =>
  (ReducibleFlow.Formal.electionT2SourcePayloadCounterKeyListing vertices nodes).complete input
theorem publication_final_population_electionT2SourcePayloadCounterKeyListing_nodup :
∀ {N : Type} (vertices : ReducibleFlow.Formal.FiniteListing N) (nodes : N → Nat × List Nat),
  (ReducibleFlow.Formal.electionT2SourcePayloadCounterKeyListing vertices nodes).elements.Nodup := fun {N} vertices nodes => (ReducibleFlow.Formal.electionT2SourcePayloadCounterKeyListing vertices nodes).nodup
theorem publication_final_population_electionUnderlyingListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.electionUnderlyingListing vertices)),
  List.Mem input (ReducibleFlow.Formal.electionUnderlyingListing vertices).elements := fun {V} vertices input => (ReducibleFlow.Formal.electionUnderlyingListing vertices).complete input
theorem publication_final_population_electionUnderlyingListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.electionUnderlyingListing vertices).elements.Nodup := fun {V} vertices => (ReducibleFlow.Formal.electionUnderlyingListing vertices).nodup
theorem publication_final_population_electionUnmarkedAcceptedSystemListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (partition : Setoid V)
  (regions : ReducibleFlow.Formal.ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
  (cross : ReducibleFlow.Formal.ElectionMarkedCrossGraph partition marked)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.electionUnmarkedAcceptedSystemListing vertices partition regions marked cross)),
  List.Mem input
    (ReducibleFlow.Formal.electionUnmarkedAcceptedSystemListing vertices partition regions marked cross).elements := fun {V} vertices partition regions marked cross input =>
  (ReducibleFlow.Formal.electionUnmarkedAcceptedSystemListing vertices partition regions marked cross).complete input
theorem publication_final_population_electionUnmarkedAcceptedSystemListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (partition : Setoid V)
  (regions : ReducibleFlow.Formal.ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
  (cross : ReducibleFlow.Formal.ElectionMarkedCrossGraph partition marked),
  (ReducibleFlow.Formal.electionUnmarkedAcceptedSystemListing vertices partition regions marked cross).elements.Nodup := fun {V} vertices partition regions marked cross =>
  (ReducibleFlow.Formal.electionUnmarkedAcceptedSystemListing vertices partition regions marked cross).nodup
theorem publication_final_population_equivariantAcyclicHeaderGraphListing_complete :
∀ {B : Type w} {J : Type z} (tails : ReducibleFlow.Formal.FiniteListing B)
  (heads : ReducibleFlow.Formal.FiniteListing J) (owner : B → J) (tailPermutation : ReducibleFlow.Formal.LabelIso B B)
  (headPermutation : ReducibleFlow.Formal.LabelIso J J)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation)),
  List.Mem input
    (ReducibleFlow.Formal.equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation
        headPermutation).elements := fun {B} {J} tails heads owner tailPermutation headPermutation input =>
  (ReducibleFlow.Formal.equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation).complete
    input
theorem publication_final_population_equivariantAcyclicHeaderGraphListing_nodup :
∀ {B : Type w} {J : Type z} (tails : ReducibleFlow.Formal.FiniteListing B)
  (heads : ReducibleFlow.Formal.FiniteListing J) (owner : B → J) (tailPermutation : ReducibleFlow.Formal.LabelIso B B)
  (headPermutation : ReducibleFlow.Formal.LabelIso J J),
  (ReducibleFlow.Formal.equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation
        headPermutation).elements.Nodup := fun {B} {J} tails heads owner tailPermutation headPermutation =>
  (ReducibleFlow.Formal.equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation).nodup
theorem publication_final_population_equivariantMarkedPartitionSplitListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.equivariantMarkedPartitionSplitListing vertices permutation)),
  List.Mem input (ReducibleFlow.Formal.equivariantMarkedPartitionSplitListing vertices permutation).elements := fun {V} vertices permutation input =>
  (ReducibleFlow.Formal.equivariantMarkedPartitionSplitListing vertices permutation).complete input
theorem publication_final_population_equivariantMarkedPartitionSplitListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V),
  (ReducibleFlow.Formal.equivariantMarkedPartitionSplitListing vertices permutation).elements.Nodup := fun {V} vertices permutation => (ReducibleFlow.Formal.equivariantMarkedPartitionSplitListing vertices permutation).nodup
theorem publication_final_population_equivariantMarkedSourceHeaderGraphListing_complete :
∀ {V : Type u} {I : Type v} (tails : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing I) (owner : V → I) (required : I → Prop)
  (tailPermutation : ReducibleFlow.Formal.LabelIso V V) (headPermutation : ReducibleFlow.Formal.LabelIso I I)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.equivariantMarkedSourceHeaderGraphListing tails heads owner required tailPermutation
        headPermutation)),
  List.Mem input
    (ReducibleFlow.Formal.equivariantMarkedSourceHeaderGraphListing tails heads owner required tailPermutation
        headPermutation).elements := fun {V} {I} tails heads owner required tailPermutation headPermutation input =>
  (ReducibleFlow.Formal.equivariantMarkedSourceHeaderGraphListing tails heads owner required tailPermutation
        headPermutation).complete
    input
theorem publication_final_population_equivariantMarkedSourceHeaderGraphListing_nodup :
∀ {V : Type u} {I : Type v} (tails : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing I) (owner : V → I) (required : I → Prop)
  (tailPermutation : ReducibleFlow.Formal.LabelIso V V) (headPermutation : ReducibleFlow.Formal.LabelIso I I),
  (ReducibleFlow.Formal.equivariantMarkedSourceHeaderGraphListing tails heads owner required tailPermutation
        headPermutation).elements.Nodup := fun {V} {I} tails heads owner required tailPermutation headPermutation =>
  (ReducibleFlow.Formal.equivariantMarkedSourceHeaderGraphListing tails heads owner required tailPermutation
      headPermutation).nodup
theorem publication_final_population_equivariantPartitionRegionFamilyListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation : ReducibleFlow.Formal.LabelIso V V}
  (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.equivariantPartitionRegionFamilyListing vertices partition)),
  List.Mem input (ReducibleFlow.Formal.equivariantPartitionRegionFamilyListing vertices partition).elements := fun {V} vertices {permutation} partition input =>
  (ReducibleFlow.Formal.equivariantPartitionRegionFamilyListing vertices partition).complete input
theorem publication_final_population_equivariantPartitionRegionFamilyListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation : ReducibleFlow.Formal.LabelIso V V}
  (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation),
  (ReducibleFlow.Formal.equivariantPartitionRegionFamilyListing vertices partition).elements.Nodup := fun {V} vertices {permutation} partition =>
  (ReducibleFlow.Formal.equivariantPartitionRegionFamilyListing vertices partition).nodup
theorem publication_final_population_equivariantSectionListing_complete :
∀ {I : Type u} (indices : ReducibleFlow.Formal.FiniteListing I) (permutation : ReducibleFlow.Formal.LabelIso I I)
  (fiber : I → Type w) (listings : (i : I) → ReducibleFlow.Formal.FiniteListing (fiber i))
  (step : (i : I) → fiber i → fiber (permutation.forward i))
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.equivariantSectionListing indices permutation fiber listings step)),
  List.Mem input (ReducibleFlow.Formal.equivariantSectionListing indices permutation fiber listings step).elements := fun {I} indices permutation fiber listings step input =>
  (ReducibleFlow.Formal.equivariantSectionListing indices permutation fiber listings step).complete input
theorem publication_final_population_equivariantSectionListing_nodup :
∀ {I : Type u} (indices : ReducibleFlow.Formal.FiniteListing I) (permutation : ReducibleFlow.Formal.LabelIso I I)
  (fiber : I → Type w) (listings : (i : I) → ReducibleFlow.Formal.FiniteListing (fiber i))
  (step : (i : I) → fiber i → fiber (permutation.forward i)),
  (ReducibleFlow.Formal.equivariantSectionListing indices permutation fiber listings step).elements.Nodup := fun {I} indices permutation fiber listings step =>
  (ReducibleFlow.Formal.equivariantSectionListing indices permutation fiber listings step).nodup
theorem publication_final_population_equivariantSetPartitionListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.equivariantSetPartitionListing vertices permutation)),
  List.Mem input (ReducibleFlow.Formal.equivariantSetPartitionListing vertices permutation).elements := fun {V} vertices permutation input =>
  (ReducibleFlow.Formal.equivariantSetPartitionListing vertices permutation).complete input
theorem publication_final_population_equivariantSetPartitionListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V),
  (ReducibleFlow.Formal.equivariantSetPartitionListing vertices permutation).elements.Nodup := fun {V} vertices permutation => (ReducibleFlow.Formal.equivariantSetPartitionListing vertices permutation).nodup
theorem publication_final_population_exactSingleBlockOrbitListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (length : Nat) (anchor : V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.exactSingleBlockOrbitListing vertices permutation length anchor)),
  List.Mem input (ReducibleFlow.Formal.exactSingleBlockOrbitListing vertices permutation length anchor).elements := fun {V} vertices permutation length anchor input =>
  (ReducibleFlow.Formal.exactSingleBlockOrbitListing vertices permutation length anchor).complete input
theorem publication_final_population_exactSingleBlockOrbitListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (length : Nat) (anchor : V),
  (ReducibleFlow.Formal.exactSingleBlockOrbitListing vertices permutation length anchor).elements.Nodup := fun {V} vertices permutation length anchor =>
  (ReducibleFlow.Formal.exactSingleBlockOrbitListing vertices permutation length anchor).nodup
theorem publication_final_population_exactSingleOrbitDecoratedPartitionListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (length : Nat) (anchor : V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor)),
  List.Mem input
    (ReducibleFlow.Formal.exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor).elements := fun {V} vertices permutation length anchor input =>
  (ReducibleFlow.Formal.exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor).complete input
theorem publication_final_population_exactSingleOrbitDecoratedPartitionListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (length : Nat) (anchor : V),
  (ReducibleFlow.Formal.exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor).elements.Nodup := fun {V} vertices permutation length anchor =>
  (ReducibleFlow.Formal.exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor).nodup
theorem publication_final_population_fiberColorPopulationMatrixListing_complete :
∀ {V : Type u} {C : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (classes : ReducibleFlow.Formal.FiniteListing C) (tag : V → C) (cells : C → Type z)
  (cellClasses : (c : C) → ReducibleFlow.Formal.FiniteListing (cells c))
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.fiberColorPopulationMatrixListing vertices classes tag cells cellClasses)),
  List.Mem input
    (ReducibleFlow.Formal.fiberColorPopulationMatrixListing vertices classes tag cells cellClasses).elements := fun {V} {C} vertices classes tag cells cellClasses input =>
  (ReducibleFlow.Formal.fiberColorPopulationMatrixListing vertices classes tag cells cellClasses).complete input
theorem publication_final_population_fiberColorPopulationMatrixListing_nodup :
∀ {V : Type u} {C : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (classes : ReducibleFlow.Formal.FiniteListing C) (tag : V → C) (cells : C → Type z)
  (cellClasses : (c : C) → ReducibleFlow.Formal.FiniteListing (cells c)),
  (ReducibleFlow.Formal.fiberColorPopulationMatrixListing vertices classes tag cells cellClasses).elements.Nodup := fun {V} {C} vertices classes tag cells cellClasses =>
  (ReducibleFlow.Formal.fiberColorPopulationMatrixListing vertices classes tag cells cellClasses).nodup
theorem publication_final_population_fixedElectionGraphListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (mode : ReducibleFlow.Formal.ElectionMode)
  (permutation : ReducibleFlow.Formal.LabelIso V V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.fixedElectionGraphListing vertices mode permutation)),
  List.Mem input (ReducibleFlow.Formal.fixedElectionGraphListing vertices mode permutation).elements := fun {V} vertices mode permutation input =>
  (ReducibleFlow.Formal.fixedElectionGraphListing vertices mode permutation).complete input
theorem publication_final_population_fixedElectionGraphListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (mode : ReducibleFlow.Formal.ElectionMode)
  (permutation : ReducibleFlow.Formal.LabelIso V V),
  (ReducibleFlow.Formal.fixedElectionGraphListing vertices mode permutation).elements.Nodup := fun {V} vertices mode permutation => (ReducibleFlow.Formal.fixedElectionGraphListing vertices mode permutation).nodup
theorem publication_final_population_fixedElectionSCCOrbitAcceptedHeaderListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (data : ReducibleFlow.Formal.ElectionSCCAssembly V)
  (fixed : ReducibleFlow.Formal.electionRelationFixed permutation data.relation)
  (orbit :
    ReducibleFlow.Formal.StrongSetBlockOrbit (ReducibleFlow.Formal.fixedElectionSCCPartition permutation data fixed))
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit)),
  List.Mem input
    (ReducibleFlow.Formal.fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit).elements := fun {V} vertices permutation data fixed orbit input =>
  (ReducibleFlow.Formal.fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit).complete input
theorem publication_final_population_fixedElectionSCCOrbitAcceptedHeaderListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (data : ReducibleFlow.Formal.ElectionSCCAssembly V)
  (fixed : ReducibleFlow.Formal.electionRelationFixed permutation data.relation)
  (orbit :
    ReducibleFlow.Formal.StrongSetBlockOrbit (ReducibleFlow.Formal.fixedElectionSCCPartition permutation data fixed)),
  (ReducibleFlow.Formal.fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit).elements.Nodup := fun {V} vertices permutation data fixed orbit =>
  (ReducibleFlow.Formal.fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit).nodup
theorem publication_final_population_fixedElectionSCCOrbitListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (data : ReducibleFlow.Formal.ElectionSCCAssembly V)
  (fixed : ReducibleFlow.Formal.electionRelationFixed permutation data.relation)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.fixedElectionSCCOrbitListing vertices permutation data fixed)),
  List.Mem input (ReducibleFlow.Formal.fixedElectionSCCOrbitListing vertices permutation data fixed).elements := fun {V} vertices permutation data fixed input =>
  (ReducibleFlow.Formal.fixedElectionSCCOrbitListing vertices permutation data fixed).complete input
theorem publication_final_population_fixedElectionSCCOrbitListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (data : ReducibleFlow.Formal.ElectionSCCAssembly V)
  (fixed : ReducibleFlow.Formal.electionRelationFixed permutation data.relation),
  (ReducibleFlow.Formal.fixedElectionSCCOrbitListing vertices permutation data fixed).elements.Nodup := fun {V} vertices permutation data fixed =>
  (ReducibleFlow.Formal.fixedElectionSCCOrbitListing vertices permutation data fixed).nodup
theorem publication_final_population_fixedElectionUnderlyingSCCAssemblyListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.fixedElectionUnderlyingSCCAssemblyListing vertices permutation)),
  List.Mem input (ReducibleFlow.Formal.fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements := fun {V} vertices permutation input =>
  (ReducibleFlow.Formal.fixedElectionUnderlyingSCCAssemblyListing vertices permutation).complete input
theorem publication_final_population_fixedElectionUnderlyingSCCAssemblyListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V),
  (ReducibleFlow.Formal.fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements.Nodup := fun {V} vertices permutation =>
  (ReducibleFlow.Formal.fixedElectionUnderlyingSCCAssemblyListing vertices permutation).nodup
theorem publication_final_population_fixedElectionUnmarkedAcceptedSystemListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation : ReducibleFlow.Formal.LabelIso V V}
  (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation)
  (regions : ReducibleFlow.Formal.StrongSetAtomSection partition Bool.false)
  (marked :
    ReducibleFlow.Formal.InvariantPredicate (ReducibleFlow.Formal.equivariantPartitionBlockPermutation partition))
  (cross : ReducibleFlow.Formal.FixedElectionMarkedCrossGraph partition marked)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked cross)),
  List.Mem input
    (ReducibleFlow.Formal.fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked cross).elements := fun {V} vertices {permutation} partition regions marked cross input =>
  (ReducibleFlow.Formal.fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked cross).complete
    input
theorem publication_final_population_fixedElectionUnmarkedAcceptedSystemListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation : ReducibleFlow.Formal.LabelIso V V}
  (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation)
  (regions : ReducibleFlow.Formal.StrongSetAtomSection partition Bool.false)
  (marked :
    ReducibleFlow.Formal.InvariantPredicate (ReducibleFlow.Formal.equivariantPartitionBlockPermutation partition))
  (cross : ReducibleFlow.Formal.FixedElectionMarkedCrossGraph partition marked),
  (ReducibleFlow.Formal.fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked
        cross).elements.Nodup := fun {V} vertices {permutation} partition regions marked cross =>
  (ReducibleFlow.Formal.fixedElectionUnmarkedAcceptedSystemListing vertices partition regions marked cross).nodup
theorem publication_final_population_fixedSingleSourceDAGListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.fixedSingleSourceDAGListing vertices)),
  List.Mem input (ReducibleFlow.Formal.fixedSingleSourceDAGListing vertices).elements := fun {V} vertices input => (ReducibleFlow.Formal.fixedSingleSourceDAGListing vertices).complete input
theorem publication_final_population_fixedSingleSourceDAGListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.fixedSingleSourceDAGListing vertices).elements.Nodup := fun {V} vertices => (ReducibleFlow.Formal.fixedSingleSourceDAGListing vertices).nodup
theorem publication_final_population_fixedSourceMarkedSinkDAGListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (r : V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.fixedSourceMarkedSinkDAGListing vertices r)),
  List.Mem input (ReducibleFlow.Formal.fixedSourceMarkedSinkDAGListing vertices r).elements := fun {V} vertices r input => (ReducibleFlow.Formal.fixedSourceMarkedSinkDAGListing vertices r).complete input
theorem publication_final_population_fixedSourceMarkedSinkDAGListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (r : V),
  (ReducibleFlow.Formal.fixedSourceMarkedSinkDAGListing vertices r).elements.Nodup := fun {V} vertices r => (ReducibleFlow.Formal.fixedSourceMarkedSinkDAGListing vertices r).nodup
theorem publication_final_population_flatMarkedConeListing_complete :
∀ {C : Type u} (cones : ReducibleFlow.Formal.FiniteListing C) (portal : C)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedConeListing cones portal)),
  List.Mem input (ReducibleFlow.Formal.flatMarkedConeListing cones portal).elements := fun {C} cones portal input => (ReducibleFlow.Formal.flatMarkedConeListing cones portal).complete input
theorem publication_final_population_flatMarkedConeListing_nodup :
∀ {C : Type u} (cones : ReducibleFlow.Formal.FiniteListing C) (portal : C),
  (ReducibleFlow.Formal.flatMarkedConeListing cones portal).elements.Nodup := fun {C} cones portal => (ReducibleFlow.Formal.flatMarkedConeListing cones portal).nodup
theorem publication_final_population_flatMarkedLabelCodeListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h m : V) (groups : List Nat)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.flatMarkedLabelCodeListing vertices h m groups)),
  List.Mem input (ReducibleFlow.Formal.flatMarkedLabelCodeListing vertices h m groups).elements := fun {V} vertices h m groups input =>
  (ReducibleFlow.Formal.flatMarkedLabelCodeListing vertices h m groups).complete input
theorem publication_final_population_flatMarkedLabelCodeListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h m : V) (groups : List Nat),
  (ReducibleFlow.Formal.flatMarkedLabelCodeListing vertices h m groups).elements.Nodup := fun {V} vertices h m groups => (ReducibleFlow.Formal.flatMarkedLabelCodeListing vertices h m groups).nodup
theorem publication_final_population_flatMarkedLabelFrameListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h m : V} (different : m ≠ h) (groups : List Nat)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.flatMarkedLabelFrameListing vertices different groups)),
  List.Mem input (ReducibleFlow.Formal.flatMarkedLabelFrameListing vertices different groups).elements := fun {V} vertices {h m} different groups input =>
  (ReducibleFlow.Formal.flatMarkedLabelFrameListing vertices different groups).complete input
theorem publication_final_population_flatMarkedLabelFrameListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h m : V} (different : m ≠ h) (groups : List Nat),
  (ReducibleFlow.Formal.flatMarkedLabelFrameListing vertices different groups).elements.Nodup := fun {V} vertices {h m} different groups =>
  (ReducibleFlow.Formal.flatMarkedLabelFrameListing vertices different groups).nodup
theorem publication_final_population_flatMarkedManuscriptProfileShellCodeListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h x : V} (different : x ≠ h)
  (shape : ReducibleFlow.Formal.FlatMarkedLiteralShapeKey vertices.elements.length)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.flatMarkedManuscriptProfileShellCodeListing vertices different shape)),
  List.Mem input (ReducibleFlow.Formal.flatMarkedManuscriptProfileShellCodeListing vertices different shape).elements := fun {V} vertices {h x} different shape input =>
  (ReducibleFlow.Formal.flatMarkedManuscriptProfileShellCodeListing vertices different shape).complete input
theorem publication_final_population_flatMarkedManuscriptProfileShellCodeListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h x : V} (different : x ≠ h)
  (shape : ReducibleFlow.Formal.FlatMarkedLiteralShapeKey vertices.elements.length),
  (ReducibleFlow.Formal.flatMarkedManuscriptProfileShellCodeListing vertices different shape).elements.Nodup := fun {V} vertices {h x} different shape =>
  (ReducibleFlow.Formal.flatMarkedManuscriptProfileShellCodeListing vertices different shape).nodup
theorem publication_final_population_flatMarkedPortalAllocationListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h x : V} (different : x ≠ h) (groups : List Nat)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.flatMarkedPortalAllocationListing vertices different groups)),
  List.Mem input (ReducibleFlow.Formal.flatMarkedPortalAllocationListing vertices different groups).elements := fun {V} vertices {h x} different groups input =>
  (ReducibleFlow.Formal.flatMarkedPortalAllocationListing vertices different groups).complete input
theorem publication_final_population_flatMarkedPortalAllocationListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {h x : V} (different : x ≠ h) (groups : List Nat),
  (ReducibleFlow.Formal.flatMarkedPortalAllocationListing vertices different groups).elements.Nodup := fun {V} vertices {h x} different groups =>
  (ReducibleFlow.Formal.flatMarkedPortalAllocationListing vertices different groups).nodup
theorem publication_final_population_flatMarkedPortalBitsListing_complete :
∀ {L P : Type u} (pool : ReducibleFlow.Formal.FiniteListing P)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatMarkedPortalBitsListing (L := L) pool)),
  List.Mem input (ReducibleFlow.Formal.flatMarkedPortalBitsListing (L := L) pool).elements := fun {L P} pool input => (ReducibleFlow.Formal.flatMarkedPortalBitsListing (L := L) pool).complete input
theorem publication_final_population_flatMarkedPortalBitsListing_nodup :
∀ {L P : Type u} (pool : ReducibleFlow.Formal.FiniteListing P),
  (ReducibleFlow.Formal.flatMarkedPortalBitsListing (L := L) pool).elements.Nodup := fun {L P} pool => (ReducibleFlow.Formal.flatMarkedPortalBitsListing (L := L) pool).nodup
theorem publication_final_population_flatMarkedWholeIsGraphListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h x r : V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.flatMarkedWholeIsGraphListing vertices h x r)),
  List.Mem input (ReducibleFlow.Formal.flatMarkedWholeIsGraphListing vertices h x r).elements := fun {V} vertices h x r input => (ReducibleFlow.Formal.flatMarkedWholeIsGraphListing vertices h x r).complete input
theorem publication_final_population_flatMarkedWholeIsGraphListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h x r : V),
  (ReducibleFlow.Formal.flatMarkedWholeIsGraphListing vertices h x r).elements.Nodup := fun {V} vertices h x r => (ReducibleFlow.Formal.flatMarkedWholeIsGraphListing vertices h x r).nodup
theorem publication_final_population_flatMarkedWholeValidGraphListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h x : V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.flatMarkedWholeValidGraphListing vertices h x)),
  List.Mem input (ReducibleFlow.Formal.flatMarkedWholeValidGraphListing vertices h x).elements := fun {V} vertices h x input => (ReducibleFlow.Formal.flatMarkedWholeValidGraphListing vertices h x).complete input
theorem publication_final_population_flatMarkedWholeValidGraphListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h x : V),
  (ReducibleFlow.Formal.flatMarkedWholeValidGraphListing vertices h x).elements.Nodup := fun {V} vertices h x => (ReducibleFlow.Formal.flatMarkedWholeValidGraphListing vertices h x).nodup
theorem publication_final_population_flatStrongGraphListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h : V)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.flatStrongGraphListing vertices h)),
  List.Mem input (ReducibleFlow.Formal.flatStrongGraphListing vertices h).elements := fun {V} vertices h input => (ReducibleFlow.Formal.flatStrongGraphListing vertices h).complete input
theorem publication_final_population_flatStrongGraphListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h : V),
  (ReducibleFlow.Formal.flatStrongGraphListing vertices h).elements.Nodup := fun {V} vertices h => (ReducibleFlow.Formal.flatStrongGraphListing vertices h).nodup
theorem publication_final_population_groupActionOrbitListing_complete :
∀ {G : Type u} {X : Type v} (action : ReducibleFlow.Formal.FiniteGroupAction G X)
  (objects : ReducibleFlow.Formal.FiniteListing X)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.groupActionOrbitListing action objects)),
  List.Mem input (ReducibleFlow.Formal.groupActionOrbitListing action objects).elements := fun {G} {X} action objects input => (ReducibleFlow.Formal.groupActionOrbitListing action objects).complete input
theorem publication_final_population_groupActionOrbitListing_nodup :
∀ {G : Type u} {X : Type v} (action : ReducibleFlow.Formal.FiniteGroupAction G X)
  (objects : ReducibleFlow.Formal.FiniteListing X),
  (ReducibleFlow.Formal.groupActionOrbitListing action objects).elements.Nodup := fun {G} {X} action objects => (ReducibleFlow.Formal.groupActionOrbitListing action objects).nodup
theorem publication_final_population_headerCrossListing_complete :
∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing C)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.headerCrossListing tails heads)),
  List.Mem input (ReducibleFlow.Formal.headerCrossListing tails heads).elements := fun {V} {C} tails heads input => (ReducibleFlow.Formal.headerCrossListing tails heads).complete input
theorem publication_final_population_headerCrossListing_nodup :
∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing C), (ReducibleFlow.Formal.headerCrossListing tails heads).elements.Nodup := fun {V} {C} tails heads => (ReducibleFlow.Formal.headerCrossListing tails heads).nodup
theorem publication_final_population_inflationPhysicalCellListing_complete :
∀ {core : ReducibleFlow.Formal.MarkedStrongState} {V : Type v}
  (frame : ReducibleFlow.Formal.CanonicalCoreInflationFrame core V) (q : core.carrier)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.inflationPhysicalCellListing frame q)),
  List.Mem input (ReducibleFlow.Formal.inflationPhysicalCellListing frame q).elements := fun {core} {V} frame q input => (ReducibleFlow.Formal.inflationPhysicalCellListing frame q).complete input
theorem publication_final_population_inflationPhysicalCellListing_nodup :
∀ {core : ReducibleFlow.Formal.MarkedStrongState} {V : Type v}
  (frame : ReducibleFlow.Formal.CanonicalCoreInflationFrame core V) (q : core.carrier),
  (ReducibleFlow.Formal.inflationPhysicalCellListing frame q).elements.Nodup := fun {core} {V} frame q => (ReducibleFlow.Formal.inflationPhysicalCellListing frame q).nodup
theorem publication_final_population_inflationPositionListing_complete :
∀ (core : ReducibleFlow.Formal.MarkedStrongState)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.inflationPositionListing core)),
  List.Mem input (ReducibleFlow.Formal.inflationPositionListing core).elements := fun core input => (ReducibleFlow.Formal.inflationPositionListing core).complete input
theorem publication_final_population_inflationPositionListing_nodup :
∀ (core : ReducibleFlow.Formal.MarkedStrongState), (ReducibleFlow.Formal.inflationPositionListing core).elements.Nodup := fun core => (ReducibleFlow.Formal.inflationPositionListing core).nodup
theorem publication_final_population_invariantPredicateListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.invariantPredicateListing vertices permutation)),
  List.Mem input (ReducibleFlow.Formal.invariantPredicateListing vertices permutation).elements := fun {V} vertices permutation input =>
  (ReducibleFlow.Formal.invariantPredicateListing vertices permutation).complete input
theorem publication_final_population_invariantPredicateListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V),
  (ReducibleFlow.Formal.invariantPredicateListing vertices permutation).elements.Nodup := fun {V} vertices permutation => (ReducibleFlow.Formal.invariantPredicateListing vertices permutation).nodup
theorem publication_final_population_markedSourceHeaderGraphListing_complete :
∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing C) (owner : V → C) (required : C → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.markedSourceHeaderGraphListing tails heads owner required)),
  List.Mem input (ReducibleFlow.Formal.markedSourceHeaderGraphListing tails heads owner required).elements := fun {V} {C} tails heads owner required input =>
  (ReducibleFlow.Formal.markedSourceHeaderGraphListing tails heads owner required).complete input
theorem publication_final_population_markedSourceHeaderGraphListing_nodup :
∀ {V : Type u} {C : Type v} (tails : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing C) (owner : V → C) (required : C → Prop),
  (ReducibleFlow.Formal.markedSourceHeaderGraphListing tails heads owner required).elements.Nodup := fun {V} {C} tails heads owner required =>
  (ReducibleFlow.Formal.markedSourceHeaderGraphListing tails heads owner required).nodup
theorem publication_final_population_optionalQuotientClasses_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {selected : V → Prop}
  (forest : ReducibleFlow.Formal.ParentForest V selected)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.optionalQuotientClasses vertices forest)),
  List.Mem input (ReducibleFlow.Formal.optionalQuotientClasses vertices forest).elements := fun {V} vertices {selected} forest input =>
  (ReducibleFlow.Formal.optionalQuotientClasses vertices forest).complete input
theorem publication_final_population_optionalQuotientClasses_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {selected : V → Prop}
  (forest : ReducibleFlow.Formal.ParentForest V selected),
  (ReducibleFlow.Formal.optionalQuotientClasses vertices forest).elements.Nodup := fun {V} vertices {selected} forest => (ReducibleFlow.Formal.optionalQuotientClasses vertices forest).nodup
theorem publication_final_population_optionalQuotientSlotListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {selected : V → Prop}
  {forest : ReducibleFlow.Formal.ParentForest V selected} (owners : ReducibleFlow.Formal.ForestOwners forest)
  (allowed : V → Prop)
  (quotient : ReducibleFlow.Formal.ForestRoot forest → ReducibleFlow.Formal.ForestRoot forest → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.optionalQuotientSlotListing vertices owners allowed quotient)),
  List.Mem input (ReducibleFlow.Formal.optionalQuotientSlotListing vertices owners allowed quotient).elements := fun {V} vertices {selected} {forest} owners allowed quotient input =>
  (ReducibleFlow.Formal.optionalQuotientSlotListing vertices owners allowed quotient).complete input
theorem publication_final_population_optionalQuotientSlotListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {selected : V → Prop}
  {forest : ReducibleFlow.Formal.ParentForest V selected} (owners : ReducibleFlow.Formal.ForestOwners forest)
  (allowed : V → Prop)
  (quotient : ReducibleFlow.Formal.ForestRoot forest → ReducibleFlow.Formal.ForestRoot forest → Prop),
  (ReducibleFlow.Formal.optionalQuotientSlotListing vertices owners allowed quotient).elements.Nodup := fun {V} vertices {selected} {forest} owners allowed quotient =>
  (ReducibleFlow.Formal.optionalQuotientSlotListing vertices owners allowed quotient).nodup
theorem publication_final_population_originalMarkedStrongGraphListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h : V) (marks : V → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.originalMarkedStrongGraphListing vertices h marks)),
  List.Mem input (ReducibleFlow.Formal.originalMarkedStrongGraphListing vertices h marks).elements := fun {V} vertices h marks input =>
  (ReducibleFlow.Formal.originalMarkedStrongGraphListing vertices h marks).complete input
theorem publication_final_population_originalMarkedStrongGraphListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h : V) (marks : V → Prop),
  (ReducibleFlow.Formal.originalMarkedStrongGraphListing vertices h marks).elements.Nodup := fun {V} vertices h marks => (ReducibleFlow.Formal.originalMarkedStrongGraphListing vertices h marks).nodup
theorem publication_final_population_permutationFixedPointListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.permutationFixedPointListing vertices permutation)),
  List.Mem input (ReducibleFlow.Formal.permutationFixedPointListing vertices permutation).elements := fun {V} vertices permutation input =>
  (ReducibleFlow.Formal.permutationFixedPointListing vertices permutation).complete input
theorem publication_final_population_permutationFixedPointListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V),
  (ReducibleFlow.Formal.permutationFixedPointListing vertices permutation).elements.Nodup := fun {V} vertices permutation => (ReducibleFlow.Formal.permutationFixedPointListing vertices permutation).nodup
theorem publication_final_population_physicalCoreAddedLabelListing_complete :
∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop}
  (core : ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.physicalCoreAddedLabelListing core)),
  List.Mem input (ReducibleFlow.Formal.physicalCoreAddedLabelListing core).elements := fun {V} {vertices} {h} {marks} core input => (ReducibleFlow.Formal.physicalCoreAddedLabelListing core).complete input
theorem publication_final_population_physicalCoreAddedLabelListing_nodup :
∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop}
  (core : ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks),
  (ReducibleFlow.Formal.physicalCoreAddedLabelListing core).elements.Nodup := fun {V} {vertices} {h} {marks} core => (ReducibleFlow.Formal.physicalCoreAddedLabelListing core).nodup
theorem publication_final_population_physicalCoreOwnerListing_complete :
∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop}
  (core : ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.physicalCoreOwnerListing core)),
  List.Mem input (ReducibleFlow.Formal.physicalCoreOwnerListing core).elements := fun {V} {vertices} {h} {marks} core input => (ReducibleFlow.Formal.physicalCoreOwnerListing core).complete input
theorem publication_final_population_physicalCoreOwnerListing_nodup :
∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop}
  (core : ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks),
  (ReducibleFlow.Formal.physicalCoreOwnerListing core).elements.Nodup := fun {V} {vertices} {h} {marks} core => (ReducibleFlow.Formal.physicalCoreOwnerListing core).nodup
theorem publication_final_population_pointedRegionListing_complete :
∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.pointedRegionListing listing)),
  List.Mem input (ReducibleFlow.Formal.pointedRegionListing listing).elements := fun {V} listing input => (ReducibleFlow.Formal.pointedRegionListing listing).complete input
theorem publication_final_population_pointedRegionListing_nodup :
∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V),
  (ReducibleFlow.Formal.pointedRegionListing listing).elements.Nodup := fun {V} listing => (ReducibleFlow.Formal.pointedRegionListing listing).nodup
theorem publication_final_population_remainingCycleListing_complete :
∀ {I : Type u} (cycles : ReducibleFlow.Formal.FiniteListing I) (anchor : I)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.remainingCycleListing cycles anchor)),
  List.Mem input (ReducibleFlow.Formal.remainingCycleListing cycles anchor).elements := fun {I} cycles anchor input => (ReducibleFlow.Formal.remainingCycleListing cycles anchor).complete input
theorem publication_final_population_remainingCycleListing_nodup :
∀ {I : Type u} (cycles : ReducibleFlow.Formal.FiniteListing I) (anchor : I),
  (ReducibleFlow.Formal.remainingCycleListing cycles anchor).elements.Nodup := fun {I} cycles anchor => (ReducibleFlow.Formal.remainingCycleListing cycles anchor).nodup
theorem publication_final_population_returnFixedValidHeaderListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (E : V → V → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.returnFixedValidHeaderListing vertices permutation E)),
  List.Mem input (ReducibleFlow.Formal.returnFixedValidHeaderListing vertices permutation E).elements := fun {V} vertices permutation E input =>
  (ReducibleFlow.Formal.returnFixedValidHeaderListing vertices permutation E).complete input
theorem publication_final_population_returnFixedValidHeaderListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (E : V → V → Prop), (ReducibleFlow.Formal.returnFixedValidHeaderListing vertices permutation E).elements.Nodup := fun {V} vertices permutation E => (ReducibleFlow.Formal.returnFixedValidHeaderListing vertices permutation E).nodup
theorem publication_final_population_rootedGraphFamilyListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (family : (V → V → Prop) → Prop)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.rootedGraphFamilyListing vertices family)),
  List.Mem input (ReducibleFlow.Formal.rootedGraphFamilyListing vertices family).elements := fun {V} vertices family input => (ReducibleFlow.Formal.rootedGraphFamilyListing vertices family).complete input
theorem publication_final_population_rootedGraphFamilyListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (family : (V → V → Prop) → Prop),
  (ReducibleFlow.Formal.rootedGraphFamilyListing vertices family).elements.Nodup := fun {V} vertices family => (ReducibleFlow.Formal.rootedGraphFamilyListing vertices family).nodup
theorem publication_final_population_selfcoreChainOrdinaryListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h m : V)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.selfcoreChainOrdinaryListing vertices h m)),
  List.Mem input (ReducibleFlow.Formal.selfcoreChainOrdinaryListing vertices h m).elements := fun {V} vertices h m input => (ReducibleFlow.Formal.selfcoreChainOrdinaryListing vertices h m).complete input
theorem publication_final_population_selfcoreChainOrdinaryListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (h m : V),
  (ReducibleFlow.Formal.selfcoreChainOrdinaryListing vertices h m).elements.Nodup := fun {V} vertices h m => (ReducibleFlow.Formal.selfcoreChainOrdinaryListing vertices h m).nodup
theorem publication_final_population_strongRootedGraphListing_complete :
∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (h : V)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.strongRootedGraphListing listing h)),
  List.Mem input (ReducibleFlow.Formal.strongRootedGraphListing listing h).elements := fun {V} listing h input => (ReducibleFlow.Formal.strongRootedGraphListing listing h).complete input
theorem publication_final_population_strongRootedGraphListing_nodup :
∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (h : V),
  (ReducibleFlow.Formal.strongRootedGraphListing listing h).elements.Nodup := fun {V} listing h => (ReducibleFlow.Formal.strongRootedGraphListing listing h).nodup
theorem publication_final_population_strongSetInvariantAtomListing_complete :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (loops : Bool)
  (input :
    ReducibleFlow.Formal.publicationPopulationCarrier
      (ReducibleFlow.Formal.strongSetInvariantAtomListing vertices permutation loops)),
  List.Mem input (ReducibleFlow.Formal.strongSetInvariantAtomListing vertices permutation loops).elements := fun {V} vertices permutation loops input =>
  (ReducibleFlow.Formal.strongSetInvariantAtomListing vertices permutation loops).complete input
theorem publication_final_population_strongSetInvariantAtomListing_nodup :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (loops : Bool), (ReducibleFlow.Formal.strongSetInvariantAtomListing vertices permutation loops).elements.Nodup := fun {V} vertices permutation loops =>
  (ReducibleFlow.Formal.strongSetInvariantAtomListing vertices permutation loops).nodup
theorem publication_final_population_validHeaderListing_complete :
∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop)
  (input : ReducibleFlow.Formal.publicationPopulationCarrier (ReducibleFlow.Formal.validHeaderListing listing E)),
  List.Mem input (ReducibleFlow.Formal.validHeaderListing listing E).elements := fun {V} listing E input => (ReducibleFlow.Formal.validHeaderListing listing E).complete input
theorem publication_final_population_validHeaderListing_nodup :
∀ {V : Type u} (listing : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop),
  (ReducibleFlow.Formal.validHeaderListing listing E).elements.Nodup := fun {V} listing E => (ReducibleFlow.Formal.validHeaderListing listing E).nodup
theorem publication_final_source_value_ElectionOriginalElevenGraphResidual :
∀ {U : Type} (network : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop) (residual : ReducibleFlow.Formal.ElectionOriginalElevenResidual),
  ReducibleFlow.Formal.ElectionOriginalElevenGraphResidual network residual = (
  ElectionOriginalElevenResidualQueriesMatch
    (electionOriginalNetworkClosureTag (electionOriginalActualClosureSignature network (Sum.inl 0) (Sum.inl 1)))
    (electionOriginalElevenGraphSeriesBit network)
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalOppositeDirectedPrefix network (Sum.inl 0)) none (some (Sum.inl 1)) true true)))
    (decide (ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
      (electionOriginalBareEdgePrefix 0 network (Sum.inl 0)) none (some (Sum.inl 1)) true true)))
    (decide (∃ forward backward : Bool,(forward=true ∨ backward=true) ∧
      ElectionOriginalProperBlockCondition (electionOriginalPoleClosure
        (electionOriginalBareEdgePrefix 2 network (Sum.inl 0)) none (some (Sum.inl 1)) forward backward))) residual
) := by intros; rfl
theorem publication_final_source_value_ElectionPhysicalLastTerminalSeparator :
∀ {U : Type} (edges : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop) (joint : U),
  ReducibleFlow.Formal.ElectionPhysicalLastTerminalSeparator edges joint = (
  ElectionPhysicalTerminalSeparator edges joint ∧
    ∀ other,ElectionPhysicalTerminalSeparator edges other →
      Dominates (UndirectedSupport edges) (Sum.inl 0) (Sum.inr other) (Sum.inr joint)
) := by intros; rfl
theorem publication_final_source_value_ElectionPhysicalTerminalSeparator :
∀ {U : Type} (edges : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop) (joint : U),
  ReducibleFlow.Formal.ElectionPhysicalTerminalSeparator edges joint = (
  ¬ Reach (deleteVertex (UndirectedSupport edges) (Sum.inr joint)) (Sum.inl 0) (Sum.inl 1)
) := by intros; rfl
theorem publication_final_source_value_ElectionPhysicalTwoTerminalDomain :
∀ {U : Type} (edges : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop),
  ReducibleFlow.Formal.ElectionPhysicalTwoTerminalDomain edges = (
  Loopless edges ∧
  RobustSupport (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true true) (fun _ => True) ∧
  NoK4Minor (UndirectedSupport (electionOriginalPoleClosure edges (Sum.inl 0) (Sum.inl 1) true true))
) := by intros; rfl
theorem publication_final_source_value_ElectionSPActualNonemptyParallelBranch :
∀ {U : Type} (G : Fin 2 ⊕ U → Fin 2 ⊕ U → Prop),
  ReducibleFlow.Formal.ElectionSPActualNonemptyParallelBranch G = (
  ElectionPhysicalTwoTerminalDomain G ∧ Nonempty U ∧ Strong (electionPhysicalParallelInterior G) ∧
    ¬G (Sum.inl 0) (Sum.inl 1) ∧ ¬G (Sum.inl 1) (Sum.inl 0)
) := by intros; rfl
theorem publication_final_source_value_electionOriginalBidirectedPrefixSurvival :
∀ (state : ReducibleFlow.Formal.ElectionOriginalBlockFiniteState),
  ReducibleFlow.Formal.electionOriginalBidirectedPrefixSurvival state = (
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 2 state))≠0)
) := by intros; rfl
theorem publication_final_source_value_electionOriginalMirrorOneWayPrefixPromotion :
∀ (state : ReducibleFlow.Formal.ElectionOriginalBlockFiniteState),
  ReducibleFlow.Formal.electionOriginalMirrorOneWayPrefixPromotion state = (
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 0 state))=12)
) := by intros; rfl
theorem publication_final_source_value_electionOriginalOneWayPrefixPromotion :
∀ (state : ReducibleFlow.Formal.ElectionOriginalBlockFiniteState),
  ReducibleFlow.Formal.electionOriginalOneWayPrefixPromotion state = (
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 1 state))=10)
) := by intros; rfl
theorem publication_final_source_value_electionT2NumericReturnedGammaSomeCensus_positive :
∀ (word : List (Nat × List Nat)),
  ∀ (positive : ∀ i : Fin word.length, 0 < (word[i.val]'i.isLt).fst),
ReducibleFlow.Formal.electionT2NumericReturnedGammaSomeCensus word = electionT2CycleProfileGammaSomeCensus (finListing word.length)
                (fun i => (word[i.val]'i.isLt).fst) positive (fun i => (word[i.val]'i.isLt).snd) := by intro word positive; simp [electionT2NumericReturnedGammaSomeCensus, positive]
theorem publication_final_source_value_electionT2NumericReturnedGammaSomeCensus_negative :
∀ (word : List (Nat × List Nat)),
  ∀ (absent : ¬ (∀ i : Fin word.length, 0 < (word[i.val]'i.isLt).fst)),
ReducibleFlow.Formal.electionT2NumericReturnedGammaSomeCensus word = 0 := by intro word absent; simp [electionT2NumericReturnedGammaSomeCensus, absent]
theorem publication_final_source_value_markedTowerFiniteAncestorChosenChildFullExitTag :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node })
  (graph :
    ReducibleFlow.Formal.markedTowerPhysicalTreeRelation
        (ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
          (Option.some Option.none)
          (ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
            (Option.some Option.none) node.val)) =
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
  (fat :
    ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame
      (ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
  (a :
    ReducibleFlow.Formal.MarkedTowerFiniteReturnedShooters fuel
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.snd
      (ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat),
  ReducibleFlow.Formal.markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat
  a = (
  Classical.choose (marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_exists state d ancestor positive fuel frame node graph fat a)
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteAncestorChosenChildRoutedSources :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node })
  (graph :
    ReducibleFlow.Formal.markedTowerPhysicalTreeRelation
        (ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
          (Option.some Option.none)
          (ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
            (Option.some Option.none) node.val)) =
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
  (fat :
    ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame
      (ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)),
  ReducibleFlow.Formal.markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node graph
  fat = (
  by
    dsimp only
    refine ⟨((markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node).snd.snd
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame),
      markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat),?_⟩
    intro a
    exact marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_inherited state d ancestor positive fuel frame node graph fat a
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteAncestorNodeCellLabels :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node })
  (graph :
    ReducibleFlow.Formal.markedTowerPhysicalTreeRelation
        (ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
          (Option.some Option.none)
          (ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
            (Option.some Option.none) node.val)) =
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation),
  ∀ (a : {a : state.carrier // ancestor.region (d+1) a}),
((ReducibleFlow.Formal.markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a).val = some (towerAncestorParentSource state d ancestor a) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteAncestorNodeChildSlot :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier),
  ∀ (bound : d < d+1),
ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame = frame.owner (some ⟨ancestor.representative d,(ancestor.proper d bound).1⟩) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteAncestorNodeInheritedProfile :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node }),
  ReducibleFlow.Formal.markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node = (
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  markedTowerFiniteReturnedInheritedPhysicalProfile fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
    (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)
    (contents.snd.snd (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteAncestorNodeLiftContents :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node }),
  ReducibleFlow.Formal.markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node = (
  (markedTowerFiniteReturnedLiftContentsLabels fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header node.property.1).forward node
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteAncestorNodeMinimum :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d) (fuel : Nat)
  (frame :
    ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
  (node :
    { node //
      ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header
        (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (Option.some Option.none) node })
  (graph :
    ReducibleFlow.Formal.markedTowerPhysicalTreeRelation
        (ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
          (Option.some Option.none)
          (ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
            (Option.some Option.none) node.val)) =
      (ReducibleFlow.Formal.MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)
  (a :
    ReducibleFlow.Formal.SelfcoreTowerCell frame.owner
      (ReducibleFlow.Formal.markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)),
  ReducibleFlow.Formal.markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a = (
  towerPhysicalMinimumExit state ancestor ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).backward a).val
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteCompatibleRecursiveNodeDecode :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (ret : Option C)
  (node : ReducibleFlow.Formal.MarkedTowerFiniteCompatibleRecursiveNodes fuel vertices header marks ret),
  ReducibleFlow.Formal.markedTowerFiniteCompatibleRecursiveNodeDecode fuel vertices header marks ret node = (
  markedTowerFiniteNativePhysicalContentsDecode fuel vertices (markedTowerFiniteEntryShapeFrame vertices node.fst.val) marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices node.fst.val) marks ret node.snd.val)
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteIndependentNativeToOriginal :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (finite : ReducibleFlow.Formal.MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks Option.none),
  (ReducibleFlow.Formal.markedTowerFiniteIndependentNativeToOriginal fuel vertices header marks finite).val.val = markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteNativePhysicalContentsDecode :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (contents : ReducibleFlow.Formal.MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks ret),
  ReducibleFlow.Formal.markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret contents = (
  markedTowerPhysicalNativeContentsCode frame marks (ret.map frame.owner)
    ⟨contents.fst,contents.snd.1,fun q => markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) (contents.snd.2 q)⟩
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteNativeRecursiveNodeChildren :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (node : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q),
  ReducibleFlow.Formal.markedTowerFiniteNativeRecursiveNodeChildren fuel vertices frame marks ret node q fat = markedTowerFiniteRootDecodedChildren fuel vertices frame marks node.snd.2 q fat := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteOriginalToIndependentNative :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C) (header : C) (marks : C → Prop)
  (graph : ReducibleFlow.Formal.MarkedTowerFiniteOriginalJointCoreGraphs C header marks),
  ReducibleFlow.Formal.markedTowerFiniteOriginalToIndependentNative vertices header marks graph = (
  Classical.choose (marked_tower_finite_original_ENTIRE_independent_native_exists vertices header marks graph)
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteReturnedCoveredRowsCellLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks),
  ∀ (rows : {rows : MarkedTowerFiniteReturnedSourceRows frame marks ret outer //
              MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret outer children rows})
              (q : frame.quotient),
((ReducibleFlow.Formal.markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret outer children).forward rows q).val = (rows.val q).val := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteReturnedFatCellSplitLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q),
  ∀ (sources : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q),
((ReducibleFlow.Formal.markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward sources).val =
              ((fun a => ∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
                ret.map frame.owner=some r.val ∧ sources.val a.val r),
               (fun a r => sources.val a.val ⟨r.val,r.property.2⟩)) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteReturnedInheritedPhysicalProfile :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient)
  (sources : ReducibleFlow.Formal.MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q)
  (a : ReducibleFlow.Formal.SelfcoreTowerCell frame.owner q),
  ReducibleFlow.Formal.markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q
  sources a = (
  ∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
    ret.map frame.owner=some r.val ∧ sources.val a r
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteReturnedLiftContentsLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C) (header : C)
  (root : frame.entry frame.root = header),
  ∀ (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
                MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
              (native : MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks node.val.snd.2)
              (covered : MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret node.val.fst node.val.snd.2
                ((markedTowerFiniteReturnedSourceRowsLabels frame marks ret node.val.fst).forward node.val.snd.1)),
(ReducibleFlow.Formal.markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node =
              ⟨node.val.fst,⟨node.val.snd.2,native⟩,
                (markedTowerFiniteReturnedCoveredRowsCellLabels fuel vertices frame marks ret node.val.fst node.val.snd.2).forward
                  ⟨(markedTowerFiniteReturnedSourceRowsLabels frame marks ret node.val.fst).forward node.val.snd.1,covered⟩⟩ := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteRoutedCellDataToSplit :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat)
  (data :
    ReducibleFlow.Formal.MarkedTowerRoutedShooterData
      (ReducibleFlow.Formal.markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (ReducibleFlow.Formal.markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (ReducibleFlow.Formal.levelActualReturnShot outer.val (Option.map frame.owner ret) q)),
  ReducibleFlow.Formal.markedTowerFiniteRoutedCellDataToSplit fuel vertices frame marks ret outer children q fat depth
  data = (
  ⟨(fun a => data.val.1 a≠Fin.last depth,data.val.2),data.property.1,data.property.2.1,
    fun a mandatory => data.property.2.2 a (Classical.not_not.mp mandatory)⟩
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteRoutedCellSourcePlacementLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat),
  ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcePlacementLabels fuel vertices frame marks ret outer children q fat
  depth = (
  (markedTowerFiniteRoutedCellSourcesDataLabels fuel vertices frame marks ret outer children q fat depth).trans
    (markedTowerRoutedShooterDataPlacementLabels (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q))
) := by intros; rfl
theorem publication_final_source_value_markedTowerFiniteRoutedCellSourcesDataLabels :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (q : frame.quotient) (fat : ReducibleFlow.Formal.MarkedTowerPhysicalCellFat frame q) (depth : Nat),
  ∀ (source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth),
((ReducibleFlow.Formal.markedTowerFiniteRoutedCellSourcesDataLabels fuel vertices frame marks ret outer children q fat
  depth).forward source).val =
              (source.val.2,((markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward source.val.1).val.2) := by intros; rfl
theorem publication_final_source_value_markedTowerOriginalAncestorFiniteRecursiveRecovery :
∀ (state : ReducibleFlow.Formal.MarkedStrongState) (loopless : ReducibleFlow.Formal.Loopless state.relation)
  (accepted : state.AllMarksValid ∧ ReducibleFlow.Formal.CoreSelfcoreShape state) (d : Nat)
  (ancestor : ReducibleFlow.Formal.TowerPhysicalAncestorFrame state (d + 1)) (positive : 0 < d),
  ReducibleFlow.Formal.markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive = (
  Classical.choose (marked_tower_original_ENTIRE_ALL_returned_nodes_finite_recursive_native_coverage
    state loopless accepted (markedTowerOriginalAncestorNode state d ancestor positive))
) := by intros; rfl
theorem publication_final_source_value_markedTowerPhysicalAssignedOwner :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (assigned : ReducibleFlow.Formal.MarkedTowerPhysicalOwnerAssignments vertices frame marks) (a : C),
  ReducibleFlow.Formal.markedTowerPhysicalAssignedOwner vertices frame marks assigned a = (
  if same : a=frame.entry frame.root then frame.root
  else (assigned (decide (marks a))).val ⟨a,same,rfl⟩
) := by intros; rfl
theorem publication_final_source_value_markedTowerPhysicalChoicesToLabels :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (choices : ReducibleFlow.Formal.MarkedTowerPhysicalLabelChoices vertices frame marks),
  ∀ (a : C),
(ReducibleFlow.Formal.markedTowerPhysicalChoicesToLabels vertices frame marks choices).owner a = markedTowerPhysicalAssignedOwner vertices frame marks choices.fst a := by intros; rfl
theorem publication_final_source_value_markedTowerPhysicalChoicesToLabels_proper :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (choices : ReducibleFlow.Formal.MarkedTowerPhysicalLabelChoices vertices frame marks),
  ∀ (q : frame.quotient) (proper : q ≠ frame.root),
(ReducibleFlow.Formal.markedTowerPhysicalChoicesToLabels vertices frame marks choices).entry q = (choices.snd ⟨q,proper⟩).val.val := by intros C vertices frame marks choices q proper; simp only [markedTowerPhysicalChoicesToLabels, dif_pos proper]
theorem publication_final_source_value_markedTowerPhysicalChoicesToLabels_root :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (choices : ReducibleFlow.Formal.MarkedTowerPhysicalLabelChoices vertices frame marks),
  (ReducibleFlow.Formal.markedTowerPhysicalChoicesToLabels vertices frame marks choices).entry frame.root = frame.entry frame.root := by intros; simp [markedTowerPhysicalChoicesToLabels]
theorem publication_final_source_value_markedTowerPhysicalLabelAllocationChoicesIso :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop),
  ReducibleFlow.Formal.markedTowerPhysicalLabelAllocationChoicesIso vertices frame marks = (
  {
    forward := markedTowerPhysicalLabelsToChoices vertices frame marks
    backward := markedTowerPhysicalChoicesToLabels vertices frame marks
    left_inverse := marked_tower_physical_labels_choices_ENTIRE_left_inverse vertices frame marks
    right_inverse := marked_tower_physical_labels_choices_ENTIRE_right_inverse vertices frame marks
  }
) := by intros; rfl
theorem publication_final_source_value_markedTowerPhysicalLabelsToChoices :
∀ {C : Type u} (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (allocation : ReducibleFlow.Formal.MarkedTowerPhysicalLabelAllocation vertices frame marks),
  ReducibleFlow.Formal.markedTowerPhysicalLabelsToChoices vertices frame marks allocation = (
  by
   let assigned : MarkedTowerPhysicalOwnerAssignments vertices frame marks :=
     fun color => ⟨fun a => allocation.owner a.val,allocation.populations color⟩
   refine ⟨assigned,fun q => ⟨⟨allocation.entry q.val,?_,allocation.entryColor q.val q.property⟩,allocation.entryIn q.val⟩⟩
   intro same
   exact q.property ((allocation.entryIn q.val).symm.trans ((congrArg allocation.owner same).trans allocation.headerOwner))
) := by intros; rfl
theorem publication_final_source_value_MarkedTowerFiniteNativeRecursiveNodeCompatible :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
  (node : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret),
  ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node = (
  let children := markedTowerFiniteNativeRecursiveNodeChildren fuel vertices frame marks ret node
  let code := markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node)
  frame.entry frame.root=header ∧
    (∀ q fat,
      Strong (fun a b : SelfcoreTowerCell frame.owner q =>
        markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
      Loopless (fun a b : SelfcoreTowerCell frame.owner q =>
        markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
      T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
        markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ⟨frame.entry q,frame.entryIn q⟩) ∧
    (∀ q fat,markedTowerPhysicalTreeRelation (children q fat)=
      returnRelation (markedTowerPhysicalTreeRelation code)
        (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩) ∧
    (∀ q,q≠frame.root → ∀ S e,
      HierarchyDescent (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q) (frame.entry q) S e →
      (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a)
) := by intros; rfl
theorem publication_final_source_value_MarkedTowerFiniteReturnedSourceCoverage :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
  (outer : ReducibleFlow.Formal.MarkedTowerPhysicalNativeOuter frame marks (Option.map frame.owner ret))
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
  (rows : ReducibleFlow.Formal.MarkedTowerFiniteReturnedSourceRows frame marks ret outer),
  ReducibleFlow.Formal.MarkedTowerFiniteReturnedSourceCoverage fuel vertices frame marks ret outer children rows = (
  ∀ q fat a,(∃ r,(rows q).val a r) ↔
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none
) := by intros; rfl
theorem publication_final_source_value_MarkedTowerFiniteRootChildrenSpec :
∀ {C : Type u} (fuel : Nat) (vertices : ReducibleFlow.Formal.FiniteListing C)
  (frame : ReducibleFlow.Formal.MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
  (children : ReducibleFlow.Formal.MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks),
  ReducibleFlow.Formal.MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children = (
  let decoded := markedTowerFiniteRootDecodedChildren fuel vertices frame marks children
  (∀ q fat,
    Strong (fun a b : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
    Loopless (fun a b : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
    T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b))
      ⟨frame.entry q,frame.entryIn q⟩) ∧
  (∀ q fat a,markedTowerPhysicalTreeRelation (decoded q fat) none (some a) ↔ a=⟨frame.entry q,frame.entryIn q⟩) ∧
  (∀ q,q≠frame.root → ∀ S e,
    HierarchyDescent (markedTowerPhysicalTreeInternal frame decoded) (fun a => frame.owner a=q) (frame.entry q) S e →
    (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a)
) := by intros; rfl
theorem publication_final_source_value_EquivariantCoverTagOrbitKernel :
∀ {V : Type u} {W : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (heads : ReducibleFlow.Formal.FiniteListing W) (first : ReducibleFlow.Formal.LabelIso V V)
  (second : ReducibleFlow.Formal.LabelIso W W) (tag : V → W)
  (commutes : ∀ (vertex : V), tag (first.forward vertex) = second.forward (tag vertex))
  (required : ReducibleFlow.Formal.InvariantPredicate second),
  ReducibleFlow.Formal.EquivariantCoverTagOrbitKernel vertices heads first second tag commutes required = (
  by
   classical
   let tails := quotientListing vertices (permutationOrbitSetoid first)
   let classes := quotientListing heads (permutationOrbitSetoid second)
   let orbitTag := equivariantOrbitMap first second tag commutes
   let needed := (invariantPredicateOrbitLabels second).forward required
   exact (classes.elements.map (fun c =>
     if needed c then 2 ^ (tagFiberListing tails orbitTag c).elements.length - 1
     else 2 ^ (tagFiberListing tails orbitTag c).elements.length)).prod
) := by intros; rfl
theorem publication_final_source_value_PermutationOrbitCrossKernel :
∀ {V : Type u} {W : Type w} (left : ReducibleFlow.Formal.FiniteListing V) (right : ReducibleFlow.Formal.FiniteListing W)
  (first : ReducibleFlow.Formal.LabelIso V V) (second : ReducibleFlow.Formal.LabelIso W W),
  ReducibleFlow.Formal.PermutationOrbitCrossKernel left right first second = (
  CycleEdgeKernel (permutationOrbitListing left first) (permutationOrbitListing right second)
    (PermutationOrbitLength left first) (PermutationOrbitLength right second)
) := by intros; rfl
theorem publication_final_source_value_colorPopulationVectorCoefficient :
∀ {V : Type u} {I : Type w} (vertices : ReducibleFlow.Formal.FiniteListing V)
  (classes : ReducibleFlow.Formal.FiniteListing I) (counts : ReducibleFlow.Formal.ColorPopulationVector vertices I),
  ReducibleFlow.Formal.colorPopulationVectorCoefficient vertices classes counts = (
  if ∃ tag : V → I, colorPopulationVector vertices tag = counts then
    Factorial vertices.elements.length / (classes.elements.map (fun i => Factorial (counts i).val)).prod
  else 0
) := by intros; rfl
theorem publication_final_source_value_electionAVOriginalUnmarkedStrongGraphOrbitCount :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V),
  ReducibleFlow.Formal.electionAVOriginalUnmarkedStrongGraphOrbitCount vertices = (
  (groupActionOrbitListing (electionAVOriginalUnmarkedStrongGraphAction vertices) (rootSubsetGraphListing vertices (fun _=>True))).elements.length
) := by intros; rfl
theorem publication_final_source_value_electionActualSourceCrossExponent :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) {permutation : ReducibleFlow.Formal.LabelIso V V}
  (partition : ReducibleFlow.Formal.EquivariantSetPartition permutation)
  (selected :
    ReducibleFlow.Formal.InvariantPredicate (ReducibleFlow.Formal.equivariantPartitionBlockPermutation partition)),
  ReducibleFlow.Formal.electionActualSourceCrossExponent vertices partition selected = (
  let tailSelection := electionSourceTailSelection partition selected
  let selectedTails := subtypeListing vertices tailSelection.val
  let remainingHeads := subtypeListing (quotientListing vertices partition.val) (fun C => ¬ selected.val C)
  let selectedPermutation := invariantSubsetPermutation permutation tailSelection
  let remainingPermutation := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected)
  PermutationOrbitCrossKernel selectedTails remainingHeads selectedPermutation remainingPermutation
) := by intros; rfl
theorem publication_final_source_value_electionRMTAllPhaseOwnerHistogramMultinomialFactor :
∀ {U W : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (targets : ReducibleFlow.Formal.FiniteListing W)
  (source : ReducibleFlow.Formal.LabelIso U U) (target : ReducibleFlow.Formal.LabelIso W W)
  (matrix : ReducibleFlow.Formal.ElectionSPActualOwnerHistogramMatrix vertices source target),
  ReducibleFlow.Formal.electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices targets source target matrix = (
  ((finListing (vertices.elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source) length)
      (permutationOrbitListing targets target) (matrix length) *
    ((permutationOrbitListing targets target).elements.map (fun color =>
      electionRMTAllPhaseOwnerDivisorCoefficient targets target length.val color ^ (matrix length color).val)).prod)).prod
) := by intros; rfl
theorem publication_final_source_value_electionRMTMarkedMPartitionPortCount :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (partition : Setoid U) (forward backward : Bool),
  ReducibleFlow.Formal.electionRMTMarkedMPartitionPortCount vertices partition forward backward = (
  (quotientListing vertices partition).elements.length+(if forward=true ∨ backward=true then 1 else 0)
) := by intros; rfl
theorem publication_final_source_value_electionSPOrdinaryOwnerHistogramMultinomial :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (permutation : ReducibleFlow.Formal.LabelIso U U)
  {n : Nat} (joints : ReducibleFlow.Formal.ElectionSPOrdinaryFixedJointTuple permutation n)
  (matrix : ReducibleFlow.Formal.ElectionSPOrdinaryOwnerHistogram vertices permutation joints),
  ReducibleFlow.Formal.electionSPOrdinaryOwnerHistogramMultinomial vertices permutation joints matrix = (
  ((finListing ((electionSPOrdinaryRemainingListing vertices joints).elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (electionSPOrdinaryOwnerOrbitListing vertices permutation joints) (electionSPOrdinaryOwnerLengthTag vertices permutation joints) length)
      (finListing (n+1)) (matrix length))).prod
) := by intros; rfl
theorem publication_final_source_value_electionSPReflectedHistogramMultinomialPhaseFactor :
∀ {U : Type} (vertices : ReducibleFlow.Formal.FiniteListing U) (source : ReducibleFlow.Formal.LabelIso U U) (m : Nat)
  (matrix :
    ReducibleFlow.Formal.ElectionSPActualOwnerHistogramMatrix vertices source
      (ReducibleFlow.Formal.electionSPFlatPositionAction Bool.true m)),
  ReducibleFlow.Formal.electionSPReflectedHistogramMultinomialPhaseFactor vertices source m matrix = (
  ((finListing (vertices.elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source) length)
      (permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m)) (matrix length) *
    ((permutationOrbitListing (finListing m) (electionSPFlatPositionAction true m)).elements.map (fun color =>
      electionSPReflectedHistogramPhaseCoefficient m length.val color ^ (matrix length color).val)).prod)).prod
) := by intros; rfl
theorem publication_final_source_value_electionSplitPhysicalCrossExponent :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : ReducibleFlow.Formal.InvariantPredicate permutation)
  (remaining :
    ReducibleFlow.Formal.EquivariantSetPartition
      (ReducibleFlow.Formal.invariantSubsetPermutation permutation
        (ReducibleFlow.Formal.complementInvariantPredicate permutation selected))),
  ReducibleFlow.Formal.electionSplitPhysicalCrossExponent vertices permutation selected remaining = (
  OrbitInventoryEdgeKernel (subtypeListing vertices selected.val).elements.length
    (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
    (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) remaining)
) := by intros; rfl
theorem publication_final_source_value_electionT2EqFixedOptionalOrbitKernel :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : V → Prop) (selectedAction : ∀ (v : V), selected v ↔ selected (permutation.forward v))
  (forest : ReducibleFlow.Formal.ElectionT2EqParentForest permutation selected)
  (allowed : ReducibleFlow.Formal.InvariantPredicate permutation)
  (quotient : ReducibleFlow.Formal.ForestRoot forest.val → ReducibleFlow.Formal.ForestRoot forest.val → Prop)
  (quotientAction :
    ReducibleFlow.Formal.PermutationInvariant
      (ReducibleFlow.Formal.electionT2EqActualForestRootAction permutation selected selectedAction forest.val)
      quotient),
  ReducibleFlow.Formal.electionT2EqFixedOptionalOrbitKernel vertices permutation selected selectedAction forest allowed
  quotient quotientAction = (
  EquivariantCoverTagOrbitKernel (optionalQuotientSlotListing vertices (resolveForestOwners forest.val vertices) allowed.val quotient)
    (optionalQuotientClasses vertices forest.val)
    (electionT2OptionalPhysicalSlotAction vertices permutation selected selectedAction forest allowed quotient quotientAction)
    ((electionT2EqActualForestRootAction permutation selected selectedAction forest.val).product
      (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)) optionalQuotientTag
    (election_t2_optional_ENTIRE_original_PHYSICAL_slot_TAG_commutes_with_actual_root_pair_action vertices permutation selected selectedAction forest allowed quotient quotientAction)
    (electionT2OptionalQuotientRequiredPairs permutation selected selectedAction forest quotient quotientAction)
) := by intros; rfl
theorem publication_final_source_value_electionT2EqOriginalOptionalLeafKernelSum :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (permutation : ReducibleFlow.Formal.LabelIso V V)
  (selected : V → Prop) (selectedAction : ∀ (v : V), selected v ↔ selected (permutation.forward v))
  (forest : ReducibleFlow.Formal.ElectionT2EqParentForest permutation selected),
  ReducibleFlow.Formal.electionT2EqOriginalOptionalLeafKernelSum vertices permutation selected selectedAction forest = (
  ((electionT2EqOriginalFixedSomeStrongListing (subtypeListing vertices (fun v => ¬selected v)) (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)).elements.map (fun quotient =>
    ((predicateCandidates (electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements).map (fun chosen =>
      AlternatingSign ((electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements.length-
        selectionSize (electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements chosen)*
      (electionT2EqFixedOptionalOrbitKernel vertices permutation selected selectedAction forest
        (electionT2LeafChoiceAllowedSources permutation selected selectedAction forest chosen) (quotient.val.val.val) quotient.property : Int))).sum)).sum
) := by intros; rfl
theorem publication_final_source_value_electionT2RootedGammaAllSelectedCensus :
∀ {V : Type} (vertices : ReducibleFlow.Formal.FiniteListing V) (action : ReducibleFlow.Formal.LabelIso V V)
  (gamma : ReducibleFlow.Formal.PermutationOrbit action → List Nat),
  ReducibleFlow.Formal.electionT2RootedGammaAllSelectedCensus vertices action gamma = (
  ((electionT2EqOriginalFixedSelectedSomeStrongListing vertices action (fun _=>True)).elements.map
    (fun graph=>(electionT2RootedGammaCrossingKernel vertices action gamma graph.val : Int))).sum
) := by intros; rfl
theorem publication_final_source_value_electionT2RootedGammaCrossingKernel :
∀ {R : Type} (vertices : ReducibleFlow.Formal.FiniteListing R) (action : ReducibleFlow.Formal.LabelIso R R)
  (gamma : ReducibleFlow.Formal.PermutationOrbit action → List Nat)
  (graph : ReducibleFlow.Formal.ElectionT2EqOriginalFixedSomeStrongGraph action),
  ReducibleFlow.Formal.electionT2RootedGammaCrossingKernel vertices action gamma graph = (
  ((permutationOrbitListing (productListing vertices vertices) (action.product action)).elements.map
    (electionT2RootedGammaCrossingOrbitFactor vertices action gamma graph)).prod
) := by intros; rfl
theorem publication_final_source_value_electionT2RootedGammaSomeCensus :
∀ {R : Type} (vertices : ReducibleFlow.Formal.FiniteListing R) (action : ReducibleFlow.Formal.LabelIso R R)
  (gamma : ReducibleFlow.Formal.PermutationOrbit action → List Nat),
  ReducibleFlow.Formal.electionT2RootedGammaSomeCensus vertices action gamma = (
  ((electionT2EqOriginalFixedSomeStrongListing vertices action).elements.map (fun graph =>
    (electionT2RootedGammaCrossingKernel vertices action gamma graph : Int))).sum
) := by intros; rfl
theorem publication_final_source_value_flatMarkedPermittedPoolSize :
∀ {V : Type u} (vertices : ReducibleFlow.Formal.FiniteListing V) (E : V → V → Prop) (h x : V),
  ReducibleFlow.Formal.flatMarkedPermittedPoolSize vertices E h x = (
  (subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex E h) x p)).elements.length
) := by intros; rfl
theorem publication_final_source_value_physicalCoreOwnerWeight :
∀ {V : Type u} {vertices : ReducibleFlow.Formal.FiniteListing V} {h : V} {marks : V → Prop}
  (core : ReducibleFlow.Formal.PhysicalCoreDescriptor vertices h marks)
  (owner : ReducibleFlow.Formal.PhysicalCoreOwner core),
  ReducibleFlow.Formal.physicalCoreOwnerWeight core owner = (
  (core.state.vertices.elements.map (fun q =>
    StrongRootNumber (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length *
    (2 ^ (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length - 1) ^
      graphOutDegree core.state.vertices core.state.relation q)).prod
) := by intros; rfl
end PublicationFinalLayerDP

theorem publication_value_twoHeaderGraphMass (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : twoHeaderGraphMass vertices capacity a b = (
  ((twoHeaderStrongGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices capacity graph.val)).sum
) := by rfl

theorem publication_value_twoRootTerminalMass (vertices : FiniteListing V) (capacity : V → Nat) (a b : V) : twoRootTerminalMass vertices capacity a b = (
  ((twoRootTerminalGraphListing vertices a b).elements.map (fun graph => graphMassWeight vertices capacity graph.val)).sum
) := by rfl

theorem publication_value_fixedRootUnsignedMassFactor (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) (root : V) : fixedRootUnsignedMassFactor vertices mass allowed root = (
  if vertices.elements.length = 1 then 1 else
    (2 ^ mass root - 1) *
      (((subtypeListing vertices allowed).elements.map (fun v => 2 ^ mass v.val - 1)).sum ^
        (vertices.elements.length - 2)) *
      2 ^ (retainedBlockTotalMass vertices mass allowed - mass root)
) := by rfl

theorem publication_value_fixedRootSignedMassFactor (vertices : FiniteListing V) (mass : V → Nat)
    (allowed : V → Prop) (root : V) : fixedRootSignedMassFactor vertices mass allowed root = (
  if allowed root then
    AlternatingSign (vertices.elements.length - selectionSize vertices.elements allowed) *
      (fixedRootUnsignedMassFactor vertices mass allowed root : Int) else 0
) := by rfl

theorem publication_value_fixedRootMassKernel (vertices : FiniteListing V) (mass : V → Nat) (root : V) (t : Nat) : fixedRootMassKernel vertices mass root t = (
  ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
    if retainedBlockTotalMass vertices mass allowed = t then
      fixedRootSignedMassFactor vertices mass allowed root else 0)).sum
) := by rfl

theorem publication_value_publicationProtectedCoefficient (vertices : FiniteListing V) (partition : Setoid V) (mass : V → Nat) (a b : V) (assigned : Quotient partition → Nat) : publicationProtectedCoefficient vertices partition mass a b assigned = (
  ((quotientListing vertices partition).elements.map (fun block =>
    if block = Quotient.mk partition a then fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition a)) (fun v => mass v.val) ⟨a, rfl⟩ (assigned block)
    else if block = Quotient.mk partition b then fixedRootMassKernel (partitionBlockListing vertices partition (Quotient.mk partition b)) (fun v => mass v.val) ⟨b, rfl⟩ (assigned block)
    else blockMassKernel (partitionBlockListing vertices partition block) (fun v => mass v.val) (assigned block))).prod
) := by rfl

theorem publication_separated_enumeration (vertices : FiniteListing V) (a b : V) :
    (separatedPartitionListing vertices a b).elements.Nodup ∧ ∀ partition, partition ∈ (separatedPartitionListing vertices a b).elements := by exact ⟨(separatedPartitionListing vertices a b).nodup, (separatedPartitionListing vertices a b).complete⟩

section
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_value_requiredTargetColumnPolynomial (rows : FiniteListing R) (t : T) (needed : Prop) : requiredTargetColumnPolynomial rows t needed = (
  degreeFamilyPolynomial (requiredColumnChoiceListing rows needed).elements
    (fun chosen => targetColumnChoiceDegree rows t chosen.val)
) := by rfl
end
section
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_value_levelNonReturnDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) : levelNonReturnDegree cones frees data ret f = (
  selectionSize (levelPhysicalNodeListing cones frees ret).elements (fun v => data.freeEdges f v.val)
) := by rfl
end
section
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_value_levelExitResolvedDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : FiniteListing I) (targets : ∀ i, FiniteListing (Targets i))
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F)
    (external : F → ∀ i, Targets i → Prop) (f : F) : levelExitResolvedDegree cones frees layers targets data escape ret external f = (
  bipartiteOutDegree
    (sumListing (optionListing (levelPhysicalNodeListing cones frees ret)) (sigmaListing layers targets))
    (levelExitResolvedEdges data escape ret external) f
) := by rfl
end
section
universe q
variable {R : Type u} {T : Type w} {C : Type u} {F : Type w} {I : Type q} {Targets : I → Type u}
open Classical
theorem publication_value_levelPhysicalNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) : levelPhysicalNodeListing cones frees ret = (
  subtypeListing (sumListing cones frees) (LevelPhysicalNode ret)
) := by rfl
end
theorem publication_option_elements {A : Type u} (listing : FiniteListing A) : (optionListing listing).elements = none :: listing.elements.map some := by unfold optionListing listingFromCover; apply uniqueList_eq_of_nodup; exact List.nodup_cons.mpr ⟨by simp, nodup_map_on listing.nodup (fun _ _ _ _ same => Option.some.inj same)⟩
section
variable {C : Type u} {F : Type w}
theorem publication_physical_cone (ret : Option F) (c : C) : LevelPhysicalNode ret (.inl c) := by trivial
theorem publication_physical_free (ret : Option F) (f : F) : LevelPhysicalNode (C := C) ret (.inr f) ↔ ret ≠ some f := by rfl
end
theorem publication_dagSourceSinkTable_zero (k l : Nat) : dagSourceSinkTable 0 k l = (if k = 0 ∧ l = 0 then 1 else 0) := by rw [dagSourceSinkTable]
theorem publication_dagSourceSinkTable_step (n : Nat) (k l : Nat) : dagSourceSinkTable (n+1) k l = (
if k = 0 ∨ n + 1 < k ∨ n + 1 < l then 0 else
      (Binomial (n + 1) k : Int) * IntPrefixSum (k + 1) (fun i =>
        IntPrefixSum (n + 1 - k + 1) (fun m => IntPrefixSum (n + 1 - k + 1) (fun s =>
          dagSourceSinkTable (n + 1 - k) m s * ((Binomial k i : Int) *
            refinedShootingKernel (k - i) m (n + 1 - k - m) * (if i + s = l then (1 : Int) else 0)))))
) := by rw [dagSourceSinkTable]
theorem publication_markedDAGSourceSinkTable_zero (k l d o : Nat) : markedDAGSourceSinkTable 0 k l d o = (0) := by rw [markedDAGSourceSinkTable]
theorem publication_markedDAGSourceSinkTable_step (n : Nat) (k l d o : Nat) : markedDAGSourceSinkTable (n+1) k l d o = (
if k = 0 ∨ l = 0 ∨ n + 1 < k ∨ n + 1 < l ∨ n + 1 < d ∨ n + 1 < o ∨ d < o then 0 else
      if d = 0 then dagSourceSinkTable n (k - 1) (l - 1) else
      if n + 1 ≤ k then 0 else
      (Binomial n k : Int) *
        IntPrefixSum (n + 1 - k + 1) (fun m => IntPrefixSum (n + 1 - k + 1) (fun s =>
          IntPrefixSum (n + 1 - k + 1) (fun e => IntPrefixSum (n + 1 - k + 1) (fun v =>
            markedDAGSourceSinkTable (n + 1 - k) m s e v *
              IntPrefixSum (k + 1) (fun i => (Binomial k i : Int) *
                IntPrefixSum (k + 1) (fun h => IntPrefixSum (k + 1) (fun j =>
                  (if e = 0 → 0 < h then markedShootingKernel (k - i) (m - (if e = 0 then 1 else 0))
                    ((n + 1 - k - 1) - (m - (if e = 0 then 1 else 0))) h j else 0) *
                      (if i + s = l ∧ h + e = d ∧ j + v = o then (1 : Int) else 0))))))))
) := by rw [markedDAGSourceSinkTable]
section
variable {R : Type u}
theorem publication_polynomial_power_zero (polynomial : DegreePolynomial R) : degreePolynomialPower polynomial 0 = degreePolynomialOne R := by rfl
theorem publication_polynomial_power_succ (polynomial : DegreePolynomial R) (n : Nat) : degreePolynomialPower polynomial (n+1) = degreePolynomialMultiply polynomial (degreePolynomialPower polynomial n) := by rfl
end
theorem publication_unit_elements : unitListing.elements = [()] := by rfl
theorem publication_sum_listing_elements {A : Type u} {B : Type w} (first : FiniteListing A) (second : FiniteListing B) : (sumListing first second).elements = first.elements.map Sum.inl ++ second.elements.map Sum.inr := by rfl
theorem publication_sigma_listing_elements {A : Type u} {B : A → Type w} (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) : (sigmaListing first second).elements = listSigma first.elements (fun a => (second a).elements) := by rfl
end ReducibleFlow.Formal
