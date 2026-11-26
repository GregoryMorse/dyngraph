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


universe u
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

end ReducibleFlow.Formal
