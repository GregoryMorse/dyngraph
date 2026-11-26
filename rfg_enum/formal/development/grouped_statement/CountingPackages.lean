module
public import CountingModels
public import MathlibAdapter

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators

theorem rooted_eq_native (n : Nat) (h : Fin n) :
    rooted n h = simpleLabeledCount (finListing n) (RootedReducible h) :=
  (native_card_eq_nat_card _).symm
theorem source_eq_native (n : Nat) (h : Fin n) :
    source n h = simpleLabeledCount (finListing n) (RootedSource h) :=
  (native_card_eq_nat_card _).symm
theorem strongRoot_eq_native (n : Nat) : strongRoot n = StrongRootNumber n := by
  cases n with
  | zero => rfl
  | succ n => exact (native_card_eq_nat_card _).symm
theorem headers_eq_native {n : Nat} (E : Fin n → Fin n → Prop) :
    headers E = ValidHeaderNumber (finListing n) E :=
  (native_card_eq_nat_card _).symm
theorem moment_eq_native (n s : Nat) : moment n s = RootMomentNumber n s :=
  (native_card_eq_nat_card _).symm
theorem distribution_eq_native (n j : Nat) : distribution n j = HeaderDistribution n j := by
  unfold distribution HeaderDistribution
  rw [native_card_eq_nat_card]
  unfold HeaderDistributionFamily
  simp only [←headers_eq_native]
theorem strong_eq_native (n : Nat) : strong n = StrongSimpleNumber n :=
  (native_card_eq_nat_card _).symm
theorem somewhere_eq_native (n : Nat) : somewhere n = SomewhereStrongNumber n :=
  (native_card_eq_nat_card _).symm
theorem everywhere_eq_native (n : Nat) : everywhere n = EverywhereStrongNumber n :=
  (native_card_eq_nat_card _).symm
theorem sourceSink_eq_native (n : Nat) : sourceSink n = SourceSinkNumber n := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => exact (native_card_eq_nat_card _).symm
    | succ n => exact (native_card_eq_nat_card _).symm
theorem rootedExit_eq_native (n : Nat) : rootedExit n = RootedExitNumber n := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => exact (native_card_eq_nat_card _).symm
    | succ n => exact (native_card_eq_nat_card _).symm
theorem election_eq_native (mode : ElectionMode) (n : Nat) :
    election mode n = publicationElectionNumber mode n :=
  (native_card_eq_nat_card _).symm
theorem electionStrong_eq_native (mode : ElectionMode) (n : Nat) :
    electionStrong mode n = publicationElectionStrongNumber mode n := by
  cases mode <;> simp only [electionStrong,publicationElectionStrongNumber,
    somewhere_eq_native,everywhere_eq_native]
theorem ordinaryKernel_eq_native (n : Nat) : ordinaryKernel n = publicationOrdinaryKernel n := by
  simp only [ordinaryKernel,publicationOrdinaryKernel,strongRoot_eq_native,Nat.cast_mul]
theorem correctionKernel_eq_native (mode : ElectionMode) (n : Nat) :
    correctionKernel mode n = publicationCorrectionKernel mode n := by
  simp only [correctionKernel,publicationCorrectionKernel,electionStrong_eq_native,ordinaryKernel_eq_native]

theorem identity_package : IdentitySpecification := by
  constructor
  · intro n h
    simpa only [labeledCount,native_card_eq_nat_card,←rooted_eq_native] using labeled_reducible_loop_factor h
  · intro n h
    simpa only [labeledCount,native_card_eq_nat_card,←source_eq_native] using labeled_source_loop_factor h
  · intro n h t
    simpa only [labeledCount,simpleLabeledCount,native_card_eq_nat_card] using labeled_source_sink_loop_factor h t
  · intro n h
    simpa only [←rooted_eq_native,←source_eq_native] using labeled_entry_edge_factor h
  · intro n h E loopless reducible
    have encoded := (encodeFamily (finListing n).elements (finListing n).complete h
      ⟨E,loopless,reducible.1,reducible.2⟩).property
    exact ⟨encoded.1,encoded.2.1,encoded.2.2,decode_encode loopless⟩
  · intro n h E source flow collapse
    have decoded := (decodeFamily (finListing n).elements (finListing n).complete h
      ⟨E,source,flow,collapse⟩).property
    exact ⟨decoded.1,⟨decoded.2.1,decoded.2.2⟩,encode_decode source⟩
  · intro n h E F same
    exact encoding_respects_iso same
  · intro n h E F same
    exact decoding_respects_iso same
  · intro n h
    simpa only [native_card_eq_nat_card] using
      loop_encoding_unlabeled_counts (finListing n).elements (finListing n).complete h

theorem structural_package : StructuralSpecification := by
  constructor
  · intro n E h flow
    exact finite_collapse_iff_hu (finListing n).elements (finListing n).complete flow
  · intro n E connected
    exact sem_characterization (finListing n).elements (finListing n).complete connected
  · intro n E connected valid h
    exact everywhere_reversal (finListing n).elements (finListing n).complete connected valid h

theorem edge_package : EdgeSpecification := by
  have count : ∀ n (E : Fin n → Fin n → Prop),
      publicationDirectedEdgeNumber (finListing n) E = edges E := by
    intro n E
    exact native_card_eq_nat_card _
  constructor
  · intro n E connected loopless valid
    simpa only [count,fin_listing_length] using
      publication_everywhere_edge_bound (finListing n) connected loopless valid
  · intro n h tree
    refine ⟨doubled_tree_strong tree,doubled_tree_loopless tree,
      doubled_tree_everywhere tree (finListing n).elements (finListing n).complete,?_⟩
    simpa only [count,fin_listing_length] using publication_doubled_tree_edge_number tree (finListing n)

theorem terminal_package : TerminalSpecification := by
  constructor
  · intro n E a b terminal
    have h := two_root_terminal_structural_certificate (finListing n) terminal
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · intro n a b different
    have h := two_root_terminal_graph_factorial (finListing n) different
    simpa only [native_card_eq_nat_card,native_factorial_eq,fin_listing_length] using h

theorem labeled_specification_bridge {B D A G H} (h : LabeledRecurrenceSpecification B D A G H) :
    LabeledSpecification B D A G H := by
  constructor
  · exact h.blockEmpty
  · exact h.blockZero
  · simpa only [native_binomial_eq_choose, native_nat_prefix_eq_sum, ←strongRoot_eq_native] using h.blockStep
  · exact h.dagZero
  · exact h.dagAbove
  · simpa only [native_binomial_eq_choose, native_int_prefix_eq_sum, AlternatingSign] using h.dagStep
  · exact h.reachZero
  · simpa only [native_binomial_eq_choose, native_int_prefix_eq_sum] using h.reachStep
  · simpa only [native_int_prefix_eq_sum, AlternatingSign] using h.marked
  · exact h.markedReachZero
  · simpa only [native_binomial_eq_choose, native_int_prefix_eq_sum] using h.markedReachStep
  · simpa only [native_int_prefix_eq_sum, ←source_eq_native] using h.sourceCount
  · simpa only [native_binomial_eq_choose, native_int_prefix_eq_sum, ←strongRoot_eq_native,
      ←rooted_eq_native, Int.mul_assoc] using h.rootedCount
  · simpa only [←strongRoot_eq_native] using h.rootSeed
  · simpa only [native_binomial_eq_choose, native_int_prefix_eq_sum, ←strongRoot_eq_native] using h.strongCount

theorem labeled_package : ∃ B D A G H T F,
    LabeledSpecification B D A G H ∧ SinkSpecification A T ∧ ExitSpecification A F := by
  obtain ⟨B,D,A,G,H,T,F,h,s,t⟩ := publication_labeled_endpoint_recurrences
  refine ⟨B,D,A,G,H,T,F,labeled_specification_bridge h,?_,?_⟩
  · constructor
    · exact s.empty
    · simpa only [native_binomial_eq_choose,native_int_prefix_eq_sum] using s.step
    · simpa only [←sourceSink_eq_native] using s.one
    · simpa only [←sourceSink_eq_native] using s.two
    · simpa only [←sourceSink_eq_native,native_int_prefix_eq_sum] using s.count
    · exact s.above
  · constructor
    · exact t.empty
    · simpa only [native_binomial_eq_choose,native_int_prefix_eq_sum] using t.step
    · simpa only [←rootedExit_eq_native] using t.one
    · simpa only [←rootedExit_eq_native,←strongRoot_eq_native,native_binomial_eq_choose,
        native_int_prefix_eq_sum] using t.count
    · exact t.above

theorem election_package (mode : ElectionMode) : ∃ B D, ElectionSpecification mode B D := by
  obtain ⟨B,D,h⟩ := publication_election_recurrence mode
  refine ⟨B,D,?_⟩
  constructor
  · exact h.blockEmpty
  · exact h.blockAbove
  · exact h.blockZero
  · simpa only [native_binomial_eq_choose,native_int_prefix_eq_sum,←ordinaryKernel_eq_native,
      ←correctionKernel_eq_native] using h.blockStep
  · exact h.dagEmpty
  · exact h.dagAbove
  · exact h.dagZero
  · simpa only [native_binomial_eq_choose,native_int_prefix_eq_sum,AlternatingSign] using h.dagStep
  · simpa only [←election_eq_native,native_int_prefix_eq_sum] using h.graphCount

theorem moment_package : MomentSpecification := by
  constructor
  · intro n s bounded
    simpa only [native_binomial_eq_choose, native_nat_prefix_eq_sum, ←moment_eq_native,
      ←distribution_eq_native] using root_moment_binomial_identity n s bounded
  · intro n j bounded
    simpa only [native_binomial_eq_choose, native_int_prefix_eq_sum, AlternatingSign,
      ←moment_eq_native, ←distribution_eq_native] using header_distribution_binomial_inversion n j bounded
  · intro n nontrivial E connected
    have h := valid_header_number_not_one (finListing n)
      (by simpa only [fin_listing_length] using nontrivial) connected
    simpa only [←headers_eq_native] using h
  · intro n nontrivial
    simpa only [←distribution_eq_native] using header_distribution_one_zero n nontrivial
  · intro n
    simpa only [native_binomial_eq_choose, native_int_prefix_eq_sum, AlternatingSign,
      ←somewhere_eq_native, ←moment_eq_native] using somewhere_strong_inclusion_exclusion n
  · intro n positive
    simpa only [←moment_eq_native, ←strongRoot_eq_native] using root_moment_one n positive
  · intro n
    simpa only [←moment_eq_native, ←everywhere_eq_native] using root_moment_all n
  · intro n
    simpa only [←everywhere_eq_native, ←distribution_eq_native] using everywhere_strong_number_distribution n
  · intro n
    have h := header_distribution_total_mass n
    change NatPrefixSum (n+1) (HeaderDistribution n) = StrongSimpleNumber n at h
    simpa only [native_nat_prefix_eq_sum, ←distribution_eq_native, ←strong_eq_native] using h

theorem flat_eq_native (n : Nat) : flat n=publicationFlatNumber n :=
  (native_card_eq_nat_card _).symm
theorem returns_eq_native (n : Nat) : returns n=publicationReturnNumber n :=
  (native_card_eq_nat_card _).symm
theorem blocks_eq_native (n : Nat) : blocks n=publicationBlockNumber n :=
  (native_card_eq_nat_card _).symm
theorem flatCoefficients_eq_native : flatCoefficients=publicationFlatCoefficients := by
  funext n
  simp only [flatCoefficients,publicationFlatCoefficients,flat_eq_native,native_factorial_eq]
theorem returnCoefficients_eq_native : returnCoefficients=publicationReturnCoefficients := by
  funext n
  simp only [returnCoefficients,publicationReturnCoefficients,returns_eq_native,native_factorial_eq]
theorem product_eq_native (f g : RationalSeries) : sProduct f g=rationalSeriesProduct f g := by rfl
theorem one_eq_native : sOne=rationalSeriesOne := by rfl
theorem shift_eq_native (f : RationalSeries) : sShift f=rationalSeriesShift f := by rfl
theorem power_eq_native (f : RationalSeries) (k : Nat) : sPower f k=rationalSeriesPower f k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sPower,rationalSeriesPower,product_eq_native,ih]
theorem compose_eq_native (f g : RationalSeries) : sCompose f g=rationalSeriesCompose f g := by
  funext n
  simp only [sCompose,rationalSeriesCompose,power_eq_native]
theorem exp_eq_native (f : RationalSeries) : sExp f=rationalSeriesExp f := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [sExp,rationalSeriesExp]
    | succ n =>
      rw [sExp,rationalSeriesExp]
      apply congrArg (fun value : Rat => mkRat 1 (n+1)*value)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (n-i.val) (by omega)]
theorem denominator_eq_native (t : RationalSeries) : denominator t=publicationReturnDenominator t := by
  unfold denominator publicationReturnDenominator
  rw [exp_eq_native,one_eq_native,product_eq_native]
theorem numerator_eq_native (t : RationalSeries) : numerator t=publicationReturnNumerator t := by
  unfold numerator publicationReturnNumerator
  simp only [exp_eq_native,one_eq_native,product_eq_native]
theorem series_specification_bridge (t p c : RationalSeries) :
    SeriesSpecification t p c ↔ PublicationEverywhereSeriesSystem t p c := by
  constructor <;> intro h
  · refine ⟨h.tauZero,?_,?_,?_,?_,?_,h.blockZero,?_⟩
    · simpa only [flatCoefficients_eq_native,exp_eq_native] using h.flat
    · simpa only [exp_eq_native,one_eq_native,product_eq_native,shift_eq_native] using h.tauEquation
    · simpa only [denominator_eq_native] using h.denominatorUnit
    · simpa only [denominator_eq_native,numerator_eq_native,product_eq_native] using h.markedEquation
    · simpa only [returnCoefficients_eq_native,exp_eq_native] using h.returns
    · simpa only [returnCoefficients_eq_native,compose_eq_native,shift_eq_native] using h.blockEquation
  · refine ⟨h.tauZero,?_,?_,?_,?_,?_,h.blockZero,?_⟩
    · simpa only [flatCoefficients_eq_native,exp_eq_native] using h.flat
    · simpa only [exp_eq_native,one_eq_native,product_eq_native,shift_eq_native] using h.tauEquation
    · simpa only [denominator_eq_native] using h.denominatorUnit
    · simpa only [denominator_eq_native,numerator_eq_native,product_eq_native] using h.markedEquation
    · simpa only [returnCoefficients_eq_native,exp_eq_native] using h.returns
    · simpa only [returnCoefficients_eq_native,compose_eq_native,shift_eq_native] using h.blockEquation
theorem series_package : ∃ tau marked blockSeries, SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries) := by
  obtain ⟨t,p,c,s,b,e,unique⟩ := publication_everywhere_series_system
  refine ⟨t,p,c,(series_specification_bridge t p c).mpr s,?_,?_,?_⟩
  · simpa only [blocks_eq_native,native_factorial_eq] using b
  · simpa only [everywhere_eq_native,native_factorial_eq,flatCoefficients_eq_native,compose_eq_native] using e
  · intro t' p' c' s'
    exact unique t' p' c' ((series_specification_bridge t' p' c').mp s')

#print axioms labeled_package
#print axioms moment_package
#print axioms structural_package
#print axioms edge_package
#print axioms terminal_package
#print axioms election_package
#print axioms series_package
#print axioms identity_package
end ReducibleFlow.Statement
