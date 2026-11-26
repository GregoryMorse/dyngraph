module
public import SelfcoreTowerSingletonExitFactor
public import StandaloneValidHeaderSelfcoreHistOptions
public import ColorPopulationRealizer

@[expose] public section

/-! Literal physical M/Is histogram rows and source multinomial multiplicities.
M removes the child shot only; Is keeps the FULL physical return indegree. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def selfcoreMHistogramRows {V : Type} (vertices : FiniteListing V) (E : V → V → Prop) (child ret : V) :
    FiniteListing {a : V // a≠child ∧ E a ret} := subtypeListing vertices _
noncomputable def selfcoreIsHistogramRows {V : Type u} (vertices : FiniteListing V) (E : V → V → Prop) (ret : V) :
    FiniteListing {a : V // E a ret} := subtypeListing vertices _

theorem selfcore_M_histogram_row_count_exact_source_q {V : Type} (vertices : FiniteListing V)
    (E : V → V → Prop) (child ret : V) :
    (selfcoreMHistogramRows vertices E child ret).elements.length=(flatMarkedPhysicalMSourceKey vertices E child ret).1 := by
  have partition := selection_size_test_partition vertices.elements (fun a => E a ret) (fun a => a=child)
  rw [selection_size_at_point] at partition
  change graphInDegree vertices E ret=selectionSize vertices.elements (fun a => a≠child ∧ E a ret)+bitValue (decide (E child ret)) at partition
  change (subtypeListing vertices (fun a => a≠child ∧ E a ret)).elements.length=_
  rw [selection_size_listing vertices _]
  change _=graphInDegree vertices E ret-bitValue (decide (E child ret))
  omega

theorem selfcore_Is_histogram_row_count_exact_FULL_Q {V : Type u} (vertices : FiniteListing V)
    (E : V → V → Prop) (ret : V) :
    (selfcoreIsHistogramRows vertices E ret).elements.length=graphInDegree vertices E ret :=
  selection_size_listing vertices _

noncomputable def selfcorePhysicalHistogram {R : Type u} (rows : FiniteListing R) (parts : Nat)
    (assignment : R → Fin parts) : List Nat :=
  (finListing parts).elements.map (fun i => (tagFiberListing rows assignment i).elements.length)

theorem selfcore_physical_histogram_ALL_assignments_source_iterator
    {R : Type u} (rows : FiniteListing R) (parts : Nat) (positive : 0<parts) (assignment : R → Fin parts) :
    selfcorePhysicalHistogram rows parts assignment∈standaloneValidHeaderSelfcoreHists rows.elements.length parts := by
  rw [standalone_valid_header_selfcore_hists_positive_mem _ parts positive]
  refine ⟨?_,?_⟩
  · simp only [selfcorePhysicalHistogram,List.length_map,fin_listing_length]
  · exact color_population_vector_total rows (finListing parts) assignment

theorem selfcore_physical_histogram_WHOLE_assignment_fiber_actual_weight
    {R : Type u} (rows : FiniteListing R) (parts : Nat) (assignment : R → Fin parts) :
    (colorPopulationAssignmentListing rows (finListing parts) assignment).elements.length=
      standaloneValidHeaderSelfcoreHistWeight rows.elements.length (selfcorePhysicalHistogram rows parts assignment) := by
  have total : (selfcorePhysicalHistogram rows parts assignment).sum=rows.elements.length :=
    color_population_vector_total rows (finListing parts) assignment
  rw [color_population_assignment_multinomial,standalone_valid_header_selfcore_hist_weight_actual_multinomial,
    numeric_sequential_multinomial_quotient _ _ total]
  simp only [selfcorePhysicalHistogram,List.map_map,Function.comp_def]

theorem selfcore_physical_histogram_WHOLE_counted_option_in_actual_iterator
    {R : Type u} (rows : FiniteListing R) (parts : Nat) (positive : 0<parts) (assignment : R → Fin parts) :
    (selfcorePhysicalHistogram rows parts assignment,
      finiteCardinality ⟨colorPopulationAssignmentListing rows (finListing parts) assignment⟩)∈
      standaloneValidHeaderSelfcoreHistOptions rows.elements.length parts := by
  apply List.mem_map.mpr
  refine ⟨selfcorePhysicalHistogram rows parts assignment,
    selfcore_physical_histogram_ALL_assignments_source_iterator rows parts positive assignment,?_⟩
  rw [cardinality_from_listing _ (colorPopulationAssignmentListing rows (finListing parts) assignment),
    selfcore_physical_histogram_WHOLE_assignment_fiber_actual_weight]

public theorem memberBound (row : List Nat) (x : Nat) (member : x∈row) : x≤row.sum := by
  induction row with
  | nil => cases member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with same | later
    · subst x; simp only [List.sum_cons]; omega
    · have bound := ih later; simp only [List.sum_cons]; omega

theorem selfcore_actual_histogram_ALL_rows_WHOLE_physical_assignment_fibers
    {R : Type u} (rows : FiniteListing R) (parts : Nat) (positive : 0<parts) (histogram : List Nat)
    (member : histogram∈standaloneValidHeaderSelfcoreHists rows.elements.length parts) :
    ∃ assignment : R → Fin parts, selfcorePhysicalHistogram rows parts assignment=histogram ∧
      finiteCardinality ⟨colorPopulationAssignmentListing rows (finListing parts) assignment⟩=
        standaloneValidHeaderSelfcoreHistWeight rows.elements.length histogram := by
  obtain ⟨size,total⟩ := (standalone_valid_header_selfcore_hists_positive_mem _ parts positive histogram).mp member
  have digit : ∀ i : Fin parts,histogram[i.val]?.getD 0≤rows.elements.length := by
    intro i
    have bounded : i.val<histogram.length := by omega
    rw [List.getElem?_eq_getElem bounded,Option.getD_some]
    simpa only [total] using memberBound histogram _ (List.getElem_mem bounded)
  let counts : ColorPopulationVector rows (Fin parts) := fun i => ⟨histogram[i.val]?.getD 0,Nat.lt_succ_of_le (digit i)⟩
  have rebuilt : ((finListing parts).elements.map (fun i : Fin parts => histogram[i.val]?.getD 0))=histogram := by
    apply List.ext_getElem
    · simp only [List.length_map,fin_listing_length,size]
    · intro i before beforeRow
      simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast,List.getElem?_eq_getElem beforeRow,Option.getD_some]
  have countTotal : ((finListing parts).elements.map (fun i => (counts i).val)).sum=rows.elements.length := by
    change ((finListing parts).elements.map (fun i : Fin parts => histogram[i.val]?.getD 0)).sum=_
    rw [rebuilt,total]
  obtain ⟨assignment,realized⟩ := (color_population_vector_realizable_iff rows (finListing parts) counts).mpr countTotal
  have recovered : selfcorePhysicalHistogram rows parts assignment=histogram :=
    (congrArg (fun profile : ColorPopulationVector rows (Fin parts) =>
      (finListing parts).elements.map (fun i => (profile i).val)) realized).trans rebuilt
  refine ⟨assignment,recovered,?_⟩
  rw [cardinality_from_listing _ (colorPopulationAssignmentListing rows (finListing parts) assignment),
    selfcore_physical_histogram_WHOLE_assignment_fiber_actual_weight,recovered]

end ReducibleFlow.Formal

