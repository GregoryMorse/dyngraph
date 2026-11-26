module
public import SelfcoreActualMNativeHistogramPort
public import StandaloneValidHeaderSelfcorePhysicalBudgets

@[expose] public section

/-! Actual native row counts and conserved source Q budgets. Literal FS/Is
terminals discharge initial bounds; no packed digit capacity is assumed. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_actual_M_next_return_row_count_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)).elements.length=
    (selfcoreLiteralMLevelKey level).1+
      selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1) := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let oldRows := subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)
  let retained := subtypeListing oldRows (fun a => (state.assignment a).val<remaining.length+1)
  let current := finListing (selfcoreLiteralMLevelKey level).1
  let nextRows := subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)
  let labels := selfcoreLiteralMNextTaggedShooterLabels level remaining state choice
  have count := bijection_listing_length (sumListing current retained) nextRows
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  calc nextRows.elements.length=current.elements.length+retained.elements.length := by
        simpa only [sumListing,List.length_append,List.length_map] using count.symm
       _=(selfcoreLiteralMLevelKey level).1+selectionSize oldRows.elements (fun a => (state.assignment a).val<remaining.length+1) := by
        rw [fin_listing_length,selection_size_listing]

theorem selfcore_actual_M_original_source_Q_budget_conserved
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)).elements.length+
      (remaining.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum ≤
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements.length+
      ((level::remaining).map (fun level => (selfcoreLiteralMLevelKey level).1)).sum := by
  have count := selfcore_actual_M_next_return_row_count_exact level remaining state choice
  have retainedBound := selection_size_bound
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
    (fun a => (state.assignment a).val<remaining.length+1)
  dsimp only at count ⊢
  rw [count]
  simp only [List.map_cons,List.sum_cons]
  omega

theorem selfcore_WHOLE_actual_chain_return_rows_bounded_by_original_source_Q
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
  let final := selfcoreLiteralNativeChainProduce levels state code
  (subtypeListing final.vertices (fun a => final.returned.graph.val (some a) none)).elements.length ≤
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements.length+
      (levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum := by
  induction levels with
  | nil => exact Nat.le_refl _
  | cons level remaining ih =>
    have later := ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
    have conserved := selfcore_actual_M_original_source_Q_budget_conserved level remaining state code.fst
    exact Nat.le_trans later conserved

theorem selfcore_literal_ALL_M_source_Q_mass_bounded_by_level_sizes
    (levels : List SelfcoreLiteralMLevel) :
    (levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤
      (levels.map (fun level => level.size+1)).sum := by
  induction levels with
  | nil => exact Nat.le_refl 0
  | cons level remaining ih =>
    have bound := standalone_valid_header_selfcore_M_physical_source_q_budget level.size
      (finListing (level.size+3)) (fin_listing_length _) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
      (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=2 at values; omega) level.graph
    change (selfcoreLiteralMLevelKey level).1≤level.size+1 at bound
    simp only [List.map_cons,List.sum_cons]
    omega

theorem selfcore_literal_FS_terminal_native_caller_row_budget
    {C : Type} (parts size : Nat) (vertices : FiniteListing C) (point : C)
    (graph : FlatStrongGraph C point) (selected : C → Prop) (nonempty : ∃ a,selected a)
    (assignment : {a : C // selected a} → Fin parts) (carrierSize : vertices.elements.length=size+1) :
  let start := selfcoreLiteralFSChainStart parts vertices point graph selected nonempty assignment
  (subtypeListing start.vertices (fun a => start.returned.graph.val (some a) none)).elements.length≤size+1 := by
  have count := selfcore_literal_FS_terminal_WHOLE_actual_selected_shooter_count vertices point graph selected nonempty
  have bound := selection_size_bound vertices.elements selected
  rw [carrierSize] at bound
  exact Nat.le_trans (Nat.le_of_eq count) bound

theorem selfcore_literal_Is_terminal_native_caller_FULL_Q_budget
    {Q : Type} (parts size : Nat) (h child r : Q) (childDifferent : child≠h)
    (returnDifferent : h≠r) (returnNotChild : r≠child) (vertices : FiniteListing Q)
    (primitive : FlatMarkedWholeIsGraph Q h child r)
    (assignment : {a : Q // primitive.val.val.val a r} → Fin parts)
    (carrierSize : vertices.elements.length=size+2) :
  let start := selfcoreLiteralIsChainStart parts h child r childDifferent returnDifferent returnNotChild vertices primitive assignment
  (subtypeListing start.vertices (fun a => start.returned.graph.val (some a) none)).elements.length≤size+1 := by
  have count := selfcore_literal_Is_terminal_WHOLE_return_shooter_count_FULL_Q h child r
    childDifferent returnDifferent returnNotChild vertices primitive
  have bound := standalone_valid_header_selfcore_Is_physical_FULL_Q_budget size vertices carrierSize h child r returnDifferent primitive
  exact Nat.le_trans (Nat.le_of_eq count) bound

theorem selfcore_actual_positive_composition_source_caller_population_budget
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (rootSize terminalSize n : Nat)
    (terminal : (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements.length≤terminalSize+1)
    (composition : (rootSize+1)+(terminalSize+1)+(levels.map (fun level => level.size+1)).sum=n) :
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements.length+
      (levels.map (fun level => (selfcoreLiteralMLevelKey level).1)).sum<n := by
  have bound := selfcore_literal_ALL_M_source_Q_mass_bounded_by_level_sizes levels
  omega

theorem selfcore_actual_M_LITERAL_n_plus_one_caller_PACK_DECODE_SUM_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (code : SelfcoreLiteralNativeChainCode (level::remaining) state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (matrix : ExitLiftEdges
      (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce (level::remaining) state code).carrier //
        (selfcoreLiteralNativeChainProduce (level::remaining) state code).returned.graph.val (some a) none} (fun _ => True))
    (n : Nat)
    (caller : (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements.length+
      ((level::remaining).map (fun level => (selfcoreLiteralMLevelKey level).1)).sum≤n) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
  let current := selfcorePhysicalHistogram (finListing (selfcoreLiteralMLevelKey level).1) (remaining.length+1) code.fst.fst
  let retained := selfcorePhysicalHistogram (subtypeListing
    (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none))
    (fun a => (state.assignment a).val<remaining.length+1)) (remaining.length+1)
    (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment)
  let packed := standaloneValidHeaderSelfcorePackLoop (n+1) current+standaloneValidHeaderSelfcorePackLoop (n+1) retained
  standaloneValidHeaderSelfcorePackLoop (n+1) (selfcoreActualMCanonicalMinimumHistogram level remaining state code size primitive matrix)=packed ∧
    standaloneValidHeaderSelfcoreDecode (n+1) (remaining.length+1) packed=
      selfcoreActualMCanonicalMinimumHistogram level remaining state code size primitive matrix ∧
    standaloneValidHeaderSelfcoreDigitSumLoop (n+1) (remaining.length+1) packed 0=
      (subtypeListing next.vertices (fun a => next.returned.graph.val (some a) none)).elements.length := by
  apply selfcore_actual_M_WHOLE_original_histogram_PACK_DECODE_SUM_exact level remaining state code size primitive matrix (n+1)
  have conserved := selfcore_actual_M_original_source_Q_budget_conserved level remaining state code.fst
  have nextBound := Nat.le_trans conserved caller
  change (subtypeListing (selfcoreLiteralNativeChainAdvance level remaining state code.fst).vertices
    (fun a => (selfcoreLiteralNativeChainAdvance level remaining state code.fst).returned.graph.val (some a) none)).elements.length< n+1
  omega

end ReducibleFlow.Formal

