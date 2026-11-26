module
public import ElevenBareBlockPackages

/-! The four-entry presentation is proved equal to the existing exact
two-state power/trace schedule. These interpretation maps are proof-side;
the closed program supplies no matrix or graph-count oracle. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def bareMatrixView (matrix : BareMatrix) : ElectionAVBlockMatrix CycleFunctional :=
  fun i j=>if i=0 then (if j=0 then matrix.aa else matrix.ab)
    else if j=0 then matrix.ba else matrix.bb

theorem bare_matrix_one_view (bound : Nat) :
    bareMatrixView bareMatrixOne=electionAVBlockDualMatOne (bareCycleOps bound) := by
  funext i j
  rcases election_mso_series_ENTIRE_two_pole_cases i with rfl|rfl
  all_goals rcases election_mso_series_ENTIRE_two_pole_cases j with rfl|rfl
  all_goals rfl

theorem bare_matrix_mul_view (bound : Nat) (a b : BareMatrix) :
    bareMatrixView (bareMatrixMul bound a b)=
      electionAVBlockDualMatMul (bareCycleOps bound) (bareMatrixView a) (bareMatrixView b) := by
  funext i j
  rcases election_mso_series_ENTIRE_two_pole_cases i with rfl|rfl
  all_goals rcases election_mso_series_ENTIRE_two_pole_cases j with rfl|rfl
  all_goals rfl

theorem bare_ring_inner_succ (bound period : Nat) (transfer : BareMatrix) (initial : CycleFunctional)
    (steps : Nat) : bareRingInner bound period transfer initial (steps+1)=
      let stored := bareRingInner bound period transfer initial steps
      let power := bareMatrixMul bound stored.1 transfer
      (power,if 3≤period*(steps+1) then cAdd bound [stored.2,
        cScale bound (mkRat (electionAVBlockPhi period : Int) (period*(steps+1)))
          (cAdd bound [power.aa,power.bb])] else stored.2) := by
  rw [bareRingInner,List.range_succ,List.foldl_append]
  rfl

/-- Every prefix, every matrix entry and the accumulated weighted trace. -/
theorem bare_ring_inner_view (bound period : Nat) (transfer : BareMatrix) (initial : CycleFunctional) :
    ∀ steps,
      bareMatrixView (bareRingInner bound period transfer initial steps).fst=
        (electionAVBlockRingInnerRun (bareCycleOps bound) (bareMatrixView transfer) period initial steps).fst ∧
      (bareRingInner bound period transfer initial steps).snd=
        (electionAVBlockRingInnerRun (bareCycleOps bound) (bareMatrixView transfer) period initial steps).snd := by
  intro steps
  induction steps with
  | zero=>exact ⟨bare_matrix_one_view bound,rfl⟩
  | succ steps ih=>
    rw [bare_ring_inner_succ,election_AV_ring_matrix_ENTIRE_actual_INNER_loop_successor]
    dsimp only [electionAVBlockRingInnerStep]
    have power := (bare_matrix_mul_view bound (bareRingInner bound period transfer initial steps).fst transfer).trans
      (congrArg (fun matrix=>electionAVBlockDualMatMul (bareCycleOps bound) matrix (bareMatrixView transfer)) ih.1)
    refine ⟨power,?_⟩
    by_cases eligible : 3≤period*(steps+1)
    · simp only [ite_eq_left eligible]
      have aa := congrFun (congrFun power bareFirst) bareFirst
      have bb := congrFun (congrFun power bareLast) bareLast
      change (bareMatrixMul bound (bareRingInner bound period transfer initial steps).fst transfer).aa=_ at aa
      change (bareMatrixMul bound (bareRingInner bound period transfer initial steps).fst transfer).bb=_ at bb
      change cAdd bound [(bareRingInner bound period transfer initial steps).snd,
        cScale bound _ (cAdd bound [_,_])]=_
      rw [aa,bb,ih.2]
      rfl
    · simpa only [ite_eq_right eligible] using ih.2

theorem bare_closed_forward_character (bound : Nat) (positive : 0<bound)
    (letter : ElectionRMTRingForwardLetter) :
    barePromoted bound (barePrimitive bound (bareIteration bound (bound+3))) letter.val=
      electionRationalCycleObservation (electionRMTRingOriginalForwardBodyCharacterSource letter bound) := by
  rcases letter with ⟨q,member⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  all_goals simp [barePromoted,bareClassIndex,bare_closed_primitive_source bound positive,
    electionRMTRingOriginalForwardBodyCharacterSource,electionRMOriginalBarePSource,
    c_one_bridge,c_add_pair]

/-- Every positive-period transfer uses the same three genuine promoted
bare sources and one actual boundary letter in each nonzero cell. -/
theorem bare_ring_transfer_native (bound : Nat) (positive : 0<bound) (period : Nat)
    (periodPositive : 0<period) : ElectionAVBlockMatricesModels
      (fun first second=>first=electionRationalCycleObservation second)
      (bareMatrixView (bareRingTransfer bound period
        (barePromoted bound (barePrimitive bound (bareIteration bound (bound+3))))))
      (electionRMTRingRawVertexLiteralSourceTransfer bound bound period) := by
  let promoted := barePromoted bound (barePrimitive bound (bareIteration bound (bound+3)))
  let weight := fun letter : ElectionRMTRingForwardLetter=>electionRationalCycleAdams bound
    (electionRMTRingOriginalForwardBodyCharacterSource letter bound) period
  have factor (letter : ElectionRMTRingForwardLetter) :
      cAdams bound period (promoted letter.val)=electionRationalCycleObservation (weight letter) := by
    rw [show promoted letter.val=_ from bare_closed_forward_character bound positive letter,c_adams_bridge]
  have cFactor : cAdams bound period (promoted .c)=
      electionRationalCycleObservation (weight electionRMTRingForwardCLetter) := factor electionRMTRingForwardCLetter
  have aFactor : cAdams bound period (promoted .rap)=
      electionRationalCycleObservation (weight electionRMTRingForwardRALetter) := factor electionRMTRingForwardRALetter
  have eFactor : cAdams bound period (promoted .e)=
      electionRationalCycleObservation (weight electionRMTRingForwardELetter) := factor electionRMTRingForwardELetter
  have empty : cMul bound (bareLetter period) (cAdams bound period (promoted .c))=
      electionRationalCycleObservation (electionRationalCycleMul bound
        (electionRMTRingRawBoundaryMonomial period 1) (weight electionRMTRingForwardCLetter)) := by
    rw [bare_letter_bridge,cFactor,c_mul_bridge]
  have occupied : cMul bound (bareLetter period) (cAdd bound
      [cAdams bound period (promoted .rap),cAdams bound period (promoted .e)])=
      electionRationalCycleObservation (electionRationalCycleMul bound
        (electionRMTRingRawBoundaryMonomial period 1)
        (electionRationalCycleAdd bound [weight electionRMTRingForwardRALetter,weight electionRMTRingForwardELetter])) := by
    rw [bare_letter_bridge,aFactor,eFactor,c_add_pair,c_mul_bridge]
  have models := election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns
    (bare_cycle_ops_model bound) _ _ _ _ empty occupied
  have index : period-1+1=period := by omega
  intro i j
  simpa only [bareRingTransfer,bareMatrixView,bareCycleOps,electionRMTRingRawVertexLiteralSourceTransfer,
    electionRMTRingUniformBodySourceTransfer,electionRMTRingLiteralBodySourceTransfer,
    electionRMTRingBoundaryFactoredLiteralTransfer,electionAVBlockRingTransfer,
    electionRMTRingBodySourceTableOps,ite_true,show (0 : Fin 2)≠1 by decide,
    show (1 : Fin 2)≠0 by decide,ite_false,index,
    promoted,weight] using models i j

/-- The complete scalar trace at EVERY prefix, not a successful-read
or expected-coefficient assumption. -/
theorem bare_ring_prefix_native (bound : Nat) (positive : 0<bound) : ∀ fuel,
    bareRingRun bound (barePromoted bound (barePrimitive bound (bareIteration bound (bound+3)))) fuel cZero=
      electionRationalCycleObservation (electionRMTRingOriginalRawScalarTraceRun bound fuel []) := by
  intro fuel
  induction fuel with
  | zero=>rfl
  | succ fuel ih=>
    let promoted := barePromoted bound (barePrimitive bound (bareIteration bound (bound+3)))
    let previous := bareRingRun bound promoted fuel cZero
    let transfer := bareRingTransfer bound (fuel+1) promoted
    let source := electionRMTRingRawVertexLiteralSourceTransfer bound bound (fuel+1)
    let top := electionAVBlockRingTop bound 1 (fuel+1)
    have inner := election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
      (bare_cycle_ops_model bound) (bareMatrixView transfer) source
      (bare_ring_transfer_native bound positive (fuel+1) (Nat.zero_lt_succ _))
      (fuel+1) previous (electionRMTRingOriginalRawScalarTraceRun bound fuel []) ih top
    have result := (bare_ring_inner_view bound (fuel+1) transfer previous top).2.trans inner.2
    simpa only [bareRingRun,electionRMTRingOriginalRawScalarTraceRun,electionAVBlockRingTop,
      Nat.one_mul,previous,transfer,source,top,promoted] using result

/-- The executed closed ring is the same original physical ring stock
as the genuine two-column caller, for every cycle-word observation. -/
theorem bare_ring_original_body (bound : Nat) (positive : 0<bound) :
    bareRingRun bound (barePromoted bound (barePrimitive bound (bareIteration bound (bound+3)))) bound cZero=
      electionRationalCycleObservation (electionElevenExecutedBareRing bound).fst := by
  obtain ⟨first,firstDone,scalar⟩:=
    election_ring_pointed_ENTIRE_complete_protected_actual_RAW_SOURCE_CALLER_ordinary_IS_same_FULL_original_scalar_TRACE bound positive
  obtain ⟨last,lastDone,_,counted⟩:=
    election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_IS_complete_original_R_SPECIFICATION_ALL_WORDS
      bound bound positive (Nat.le_refl _)
  have same : first=last := Option.some.inj (firstDone.symm.trans lastDone)
  rw [←same] at counted
  have original := (election_eleven_RMT_ENTIRE_executed_BARE_RING_BOTH_columns_ARE_complete_original_R_GRAPH_sources
    bound positive).1
  exact (bare_ring_prefix_native bound positive bound).trans
    ((congrArg electionRationalCycleObservation scalar).symm.trans
      ((funext counted).trans (funext original).symm))

end ReducibleFlow.Statement
