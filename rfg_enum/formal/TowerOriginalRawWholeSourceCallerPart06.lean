module
public import TowerOriginalIndependentPhysicalGraft
import all Init.Data.Int.Bitwise.Basic
import all Init.Data.Repr
public import DoubledTrees
public import TowerOriginalRawWholeSourceCallerPart05
import all TowerOriginalRawWholeSourceCallerPart05

@[expose] public section

set_option autoImplicit false


set_option autoImplicit false


-- FR610: all independent raw FF/TT rows and genuine signed level/R0 cache execution.
set_option autoImplicit false

-- FR611: actual signed-R0 warm whole-public graph census and cache-key retention.
set_option autoImplicit false

-- FR612: literal lower helper LRUs through the ENTIRE raw recursive DP and original graph census.
set_option autoImplicit false

-- FR613: five lower LRUs through native-reference shape/solve census; literal child population/order bridge and mismatch witness.
set_option autoImplicit false

-- FR614: actual recursive tuple-shape LRU, sorted/tagged source word and BOTH whole rooted-tree population inverses/counts.
set_option autoImplicit false

-- FR615: actual run-block recursive automorphism LRU and whole source-generated physical graph/normalized denominators.
set_option autoImplicit false

-- FR617: actual literal-source DFS/fpred/classes and seven-helper positive shape engine, full raw DP groups and all-order forest/Cayley census.

set_option autoImplicit false

-- FR618: actual all-order literal-source zero/positive groups, masks solve, seven global helpers and SAME-FF raw cache/physical census.

set_option autoImplicit false

-- FR619: actual literal-source dasm, recursive physical level census and signed integer dlvl boundary, with seven-helper and FF cache threading.

set_option autoImplicit false

-- FR620: actual literal-source M/signed-R and full-context physical consumers, R0 dual-key stores and seven-helper/TT invariants.

set_option autoImplicit false

-- FR621: entire actual literal-source W with inherited FF/TT and seven-helper state, original graph fibers, M-only R-cache independence and cache laws.

set_option autoImplicit false

-- FR622: exact reachable-budget source-W state refinement, unguarded actual W, signed R-child physical/source census and cache laws.

set_option autoImplicit false

-- FR623: actual source root/public execution, derived positive R orders, scheduled J! assertions, complete original graph census and full helper-bearing cache contracts.

set_option autoImplicit false

-- FR624: actual W/root divmod assertion loops, zero-label M-state retention, inherited-fuel source budgets and entire checked miss-body correspondence.

set_option autoImplicit false

-- FR625: BOTH complete refined named-graph permutation fibers, genuine distinct-order multiplicity and actual source M whole-coefficient division with full q/free data.

set_option autoImplicit false

-- FR627: actual complete ordered M emission, derived physical row image/target inventory, every raw graph fiber and exact whole-source assertion/state correspondence.

set_option autoImplicit false

-- FR628: positive original named-M stock, exact native/source dictionary, independent ordered-M LRU and complete inherited caller/foreign-state contracts.

set_option autoImplicit false


/-! FR629: actual scalar ordered R source, signed boundary and strict joint ordered caller. -/

set_option autoImplicit false


/-! FR630: literal unrefined class kernels, local caches and original physical transition. -/

set_option autoImplicit false


/-! FR631: plain source helper interleaving, full transition dictionary and parametric record operator. -/

set_option autoImplicit false


/-! FR632: literal plain recursive value, every raw output word and source/native cache coordinates. -/

set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false

-- FR642: original raw successor statistics and literal ordered StateAdd branch.

set_option autoImplicit false

-- FR643: complete original fresh-allocated numeric statistical stage and strict physical layer routing.

set_option autoImplicit false

-- FR644: original root-only statistical branch, both-phase physical fiber census and literal startup.

set_option autoImplicit false

-- FR645: unrestricted nine-input statistical stage and original equal-signature physical-family aggregation.

set_option autoImplicit false

-- FR646: literal first/no-prev/candidate schedule and whole original key/focus/record family aggregation.

set_option autoImplicit false

-- FR647: genuine key-only both-phase original physical-family execution and complete unfed signed-zero pruning.

set_option autoImplicit false

-- FR648: entire native record loop over actual indexed arrays and original all-selection physical stocks.

set_option autoImplicit false

-- FR649: complete aggregated physical-family and actual dictionary-snapshot outgoing execution, with original integer terminal guard and signed all9-zero safety.

set_option autoImplicit false

-- FR650: complete independent physical-stock moments, omitted signed fibers, actual outgoing invariant preservation on good edge columns, and literal startup array.

set_option autoImplicit false

-- FR651: actual edge-history guards/root/children, independent finite history stocks, complete all-placed physical moments, and deterministic source-only array/cache execution.

set_option autoImplicit false

-- FR652: complete original terminal escape moments, actual previous/older physical pools, literal zero-retaining result writes and canonical actual-history-row caller.

set_option autoImplicit false

-- FR653: original physical terminal iff final placed index; literal interleaved source result/array/cache execution and whole independent history/escape census.

set_option autoImplicit false

-- FR654: original complete-future conservation and full fixed-focus graph/escape census.

set_option autoImplicit false

-- FR655: actual warm-source graph census and separate tree/zero-cone LRUs with exact native provenance.

set_option autoImplicit false

-- FR656: original full-profile statistical compression and actual complete labeled shape-group source census.

set_option autoImplicit false

-- FR657: complete original statistical solve compute/zero/error paths and genuine dictionary getter cardinalities.

set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false


set_option autoImplicit false
namespace ReducibleFlow.Formal

theorem valid_header_source_reduction_init_from_ENTIRE_actual_construction {n : Nat}
    (mask : Nat) (todo : List (Fin n)) (state : ValidHeaderSourceReductionInitState n)
    (unique : todo.Nodup) (fresh : ∀ x, x∈todo → x∉state.gKeys) (allPred : ∀ y, y∈state.predKeys) :
    ∃ result, validHeaderSourceReductionInitFrom mask state todo=some result ∧
      ValidHeaderSourceReductionInitTrace mask state todo result ∧
      result.gKeys=state.gKeys++todo ∧ result.predKeys=state.predKeys ∧
      (∀ x y, result.g x y=if x∈todo then validHeaderSourceReductionInitBit mask n x y else state.g x y) ∧
      (∀ y x, result.pred y x=(state.pred y x ||
        (decide (x∈todo) && validHeaderSourceReductionInitBit mask n x y))) := by
  induction todo generalizing state with
  | nil =>
      refine ⟨state,rfl,.done state,?_,rfl,?_,?_⟩
      · simp
      · intro x y
        simp
      · intro y x
        simp
  | cons x rest ih =>
      obtain ⟨cells,rowNative,rowTrace,sCell,predCell⟩ := valid_header_source_reduction_init_row_ENTIRE_actual_trace x
        (validHeaderSourceSCCRemRow mask n x.val) (valid_header_source_scc_rem_ENTIRE_original_row_width mask n x.val)
        (fun _ => false,state.pred)
      let next := validHeaderSourceReductionInitFinish state x cells
      have tailFresh : ∀ y, y∈rest → y∉next.gKeys := by
        intro y member present
        rcases List.mem_append.mp present with old | current
        · exact fresh y (List.mem_cons_of_mem x member) old
        · have same : y=x := List.mem_singleton.mp current
          exact (List.nodup_cons.mp unique).1 (same ▸ member)
      obtain ⟨result,native,trace,keys,predKeys,gCell,allPredCell⟩ :=
        ih next (List.nodup_cons.mp unique).2 tailFresh allPred
      refine ⟨result,?_,.row (fresh x List.mem_cons_self) allPred rowTrace trace,?_,predKeys,?_,?_⟩
      · change (validHeaderSourceReductionInitRow mask state x).bind
          (fun moved => validHeaderSourceReductionInitFrom mask moved rest)=some result
        have call : validHeaderSourceReductionInitRow mask state x=some next := by
          simp only [validHeaderSourceReductionInitRow,rowNative,Option.map_some]
          rfl
        rw [call]
        exact native
      · rw [keys]
        change (state.gKeys++[x])++rest=state.gKeys++(x::rest)
        rw [List.append_assoc]
        rfl
      · intro a b
        rw [gCell]
        by_cases member : a∈rest
        · simp [member]
        · by_cases same : a=x
          · subst a
            have bit := sCell b
            simp only [Bool.false_or] at bit
            simp only [member,ite_false,next,validHeaderSourceReductionInitFinish,
              validHeaderSourceTarjanSet,ite_true,List.mem_cons_self,validHeaderSourceReductionInitBit]
            exact bit
          · simp [member,same,next,validHeaderSourceReductionInitFinish,validHeaderSourceTarjanSet]
      · intro y a
        rw [allPredCell]
        change (cells.2 y a || (decide (a∈rest) && validHeaderSourceReductionInitBit mask n a y))=_
        rw [predCell]
        by_cases same : a=x
        · subst a
          have absent := (List.nodup_cons.mp unique).1
          simp [absent,validHeaderSourceReductionInitBit]
        · simp [same,validHeaderSourceReductionInitBit]

theorem valid_header_source_reduction_init_trace_ENTIRE_native_execution {n : Nat}
    {mask : Nat} {state result : ValidHeaderSourceReductionInitState n} {todo : List (Fin n)}
    (trace : ValidHeaderSourceReductionInitTrace mask state todo result) :
    validHeaderSourceReductionInitFrom mask state todo=some result := by
  induction trace with
  | done state => rfl
  | @row state next x rest cells visits fresh predKeys scan tail ih =>
      have rowNative := (valid_header_source_reduction_init_row_trace_ENTIRE_native_execution scan).1
      have call : validHeaderSourceReductionInitRow mask state x=
          some (validHeaderSourceReductionInitFinish state x cells) := by
        simp only [validHeaderSourceReductionInitRow,rowNative,Option.map_some]
      change (validHeaderSourceReductionInitRow mask state x).bind
        (fun moved => validHeaderSourceReductionInitFrom mask moved rest)=some next
      rw [call]
      exact ih

/-- This is the derived complete postcondition, not the source initializer. -/
def validHeaderSourceReductionInitComplete (mask n : Nat) : ValidHeaderSourceReductionInitState n :=
  ⟨(finListing n).elements,(finListing n).elements,validHeaderSourceReductionInitBit mask n,
    fun y x => validHeaderSourceReductionInitBit mask n x y⟩

theorem valid_header_source_reduction_init_ENTIRE_actual_source {n : Nat} (mask : Nat) :
    validHeaderSourceReductionInitNative mask n=some (validHeaderSourceReductionInitComplete mask n) ∧
      ValidHeaderSourceReductionInitTrace mask (validHeaderSourceReductionInitStart n) (finListing n).elements
        (validHeaderSourceReductionInitComplete mask n) := by
  obtain ⟨result,native,trace,keys,predKeys,gCell,predCell⟩ :=
    valid_header_source_reduction_init_from_ENTIRE_actual_construction mask (finListing n).elements
      (validHeaderSourceReductionInitStart n) (finListing n).nodup (by intro x _; exact List.not_mem_nil)
      (finListing n).complete
  have g : result.g=validHeaderSourceReductionInitBit mask n := by
    funext x y
    rw [gCell]
    simp only [(finListing n).complete x,ite_true]
  have pred : result.pred=(fun y x => validHeaderSourceReductionInitBit mask n x y) := by
    funext y x
    rw [predCell]
    simp only [validHeaderSourceReductionInitStart,(finListing n).complete x,decide_true,Bool.true_and,Bool.false_or]
  have same : result=validHeaderSourceReductionInitComplete mask n := by
    cases result
    change ValidHeaderSourceReductionInitState.mk _ _ _ _=ValidHeaderSourceReductionInitState.mk _ _ _ _
    simp only [ValidHeaderSourceReductionInitState.mk.injEq]
    exact ⟨keys,predKeys,g,pred⟩
  exact ⟨same ▸ native,same ▸ trace⟩

theorem valid_header_source_reduction_init_ENTIRE_source_evaluator_iff {n : Nat}
    (mask : Nat) (result : ValidHeaderSourceReductionInitState n) :
    ValidHeaderSourceReductionInitTrace mask (validHeaderSourceReductionInitStart n) (finListing n).elements result ↔
      validHeaderSourceReductionInitNative mask n=some result := by
  constructor
  · exact valid_header_source_reduction_init_trace_ENTIRE_native_execution
  · intro actual
    have source := valid_header_source_reduction_init_ENTIRE_actual_source (n:=n) mask
    have same : validHeaderSourceReductionInitComplete mask n=result := Option.some.inj (source.1.symm.trans actual)
    exact same ▸ source.2

theorem valid_header_source_reduction_init_ENTIRE_result {n : Nat}
    (mask : Nat) (result : ValidHeaderSourceReductionInitState n)
    (actual : validHeaderSourceReductionInitNative mask n=some result) :
    result=validHeaderSourceReductionInitComplete mask n :=
  Option.some.inj (actual.symm.trans (valid_header_source_reduction_init_ENTIRE_actual_source (n:=n) mask).1)

def validHeaderSourceReductionInitToState {n : Nat} (state : ValidHeaderSourceReductionInitState n) :
    ValidHeaderSourceReductionState n := ⟨state.gKeys,state.g,state.pred⟩

theorem valid_header_source_reduction_init_bit_ENTIRE_original_loop_erasure (mask n : Nat) (x y : Fin n) :
    validHeaderSourceReductionInitBit mask n x y=true ↔ withoutLoops (validHeaderSourceTarjanEdges mask n) x y := by
  rw [validHeaderSourceReductionInitBit,valid_header_source_scc_rem_ENTIRE_literal_bits,
    Bool.and_eq_true,decide_eq_true_eq]
  change (validHeaderSourceMaskMatrix n mask x y=true ∧ y.val≠x.val) ↔
    (x≠y ∧ validHeaderSourceMaskMatrix n mask x y=true)
  exact ⟨fun bit => ⟨fun same => bit.2 (congrArg Fin.val same).symm,bit.1⟩,
    fun edge => ⟨edge.2,fun same => edge.1 (Fin.ext same.symm)⟩⟩

theorem valid_header_source_reduction_init_complete_ENTIRE_invariant (mask n : Nat) (root : Fin n) :
    ValidHeaderSourceReductionInvariant
      (validHeaderSourceReductionInitToState (validHeaderSourceReductionInitComplete mask n)) root := by
  refine ⟨(finListing n).nodup,(finListing n).complete root,?_,fun _ _ => rfl,?_⟩
  · intro x y _
    exact ⟨(finListing n).complete x,(finListing n).complete y⟩
  · intro x
    change validHeaderSourceReductionInitBit mask n x x=false
    simp only [validHeaderSourceReductionInitBit,valid_header_source_scc_rem_ENTIRE_literal_bits,
      ne_eq,not_true_eq_false,decide_false,Bool.and_false]

def validHeaderSourceReductionInitGraphIso (mask n : Nat) :
    GraphIso (validHeaderSourceReductionEdges
      (validHeaderSourceReductionInitToState (validHeaderSourceReductionInitComplete mask n)))
      (withoutLoops (validHeaderSourceTarjanEdges mask n)) where
  forward := Subtype.val
  backward := fun x => ⟨x,(finListing n).complete x⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => rfl
  edge_iff := fun a b => valid_header_source_reduction_init_bit_ENTIRE_original_loop_erasure mask n a.val b.val

theorem valid_header_source_reduction_init_complete_ENTIRE_original_FLOW_HU_T1T2 (mask n : Nat) (root : Fin n)
    (flow : Flow (validHeaderSourceTarjanEdges mask n) root) :
    let state := validHeaderSourceReductionInitToState (validHeaderSourceReductionInitComplete mask n)
    let valid := valid_header_source_reduction_init_complete_ENTIRE_invariant mask n root
    Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ∧
      (HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
        HUreducible (validHeaderSourceTarjanEdges mask n) root) ∧
      (T1T2Collapse (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
        T1T2Collapse (validHeaderSourceTarjanEdges mask n) root) := by
  let state := validHeaderSourceReductionInitToState (validHeaderSourceReductionInitComplete mask n)
  let valid := valid_header_source_reduction_init_complete_ENTIRE_invariant mask n root
  let iso := validHeaderSourceReductionInitGraphIso mask n
  have erasedFlow : Flow (withoutLoops (validHeaderSourceTarjanEdges mask n)) root :=
    fun x => reach_withoutLoops.mpr (flow x)
  have nativeFlow : Flow (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ := iso_flow iso.symm erasedFlow
  have huSame : HUreducible (validHeaderSourceReductionEdges state) ⟨root,valid.entry_alive⟩ ↔
      HUreducible (validHeaderSourceTarjanEdges mask n) root :=
    (iso_hu_iff iso).trans hu_withoutLoops_iff
  exact ⟨nativeFlow,huSame,
    (finite_collapse_iff_hu state.alive.attach (fun x => List.mem_attach _ x) nativeFlow).trans
      (huSame.trans (finite_collapse_iff_hu (finListing n).elements (finListing n).complete flow).symm)⟩

theorem valid_header_source_reduction_init_native_ENTIRE_invariant {n : Nat}
    (mask : Nat) (result : ValidHeaderSourceReductionInitState n) (root : Fin n)
    (actual : validHeaderSourceReductionInitNative mask n=some result) :
    ValidHeaderSourceReductionInvariant (validHeaderSourceReductionInitToState result) root := by
  have same := valid_header_source_reduction_init_ENTIRE_result mask result actual
  subst result
  exact valid_header_source_reduction_init_complete_ENTIRE_invariant mask n root

theorem valid_header_source_reduction_init_native_ENTIRE_original_FLOW {n : Nat}
    (mask : Nat) (result : ValidHeaderSourceReductionInitState n) (root : Fin n)
    (flow : Flow (validHeaderSourceTarjanEdges mask n) root)
    (actual : validHeaderSourceReductionInitNative mask n=some result) :
    Flow (validHeaderSourceReductionEdges (validHeaderSourceReductionInitToState result))
      ⟨root,(valid_header_source_reduction_init_native_ENTIRE_invariant mask result root actual).entry_alive⟩ := by
  have same := valid_header_source_reduction_init_ENTIRE_result mask result actual
  subst result
  exact (valid_header_source_reduction_init_complete_ENTIRE_original_FLOW_HU_T1T2 mask n root flow).1

def ValidHeaderSourceReductionMaskDomain (mask n entry : Nat) : Prop :=
  n=0 ∨ ∃ inside : entry<n, Flow (validHeaderSourceTarjanEdges mask n) ⟨entry,inside⟩

def validHeaderSourceReductionMaskRoot {mask n entry : Nat}
    (domain : ValidHeaderSourceReductionMaskDomain mask n entry) (nonzero : n≠0) : Fin n :=
  ⟨entry,by obtain ⟨inside,_⟩ := domain.resolve_left nonzero; exact inside⟩

theorem valid_header_source_reduction_mask_domain_ENTIRE_original_FLOW {mask n entry : Nat}
    (domain : ValidHeaderSourceReductionMaskDomain mask n entry) (nonzero : n≠0) :
    Flow (validHeaderSourceTarjanEdges mask n) (validHeaderSourceReductionMaskRoot domain nonzero) := by
  obtain ⟨_,flow⟩ := domain.resolve_left nonzero
  exact flow

/-- Literal n=0 early return, ACTUAL initializer, then the entire ACTUAL
mutable snapshot/while driver. The only input premise is the original
source Flow/physical-entry domain; every internal state condition is derived. -/
def validHeaderSourceReductionMaskQuery (mask n entry : Nat)
    (domain : ValidHeaderSourceReductionMaskDomain mask n entry) : Option Bool :=
  if empty : n=0 then some true else
    let root := validHeaderSourceReductionMaskRoot domain empty
    let flow := valid_header_source_reduction_mask_domain_ENTIRE_original_FLOW domain empty
    match actual : validHeaderSourceReductionInitNative mask n with
    | none => none
    | some built => validHeaderSourceReductionEvaluate (validHeaderSourceReductionInitToState built) root
        (valid_header_source_reduction_init_native_ENTIRE_invariant mask built root actual)
        (valid_header_source_reduction_init_native_ENTIRE_original_FLOW mask built root flow actual)

theorem valid_header_source_reduction_mask_query_ENTIRE_literal_zero (mask entry : Nat)
    (domain : ValidHeaderSourceReductionMaskDomain mask 0 entry) :
    validHeaderSourceReductionMaskQuery mask 0 entry domain=some true := by
  rw [validHeaderSourceReductionMaskQuery]
  rfl

theorem valid_header_source_reduction_mask_query_ENTIRE_actual_initialized_driver {mask n : Nat}
    (root : Fin n) (flow : Flow (validHeaderSourceTarjanEdges mask n) root)
    (domain : ValidHeaderSourceReductionMaskDomain mask n root.val) :
    validHeaderSourceReductionMaskQuery mask n root.val domain=
      validHeaderSourceReductionEvaluate
        (validHeaderSourceReductionInitToState (validHeaderSourceReductionInitComplete mask n)) root
        (valid_header_source_reduction_init_complete_ENTIRE_invariant mask n root)
        (valid_header_source_reduction_init_complete_ENTIRE_original_FLOW_HU_T1T2 mask n root flow).1 := by
  have nonzero : n≠0 := by have bound := root.isLt; omega
  rw [validHeaderSourceReductionMaskQuery]
  split
  · contradiction
  · dsimp only
    split
    · rename_i missing
      have bad := missing.symm.trans (valid_header_source_reduction_init_ENTIRE_actual_source (n:=n) mask).1
      cases bad
    · rename_i built actual
      have same := valid_header_source_reduction_init_ENTIRE_result mask built actual
      subst built
      rfl

/-- Complete literal helper trace: the zero early return, or actual range/
signed-neighbor initialization followed by the actual whole mutable loop and
the exact final dictionary-size comparison. -/
def ValidHeaderSourceReductionMaskTrace (mask n entry : Nat) (answer : Bool) : Prop :=
  (n=0 ∧ answer=true) ∨ ∃ (inside : entry<n) (built : ValidHeaderSourceReductionInitState n)
    (result : ValidHeaderSourceReductionState n),
    ValidHeaderSourceReductionInitTrace mask (validHeaderSourceReductionInitStart n) (finListing n).elements built ∧
    ValidHeaderSourceReductionTerminatingTrace ⟨entry,inside⟩ (validHeaderSourceReductionInitToState built) result ∧
    answer=decide (result.alive.length=1)

theorem valid_header_source_reduction_mask_trace_ENTIRE_positive_characterization {mask n : Nat}
    (root : Fin n) (answer : Bool) :
    ValidHeaderSourceReductionMaskTrace mask n root.val answer ↔
      ∃ result, ValidHeaderSourceReductionTerminatingTrace root
        (validHeaderSourceReductionInitToState (validHeaderSourceReductionInitComplete mask n)) result ∧
        answer=decide (result.alive.length=1) := by
  have nonzero : n≠0 := by have bound := root.isLt; omega
  constructor
  · rintro (⟨empty,_⟩ | ⟨inside,built,result,initial,execution,output⟩)
    · exact False.elim (nonzero empty)
    · have native := valid_header_source_reduction_init_trace_ENTIRE_native_execution initial
      have same := valid_header_source_reduction_init_ENTIRE_result mask built native
      subst built
      exact ⟨result,execution,output⟩
  · rintro ⟨result,execution,output⟩
    exact Or.inr ⟨root.isLt,validHeaderSourceReductionInitComplete mask n,result,
      (valid_header_source_reduction_init_ENTIRE_actual_source (n:=n) mask).2,execution,output⟩

theorem valid_header_source_reduction_mask_query_ENTIRE_positive_source_evaluator_iff {mask n : Nat}
    (root : Fin n) (flow : Flow (validHeaderSourceTarjanEdges mask n) root)
    (domain : ValidHeaderSourceReductionMaskDomain mask n root.val) (answer : Bool) :
    ValidHeaderSourceReductionMaskTrace mask n root.val answer ↔
      validHeaderSourceReductionMaskQuery mask n root.val domain=some answer := by
  let state := validHeaderSourceReductionInitToState (validHeaderSourceReductionInitComplete mask n)
  let valid := valid_header_source_reduction_init_complete_ENTIRE_invariant mask n root
  have nativeFlow := (valid_header_source_reduction_init_complete_ENTIRE_original_FLOW_HU_T1T2 mask n root flow).1
  have literal := valid_header_source_reduction_mask_query_ENTIRE_actual_initialized_driver root flow domain
  constructor
  · intro trace
    obtain ⟨result,execution,output⟩ :=
      (valid_header_source_reduction_mask_trace_ENTIRE_positive_characterization root answer).mp trace
    have native := (valid_header_source_reduction_run_ENTIRE_complete_source_trace_iff state result root valid nativeFlow).mp execution
    have evaluated : validHeaderSourceReductionEvaluate state root valid nativeFlow=some (decide (result.alive.length=1)) := by
      simp only [validHeaderSourceReductionEvaluate,native,Option.map_some]
    rw [output]
    exact literal.trans evaluated
  · intro actual
    obtain ⟨result,_,_,execution,_,_,output,_,_⟩ :=
      valid_header_source_reduction_evaluate_ENTIRE_original_T1T2_iff_and_whole_loop state root valid nativeFlow
    have same : answer=decide (result.alive.length=1) := Option.some.inj (actual.symm.trans (literal.trans output))
    exact (valid_header_source_reduction_mask_trace_ENTIRE_positive_characterization root answer).mpr
      ⟨result,execution,same⟩

theorem valid_header_source_reduction_mask_query_ENTIRE_source_evaluator_iff (mask n entry : Nat)
    (domain : ValidHeaderSourceReductionMaskDomain mask n entry) (answer : Bool) :
    ValidHeaderSourceReductionMaskTrace mask n entry answer ↔
      validHeaderSourceReductionMaskQuery mask n entry domain=some answer := by
  by_cases empty : n=0
  · subst n
    rw [valid_header_source_reduction_mask_query_ENTIRE_literal_zero,Option.some.injEq]
    constructor
    · rintro (⟨_,output⟩ | ⟨inside,_⟩)
      · exact output.symm
      · exact False.elim (Nat.not_lt_zero entry inside)
    · intro output
      exact Or.inl ⟨rfl,output.symm⟩
  · let root := validHeaderSourceReductionMaskRoot domain empty
    have flow := valid_header_source_reduction_mask_domain_ENTIRE_original_FLOW domain empty
    exact valid_header_source_reduction_mask_query_ENTIRE_positive_source_evaluator_iff root flow domain answer

/-- Entire actual _mask_reducible helper on its ORIGINAL Flow domain.
Every initializer/native-state premise is derived from literal source writes. -/
theorem valid_header_source_reduction_mask_query_ENTIRE_original_graph_PROGRAM_port {mask n : Nat}
    (root : Fin n) (flow : Flow (validHeaderSourceTarjanEdges mask n) root)
    (domain : ValidHeaderSourceReductionMaskDomain mask n root.val) :
    ∃ answer, validHeaderSourceReductionMaskQuery mask n root.val domain=some answer ∧
      ValidHeaderSourceReductionMaskTrace mask n root.val answer ∧
      (answer=true ↔ HUreducible (validHeaderSourceTarjanEdges mask n) root) ∧
      (answer=true ↔ T1T2Collapse (validHeaderSourceTarjanEdges mask n) root) := by
  let state := validHeaderSourceReductionInitToState (validHeaderSourceReductionInitComplete mask n)
  let valid := valid_header_source_reduction_init_complete_ENTIRE_invariant mask n root
  have models := valid_header_source_reduction_init_complete_ENTIRE_original_FLOW_HU_T1T2 mask n root flow
  obtain ⟨result,_,_,execution,_,_,output,hu,collapse⟩ :=
    valid_header_source_reduction_evaluate_ENTIRE_original_T1T2_iff_and_whole_loop state root valid models.1
  have literal := valid_header_source_reduction_mask_query_ENTIRE_actual_initialized_driver root flow domain
  have originalHU := hu.trans models.2.1
  have originalCollapse := collapse.trans models.2.2
  rw [output,Option.some.injEq] at originalHU originalCollapse
  exact ⟨decide (result.alive.length=1),literal.trans output,
    (valid_header_source_reduction_mask_trace_ENTIRE_positive_characterization root _).mpr ⟨result,execution,rfl⟩,
    originalHU,originalCollapse⟩

theorem valid_header_source_reduction_original_input_ENTIRE_domain (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) (root : Fin n)
    (flow : Flow (validHeaderSourceModeGraphRelation n loops graph) root) :
    ValidHeaderSourceReductionMaskDomain (validHeaderSourceModeGraphMask n loops graph) n root.val := by
  refine Or.inr ⟨root.isLt,?_⟩
  intro x
  exact reach_mono (fun a b edge =>
    (valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations n loops graph a b).mpr edge) (flow x)

/-- BOTH entire original loopless/unrestricted graph populations, physical
entry and every original edge/loop choice feed the complete ACTUAL helper.
The source explicitly removes loops; graph domain and Flow remain original. -/
theorem valid_header_source_reduction_mask_query_ENTIRE_BOTH_original_graph_PROGRAM_port (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) (root : Fin n)
    (flow : Flow (validHeaderSourceModeGraphRelation n loops graph) root) :
    let mask := validHeaderSourceModeGraphMask n loops graph
    let domain := valid_header_source_reduction_original_input_ENTIRE_domain n loops graph root flow
    ∃ answer, validHeaderSourceReductionMaskQuery mask n root.val domain=some answer ∧
      ValidHeaderSourceReductionMaskTrace mask n root.val answer ∧
      (answer=true ↔ HUreducible (validHeaderSourceModeGraphRelation n loops graph) root) ∧
      (answer=true ↔ T1T2Collapse (validHeaderSourceModeGraphRelation n loops graph) root) ∧
      (∀ x y, validHeaderSourceReductionInitBit mask n x y=true ↔
        x≠y ∧ validHeaderSourceModeGraphRelation n loops graph x y) := by
  dsimp only
  let mask := validHeaderSourceModeGraphMask n loops graph
  let domain := valid_header_source_reduction_original_input_ENTIRE_domain n loops graph root flow
  have relation : validHeaderSourceTarjanEdges mask n=validHeaderSourceModeGraphRelation n loops graph := by
    funext a b
    exact propext (valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations n loops graph a b)
  have originalFlow : Flow (validHeaderSourceTarjanEdges mask n) root := by
    rw [relation]
    exact flow
  obtain ⟨answer,query,trace,hu,collapse⟩ :=
    valid_header_source_reduction_mask_query_ENTIRE_original_graph_PROGRAM_port root originalFlow domain
  rw [relation] at hu collapse
  refine ⟨answer,query,trace,hu,collapse,?_⟩
  intro x y
  have bit := valid_header_source_reduction_init_bit_ENTIRE_original_loop_erasure mask n x y
  simpa only [withoutLoops,relation] using bit

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- A representation witness for the input list. It is used only in proofs;
the row-input machine below reads the supplied list directly. -/
noncomputable def validHeaderSourceRowsMask (rows : List Nat) (n : Nat) : Nat :=
  validHeaderSourceModeGraphMask n true (fun a b => (rows.getD a.val 0).testBit b.val=true)

theorem valid_header_source_rows_mask_ENTIRE_physical_bits (rows : List Nat) (n : Nat) (a b : Fin n) :
    ((validHeaderSourceRows (validHeaderSourceRowsMask rows n) n).getD a.val 0).testBit b.val=
      (rows.getD a.val 0).testBit b.val := by
  classical
  have bits := valid_header_source_mode_graph_mask_ENTIRE_original_rows n true
    (fun a b => (rows.getD a.val 0).testBit b.val=true) a b
  apply Bool.eq_iff_iff.mpr
  have equivalence := Iff.of_eq (congrArg (fun value : Bool => value=true) bits)
  simpa only [validHeaderSourceRowsMask,validHeaderSourceModeGraphMatrix,decide_eq_true_eq] using equivalence

theorem valid_header_source_rows_mask_ENTIRE_whole_input (rows : List Nat) (n : Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n) :
    validHeaderSourceRows (validHeaderSourceRowsMask rows n) n=rows := by
  apply List.ext_getElem
  · rw [valid_header_source_rows_ENTIRE_native_length,length]
  · intro i hi hj
    have inside : i<n := by simpa only [valid_header_source_rows_ENTIRE_native_length] using hi
    rw [List.getElem_eq_getD 0,List.getElem_eq_getD 0]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases column : j<n
    · exact valid_header_source_rows_mask_ENTIRE_physical_bits rows n ⟨i,inside⟩ ⟨j,column⟩
    · have outside : ∀ r, r<2^n → r.testBit j=false := by
        intro r bound
        apply Bool.eq_false_iff.mpr
        intro bit
        have power := Nat.ge_two_pow_of_testBit bit
        have order := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt column)
        omega
      rw [outside _ (valid_header_source_rows_ENTIRE_native_row_width _ n i),outside _ (width i)]

def validHeaderSourceTarjanRowsRem (rows : List Nat) (v : Nat) : Nat :=
  validHeaderSourceNonnegativeAndInt (rows.getD v 0) (~~~((1:Int) <<< v))

def validHeaderSourceTarjanRowsDiscover {n : Nat} (rows : List Nat) (state : ValidHeaderSourceTarjanState n)
    (v : Fin n) : ValidHeaderSourceTarjanState n :=
  {state with
    index:=validHeaderSourceTarjanSet state.index v state.counter
    low:=validHeaderSourceTarjanSet state.low v state.counter
    onstk:=validHeaderSourceTarjanSet state.onstk v true
    rem:=validHeaderSourceTarjanSet state.rem v (validHeaderSourceTarjanRowsRem rows v.val)
    counter:=state.counter+1,stk:=v::state.stk,work:=v::state.work}

def validHeaderSourceTarjanRowsWhileStep {n : Nat} (rows : List Nat) (state : ValidHeaderSourceTarjanState n) :
    Option (Bool × ValidHeaderSourceTarjanState n) :=
  match state.work with
  | [] => some (false,state)
  | v::parents =>
      if state.rem v=0 then
        (validHeaderSourceTarjanFinishFrom state v parents).map (fun next => (true,next))
      else
        let w := validHeaderSourceNeighborIndex (state.rem v)
        if inside : w<n then
          let vertex : Fin n := ⟨w,inside⟩
          let consumed := validHeaderSourceTarjanConsume state v
          if consumed.index vertex=0 then some (true,validHeaderSourceTarjanRowsDiscover rows consumed vertex)
          else some (true,validHeaderSourceTarjanBackEdge consumed v vertex)
        else none

def validHeaderSourceTarjanRowsRootStep {n : Nat} (rows : List Nat) (state : ValidHeaderSourceTarjanState n) (v : Fin n) :
    ValidHeaderSourceTarjanState n :=
  if state.index v=0 then validHeaderSourceTarjanRowsDiscover rows state v else state

def validHeaderSourceTarjanRowsMachineStep {n : Nat} (rows : List Nat) (roots : List (Fin n))
    (state : ValidHeaderSourceTarjanState n) : Option (Bool × List (Fin n) × ValidHeaderSourceTarjanState n) :=
  if state.work=[] then
    match roots with
    | [] => some (false,[],state)
    | v::remaining => some (true,remaining,validHeaderSourceTarjanRowsRootStep rows state v)
  else
    (validHeaderSourceTarjanRowsWhileStep rows state).map (fun result => (true,roots,result.2))

/-- Every actual list read, discovery assignment and complete control branch
is identical at EVERY state, not just at a proposed final SCC result. -/
theorem valid_header_source_tarjan_rows_machine_ENTIRE_input_transport {n : Nat}
    (rows : List Nat) (mask : Nat) (input : rows=validHeaderSourceRows mask n)
    (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n) :
    validHeaderSourceTarjanRowsMachineStep rows roots state=validHeaderSourceTarjanMachineStep mask roots state := by
  subst rows
  rfl

theorem valid_header_source_tarjan_rows_machine_ENTIRE_reachable_next {n : Nat} (rows : List Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n)
    {roots remaining : List (Fin n)} {state next : ValidHeaderSourceTarjanState n}
    (reached : ValidHeaderSourceTarjanReachable (validHeaderSourceRowsMask rows n) n roots state)
    (call : validHeaderSourceTarjanRowsMachineStep rows roots state=some (true,remaining,next)) :
    ValidHeaderSourceTarjanReachable (validHeaderSourceRowsMask rows n) n remaining next := by
  have input := (valid_header_source_rows_mask_ENTIRE_whole_input rows n length width).symm
  have actual := (valid_header_source_tarjan_rows_machine_ENTIRE_input_transport rows _ input roots state).symm.trans call
  exact valid_header_source_tarjan_machine_ENTIRE_actual_transition_reachable reached actual

theorem valid_header_source_tarjan_rows_machine_ENTIRE_descent {n : Nat} (rows : List Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n)
    {roots remaining : List (Fin n)} {state next : ValidHeaderSourceTarjanState n}
    (reached : ValidHeaderSourceTarjanReachable (validHeaderSourceRowsMask rows n) n roots state)
    (call : validHeaderSourceTarjanRowsMachineStep rows roots state=some (true,remaining,next)) :
    Prod.Lex (·<·) (Prod.Lex (·<·) (·<·))
      (validHeaderSourceTarjanMeasure remaining next) (validHeaderSourceTarjanMeasure roots state) := by
  have input := (valid_header_source_rows_mask_ENTIRE_whole_input rows n length width).symm
  have actual := (valid_header_source_tarjan_rows_machine_ENTIRE_input_transport rows _ input roots state).symm.trans call
  exact valid_header_source_tarjan_machine_ENTIRE_measure_descent reached actual

/-- The source driver reads its OWN rows argument directly. The packed-mask
witness supplies only already-proved invariant/descent proofs. -/
def validHeaderSourceTarjanRowsRun {n : Nat} (rows : List Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n)
    (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
    (reached : ValidHeaderSourceTarjanReachable (validHeaderSourceRowsMask rows n) n roots state) :
    Option (ValidHeaderSourceTarjanState n) :=
  match call : validHeaderSourceTarjanRowsMachineStep rows roots state with
  | none => none
  | some (false,_,next) => some next
  | some (true,remaining,next) => validHeaderSourceTarjanRowsRun rows length width remaining next
      (valid_header_source_tarjan_rows_machine_ENTIRE_reachable_next rows length width reached call)
termination_by validHeaderSourceTarjanMeasure roots state
decreasing_by exact valid_header_source_tarjan_rows_machine_ENTIRE_descent rows length width reached call

theorem valid_header_source_tarjan_rows_run_ENTIRE_halt_equation {n : Nat} (rows : List Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n)
    (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
    (reached : ValidHeaderSourceTarjanReachable (validHeaderSourceRowsMask rows n) n roots state)
    (remaining : List (Fin n)) (next : ValidHeaderSourceTarjanState n)
    (call : validHeaderSourceTarjanRowsMachineStep rows roots state=some (false,remaining,next)) :
    validHeaderSourceTarjanRowsRun rows length width roots state reached=some next := by
  rw [validHeaderSourceTarjanRowsRun]
  split
  · rename_i missing
    cases missing.symm.trans call
  · rename_i remaining' next' actual
    have same : next'=next := congrArg (fun result : Bool × List (Fin n) × ValidHeaderSourceTarjanState n => result.2.2)
      (Option.some.inj (actual.symm.trans call))
    exact congrArg some same
  · rename_i remaining' next' actual
    have bad : true=false := congrArg Prod.fst (Option.some.inj (actual.symm.trans call))
    cases bad

theorem valid_header_source_tarjan_rows_run_ENTIRE_step_equation {n : Nat} (rows : List Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n)
    (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
    (reached : ValidHeaderSourceTarjanReachable (validHeaderSourceRowsMask rows n) n roots state)
    (remaining : List (Fin n)) (next : ValidHeaderSourceTarjanState n)
    (call : validHeaderSourceTarjanRowsMachineStep rows roots state=some (true,remaining,next)) :
    validHeaderSourceTarjanRowsRun rows length width roots state reached=
      validHeaderSourceTarjanRowsRun rows length width remaining next
        (valid_header_source_tarjan_rows_machine_ENTIRE_reachable_next rows length width reached call) := by
  rw [validHeaderSourceTarjanRowsRun]
  split
  · rename_i missing
    cases missing.symm.trans call
  · rename_i remaining' next' actual
    have bad : false=true := congrArg Prod.fst (Option.some.inj (actual.symm.trans call))
    cases bad
  · rename_i remaining' next' actual
    have coordinates : remaining'=remaining ∧ next'=next := by
      simpa only [Prod.mk.injEq,true_and] using Option.some.inj (actual.symm.trans call)
    rcases coordinates with ⟨rfl,rfl⟩
    rfl

theorem valid_header_source_tarjan_rows_run_ENTIRE_same_native_execution {n : Nat} (rows : List Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n)
    (roots : List (Fin n)) (state : ValidHeaderSourceTarjanState n)
    (reached : ValidHeaderSourceTarjanReachable (validHeaderSourceRowsMask rows n) n roots state) :
    validHeaderSourceTarjanRowsRun rows length width roots state reached=validHeaderSourceTarjanRun roots state reached := by
  have input := (valid_header_source_rows_mask_ENTIRE_whole_input rows n length width).symm
  have equal := valid_header_source_tarjan_rows_machine_ENTIRE_input_transport rows _ input roots state
  obtain ⟨running,remaining,next,call,_,_⟩ := valid_header_source_tarjan_machine_ENTIRE_reached_next_step reached
  have actual := equal.trans call
  cases running with
  | false =>
      exact (valid_header_source_tarjan_rows_run_ENTIRE_halt_equation rows length width roots state reached remaining next actual).trans
        (valid_header_source_tarjan_run_ENTIRE_halt_equation roots state reached remaining next call).symm
  | true =>
      have recur := valid_header_source_tarjan_rows_run_ENTIRE_same_native_execution rows length width remaining next
        (valid_header_source_tarjan_machine_ENTIRE_actual_transition_reachable reached call)
      exact (valid_header_source_tarjan_rows_run_ENTIRE_step_equation rows length width roots state reached remaining next actual).trans
        (recur.trans (valid_header_source_tarjan_run_ENTIRE_step_equation roots state reached remaining next call).symm)
termination_by validHeaderSourceTarjanMeasure roots state
decreasing_by exact valid_header_source_tarjan_machine_ENTIRE_measure_descent reached call

inductive ValidHeaderSourceTarjanRowsTerminatingTrace {n : Nat} (rows : List Nat) :
    List (Fin n) → ValidHeaderSourceTarjanState n → ValidHeaderSourceTarjanState n → Prop
  | halt (state) (idle : state.work=[]) : ValidHeaderSourceTarjanRowsTerminatingTrace rows [] state state
  | step (roots remaining : List (Fin n)) (state next final : ValidHeaderSourceTarjanState n)
      (call : validHeaderSourceTarjanRowsMachineStep rows roots state=some (true,remaining,next))
      (tail : ValidHeaderSourceTarjanRowsTerminatingTrace rows remaining next final) :
      ValidHeaderSourceTarjanRowsTerminatingTrace rows roots state final

theorem valid_header_source_tarjan_rows_trace_ENTIRE_input_transport {n : Nat}
    (rows : List Nat) (mask : Nat) (input : rows=validHeaderSourceRows mask n)
    (roots : List (Fin n)) (state final : ValidHeaderSourceTarjanState n) :
    ValidHeaderSourceTarjanRowsTerminatingTrace rows roots state final ↔
      ValidHeaderSourceTarjanTerminatingTrace mask n roots state final := by
  constructor
  · intro execution
    induction execution with
    | halt state idle => exact .halt state idle
    | step roots remaining state next final call tail ih =>
        exact .step roots remaining state next final
          ((valid_header_source_tarjan_rows_machine_ENTIRE_input_transport rows mask input roots state).symm.trans call) ih
  · intro execution
    induction execution with
    | halt state idle => exact .halt state idle
    | step roots remaining state next final call tail ih =>
        exact .step roots remaining state next final
          ((valid_header_source_tarjan_rows_machine_ENTIRE_input_transport rows mask input roots state).trans call) ih

def validHeaderSourceTarjanRowsQuery (rows : List Nat) (n : Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n) : Option (List Nat) :=
  (validHeaderSourceTarjanRowsRun rows length width (finListing n).elements (validHeaderSourceTarjanInitial n) .initial).map
    (fun state => state.out)

theorem valid_header_source_tarjan_rows_query_ENTIRE_same_native_execution (rows : List Nat) (n : Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n) :
    validHeaderSourceTarjanRowsQuery rows n length width=validHeaderSourceTarjanMaskQuery (validHeaderSourceRowsMask rows n) n := by
  unfold validHeaderSourceTarjanRowsQuery validHeaderSourceTarjanMaskQuery
  rw [valid_header_source_tarjan_rows_run_ENTIRE_same_native_execution]

theorem valid_header_source_tarjan_rows_query_ENTIRE_source_evaluator_iff (rows : List Nat) (n : Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n) (output : List Nat) :
    validHeaderSourceTarjanRowsQuery rows n length width=some output ↔
      ∃ final, ValidHeaderSourceTarjanRowsTerminatingTrace rows (finListing n).elements
        (validHeaderSourceTarjanInitial n) final ∧ output=final.out := by
  rw [valid_header_source_tarjan_rows_query_ENTIRE_same_native_execution]
  have input := (valid_header_source_rows_mask_ENTIRE_whole_input rows n length width).symm
  constructor
  · intro call
    obtain ⟨final,trace,same⟩ := (valid_header_source_tarjan_query_ENTIRE_source_evaluator_iff _ n output).mp call
    exact ⟨final,(valid_header_source_tarjan_rows_trace_ENTIRE_input_transport rows _ input _ _ _).mpr trace,same⟩
  · rintro ⟨final,trace,same⟩
    exact (valid_header_source_tarjan_query_ENTIRE_source_evaluator_iff _ n output).mpr
      ⟨final,(valid_header_source_tarjan_rows_trace_ENTIRE_input_transport rows _ input _ _ _).mp trace,same⟩

def validHeaderSourceRowsEdges (rows : List Nat) (n : Nat) (a b : Fin n) : Prop :=
  (rows.getD a.val 0).testBit b.val=true

theorem valid_header_source_tarjan_rows_edges_ENTIRE_input_transport (rows : List Nat) (n : Nat) :
    validHeaderSourceTarjanEdges (validHeaderSourceRowsMask rows n) n=validHeaderSourceRowsEdges rows n := by
  funext a b
  apply propext
  change ((validHeaderSourceRows (validHeaderSourceRowsMask rows n) n).getD a.val 0).testBit b.val=true ↔
    (rows.getD a.val 0).testBit b.val=true
  rw [valid_header_source_rows_mask_ENTIRE_physical_bits]

/-- Complete actual _mask_sccs(rows,n) input-list port. It reads the supplied
rows at every discovery; the kernel theorem gives its OWN emitted SCCs,
maximality/order/partition and whole terminating source trace at all sizes. -/
theorem valid_header_source_tarjan_rows_query_ENTIRE_original_SCC_PROGRAM_port (rows : List Nat) (n : Nat)
    (length : rows.length=n) (width : ∀ i, rows.getD i 0<2^n) :
    ∃ output, validHeaderSourceTarjanRowsQuery rows n length width=some output ∧ output.Nodup ∧
      (∀ comp, comp∈output → comp≠0 ∧ comp<2^n) ∧
      output.Pairwise (fun c d => ∀ v : Fin n, c.testBit v.val=true → d.testBit v.val=false) ∧
      (∀ v : Fin n, ∃ comp∈output,comp.testBit v.val=true) ∧
      output.Pairwise (fun c d => ∀ a b : Fin n, c.testBit a.val=true → d.testBit b.val=true →
        ¬validHeaderSourceRowsEdges rows n a b) ∧
      (∀ a b : Fin n, SameSCC (validHeaderSourceRowsEdges rows n) a b ↔
        ∃ comp∈output,comp.testBit a.val=true ∧ comp.testBit b.val=true) ∧
      ∃ final, output=final.out ∧ ValidHeaderSourceTarjanRowsTerminatingTrace rows (finListing n).elements
        (validHeaderSourceTarjanInitial n) final ∧ final.work=[] := by
  let mask := validHeaderSourceRowsMask rows n
  obtain ⟨output,query,unique,bounds,disjoint,cover,order,scc⟩ :=
    valid_header_source_tarjan_query_ENTIRE_original_SCC_iff_and_reverse_topological_order mask n
  have relation := valid_header_source_tarjan_rows_edges_ENTIRE_input_transport rows n
  rw [relation] at order scc
  obtain ⟨final,call,execution,reached,idle,_⟩ := valid_header_source_tarjan_query_ENTIRE_native_terminating_trace mask n
  have same : output=final.out := Option.some.inj (query.symm.trans call)
  have input := (valid_header_source_rows_mask_ENTIRE_whole_input rows n length width).symm
  exact ⟨output,(valid_header_source_tarjan_rows_query_ENTIRE_same_native_execution rows n length width).trans query,
    unique,bounds,disjoint,cover,order,scc,final,same,
    (valid_header_source_tarjan_rows_trace_ENTIRE_input_transport rows _ input _ _ _).mpr execution,idle⟩

def validHeaderSourceSEMClear (row index : Nat) : Nat :=
  validHeaderSourceNonnegativeAndInt row (~~~((1:Int) <<< index))

theorem valid_header_source_sem_clear_ENTIRE_signed_bits (row index i : Nat) :
    (validHeaderSourceSEMClear row index).testBit i=(row.testBit i && decide (i≠index)) := by
  have actual : (~~~((1:Int) <<< index))=Int.negSucc (2^index) := by
    change Int.negSucc ((1:Nat) <<< index)=Int.negSucc (2^index)
    simp only [Nat.shiftLeft_eq,Nat.one_mul]
  rw [validHeaderSourceSEMClear,actual,validHeaderSourceNonnegativeAndInt,
    valid_header_source_and_complement_ENTIRE_bits,Nat.testBit_two_pow]
  congr 1
  simp only [decide_not,ne_eq,eq_comm]

theorem valid_header_source_sem_clear_ENTIRE_size (row index : Nat) :
    validHeaderSourceSEMClear row index≤row := by
  apply Nat.le_of_testBit
  intro i bit
  rw [valid_header_source_sem_clear_ENTIRE_signed_bits,Bool.and_eq_true] at bit
  exact bit.1

def validHeaderSourceSEMSimple (mask n : Nat) : List Nat :=
  (List.range n).map (fun v => validHeaderSourceSEMClear ((validHeaderSourceRows mask n).getD v 0) v)

def validHeaderSourceSEMDx (mask n x : Nat) : List Nat :=
  (List.range n).map (fun v => if v≠x then validHeaderSourceSEMClear ((validHeaderSourceSEMSimple mask n).getD v 0) x else 0)

theorem valid_header_source_sem_simple_ENTIRE_literal_row (mask n v : Nat) (inside : v<n) :
    (validHeaderSourceSEMSimple mask n).getD v 0=validHeaderSourceSCCRemRow mask n v := by
  rw [validHeaderSourceSEMSimple,←List.getElem_eq_getD (h:=by simpa only [List.length_map,List.length_range] using inside)]
  simp only [List.getElem_map,List.getElem_range]
  rfl

theorem valid_header_source_sem_simple_ENTIRE_width (mask n v : Nat) :
    (validHeaderSourceSEMSimple mask n).getD v 0<2^n := by
  by_cases inside : v<n
  · rw [valid_header_source_sem_simple_ENTIRE_literal_row mask n v inside]
    exact valid_header_source_scc_rem_ENTIRE_original_row_width mask n v
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (by simp only [validHeaderSourceSEMSimple,List.length_map,List.length_range];omega)]
    simp only [Option.getD_none,Nat.two_pow_pos]

theorem valid_header_source_sem_dx_ENTIRE_length (mask n x : Nat) :
    (validHeaderSourceSEMDx mask n x).length=n := by
  simp only [validHeaderSourceSEMDx,List.length_map,List.length_range]

theorem valid_header_source_sem_dx_ENTIRE_literal_row (mask n x v : Nat) (inside : v<n) :
    (validHeaderSourceSEMDx mask n x).getD v 0=
      if v≠x then validHeaderSourceSEMClear ((validHeaderSourceSEMSimple mask n).getD v 0) x else 0 := by
  rw [validHeaderSourceSEMDx,←List.getElem_eq_getD (h:=by simpa only [List.length_map,List.length_range] using inside)]
  simp only [List.getElem_map,List.getElem_range]

theorem valid_header_source_sem_dx_ENTIRE_width (mask n x v : Nat) :
    (validHeaderSourceSEMDx mask n x).getD v 0<2^n := by
  by_cases inside : v<n
  · rw [valid_header_source_sem_dx_ENTIRE_literal_row mask n x v inside]
    split
    · exact Nat.lt_of_le_of_lt (valid_header_source_sem_clear_ENTIRE_size _ x) (valid_header_source_sem_simple_ENTIRE_width mask n v)
    · exact Nat.two_pow_pos n
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (by rw [valid_header_source_sem_dx_ENTIRE_length];omega)]
    exact Nat.two_pow_pos n

theorem valid_header_source_sem_dx_ENTIRE_original_deleted_edges (mask n : Nat) (x a b : Fin n) :
    validHeaderSourceRowsEdges (validHeaderSourceSEMDx mask n x.val) n a b ↔
      withoutLoops (deleteVertex (validHeaderSourceTarjanEdges mask n) x) a b := by
  change ((validHeaderSourceSEMDx mask n x.val).getD a.val 0).testBit b.val=true ↔ _
  rw [valid_header_source_sem_dx_ENTIRE_literal_row mask n x.val a.val a.isLt]
  by_cases same : a=x
  · subst a
    simp only [ne_eq,not_true_eq_false,ite_false,Nat.zero_testBit,Bool.false_eq_true,
      withoutLoops,deleteVertex,false_and,and_false]
  · have other : a.val≠x.val := fun equal => same (Fin.ext equal)
    rw [ite_eq_left other,valid_header_source_sem_clear_ENTIRE_signed_bits,
      valid_header_source_sem_simple_ENTIRE_literal_row mask n a.val a.isLt,
      valid_header_source_scc_rem_ENTIRE_literal_bits]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    change ((validHeaderSourceMaskMatrix n mask a b=true ∧ b.val≠a.val) ∧ b.val≠x.val) ↔
      a≠b ∧ a≠x ∧ b≠x ∧ validHeaderSourceMaskMatrix n mask a b=true
    constructor
    · rintro ⟨⟨edge,nonself⟩,notX⟩
      exact ⟨fun equal => nonself (congrArg Fin.val equal).symm,same,fun equal => notX (congrArg Fin.val equal),edge⟩
    · rintro ⟨nonself,_,notX,edge⟩
      exact ⟨⟨edge,fun equal => nonself (Fin.ext equal.symm)⟩,fun equal => notX (Fin.ext equal)⟩

theorem valid_header_source_sem_dx_ENTIRE_original_deleted_SCC (mask n : Nat) (x a b : Fin n) :
    SameSCC (validHeaderSourceRowsEdges (validHeaderSourceSEMDx mask n x.val) n) a b ↔
      SameSCC (deleteVertex (validHeaderSourceTarjanEdges mask n) x) a b := by
  have relation : validHeaderSourceRowsEdges (validHeaderSourceSEMDx mask n x.val) n=
      withoutLoops (deleteVertex (validHeaderSourceTarjanEdges mask n) x) := by
    funext u v
    exact propext (valid_header_source_sem_dx_ENTIRE_original_deleted_edges mask n x u v)
  simp only [relation,SameSCC,reach_withoutLoops]

theorem valid_header_source_sem_skip_ENTIRE_literal_bit (comp x : Nat) :
    ((comp >>> x) &&& 1=0) ↔ comp.testBit x=false := by
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (comp/2^x) with zero | one <;> simp [*]

def validHeaderSourceSEMKept (output : List Nat) (x : Nat) : List Nat :=
  output.filter (fun comp => decide (((comp >>> x) &&& 1)=0))

theorem valid_header_source_sem_kept_ENTIRE_literal_membership (output : List Nat) (x comp : Nat) :
    comp∈validHeaderSourceSEMKept output x ↔ comp∈output ∧ comp.testBit x=false := by
  simp only [validHeaderSourceSEMKept,List.mem_filter,decide_eq_true_eq,
    valid_header_source_sem_skip_ENTIRE_literal_bit]

theorem valid_header_source_tarjan_output_ENTIRE_common_vertex_same_mask {n : Nat} (output : List Nat)
    (disjoint : output.Pairwise (fun c d => ∀ v : Fin n, c.testBit v.val=true → d.testBit v.val=false))
    (c d : Nat) (cIn : c∈output) (dIn : d∈output) (v : Fin n)
    (cBit : c.testBit v.val=true) (dBit : d.testBit v.val=true) : c=d := by
  induction output with
  | nil => exact False.elim (List.not_mem_nil cIn)
  | cons head rest ih =>
      rcases List.mem_cons.mp cIn with first | later
      · subst c
        rcases List.mem_cons.mp dIn with first | later
        · exact first.symm
        · have absent := (List.pairwise_cons.mp disjoint).1 d later v cBit
          rw [absent] at dBit
          exact False.elim (Bool.false_ne_true dBit)
      · rcases List.mem_cons.mp dIn with first | tail
        · subst d
          have absent := (List.pairwise_cons.mp disjoint).1 c later v dBit
          rw [absent] at cBit
          exact False.elim (Bool.false_ne_true cBit)
        · exact ih (List.pairwise_cons.mp disjoint).2 later tail

theorem valid_header_source_sem_skip_ENTIRE_literal_truth (comp x : Nat) :
    ((comp >>> x) &&& 1≠0) ↔ comp.testBit x=true := by
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have bound := Nat.mod_lt (comp/2^x) (by omega : 0<2)
  omega

def validHeaderSourceSEMDeletedQuery (mask n x : Nat) : Option (List Nat) :=
  validHeaderSourceTarjanRowsQuery (validHeaderSourceSEMDx mask n x) n
    (valid_header_source_sem_dx_ENTIRE_length mask n x) (valid_header_source_sem_dx_ENTIRE_width mask n x)

def validHeaderSourceSEMDeletedKeptQuery (mask n x : Nat) : Option (List Nat) :=
  (validHeaderSourceSEMDeletedQuery mask n x).map (fun output => validHeaderSourceSEMKept output x)

/-- The actual deletion-row SCC call and literal skip test recover EVERY
original deleted SCC, exactly once in source order. No semantic SCC list
or component/grammar premise supplies the output. -/
theorem valid_header_source_sem_deleted_query_ENTIRE_actual_original_SCCs (mask n : Nat) (x : Fin n) :
    ∃ output, validHeaderSourceSEMDeletedQuery mask n x.val=some output ∧
      validHeaderSourceSEMDeletedKeptQuery mask n x.val=some (validHeaderSourceSEMKept output x.val) ∧
      output.Nodup ∧ (∀ c, c∈output → c≠0 ∧ c<2^n) ∧
      output.Pairwise (fun c d => ∀ v : Fin n, c.testBit v.val=true → d.testBit v.val=false) ∧
      output.Pairwise (fun c d => ∀ a b : Fin n, c.testBit a.val=true → d.testBit b.val=true →
        ¬validHeaderSourceRowsEdges (validHeaderSourceSEMDx mask n x.val) n a b) ∧
      2^x.val∈output ∧
      (∀ c, c∈output → (((c >>> x.val) &&& 1≠0) ↔ c=2^x.val)) ∧
      (validHeaderSourceSEMKept output x.val).Nodup ∧
      (∀ c, c∈validHeaderSourceSEMKept output x.val →
        ∃ t : Fin n, t≠x ∧ c.testBit t.val=true ∧
          ∀ v : Fin n, c.testBit v.val=true ↔ DeletedSCC (validHeaderSourceTarjanEdges mask n) x t v) ∧
      (∀ t : Fin n, t≠x → ∃ c∈validHeaderSourceSEMKept output x.val,
        ∀ v : Fin n, c.testBit v.val=true ↔ DeletedSCC (validHeaderSourceTarjanEdges mask n) x t v) ∧
      ∃ final, output=final.out ∧ ValidHeaderSourceTarjanRowsTerminatingTrace
        (validHeaderSourceSEMDx mask n x.val) (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧
        final.work=[] := by
  let rows := validHeaderSourceSEMDx mask n x.val
  obtain ⟨output,query,unique,bounds,disjoint,cover,order,nativeSCC,execution⟩ :=
    valid_header_source_tarjan_rows_query_ENTIRE_original_SCC_PROGRAM_port rows n
      (valid_header_source_sem_dx_ENTIRE_length mask n x.val) (valid_header_source_sem_dx_ENTIRE_width mask n x.val)
  have scc : ∀ a b : Fin n, SameSCC (deleteVertex (validHeaderSourceTarjanEdges mask n) x) a b ↔
      ∃ c∈output,c.testBit a.val=true ∧ c.testBit b.val=true := by
    intro a b
    exact (valid_header_source_sem_dx_ENTIRE_original_deleted_SCC mask n x a b).symm.trans (nativeSCC a b)
  have classOf : ∀ c, c∈output → ∀ t : Fin n, c.testBit t.val=true →
      ∀ v : Fin n, c.testBit v.val=true ↔ SameSCC (deleteVertex (validHeaderSourceTarjanEdges mask n) x) t v := by
    intro c member t tBit v
    constructor
    · intro vBit
      exact (scc t v).mpr ⟨c,member,tBit,vBit⟩
    · intro connected
      obtain ⟨d,dIn,tOther,vBit⟩ := (scc t v).mp connected
      have same := valid_header_source_tarjan_output_ENTIRE_common_vertex_same_mask output disjoint c d member dIn t tBit tOther
      rw [same]
      exact vBit
  have source : Source (deleteVertex (validHeaderSourceTarjanEdges mask n) x) x := fun _ edge => edge.2.1 rfl
  have skipped : ∀ c, c∈output → (c.testBit x.val=true ↔ c=2^x.val) := by
    intro c member
    constructor
    · intro xBit
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases inside : i<n
      · apply Bool.eq_iff_iff.mpr
        rw [Nat.testBit_two_pow,decide_eq_true_eq]
        constructor
        · intro bit
          have same := source_scc_singleton source ((classOf c member x xBit ⟨i,inside⟩).mp bit)
          exact (congrArg Fin.val same).symm
        · intro same
          rw [←same]
          exact xBit
      · have different : x.val≠i := by have small := x.isLt; omega
        rw [Nat.testBit_two_pow,decide_eq_false different]
        apply Bool.eq_false_iff.mpr
        intro bit
        have high := Nat.ge_two_pow_of_testBit bit
        have powers := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt inside)
        have low := (bounds c member).2
        omega
    · intro same
      rw [same,Nat.testBit_two_pow]
      exact decide_eq_true rfl
  have rootIn : 2^x.val∈output := by
    obtain ⟨c,member,bit⟩ := cover x
    exact ((skipped c member).mp bit) ▸ member
  have keptClass : ∀ c, c∈validHeaderSourceSEMKept output x.val →
      ∀ t : Fin n, c.testBit t.val=true →
      ∀ v : Fin n, c.testBit v.val=true ↔ DeletedSCC (validHeaderSourceTarjanEdges mask n) x t v := by
    intro c kept t tBit v
    obtain ⟨member,xAbsent⟩ := (valid_header_source_sem_kept_ENTIRE_literal_membership output x.val c).mp kept
    constructor
    · intro bit
      refine ⟨?_,(classOf c member t tBit v).mp bit⟩
      intro same
      subst v
      rw [xAbsent] at bit
      exact Bool.false_ne_true bit
    · intro connected
      exact (classOf c member t tBit v).mpr connected.2
  have actualQuery : validHeaderSourceSEMDeletedQuery mask n x.val=some output := query
  refine ⟨output,actualQuery,?_,unique,bounds,disjoint,order,rootIn,?_,unique.filter _,?_,?_,execution⟩
  · simp only [validHeaderSourceSEMDeletedKeptQuery,actualQuery,Option.map_some]
  · intro c member
    exact (valid_header_source_sem_skip_ENTIRE_literal_truth c x.val).trans (skipped c member)
  · intro c kept
    have member := ((valid_header_source_sem_kept_ENTIRE_literal_membership output x.val c).mp kept).1
    have xAbsent := ((valid_header_source_sem_kept_ENTIRE_literal_membership output x.val c).mp kept).2
    obtain ⟨t,bit⟩ := valid_header_source_tarjan_mask_ENTIRE_nonempty_physical_support (bounds c member).1 (bounds c member).2
    refine ⟨t,?_,bit,keptClass c kept t bit⟩
    intro same
    subst t
    rw [xAbsent] at bit
    exact Bool.false_ne_true bit
  · intro t notX
    obtain ⟨c,member,bit⟩ := cover t
    have absent : c.testBit x.val=false := by
      apply Bool.eq_false_iff.mpr
      intro xBit
      exact notX (source_scc_singleton source ((classOf c member x xBit t).mp bit))
    have kept := (valid_header_source_sem_kept_ENTIRE_literal_membership output x.val c).mpr ⟨member,absent⟩
    exact ⟨c,kept,keptClass c kept t bit⟩

theorem valid_header_source_sem_deleted_query_ENTIRE_BOTH_original_graph_stocks (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) (x : Fin n) :
    let mask := validHeaderSourceModeGraphMask n loops graph
    ∃ output, validHeaderSourceSEMDeletedQuery mask n x.val=some output ∧
      validHeaderSourceSEMDeletedKeptQuery mask n x.val=some (validHeaderSourceSEMKept output x.val) ∧
      output.Nodup ∧ (∀ c, c∈output → c≠0 ∧ c<2^n) ∧
      output.Pairwise (fun c d => ∀ v : Fin n, c.testBit v.val=true → d.testBit v.val=false) ∧
      output.Pairwise (fun c d => ∀ a b : Fin n, c.testBit a.val=true → d.testBit b.val=true →
        ¬validHeaderSourceRowsEdges (validHeaderSourceSEMDx mask n x.val) n a b) ∧
      2^x.val∈output ∧
      (∀ c, c∈output → (((c >>> x.val) &&& 1≠0) ↔ c=2^x.val)) ∧
      (validHeaderSourceSEMKept output x.val).Nodup ∧
      (∀ c, c∈validHeaderSourceSEMKept output x.val →
        ∃ t : Fin n, t≠x ∧ c.testBit t.val=true ∧
          ∀ v : Fin n, c.testBit v.val=true ↔ DeletedSCC (validHeaderSourceModeGraphRelation n loops graph) x t v) ∧
      (∀ t : Fin n, t≠x → ∃ c∈validHeaderSourceSEMKept output x.val,
        ∀ v : Fin n, c.testBit v.val=true ↔ DeletedSCC (validHeaderSourceModeGraphRelation n loops graph) x t v) ∧
      ∃ final, output=final.out ∧ ValidHeaderSourceTarjanRowsTerminatingTrace
        (validHeaderSourceSEMDx mask n x.val) (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧
        final.work=[] := by
  dsimp only
  let mask := validHeaderSourceModeGraphMask n loops graph
  obtain ⟨output,query,keptQuery,unique,bounds,disjoint,order,rootIn,skipped,keptUnique,classes,complete,execution⟩ :=
    valid_header_source_sem_deleted_query_ENTIRE_actual_original_SCCs mask n x
  have relation : validHeaderSourceTarjanEdges mask n=validHeaderSourceModeGraphRelation n loops graph := by
    funext a b
    exact propext (valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations n loops graph a b)
  rw [relation] at classes complete
  exact ⟨output,query,keptQuery,unique,bounds,disjoint,order,rootIn,skipped,keptUnique,classes,complete,execution⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

def validHeaderSourceSEMEntryStep (mask n comp ent u : Nat) : Nat :=
  if ((comp >>> u) &&& 1)=0 then ent ||| ((validHeaderSourceSEMSimple mask n).getD u 0 &&& comp) else ent

def validHeaderSourceSEMEntryFrom (mask n comp : Nat) (vertices : List Nat) (ent : Nat) : Nat :=
  vertices.foldl (validHeaderSourceSEMEntryStep mask n comp) ent

def validHeaderSourceSEMEntry (mask n comp : Nat) : Nat :=
  validHeaderSourceSEMEntryFrom mask n comp (List.range n) 0

theorem valid_header_source_sem_entry_step_ENTIRE_literal_bits (mask n comp ent u i : Nat) :
    (validHeaderSourceSEMEntryStep mask n comp ent u).testBit i=
      (ent.testBit i || (!comp.testBit u && ((validHeaderSourceSEMSimple mask n).getD u 0).testBit i) && comp.testBit i) := by
  by_cases outside : ((comp >>> u) &&& 1)=0
  · have bit := (valid_header_source_sem_skip_ENTIRE_literal_bit comp u).mp outside
    rw [validHeaderSourceSEMEntryStep,ite_eq_left outside]
    simp only [bit,Bool.not_false,Bool.true_and,Nat.testBit_or,Nat.testBit_and]
  · have bit : comp.testBit u=true := (valid_header_source_sem_skip_ENTIRE_literal_truth comp u).mp outside
    rw [validHeaderSourceSEMEntryStep,ite_eq_right outside]
    simp only [bit,Bool.not_true,Bool.false_and,Bool.or_false]

theorem valid_header_source_sem_entry_from_ENTIRE_all_prefix_bits (mask n comp : Nat) (vertices : List Nat) (ent i : Nat) :
    (validHeaderSourceSEMEntryFrom mask n comp vertices ent).testBit i=
      (ent.testBit i || (comp.testBit i && vertices.any
        (fun u => !comp.testBit u && ((validHeaderSourceSEMSimple mask n).getD u 0).testBit i))) := by
  induction vertices generalizing ent with
  | nil => simp [validHeaderSourceSEMEntryFrom]
  | cons u rest ih =>
      change (validHeaderSourceSEMEntryFrom mask n comp rest (validHeaderSourceSEMEntryStep mask n comp ent u)).testBit i=_
      rw [ih,valid_header_source_sem_entry_step_ENTIRE_literal_bits,List.any_cons]
      cases a : ent.testBit i <;> cases b : comp.testBit i <;> cases c : comp.testBit u <;>
        cases d : ((validHeaderSourceSEMSimple mask n).getD u 0).testBit i <;>
        cases e : rest.any (fun v => !comp.testBit v && ((validHeaderSourceSEMSimple mask n).getD v 0).testBit i) <;>
        simp_all

theorem valid_header_source_sem_entry_ENTIRE_original_targets (mask n comp : Nat) (v : Fin n) :
    (validHeaderSourceSEMEntry mask n comp).testBit v.val=true ↔
      comp.testBit v.val=true ∧ ∃ u : Fin n, comp.testBit u.val=false ∧ validHeaderSourceTarjanEdges mask n u v := by
  rw [validHeaderSourceSEMEntry,valid_header_source_sem_entry_from_ENTIRE_all_prefix_bits]
  simp only [Nat.zero_testBit,Bool.false_or,Bool.and_eq_true,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨vBit,u,bound,outsideNeg,edge⟩
    have outside : comp.testBit u=false := by cases bit : comp.testBit u <;> simp_all
    rw [valid_header_source_sem_simple_ENTIRE_literal_row mask n u bound,
      valid_header_source_scc_rem_ENTIRE_literal_bits,Bool.and_eq_true] at edge
    exact ⟨vBit,⟨u,bound⟩,outside,edge.1⟩
  · rintro ⟨vBit,u,outside,edge⟩
    refine ⟨vBit,u.val,u.isLt,by rw [outside];rfl,?_⟩
    rw [valid_header_source_sem_simple_ENTIRE_literal_row mask n u.val u.isLt,
      valid_header_source_scc_rem_ENTIRE_literal_bits,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨edge,?_⟩
    intro same
    rw [same,outside] at vBit
    exact Bool.false_ne_true vBit

theorem valid_header_source_sem_entry_ENTIRE_size (mask n comp : Nat) :
    validHeaderSourceSEMEntry mask n comp≤comp := by
  apply Nat.le_of_testBit
  intro i bit
  rw [validHeaderSourceSEMEntry,valid_header_source_sem_entry_from_ENTIRE_all_prefix_bits] at bit
  simp only [Nat.zero_testBit,Bool.false_or,Bool.and_eq_true] at bit
  exact bit.1

/-- Literal nonnegative Python bin representation: prefix 0b and the
ENTIRE ordinary base-two digit word, including bin(0)=0b0. -/
def validHeaderSourceSEMBinary (ent : Nat) : List Char := ['0','b']++Nat.toDigits 2 ent

/-- count("1") on a one-character substring is its character occurrence count. -/
def validHeaderSourceSEMBinaryOnes (ent : Nat) : Nat := (validHeaderSourceSEMBinary ent).count '1'

theorem valid_header_source_sem_binary_ENTIRE_count (ent : Nat) :
    validHeaderSourceSEMBinaryOnes ent=(Nat.toDigits 2 ent).count '1' := by
  simp [validHeaderSourceSEMBinaryOnes,validHeaderSourceSEMBinary]

theorem valid_header_source_sem_binary_ENTIRE_zero : validHeaderSourceSEMBinary 0=['0','b','0'] := by
  rw [validHeaderSourceSEMBinary,Nat.toDigits_zero]
  rfl

theorem valid_header_source_sem_binary_ones_ENTIRE_zero : validHeaderSourceSEMBinaryOnes 0=0 := by
  rw [validHeaderSourceSEMBinaryOnes,valid_header_source_sem_binary_ENTIRE_zero]
  rfl

theorem valid_header_source_sem_binary_ones_ENTIRE_division (ent : Nat) :
    validHeaderSourceSEMBinaryOnes ent=validHeaderSourceSEMBinaryOnes (ent/2)+ent%2 := by
  by_cases small : ent<2
  · have boundary : ent=0 ∨ ent=1 := by omega
    rcases boundary with empty | one
    · subst ent
      rfl
    · subst ent
      rfl
  · rw [valid_header_source_sem_binary_ENTIRE_count,
      Nat.toDigits_of_base_le (by omega : 1<2) (Nat.le_of_not_gt small),List.count_append,
      ←valid_header_source_sem_binary_ENTIRE_count]
    rcases Nat.mod_two_eq_zero_or_one ent with even | odd
    · rw [even]
      rfl
    · rw [odd]
      rfl

theorem valid_header_source_sem_binary_ones_ENTIRE_zero_iff (ent : Nat) :
    validHeaderSourceSEMBinaryOnes ent=0 ↔ ent=0 := by
  induction ent using Nat.strongRecOn with
  | ind ent ih =>
      by_cases zero : ent=0
      · subst ent
        simp only [valid_header_source_sem_binary_ones_ENTIRE_zero]
      · have descent : ent/2<ent := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by omega)
        constructor
        · intro count
          have equation := valid_header_source_sem_binary_ones_ENTIRE_division ent
          have parent : validHeaderSourceSEMBinaryOnes (ent/2)=0 := by omega
          have quotient := (ih (ent/2) descent).mp parent
          have remainder : ent%2=0 := by omega
          omega
        · exact fun empty => False.elim (zero empty)

theorem valid_header_source_sem_binary_ones_ENTIRE_power (i : Nat) :
    validHeaderSourceSEMBinaryOnes (2^i)=1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [valid_header_source_sem_binary_ones_ENTIRE_division,Nat.pow_succ]
      have quotient : (2^i*2)/2=2^i := by omega
      have remainder : (2^i*2)%2=0 := by omega
      rw [quotient,remainder,ih]

theorem valid_header_source_sem_binary_ones_ENTIRE_at_most_one (ent : Nat) :
    validHeaderSourceSEMBinaryOnes ent≤1 ↔ ent=0 ∨ ∃ i, ent=2^i := by
  constructor
  · intro count
    induction ent using Nat.strongRecOn with
    | ind ent ih =>
        by_cases zero : ent=0
        · exact Or.inl zero
        · have descent : ent/2<ent := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by omega)
          have equation := valid_header_source_sem_binary_ones_ENTIRE_division ent
          have parent : validHeaderSourceSEMBinaryOnes (ent/2)≤1 := by omega
          rcases ih (ent/2) descent parent with empty | ⟨i,power⟩
          · right
            refine ⟨0,?_⟩
            have remainder := Nat.mod_lt ent (by omega : 0<2)
            have positive := Nat.pos_of_ne_zero zero
            change ent=1
            omega
          · have parentCount : validHeaderSourceSEMBinaryOnes (ent/2)=1 := by
              rw [power]
              exact valid_header_source_sem_binary_ones_ENTIRE_power i
            have remainder : ent%2=0 := by omega
            right
            refine ⟨i+1,?_⟩
            rw [Nat.pow_succ]
            have reconstruction : ent=ent/2*2 := by omega
            rw [reconstruction,power]
  · rintro (empty | ⟨i,power⟩)
    · rw [empty,valid_header_source_sem_binary_ones_ENTIRE_zero]
      omega
    · rw [power,valid_header_source_sem_binary_ones_ENTIRE_power]
      exact Nat.le_refl _

theorem valid_header_source_sem_binary_ones_ENTIRE_bit_threshold (ent : Nat) :
    validHeaderSourceSEMBinaryOnes ent≤1 ↔
      ∀ i j, ent.testBit i=true → ent.testBit j=true → i=j := by
  rw [valid_header_source_sem_binary_ones_ENTIRE_at_most_one]
  constructor
  · rintro (empty | ⟨k,power⟩) i j iBit jBit
    · rw [empty,Nat.zero_testBit] at iBit
      exact False.elim (Bool.false_ne_true iBit)
    · rw [power,Nat.testBit_two_pow,decide_eq_true_eq] at iBit jBit
      exact iBit.symm.trans jBit
  · intro unique
    by_cases empty : ent=0
    · exact Or.inl empty
    · obtain ⟨k,chosen⟩ := Nat.exists_testBit_of_ne_zero empty
      refine Or.inr ⟨k,?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      exact ⟨fun bit => unique k i chosen bit,fun same => same ▸ chosen⟩

def ValidHeaderSourceSEMSingleTarget (mask n comp : Nat) : Prop :=
  ∀ u v p q : Fin n, comp.testBit u.val=false → comp.testBit v.val=true →
    comp.testBit p.val=false → comp.testBit q.val=true →
    validHeaderSourceTarjanEdges mask n u v → validHeaderSourceTarjanEdges mask n p q → v=q

theorem valid_header_source_sem_entry_binary_ENTIRE_original_target_condition (mask n comp : Nat)
    (width : comp<2^n) :
    validHeaderSourceSEMBinaryOnes (validHeaderSourceSEMEntry mask n comp)≤1 ↔
      ValidHeaderSourceSEMSingleTarget mask n comp := by
  rw [valid_header_source_sem_binary_ones_ENTIRE_bit_threshold]
  constructor
  · intro unique u v p q uOut vIn pOut qIn first second
    exact Fin.ext (unique v.val q.val
      ((valid_header_source_sem_entry_ENTIRE_original_targets mask n comp v).mpr ⟨vIn,u,uOut,first⟩)
      ((valid_header_source_sem_entry_ENTIRE_original_targets mask n comp q).mpr ⟨qIn,p,pOut,second⟩))
  · intro unique i j iBit jBit
    have bound : ∀ k, (validHeaderSourceSEMEntry mask n comp).testBit k=true → k<n := by
      intro k bit
      by_cases inside : k<n
      · exact inside
      · have high := Nat.ge_two_pow_of_testBit bit
        have low := Nat.lt_of_le_of_lt (valid_header_source_sem_entry_ENTIRE_size mask n comp) width
        have powers := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt inside)
        omega
    let a : Fin n := ⟨i,bound i iBit⟩
    let b : Fin n := ⟨j,bound j jBit⟩
    obtain ⟨aIn,u,uOut,first⟩ := (valid_header_source_sem_entry_ENTIRE_original_targets mask n comp a).mp iBit
    obtain ⟨bIn,p,pOut,second⟩ := (valid_header_source_sem_entry_ENTIRE_original_targets mask n comp b).mp jBit
    exact congrArg Fin.val (unique u a p b uOut aIn pOut bIn first second)

def ValidHeaderSourceSEMClassCondition {V : Type} (E : V → V → Prop) (x t : V) : Prop :=
  ∀ u v p q, ¬DeletedSCC E x t u → DeletedSCC E x t v →
    ¬DeletedSCC E x t p → DeletedSCC E x t q → E u v → E p q → v=q

theorem valid_header_source_sem_entry_binary_ENTIRE_original_class_condition (mask n comp : Nat)
    (x t : Fin n) (width : comp<2^n)
    (classBits : ∀ v : Fin n, comp.testBit v.val=true ↔ DeletedSCC (validHeaderSourceTarjanEdges mask n) x t v) :
    validHeaderSourceSEMBinaryOnes (validHeaderSourceSEMEntry mask n comp)≤1 ↔
      ValidHeaderSourceSEMClassCondition (validHeaderSourceTarjanEdges mask n) x t := by
  have absent : ∀ v : Fin n, comp.testBit v.val=false ↔ ¬DeletedSCC (validHeaderSourceTarjanEdges mask n) x t v := by
    intro v
    constructor
    · intro missing present
      have bit := (classBits v).mpr present
      rw [missing] at bit
      exact Bool.false_ne_true bit
    · intro missing
      apply Bool.eq_false_iff.mpr
      exact fun bit => missing ((classBits v).mp bit)
  rw [valid_header_source_sem_entry_binary_ENTIRE_original_target_condition mask n comp width]
  constructor
  · intro unique u v p q uOut vIn pOut qIn first second
    exact unique u v p q ((absent u).mpr uOut) ((classBits v).mpr vIn)
      ((absent p).mpr pOut) ((classBits q).mpr qIn) first second
  · intro unique u v p q uOut vIn pOut qIn first second
    exact unique u v p q ((absent u).mp uOut) ((classBits v).mp vIn)
      ((absent p).mp pOut) ((classBits q).mp qIn) first second

def validHeaderSourceSEMComponents (mask n x : Nat) : List Nat → Bool
  | [] => true
  | comp::rest =>
      if ((comp >>> x) &&& 1)≠0 then validHeaderSourceSEMComponents mask n x rest
      else if 1<validHeaderSourceSEMBinaryOnes (validHeaderSourceSEMEntry mask n comp) then false
      else validHeaderSourceSEMComponents mask n x rest

theorem valid_header_source_sem_components_ENTIRE_actual_acceptance (mask n x : Nat) (output : List Nat) :
    validHeaderSourceSEMComponents mask n x output=true ↔
      ∀ comp, comp∈output → ((comp >>> x) &&& 1)=0 →
        validHeaderSourceSEMBinaryOnes (validHeaderSourceSEMEntry mask n comp)≤1 := by
  induction output with
  | nil => simp [validHeaderSourceSEMComponents]
  | cons comp rest ih =>
      by_cases skip : ((comp >>> x) &&& 1)≠0
      · rw [validHeaderSourceSEMComponents,ite_eq_left skip,ih]
        constructor
        · intro accepted c member zero
          rcases List.mem_cons.mp member with same | tail
          · exact False.elim (skip (same ▸ zero))
          · exact accepted c tail zero
        · intro accepted c member zero
          exact accepted c (List.mem_cons_of_mem comp member) zero
      · have zero : ((comp >>> x) &&& 1)=0 := by omega
        rw [validHeaderSourceSEMComponents,ite_eq_right skip]
        by_cases bad : 1<validHeaderSourceSEMBinaryOnes (validHeaderSourceSEMEntry mask n comp)
        · rw [ite_eq_left bad]
          constructor
          · intro impossible
            exact False.elim (Bool.false_ne_true impossible)
          · intro accepted
            exact False.elim (Nat.not_le_of_gt bad (accepted comp List.mem_cons_self zero))
        · rw [ite_eq_right bad,ih]
          constructor
          · intro accepted c member missing
            rcases List.mem_cons.mp member with same | tail
            · subst c
              omega
            · exact accepted c tail missing
          · intro accepted c member missing
            exact accepted c (List.mem_cons_of_mem comp member) missing

def validHeaderSourceSEMVertexCheck (mask n x : Nat) : Option Bool :=
  (validHeaderSourceSEMDeletedQuery mask n x).map (validHeaderSourceSEMComponents mask n x)

theorem valid_header_source_sem_vertex_ENTIRE_original_sem_clause (mask n : Nat) (x : Fin n) :
    ∃ output, validHeaderSourceSEMDeletedQuery mask n x.val=some output ∧
      validHeaderSourceSEMVertexCheck mask n x.val=some (validHeaderSourceSEMComponents mask n x.val output) ∧
      (validHeaderSourceSEMComponents mask n x.val output=true ↔
        ∀ t : Fin n, t≠x → ValidHeaderSourceSEMClassCondition (validHeaderSourceTarjanEdges mask n) x t) := by
  obtain ⟨output,query,_,_,bounds,_,_,_,_,_,classes,complete,_⟩ :=
    valid_header_source_sem_deleted_query_ENTIRE_actual_original_SCCs mask n x
  refine ⟨output,query,?_,?_⟩
  · simp only [validHeaderSourceSEMVertexCheck,query,Option.map_some]
  · rw [valid_header_source_sem_components_ENTIRE_actual_acceptance]
    constructor
    · intro accepted t notX
      obtain ⟨comp,kept,classBits⟩ := complete t notX
      have member := ((valid_header_source_sem_kept_ENTIRE_literal_membership output x.val comp).mp kept).1
      have outside := ((valid_header_source_sem_kept_ENTIRE_literal_membership output x.val comp).mp kept).2
      have zero := (valid_header_source_sem_skip_ENTIRE_literal_bit comp x.val).mpr outside
      exact (valid_header_source_sem_entry_binary_ENTIRE_original_class_condition mask n comp x t
        (bounds comp member).2 classBits).mp (accepted comp member zero)
    · intro accepted comp member zero
      have outside := (valid_header_source_sem_skip_ENTIRE_literal_bit comp x.val).mp zero
      have kept := (valid_header_source_sem_kept_ENTIRE_literal_membership output x.val comp).mpr ⟨member,outside⟩
      obtain ⟨t,notX,_,classBits⟩ := classes comp kept
      exact (valid_header_source_sem_entry_binary_ENTIRE_original_class_condition mask n comp x t
        (bounds comp member).2 classBits).mpr (accepted t notX)

def validHeaderSourceSEMFrom (mask n : Nat) : List Nat → Option Bool
  | [] => some true
  | x::rest =>
      match validHeaderSourceSEMVertexCheck mask n x with
      | none => none
      | some false => some false
      | some true => validHeaderSourceSEMFrom mask n rest

def validHeaderSourceSEMQuery (mask n : Nat) : Option Bool := validHeaderSourceSEMFrom mask n (List.range n)

theorem valid_header_source_sem_from_ENTIRE_actual_all_vertex_loops (mask n : Nat) (vertices : List Nat)
    (inside : ∀ x, x∈vertices → x<n) :
    ∃ answer, validHeaderSourceSEMFrom mask n vertices=some answer ∧
      (answer=true ↔ ∀ x : Fin n, x.val∈vertices → ∀ t : Fin n, t≠x →
        ValidHeaderSourceSEMClassCondition (validHeaderSourceTarjanEdges mask n) x t) := by
  induction vertices with
  | nil =>
      refine ⟨true,rfl,?_⟩
      simp
  | cons x rest ih =>
      let root : Fin n := ⟨x,inside x List.mem_cons_self⟩
      obtain ⟨output,_,call,clause⟩ := valid_header_source_sem_vertex_ENTIRE_original_sem_clause mask n root
      obtain ⟨answer,native,accepted⟩ := ih (fun v member => inside v (List.mem_cons_of_mem x member))
      cases current : validHeaderSourceSEMComponents mask n root.val output with
      | false =>
          rw [current] at call clause
          have actual : validHeaderSourceSEMVertexCheck mask n x=some false := call
          refine ⟨false,?_,?_⟩
          · simp only [validHeaderSourceSEMFrom,actual]
          · constructor
            · intro bad
              exact False.elim (Bool.false_ne_true bad)
            · intro all
              exact False.elim (Bool.false_ne_true (clause.mpr (all root List.mem_cons_self)))
      | true =>
          rw [current] at call clause
          have actual : validHeaderSourceSEMVertexCheck mask n x=some true := call
          have head := clause.mp rfl
          refine ⟨answer,?_,?_⟩
          · simp only [validHeaderSourceSEMFrom,actual]
            exact native
          · constructor
            · intro yes v member t different
              rcases List.mem_cons.mp member with same | tail
              · have roots : v=root := Fin.ext same
                subst v
                exact head t different
              · exact (accepted.mp yes) v tail t different
            · intro all
              exact accepted.mpr (fun v member => all v (List.mem_cons_of_mem x member))

theorem valid_header_source_sem_query_ENTIRE_original_SingleEntryAfterDeletion (mask n : Nat) :
    ∃ answer, validHeaderSourceSEMQuery mask n=some answer ∧
      (answer=true ↔ SingleEntryAfterDeletion (validHeaderSourceTarjanEdges mask n)) := by
  obtain ⟨answer,native,accepted⟩ := valid_header_source_sem_from_ENTIRE_actual_all_vertex_loops mask n (List.range n)
    (fun x member => List.mem_range.mp member)
  refine ⟨answer,native,?_⟩
  constructor
  · intro yes x t different
    exact (accepted.mp yes) x (List.mem_range.mpr x.isLt) t different
  · intro sem
    exact accepted.mpr (fun x _ t different => sem x t different)

theorem valid_header_source_sem_query_ENTIRE_literal_zero (mask : Nat) :
    validHeaderSourceSEMQuery mask 0=some true := rfl

theorem valid_header_source_sem_query_ENTIRE_original_every_root (mask n : Nat)
    (strong : Strong (validHeaderSourceTarjanEdges mask n)) :
    ∃ answer, validHeaderSourceSEMQuery mask n=some answer ∧
      (answer=true ↔ ∀ root, T1T2Collapse (validHeaderSourceTarjanEdges mask n) root) := by
  obtain ⟨answer,native,accepted⟩ := valid_header_source_sem_query_ENTIRE_original_SingleEntryAfterDeletion mask n
  exact ⟨answer,native,accepted.trans (sem_characterization (finListing n).elements (finListing n).complete strong).symm⟩

inductive ValidHeaderSourceSEMEntryTrace (mask n comp : Nat) : List Nat → Nat → Nat → Prop
  | done (ent) : ValidHeaderSourceSEMEntryTrace mask n comp [] ent ent
  | step (u : Nat) (rest : List Nat) (ent result : Nat)
      (tail : ValidHeaderSourceSEMEntryTrace mask n comp rest (validHeaderSourceSEMEntryStep mask n comp ent u) result) :
      ValidHeaderSourceSEMEntryTrace mask n comp (u::rest) ent result

theorem valid_header_source_sem_entry_trace_ENTIRE_evaluator_iff (mask n comp : Nat)
    (vertices : List Nat) (ent result : Nat) :
    ValidHeaderSourceSEMEntryTrace mask n comp vertices ent result ↔
      validHeaderSourceSEMEntryFrom mask n comp vertices ent=result := by
  induction vertices generalizing ent result with
  | nil =>
      constructor
      · intro execution
        cases execution
        rfl
      · intro same
        exact same ▸ .done ent
  | cons u rest ih =>
      constructor
      · intro execution
        cases execution with
        | step _ _ _ _ tail => exact (ih _ _).mp tail
      · intro same
        exact .step u rest ent result ((ih _ _).mpr same)

inductive ValidHeaderSourceSEMComponentsTrace (mask n x : Nat) : List Nat → Bool → Prop
  | done : ValidHeaderSourceSEMComponentsTrace mask n x [] true
  | skip (comp : Nat) (rest : List Nat) (answer : Bool) (outside : ((comp >>> x) &&& 1)≠0)
      (tail : ValidHeaderSourceSEMComponentsTrace mask n x rest answer) :
      ValidHeaderSourceSEMComponentsTrace mask n x (comp::rest) answer
  | fail (comp : Nat) (rest : List Nat) (ent : Nat) (inside : ((comp >>> x) &&& 1)=0)
      (entry : ValidHeaderSourceSEMEntryTrace mask n comp (List.range n) 0 ent)
      (bad : 1<validHeaderSourceSEMBinaryOnes ent) :
      ValidHeaderSourceSEMComponentsTrace mask n x (comp::rest) false
  | next (comp : Nat) (rest : List Nat) (ent : Nat) (answer : Bool) (inside : ((comp >>> x) &&& 1)=0)
      (entry : ValidHeaderSourceSEMEntryTrace mask n comp (List.range n) 0 ent)
      (good : validHeaderSourceSEMBinaryOnes ent≤1)
      (tail : ValidHeaderSourceSEMComponentsTrace mask n x rest answer) :
      ValidHeaderSourceSEMComponentsTrace mask n x (comp::rest) answer

theorem valid_header_source_sem_components_trace_ENTIRE_native_evaluation {mask n x : Nat}
    {output : List Nat} {answer : Bool} (execution : ValidHeaderSourceSEMComponentsTrace mask n x output answer) :
    validHeaderSourceSEMComponents mask n x output=answer := by
  induction execution with
  | done => rfl
  | skip comp rest answer outside tail ih =>
      rw [validHeaderSourceSEMComponents,ite_eq_left outside]
      exact ih
  | fail comp rest ent inside entry bad =>
      have native : validHeaderSourceSEMEntry mask n comp=ent :=
        (valid_header_source_sem_entry_trace_ENTIRE_evaluator_iff mask n comp (List.range n) 0 ent).mp entry
      have notSkip : ¬((comp >>> x) &&& 1)≠0 := fun different => different inside
      rw [validHeaderSourceSEMComponents,ite_eq_right notSkip,native,ite_eq_left bad]
  | next comp rest ent answer inside entry good tail ih =>
      have native : validHeaderSourceSEMEntry mask n comp=ent :=
        (valid_header_source_sem_entry_trace_ENTIRE_evaluator_iff mask n comp (List.range n) 0 ent).mp entry
      have notSkip : ¬((comp >>> x) &&& 1)≠0 := fun different => different inside
      have notBad : ¬1<validHeaderSourceSEMBinaryOnes ent := by omega
      rw [validHeaderSourceSEMComponents,ite_eq_right notSkip,native,ite_eq_right notBad]
      exact ih

theorem valid_header_source_sem_components_ENTIRE_complete_source_trace (mask n x : Nat) (output : List Nat) :
    ValidHeaderSourceSEMComponentsTrace mask n x output (validHeaderSourceSEMComponents mask n x output) := by
  induction output with
  | nil => exact .done
  | cons comp rest ih =>
      by_cases skip : ((comp >>> x) &&& 1)≠0
      · rw [validHeaderSourceSEMComponents,ite_eq_left skip]
        exact .skip comp rest _ skip ih
      · have inside : ((comp >>> x) &&& 1)=0 := by omega
        have entry : ValidHeaderSourceSEMEntryTrace mask n comp (List.range n) 0 (validHeaderSourceSEMEntry mask n comp) :=
          (valid_header_source_sem_entry_trace_ENTIRE_evaluator_iff mask n comp (List.range n) 0 _).mpr rfl
        rw [validHeaderSourceSEMComponents,ite_eq_right skip]
        by_cases bad : 1<validHeaderSourceSEMBinaryOnes (validHeaderSourceSEMEntry mask n comp)
        · rw [ite_eq_left bad]
          exact .fail comp rest _ inside entry bad
        · rw [ite_eq_right bad]
          exact .next comp rest _ _ inside entry (by omega) ih

theorem valid_header_source_sem_components_trace_ENTIRE_evaluator_iff (mask n x : Nat) (output : List Nat) (answer : Bool) :
    ValidHeaderSourceSEMComponentsTrace mask n x output answer ↔ validHeaderSourceSEMComponents mask n x output=answer := by
  constructor
  · exact valid_header_source_sem_components_trace_ENTIRE_native_evaluation
  · intro same
    exact same ▸ valid_header_source_sem_components_ENTIRE_complete_source_trace mask n x output

def ValidHeaderSourceSEMVertexTrace (mask n x : Nat) (answer : Bool) : Prop :=
  ∃ output, (∃ final, ValidHeaderSourceTarjanRowsTerminatingTrace (validHeaderSourceSEMDx mask n x)
      (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧ output=final.out) ∧
    ValidHeaderSourceSEMComponentsTrace mask n x output answer

theorem valid_header_source_sem_vertex_trace_ENTIRE_evaluator_iff (mask n x : Nat) (answer : Bool) :
    ValidHeaderSourceSEMVertexTrace mask n x answer ↔ validHeaderSourceSEMVertexCheck mask n x=some answer := by
  have scc (output : List Nat) : validHeaderSourceSEMDeletedQuery mask n x=some output ↔
      ∃ final, ValidHeaderSourceTarjanRowsTerminatingTrace (validHeaderSourceSEMDx mask n x)
        (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧ output=final.out :=
    valid_header_source_tarjan_rows_query_ENTIRE_source_evaluator_iff (validHeaderSourceSEMDx mask n x) n
      (valid_header_source_sem_dx_ENTIRE_length mask n x) (valid_header_source_sem_dx_ENTIRE_width mask n x) output
  constructor
  · rintro ⟨output,execution,components⟩
    have call := (scc output).mpr execution
    have value := valid_header_source_sem_components_trace_ENTIRE_native_evaluation components
    simp only [validHeaderSourceSEMVertexCheck,call,Option.map_some,value]
  · intro actual
    cases call : validHeaderSourceSEMDeletedQuery mask n x with
    | none =>
        simp only [validHeaderSourceSEMVertexCheck,call,Option.map_none] at actual
        cases actual
    | some output =>
        have source : validHeaderSourceSEMVertexCheck mask n x=some (validHeaderSourceSEMComponents mask n x output) := by
          simp only [validHeaderSourceSEMVertexCheck,call,Option.map_some]
        have value := Option.some.inj (source.symm.trans actual)
        exact ⟨output,(scc output).mp call,(valid_header_source_sem_components_trace_ENTIRE_evaluator_iff mask n x output answer).mpr value⟩

inductive ValidHeaderSourceSEMTrace (mask n : Nat) : List Nat → Bool → Prop
  | done : ValidHeaderSourceSEMTrace mask n [] true
  | fail (x : Nat) (rest : List Nat) (vertex : ValidHeaderSourceSEMVertexTrace mask n x false) :
      ValidHeaderSourceSEMTrace mask n (x::rest) false
  | next (x : Nat) (rest : List Nat) (answer : Bool)
      (vertex : ValidHeaderSourceSEMVertexTrace mask n x true) (tail : ValidHeaderSourceSEMTrace mask n rest answer) :
      ValidHeaderSourceSEMTrace mask n (x::rest) answer

theorem valid_header_source_sem_trace_ENTIRE_native_evaluation {mask n : Nat} {vertices : List Nat} {answer : Bool}
    (execution : ValidHeaderSourceSEMTrace mask n vertices answer) :
    validHeaderSourceSEMFrom mask n vertices=some answer := by
  induction execution with
  | done => rfl
  | fail x rest vertex =>
      have call := (valid_header_source_sem_vertex_trace_ENTIRE_evaluator_iff mask n x false).mp vertex
      simp only [validHeaderSourceSEMFrom,call]
  | next x rest answer vertex tail ih =>
      have call := (valid_header_source_sem_vertex_trace_ENTIRE_evaluator_iff mask n x true).mp vertex
      simp only [validHeaderSourceSEMFrom,call]
      exact ih

theorem valid_header_source_sem_from_ENTIRE_source_evaluator_iff (mask n : Nat) (vertices : List Nat) (answer : Bool) :
    validHeaderSourceSEMFrom mask n vertices=some answer ↔ ValidHeaderSourceSEMTrace mask n vertices answer := by
  constructor
  · intro native
    induction vertices with
    | nil =>
        have same : true=answer := Option.some.inj native
        exact same ▸ .done
    | cons x rest ih =>
        cases call : validHeaderSourceSEMVertexCheck mask n x with
        | none =>
            simp only [validHeaderSourceSEMFrom,call] at native
            cases native
        | some result =>
            cases result with
            | false =>
                have actual : validHeaderSourceSEMFrom mask n (x::rest)=some false := by simp only [validHeaderSourceSEMFrom,call]
                have same : false=answer := Option.some.inj (actual.symm.trans native)
                exact same ▸ .fail x rest ((valid_header_source_sem_vertex_trace_ENTIRE_evaluator_iff mask n x false).mpr call)
            | true =>
                have tail : validHeaderSourceSEMFrom mask n rest=some answer := by
                  simpa only [validHeaderSourceSEMFrom,call] using native
                exact .next x rest answer ((valid_header_source_sem_vertex_trace_ENTIRE_evaluator_iff mask n x true).mpr call) (ih tail)
  · exact valid_header_source_sem_trace_ENTIRE_native_evaluation

theorem valid_header_source_sem_query_ENTIRE_source_evaluator_iff (mask n : Nat) (answer : Bool) :
    validHeaderSourceSEMQuery mask n=some answer ↔ ValidHeaderSourceSEMTrace mask n (List.range n) answer :=
  valid_header_source_sem_from_ENTIRE_source_evaluator_iff mask n (List.range n) answer

theorem valid_header_source_sem_query_ENTIRE_literal_singleton (mask : Nat) :
    validHeaderSourceSEMQuery mask 1=some true := by
  obtain ⟨answer,native,accepted⟩ := valid_header_source_sem_query_ENTIRE_original_SingleEntryAfterDeletion mask 1
  have sem : SingleEntryAfterDeletion (validHeaderSourceTarjanEdges mask 1) := by
    intro x t different
    have same : t=x := Fin.ext (by have a := t.isLt; have b := x.isLt; omega)
    exact False.elim (different same)
  have yes := accepted.mpr sem
  exact yes ▸ native

/-- ENTIRE ACTUAL _mask_all_valid_local: real row/SCC calls, literal skips,
original-simple-row OR, whole binary count, both early-return loops and
original SEM/every-root T1T2 iff. No semantic Boolean oracle supplies output. -/
theorem valid_header_source_sem_query_ENTIRE_original_strong_PROGRAM_port (mask n : Nat)
    (strong : Strong (validHeaderSourceTarjanEdges mask n)) :
    ∃ answer, validHeaderSourceSEMQuery mask n=some answer ∧
      ValidHeaderSourceSEMTrace mask n (List.range n) answer ∧
      (answer=true ↔ SingleEntryAfterDeletion (validHeaderSourceTarjanEdges mask n)) ∧
      (answer=true ↔ ∀ root, T1T2Collapse (validHeaderSourceTarjanEdges mask n) root) := by
  obtain ⟨answer,native,accepted⟩ := valid_header_source_sem_query_ENTIRE_original_SingleEntryAfterDeletion mask n
  exact ⟨answer,native,(valid_header_source_sem_query_ENTIRE_source_evaluator_iff mask n answer).mp native,accepted,
    accepted.trans (sem_characterization (finListing n).elements (finListing n).complete strong).symm⟩

theorem valid_header_source_sem_query_ENTIRE_BOTH_original_strong_graph_PROGRAM_port (n : Nat) (loops : Bool)
    (graph : ValidHeaderSourceModeGraphs n loops) (strong : Strong (validHeaderSourceModeGraphRelation n loops graph)) :
    let mask := validHeaderSourceModeGraphMask n loops graph
    ∃ answer, validHeaderSourceSEMQuery mask n=some answer ∧
      ValidHeaderSourceSEMTrace mask n (List.range n) answer ∧
      (answer=true ↔ SingleEntryAfterDeletion (validHeaderSourceModeGraphRelation n loops graph)) ∧
      (answer=true ↔ ∀ root, T1T2Collapse (validHeaderSourceModeGraphRelation n loops graph) root) ∧
      (∀ a b : Fin n, ((validHeaderSourceRows mask n).getD a.val 0).testBit b.val=
        validHeaderSourceModeGraphMatrix n loops graph a b) := by
  dsimp only
  let mask := validHeaderSourceModeGraphMask n loops graph
  have relation : validHeaderSourceTarjanEdges mask n=validHeaderSourceModeGraphRelation n loops graph := by
    funext a b
    exact propext (valid_header_source_tarjan_edges_ENTIRE_BOTH_original_relations n loops graph a b)
  have originalStrong : Strong (validHeaderSourceTarjanEdges mask n) := by
    rw [relation]
    exact strong
  obtain ⟨answer,native,execution,sem,every⟩ := valid_header_source_sem_query_ENTIRE_original_strong_PROGRAM_port mask n originalStrong
  rw [relation] at sem every
  exact ⟨answer,native,execution,sem,every,valid_header_source_mode_graph_mask_ENTIRE_original_rows n loops graph⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

def validHeaderSourceStrongSCCQuery (mask n : Nat) : Option (List Nat) :=
  validHeaderSourceTarjanRowsQuery (validHeaderSourceRows mask n) n
    (valid_header_source_rows_ENTIRE_native_length mask n) (valid_header_source_rows_ENTIRE_native_row_width mask n)

theorem valid_header_source_strong_scc_ENTIRE_actual_length_gate (mask n : Nat) (positive : 0<n) :
    ∃ output, validHeaderSourceStrongSCCQuery mask n=some output ∧
      (output.length=1 ↔ Strong (validHeaderSourceTarjanEdges mask n)) := by
  obtain ⟨output,query,unique,bounds,disjoint,cover,_,scc,_⟩ :=
    valid_header_source_tarjan_rows_query_ENTIRE_original_SCC_PROGRAM_port (validHeaderSourceRows mask n) n
      (valid_header_source_rows_ENTIRE_native_length mask n) (valid_header_source_rows_ENTIRE_native_row_width mask n)
  have relation : validHeaderSourceRowsEdges (validHeaderSourceRows mask n) n=validHeaderSourceTarjanEdges mask n := rfl
  rw [relation] at scc
  refine ⟨output,query,?_⟩
  constructor
  · intro count
    obtain ⟨only,single⟩ := List.length_eq_one_iff.mp count
    intro a b
    obtain ⟨c,cIn,aBit⟩ := cover a
    obtain ⟨d,dIn,bBit⟩ := cover b
    have cSame : c=only := by simpa only [single,List.mem_singleton] using cIn
    have dSame : d=only := by simpa only [single,List.mem_singleton] using dIn
    exact ((scc a b).mpr ⟨only,single ▸ List.mem_singleton_self only,cSame ▸ aBit,dSame ▸ bBit⟩).1
  · intro strong
    let root : Fin n := ⟨0,positive⟩
    obtain ⟨c,cIn,cBit⟩ := cover root
    have allSame : ∀ d, d∈output → d=c := by
      intro d dIn
      obtain ⟨v,vBit⟩ := valid_header_source_tarjan_mask_ENTIRE_nonempty_physical_support (bounds d dIn).1 (bounds d dIn).2
      obtain ⟨e,eIn,rootBit,targetBit⟩ := (scc root v).mp ⟨strong root v,strong v root⟩
      have first := valid_header_source_tarjan_output_ENTIRE_common_vertex_same_mask output disjoint c e cIn eIn root cBit rootBit
      have second := valid_header_source_tarjan_output_ENTIRE_common_vertex_same_mask output disjoint d e dIn eIn v vBit targetBit
      exact second.trans first.symm
    have single : output=[c] := by
      apply List.Perm.eq_singleton
      apply (List.perm_ext_iff_of_nodup unique (by simp)).mpr
      intro d
      rw [List.mem_singleton]
      exact ⟨allSame d,fun same => same.symm ▸ cIn⟩
    rw [single]
    rfl

theorem valid_header_source_strong_scc_ENTIRE_accepted_original_Strong (mask n : Nat) (positive : 0<n)
    (output : List Nat) (call : validHeaderSourceStrongSCCQuery mask n=some output) (single : output.length=1) :
    Strong (validHeaderSourceTarjanEdges mask n) := by
  obtain ⟨actual,native,accepted⟩ := valid_header_source_strong_scc_ENTIRE_actual_length_gate mask n positive
  have same : actual=output := Option.some.inj (native.symm.trans call)
  exact accepted.mp (same.symm ▸ single)

theorem validHeaderSourceStrongRootDomain {mask n : Nat} (strong : Strong (validHeaderSourceTarjanEdges mask n)) (h : Fin n) :
    ValidHeaderSourceReductionMaskDomain mask n h.val := Or.inr ⟨h.isLt,strong h⟩

def validHeaderSourceStrongAny {mask n : Nat} (strong : Strong (validHeaderSourceTarjanEdges mask n)) :
    List (Fin n) → Option Bool
  | [] => some false
  | h::rest =>
      match validHeaderSourceReductionMaskQuery mask n h.val (validHeaderSourceStrongRootDomain strong h) with
      | none => none
      | some true => some true
      | some false => validHeaderSourceStrongAny strong rest

theorem valid_header_source_strong_any_ENTIRE_actual_physical_roots {mask n : Nat}
    (strong : Strong (validHeaderSourceTarjanEdges mask n)) (roots : List (Fin n)) :
    ∃ answer, validHeaderSourceStrongAny strong roots=some answer ∧
      (answer=true ↔ ∃ h∈roots,T1T2Collapse (validHeaderSourceTarjanEdges mask n) h) := by
  induction roots with
  | nil =>
      refine ⟨false,rfl,?_⟩
      simp
  | cons h rest ih =>
      obtain ⟨current,call,_,_,accepted⟩ := valid_header_source_reduction_mask_query_ENTIRE_original_graph_PROGRAM_port
        h (strong h) (validHeaderSourceStrongRootDomain strong h)
      cases current with
      | true =>
          refine ⟨true,?_,?_⟩
          · simp only [validHeaderSourceStrongAny,call]
          · exact ⟨fun _ => ⟨h,List.mem_cons_self,accepted.mp rfl⟩,fun _ => rfl⟩
      | false =>
          obtain ⟨answer,native,tail⟩ := ih
          refine ⟨answer,?_,?_⟩
          · simp only [validHeaderSourceStrongAny,call]
            exact native
          · constructor
            · intro yes
              obtain ⟨v,member,valid⟩ := tail.mp yes
              exact ⟨v,List.mem_cons_of_mem h member,valid⟩
            · rintro ⟨v,member,valid⟩
              rcases List.mem_cons.mp member with same | later
              · subst v
                exact False.elim (Bool.false_ne_true (accepted.mpr valid))
              · exact tail.mpr ⟨v,later,valid⟩

def ValidHeaderSourceStrongAccepts (n : Nat) (mode : String) (E : Fin n → Fin n → Prop) : Prop :=
  Strong E ∧ if mode="every" then (∀ h, T1T2Collapse E h) else (∃ h, T1T2Collapse E h)

/-- Literal inline SCC-length gate and the two enumeration-body branches.
The public "some" direct T2M branch is dispatched before enumeration. -/
def validHeaderSourceStrongMaskCheck (mask n : Nat) (positive : 0<n) (mode : String) : Option Bool :=
  match call : validHeaderSourceStrongSCCQuery mask n with
  | none => none
  | some output =>
      if single : output.length=1 then
        if mode="every" then validHeaderSourceSEMQuery mask n
        else validHeaderSourceStrongAny
          (valid_header_source_strong_scc_ENTIRE_accepted_original_Strong mask n positive output call single) (finListing n).elements
      else some false

theorem valid_header_source_strong_mask_check_ENTIRE_actual_acceptance (mask n : Nat) (positive : 0<n) (mode : String) :
    ∃ answer, validHeaderSourceStrongMaskCheck mask n positive mode=some answer ∧
      (answer=true ↔ ValidHeaderSourceStrongAccepts n mode (validHeaderSourceTarjanEdges mask n)) := by
  obtain ⟨output,call,accepted⟩ := valid_header_source_strong_scc_ENTIRE_actual_length_gate mask n positive
  by_cases single : output.length=1
  · have strong := accepted.mp single
    by_cases every : mode="every"
    · obtain ⟨answer,native,_,_,valid⟩ := valid_header_source_sem_query_ENTIRE_original_strong_PROGRAM_port mask n strong
      refine ⟨answer,?_,?_⟩
      · unfold validHeaderSourceStrongMaskCheck
        split
        · rename_i missing
          cases missing.symm.trans call
        · rename_i actual actualCall
          have same : actual=output := Option.some.inj (actualCall.symm.trans call)
          subst actual
          rw [dite_eq_left single,ite_eq_left every]
          exact native
      · change answer=true ↔ Strong _ ∧ _
        rw [ite_eq_left every]
        exact ⟨fun yes => ⟨strong,valid.mp yes⟩,fun good => valid.mpr good.2⟩
    · obtain ⟨answer,native,valid⟩ := valid_header_source_strong_any_ENTIRE_actual_physical_roots strong (finListing n).elements
      refine ⟨answer,?_,?_⟩
      · unfold validHeaderSourceStrongMaskCheck
        split
        · rename_i missing
          cases missing.symm.trans call
        · rename_i actual actualCall
          have same : actual=output := Option.some.inj (actualCall.symm.trans call)
          subst actual
          rw [dite_eq_left single,ite_eq_right every]
          exact native
      · change answer=true ↔ Strong _ ∧ _
        rw [ite_eq_right every]
        constructor
        · intro yes
          obtain ⟨h,_,good⟩ := valid.mp yes
          exact ⟨strong,h,good⟩
        · rintro ⟨_,h,good⟩
          exact valid.mpr ⟨h,(finListing n).complete h,good⟩
  · have notStrong : ¬Strong (validHeaderSourceTarjanEdges mask n) := fun strong => single (accepted.mpr strong)
    refine ⟨false,?_,?_⟩
    · unfold validHeaderSourceStrongMaskCheck
      split
      · rename_i missing
        cases missing.symm.trans call
      · rename_i actual actualCall
        have same : actual=output := Option.some.inj (actualCall.symm.trans call)
        subst actual
        rw [dite_eq_right single]
    · exact ⟨fun bad => False.elim (Bool.false_ne_true bad),fun good => False.elim (notStrong good.1)⟩

def validHeaderSourceStrongCountFrom (n : Nat) (positive : 0<n) (mode : String) : List Nat → Int → Option Int
  | [],total => some total
  | mask::rest,total =>
      match validHeaderSourceStrongMaskCheck mask n positive mode with
      | none => none
      | some ok => validHeaderSourceStrongCountFrom n positive mode rest (if ok then total+1 else total)

noncomputable def validHeaderSourceStrongWeight (n : Nat) (mode : String) (matrix : Fin n → Fin n → Bool) : Int := by
  classical
  exact if ValidHeaderSourceStrongAccepts n mode (fun a b => matrix a b=true) then 1 else 0

theorem valid_header_source_strong_count_from_ENTIRE_actual_increment_sum (n : Nat) (positive : 0<n) (mode : String)
    (masks : List Nat) (total : Int) :
    ∃ result, validHeaderSourceStrongCountFrom n positive mode masks total=some result ∧
      result=total+(masks.map (fun mask => validHeaderSourceStrongWeight n mode (validHeaderSourceMaskMatrix n mask))).sum := by
  classical
  induction masks generalizing total with
  | nil =>
      refine ⟨total,rfl,?_⟩
      simp
  | cons mask rest ih =>
      obtain ⟨ok,call,accepted⟩ := valid_header_source_strong_mask_check_ENTIRE_actual_acceptance mask n positive mode
      obtain ⟨result,native,count⟩ := ih (if ok then total+1 else total)
      refine ⟨result,?_,?_⟩
      · simp only [validHeaderSourceStrongCountFrom,call]
        exact native
      · rw [List.map_cons,List.sum_cons]
        cases ok with
        | false =>
            have absent : ¬ValidHeaderSourceStrongAccepts n mode (validHeaderSourceTarjanEdges mask n) :=
              fun present => Bool.false_ne_true (accepted.mpr present)
            have weight : validHeaderSourceStrongWeight n mode (validHeaderSourceMaskMatrix n mask)=0 := by
              unfold validHeaderSourceStrongWeight
              change (if ValidHeaderSourceStrongAccepts n mode (validHeaderSourceTarjanEdges mask n) then (1:Int) else 0)=0
              exact ite_eq_right absent
            rw [weight]
            simp only [Bool.false_eq_true,ite_false] at count
            omega
        | true =>
            have present := accepted.mp rfl
            have weight : validHeaderSourceStrongWeight n mode (validHeaderSourceMaskMatrix n mask)=1 := by
              unfold validHeaderSourceStrongWeight
              change (if ValidHeaderSourceStrongAccepts n mode (validHeaderSourceTarjanEdges mask n) then (1:Int) else 0)=1
              exact ite_eq_left present
            rw [weight]
            simp only [ite_true] at count
            omega

def validHeaderSourceStrongEnumeration (n : Nat) (positive : 0<n) (mode : String) : Option Int :=
  (validHeaderSourceActualIterMasks n).bind (fun masks => validHeaderSourceStrongCountFrom n positive mode masks 0)

def validHeaderSourceStrongMode (mode : String) : ElectionMode := if mode="every" then .every else .some

theorem valid_header_source_strong_accepts_ENTIRE_original_kernel (n : Nat) (mode : String) (E : Fin n → Fin n → Prop) :
    ValidHeaderSourceStrongAccepts n mode E ↔ Strong E ∧ StrongElectionModeValid (validHeaderSourceStrongMode mode) E := by
  by_cases every : mode="every" <;>
    simp only [ValidHeaderSourceStrongAccepts,validHeaderSourceStrongMode,every,ite_true,ite_false,StrongElectionModeValid]

open Classical in
theorem valid_header_source_strong_weight_ENTIRE_original_stock_count (n : Nat) (mode : String) :
    ((validHeaderSourceLooplessGraphListing n).elements.map
      (fun graph => validHeaderSourceStrongWeight n mode (fun a b => decide (graph.val a b)))).sum=
        (StrongElectionKernelNumber (validHeaderSourceStrongMode mode) n : Int) := by
  classical
  let P : ValidHeaderSourceLooplessGraphs n → Prop := fun graph => ValidHeaderSourceStrongAccepts n mode graph.val
  let selected := subtypeListing (validHeaderSourceLooplessGraphListing n) P
  let target := strongElectionKernelListing (finListing n) (validHeaderSourceStrongMode mode)
  let forward : {graph : ValidHeaderSourceLooplessGraphs n // P graph} →
      StrongElectionKernelGraph (validHeaderSourceStrongMode mode) (Fin n) := fun graph =>
    ⟨⟨graph.val.val,(valid_header_source_strong_accepts_ENTIRE_original_kernel n mode graph.val.val).mp graph.property |>.1,
      graph.val.property⟩,(valid_header_source_strong_accepts_ENTIRE_original_kernel n mode graph.val.val).mp graph.property |>.2⟩
  let backward : StrongElectionKernelGraph (validHeaderSourceStrongMode mode) (Fin n) →
      {graph : ValidHeaderSourceLooplessGraphs n // P graph} := fun graph =>
    ⟨⟨graph.val.val,graph.val.property.2⟩,
      (valid_header_source_strong_accepts_ENTIRE_original_kernel n mode graph.val.val).mpr ⟨graph.val.property.1,graph.property⟩⟩
  have card : finiteCardinality ⟨selected⟩=StrongElectionKernelNumber (validHeaderSourceStrongMode mode) n :=
    cardinality_bijection ⟨selected⟩ ⟨target⟩ forward backward
      (fun _ => Subtype.ext (Subtype.ext rfl)) (fun _ => Subtype.ext (Subtype.ext rfl))
  have size : finiteCardinality ⟨selected⟩=
      ((validHeaderSourceLooplessGraphListing n).elements.filter (fun graph => decide (P graph))).length :=
    (cardinality_from_listing ⟨selected⟩ selected).trans (subtypeListing_length (validHeaderSourceLooplessGraphListing n) P)
  have weight : ∀ graph : ValidHeaderSourceLooplessGraphs n,
      validHeaderSourceStrongWeight n mode (fun a b => decide (graph.val a b))=if P graph then (1:Int) else 0 := by
    intro graph
    have relation : (fun a b : Fin n => decide (graph.val a b)=true)=graph.val := by
      funext a b
      apply propext
      simp only [decide_eq_true_eq]
    unfold validHeaderSourceStrongWeight
    rw [relation]
  calc
    _ = ((validHeaderSourceLooplessGraphListing n).elements.map (fun graph => if P graph then (1:Int) else 0)).sum :=
      congrArg List.sum (List.map_congr_left (fun graph _ => weight graph))
    _ = (((validHeaderSourceLooplessGraphListing n).elements.filter (fun graph => decide (P graph))).length : Int) :=
      sum_map_predicate_integer _ P
    _ = (finiteCardinality ⟨selected⟩ : Int) := congrArg (fun k : Nat => (k:Int)) size.symm
    _ = (StrongElectionKernelNumber (validHeaderSourceStrongMode mode) n : Int) := congrArg (fun k : Nat => (k:Int)) card

/-- The ACTUAL all-mask counter equals the ENTIRE original loopless graph
count. The no-repeat/all-observations iterator census supplies both directions;
the native counter still performs its OWN SCC/SEM/reducer tests. -/
theorem valid_header_source_strong_enumeration_ENTIRE_original_count (n : Nat) (positive : 0<n) (mode : String) :
    validHeaderSourceStrongEnumeration n positive mode=
      some (StrongElectionKernelNumber (validHeaderSourceStrongMode mode) n : Int) := by
  obtain ⟨masks,iterator,_,census⟩ := valid_header_source_iter_masks_ENTIRE_original_stock_census n
  obtain ⟨result,native,count⟩ := valid_header_source_strong_count_from_ENTIRE_actual_increment_sum n positive mode masks 0
  have counted := census (validHeaderSourceStrongWeight n mode)
  have stock := valid_header_source_strong_weight_ENTIRE_original_stock_count n mode
  have same : result=(StrongElectionKernelNumber (validHeaderSourceStrongMode mode) n : Int) := by
    rw [Int.zero_add] at count
    exact count.trans (counted.trans stock)
  rw [validHeaderSourceStrongEnumeration,iterator]
  exact native.trans (congrArg some same)

noncomputable def validHeaderSourceStrongLiteralValue (n : Nat) (mode : String) : Int :=
  if n=0 then 1 else (StrongElectionKernelNumber (validHeaderSourceStrongMode mode) n : Int)

theorem valid_header_source_strong_literal_ENTIRE_some_value (n : Nat) :
    validHeaderSourceStrongLiteralValue n "some"=standaloneValidHeaderStrongSomePublicValue n := by
  simp [validHeaderSourceStrongLiteralValue,validHeaderSourceStrongMode,standaloneValidHeaderStrongSomePublicValue,
    strong_election_some_kernel]

theorem valid_header_source_strong_literal_ENTIRE_every_value (n : Nat) (positive : 0<n) :
    validHeaderSourceStrongLiteralValue n "every"=(EverywhereStrongNumber n : Int) := by
  simp [validHeaderSourceStrongLiteralValue,validHeaderSourceStrongMode,show n≠0 by omega,strong_election_every_kernel]

/-- Exact underlying public body: zero first; SOME calls the real shared
T2M singleton-weight evaluator; EVERY and fallback execute actual enumeration. -/
def validHeaderSourceStrongBody (n : Nat) (mode : String) (caches : StandaloneValidHeaderSharedCaches) :
    Option Int × StandaloneValidHeaderSharedCaches :=
  if zero : n=0 then (some 1,caches) else
    if mode="some" then standaloneValidHeaderSharedSomeQuery (List.replicate n 1) caches
    else (validHeaderSourceStrongEnumeration n (by omega) mode,caches)

theorem valid_header_source_strong_body_ENTIRE_same_some_adapter (n : Nat) (caches : StandaloneValidHeaderSharedCaches) :
    validHeaderSourceStrongBody n "some" caches=standaloneValidHeaderStrongSomeBody n caches := by
  by_cases zero : n=0 <;> simp [validHeaderSourceStrongBody,standaloneValidHeaderStrongSomeBody,zero]

theorem valid_header_source_strong_body_ENTIRE_original_counts_and_context (n : Nat) (mode : String)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches) :
    (validHeaderSourceStrongBody n mode caches).1=some (validHeaderSourceStrongLiteralValue n mode) ∧
      StandaloneValidHeaderSharedModels (validHeaderSourceStrongBody n mode caches).2 := by
  by_cases zero : n=0
  · simp only [validHeaderSourceStrongBody,dite_eq_left zero,validHeaderSourceStrongLiteralValue,ite_eq_left zero]
    exact ⟨True.intro,models⟩
  · by_cases someMode : mode="some"
    · subst mode
      rw [valid_header_source_strong_body_ENTIRE_same_some_adapter,valid_header_source_strong_literal_ENTIRE_some_value]
      exact standalone_valid_header_strong_some_body_models n caches models
    · have count := valid_header_source_strong_enumeration_ENTIRE_original_count n (by omega) mode
      simp only [validHeaderSourceStrongBody,dite_eq_right zero,ite_eq_right someMode,count,
        validHeaderSourceStrongLiteralValue,ite_eq_right zero]
      exact ⟨True.intro,models⟩

def ValidHeaderSourceStrongFullMemoModels (memo : StandaloneValidHeaderStrongMemo) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry∈memo, entry.2=validHeaderSourceStrongLiteralValue entry.1.1 entry.1.2

def ValidHeaderSourceStrongFullCachesModels (caches : StandaloneValidHeaderStrongSomeCaches) : Prop :=
  ValidHeaderSourceStrongFullMemoModels caches.1 ∧ StandaloneValidHeaderSharedModels caches.2

theorem valid_header_source_strong_full_models_ENTIRE_protected_some_slice
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    StandaloneValidHeaderStrongSomeCachesModels caches := by
  refine ⟨⟨models.1.1,?_⟩,models.2⟩
  intro entry member mode
  have count := models.1.2 entry member
  rw [mode,valid_header_source_strong_literal_ENTIRE_some_value] at count
  exact count

theorem valid_header_source_strong_full_memo_ENTIRE_lookup (memo : StandaloneValidHeaderStrongMemo)
    (models : ValidHeaderSourceStrongFullMemoModels memo) (n : Nat) (mode : String) (value : Int)
    (found : memo.lookup (n,mode)=some value) : value=validHeaderSourceStrongLiteralValue n mode := by
  obtain ⟨before,after,same,_⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 ((n,mode),value) (by rw [same];simp)

theorem valid_header_source_strong_full_memo_ENTIRE_store (memo : StandaloneValidHeaderStrongMemo)
    (models : ValidHeaderSourceStrongFullMemoModels memo) (n : Nat) (mode : String) (value : Int)
    (count : value=validHeaderSourceStrongLiteralValue n mode) :
    ValidHeaderSourceStrongFullMemoModels (standaloneValidHeaderStrongMemoStore (n,mode) value memo) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry,filtered,same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same,bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) models.1
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry
      exact count
    · exact models.2 entry (List.mem_filter.mp old).1

/-- The SAME source public memo and SAME shared T2M state as the protected
SOME adapter. The key retains ALL literal mode strings; no separate copy. -/
def validHeaderSourceStrongCachedQuery (n : Nat) (mode : String) (caches : StandaloneValidHeaderStrongSomeCaches) :
    Option Int × StandaloneValidHeaderStrongSomeCaches :=
  match caches.1.lookup (n,mode) with
  | some value => (some value,caches)
  | none =>
      let result := validHeaderSourceStrongBody n mode caches.2
      match result.1 with
      | none => (none,(caches.1,result.2))
      | some value => (some value,(standaloneValidHeaderStrongMemoStore (n,mode) value caches.1,result.2))

theorem valid_header_source_strong_cached_ENTIRE_same_some_adapter (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches) :
    validHeaderSourceStrongCachedQuery n "some" caches=standaloneValidHeaderStrongSomeCachedQuery n caches := by
  unfold validHeaderSourceStrongCachedQuery standaloneValidHeaderStrongSomeCachedQuery
  rw [valid_header_source_strong_body_ENTIRE_same_some_adapter]
  rfl

theorem valid_header_source_strong_cached_ENTIRE_ALL_modes_original_counts_and_context (n : Nat) (mode : String)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    (validHeaderSourceStrongCachedQuery n mode caches).1=some (validHeaderSourceStrongLiteralValue n mode) ∧
      ValidHeaderSourceStrongFullCachesModels (validHeaderSourceStrongCachedQuery n mode caches).2 := by
  cases found : caches.1.lookup (n,mode) with
  | some value =>
      simp only [validHeaderSourceStrongCachedQuery,found]
      exact ⟨congrArg some (valid_header_source_strong_full_memo_ENTIRE_lookup caches.1 models.1 n mode value found),models⟩
  | none =>
      have body := valid_header_source_strong_body_ENTIRE_original_counts_and_context n mode caches.2 models.2
      rw [validHeaderSourceStrongCachedQuery,found]
      dsimp only
      rw [body.1]
      exact ⟨rfl,valid_header_source_strong_full_memo_ENTIRE_store _ models.1 n mode _ rfl,body.2⟩

theorem valid_header_source_strong_cached_ENTIRE_actual_hit (n : Nat) (mode : String)
    (caches : StandaloneValidHeaderStrongSomeCaches) (value : Int) (found : caches.1.lookup (n,mode)=some value) :
    validHeaderSourceStrongCachedQuery n mode caches=(some value,caches) := by
  rw [validHeaderSourceStrongCachedQuery,found]

theorem valid_header_source_strong_cached_ENTIRE_emitted_key (n : Nat) (mode : String)
    (caches : StandaloneValidHeaderStrongSomeCaches) (value : Int)
    (success : (validHeaderSourceStrongCachedQuery n mode caches).1=some value) :
    (validHeaderSourceStrongCachedQuery n mode caches).2.1.lookup (n,mode)=some value := by
  cases found : caches.1.lookup (n,mode) with
  | some stored =>
      simp only [validHeaderSourceStrongCachedQuery,found] at success ⊢
      exact success
  | none =>
      simp only [validHeaderSourceStrongCachedQuery,found] at success ⊢
      cases body : (validHeaderSourceStrongBody n mode caches.2).1 with
      | none =>
          simp only [body] at success
          cases success
      | some stored =>
          simp only [body] at success ⊢
          exact List.lookup_cons_self.trans success

theorem valid_header_source_strong_cached_ENTIRE_actual_repeat (n : Nat) (mode : String)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    validHeaderSourceStrongCachedQuery n mode (validHeaderSourceStrongCachedQuery n mode caches).2=
      validHeaderSourceStrongCachedQuery n mode caches := by
  have value := (valid_header_source_strong_cached_ENTIRE_ALL_modes_original_counts_and_context n mode caches models).1
  have parent := valid_header_source_strong_cached_ENTIRE_emitted_key n mode caches _ value
  rw [valid_header_source_strong_cached_ENTIRE_actual_hit n mode _ _ parent]
  exact Prod.ext value.symm rfl

def validHeaderSourceStrongRequests : List (Nat × String) → StandaloneValidHeaderStrongSomeCaches →
    Option (List Int) × StandaloneValidHeaderStrongSomeCaches
  | [],caches => (some [],caches)
  | request::rest,caches =>
      let first := validHeaderSourceStrongCachedQuery request.1 request.2 caches
      match first.1 with
      | none => (none,first.2)
      | some value =>
          let later := validHeaderSourceStrongRequests rest first.2
          (later.1.map (List.cons value),later.2)

theorem valid_header_source_strong_requests_ENTIRE_ALL_mixed_mode_counts (requests : List (Nat × String))
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    (validHeaderSourceStrongRequests requests caches).1=
        some (requests.map (fun request => validHeaderSourceStrongLiteralValue request.1 request.2)) ∧
      ValidHeaderSourceStrongFullCachesModels (validHeaderSourceStrongRequests requests caches).2 := by
  induction requests generalizing caches with
  | nil => exact ⟨rfl,models⟩
  | cons request rest ih =>
      have first := valid_header_source_strong_cached_ENTIRE_ALL_modes_original_counts_and_context request.1 request.2 caches models
      have later := ih _ first.2
      simp only [validHeaderSourceStrongRequests,first.1,Option.map_some,later.1,List.map_cons]
      exact ⟨True.intro,later.2⟩

theorem valid_header_source_strong_full_caches_ENTIRE_cold_models :
    ValidHeaderSourceStrongFullCachesModels ([],[],[],[],[],[],[],[]) :=
  ⟨⟨List.nodup_nil,fun _ member => by cases member⟩,standalone_valid_header_shared_empty_models⟩

inductive ValidHeaderSourceStrongAnyTrace (mask n : Nat) : List (Fin n) → Bool → Prop
  | done : ValidHeaderSourceStrongAnyTrace mask n [] false
  | found (h : Fin n) (rest : List (Fin n)) (call : ValidHeaderSourceReductionMaskTrace mask n h.val true) :
      ValidHeaderSourceStrongAnyTrace mask n (h::rest) true
  | next (h : Fin n) (rest : List (Fin n)) (answer : Bool)
      (call : ValidHeaderSourceReductionMaskTrace mask n h.val false)
      (tail : ValidHeaderSourceStrongAnyTrace mask n rest answer) :
      ValidHeaderSourceStrongAnyTrace mask n (h::rest) answer

theorem valid_header_source_strong_any_trace_ENTIRE_native_evaluation {mask n : Nat}
    (strong : Strong (validHeaderSourceTarjanEdges mask n)) {roots : List (Fin n)} {answer : Bool}
    (trace : ValidHeaderSourceStrongAnyTrace mask n roots answer) : validHeaderSourceStrongAny strong roots=some answer := by
  induction trace with
  | done => rfl
  | found h rest call =>
      have actual := (valid_header_source_reduction_mask_query_ENTIRE_source_evaluator_iff mask n h.val
        (validHeaderSourceStrongRootDomain strong h) true).mp call
      simp only [validHeaderSourceStrongAny,actual]
  | next h rest answer call tail ih =>
      have actual := (valid_header_source_reduction_mask_query_ENTIRE_source_evaluator_iff mask n h.val
        (validHeaderSourceStrongRootDomain strong h) false).mp call
      simp only [validHeaderSourceStrongAny,actual]
      exact ih

theorem valid_header_source_strong_any_ENTIRE_source_evaluator_iff {mask n : Nat}
    (strong : Strong (validHeaderSourceTarjanEdges mask n)) (roots : List (Fin n)) (answer : Bool) :
    validHeaderSourceStrongAny strong roots=some answer ↔ ValidHeaderSourceStrongAnyTrace mask n roots answer := by
  constructor
  · intro native
    induction roots with
    | nil =>
        have same : false=answer := Option.some.inj native
        exact same ▸ .done
    | cons h rest ih =>
        cases call : validHeaderSourceReductionMaskQuery mask n h.val (validHeaderSourceStrongRootDomain strong h) with
        | none =>
            simp only [validHeaderSourceStrongAny,call] at native
            cases native
        | some value =>
            cases value with
            | true =>
                have actual : validHeaderSourceStrongAny strong (h::rest)=some true := by simp only [validHeaderSourceStrongAny,call]
                have same : true=answer := Option.some.inj (actual.symm.trans native)
                exact same ▸ .found h rest ((valid_header_source_reduction_mask_query_ENTIRE_source_evaluator_iff mask n h.val
                  (validHeaderSourceStrongRootDomain strong h) true).mpr call)
            | false =>
                have tail : validHeaderSourceStrongAny strong rest=some answer := by
                  simpa only [validHeaderSourceStrongAny,call] using native
                exact .next h rest answer ((valid_header_source_reduction_mask_query_ENTIRE_source_evaluator_iff mask n h.val
                  (validHeaderSourceStrongRootDomain strong h) false).mpr call) (ih tail)
  · exact valid_header_source_strong_any_trace_ENTIRE_native_evaluation strong

def ValidHeaderSourceStrongSCCTrace (mask n : Nat) (output : List Nat) : Prop :=
  ∃ final, ValidHeaderSourceTarjanRowsTerminatingTrace (validHeaderSourceRows mask n)
    (finListing n).elements (validHeaderSourceTarjanInitial n) final ∧ output=final.out

theorem valid_header_source_strong_scc_ENTIRE_source_evaluator_iff (mask n : Nat) (output : List Nat) :
    validHeaderSourceStrongSCCQuery mask n=some output ↔ ValidHeaderSourceStrongSCCTrace mask n output :=
  valid_header_source_tarjan_rows_query_ENTIRE_source_evaluator_iff (validHeaderSourceRows mask n) n
    (valid_header_source_rows_ENTIRE_native_length mask n) (valid_header_source_rows_ENTIRE_native_row_width mask n) output

def ValidHeaderSourceStrongMaskTrace (mask n : Nat) (mode : String) (answer : Bool) : Prop :=
  ∃ output, ValidHeaderSourceStrongSCCTrace mask n output ∧
    ((output.length≠1 ∧ answer=false) ∨
      (output.length=1 ∧ if mode="every" then ValidHeaderSourceSEMTrace mask n (List.range n) answer
        else ValidHeaderSourceStrongAnyTrace mask n (finListing n).elements answer))

theorem valid_header_source_strong_mask_check_ENTIRE_source_evaluator_iff (mask n : Nat) (positive : 0<n)
    (mode : String) (answer : Bool) :
    validHeaderSourceStrongMaskCheck mask n positive mode=some answer ↔ ValidHeaderSourceStrongMaskTrace mask n mode answer := by
  constructor
  · intro native
    unfold validHeaderSourceStrongMaskCheck at native
    split at native
    · cases native
    · rename_i output call
      have scc := (valid_header_source_strong_scc_ENTIRE_source_evaluator_iff mask n output).mp call
      by_cases single : output.length=1
      · rw [dite_eq_left single] at native
        refine ⟨output,scc,Or.inr ⟨single,?_⟩⟩
        by_cases every : mode="every"
        · rw [ite_eq_left every] at native ⊢
          exact (valid_header_source_sem_query_ENTIRE_source_evaluator_iff mask n answer).mp native
        · rw [ite_eq_right every] at native ⊢
          exact (valid_header_source_strong_any_ENTIRE_source_evaluator_iff _ _ answer).mp native
      · rw [dite_eq_right single] at native
        have same : false=answer := Option.some.inj native
        exact ⟨output,scc,Or.inl ⟨single,same.symm⟩⟩
  · rintro ⟨output,scc,branches⟩
    have call := (valid_header_source_strong_scc_ENTIRE_source_evaluator_iff mask n output).mpr scc
    unfold validHeaderSourceStrongMaskCheck
    split
    · rename_i missing
      cases missing.symm.trans call
    · rename_i actual actualCall
      have same : actual=output := Option.some.inj (actualCall.symm.trans call)
      subst actual
      rcases branches with ⟨single,value⟩ | ⟨single,accepted⟩
      · rw [dite_eq_right single,value]
      · rw [dite_eq_left single]
        by_cases every : mode="every"
        · rw [ite_eq_left every] at accepted ⊢
          exact (valid_header_source_sem_query_ENTIRE_source_evaluator_iff mask n answer).mpr accepted
        · rw [ite_eq_right every] at accepted ⊢
          exact (valid_header_source_strong_any_ENTIRE_source_evaluator_iff _ _ answer).mpr accepted

inductive ValidHeaderSourceStrongCountTrace (n : Nat) (mode : String) : List Nat → Int → Int → Prop
  | done (total) : ValidHeaderSourceStrongCountTrace n mode [] total total
  | step (mask : Nat) (rest : List Nat) (total result : Int) (ok : Bool)
      (check : ValidHeaderSourceStrongMaskTrace mask n mode ok)
      (tail : ValidHeaderSourceStrongCountTrace n mode rest (if ok then total+1 else total) result) :
      ValidHeaderSourceStrongCountTrace n mode (mask::rest) total result

theorem valid_header_source_strong_count_trace_ENTIRE_native_evaluation {n : Nat} (positive : 0<n) {mode : String}
    {masks : List Nat} {total result : Int} (trace : ValidHeaderSourceStrongCountTrace n mode masks total result) :
    validHeaderSourceStrongCountFrom n positive mode masks total=some result := by
  induction trace with
  | done total => rfl
  | step mask rest total result ok check tail ih =>
      have call := (valid_header_source_strong_mask_check_ENTIRE_source_evaluator_iff mask n positive mode ok).mpr check
      simp only [validHeaderSourceStrongCountFrom,call]
      exact ih

theorem valid_header_source_strong_count_from_ENTIRE_source_evaluator_iff (n : Nat) (positive : 0<n) (mode : String)
    (masks : List Nat) (total result : Int) :
    validHeaderSourceStrongCountFrom n positive mode masks total=some result ↔ ValidHeaderSourceStrongCountTrace n mode masks total result := by
  constructor
  · intro native
    induction masks generalizing total with
    | nil =>
        have same : total=result := Option.some.inj native
        exact same ▸ .done total
    | cons mask rest ih =>
        cases call : validHeaderSourceStrongMaskCheck mask n positive mode with
        | none =>
            simp only [validHeaderSourceStrongCountFrom,call] at native
            cases native
        | some ok =>
            have tail : validHeaderSourceStrongCountFrom n positive mode rest (if ok then total+1 else total)=some result := by
              simpa only [validHeaderSourceStrongCountFrom,call] using native
            exact .step mask rest total result ok
              ((valid_header_source_strong_mask_check_ENTIRE_source_evaluator_iff mask n positive mode ok).mp call) (ih _ tail)
  · exact valid_header_source_strong_count_trace_ENTIRE_native_evaluation positive

def ValidHeaderSourceStrongEnumerationTrace (n : Nat) (mode : String) (result : Int) : Prop :=
  ∃ masks, validHeaderSourceActualIterMasks n=some masks ∧ ValidHeaderSourceStrongCountTrace n mode masks 0 result

theorem valid_header_source_strong_enumeration_ENTIRE_source_evaluator_iff (n : Nat) (positive : 0<n) (mode : String) (result : Int) :
    validHeaderSourceStrongEnumeration n positive mode=some result ↔ ValidHeaderSourceStrongEnumerationTrace n mode result := by
  constructor
  · intro native
    cases iterator : validHeaderSourceActualIterMasks n with
    | none =>
        simp only [validHeaderSourceStrongEnumeration,iterator,Option.bind_none] at native
        cases native
    | some masks =>
        have count : validHeaderSourceStrongCountFrom n positive mode masks 0=some result := by
          simpa only [validHeaderSourceStrongEnumeration,iterator,Option.bind_some] using native
        exact ⟨masks,iterator,(valid_header_source_strong_count_from_ENTIRE_source_evaluator_iff n positive mode masks 0 result).mp count⟩
  · rintro ⟨masks,iterator,trace⟩
    have count := (valid_header_source_strong_count_from_ENTIRE_source_evaluator_iff n positive mode masks 0 result).mpr trace
    simp only [validHeaderSourceStrongEnumeration,iterator,Option.bind_some]
    exact count

inductive ValidHeaderSourceStrongBodyTrace (n : Nat) (mode : String) (before : StandaloneValidHeaderSharedCaches) :
    Int → StandaloneValidHeaderSharedCaches → Prop
  | zero (empty : n=0) : ValidHeaderSourceStrongBodyTrace n mode before 1 before
  | someBranch (nonzero : n≠0) (someMode : mode="some") (value : Int) (after : StandaloneValidHeaderSharedCaches)
      (call : standaloneValidHeaderSharedSomeQuery (List.replicate n 1) before=(some value,after)) :
      ValidHeaderSourceStrongBodyTrace n mode before value after
  | enumeration (positive : 0<n) (notSome : mode≠"some") (value : Int)
      (trace : ValidHeaderSourceStrongEnumerationTrace n mode value) :
      ValidHeaderSourceStrongBodyTrace n mode before value before

theorem valid_header_source_strong_body_ENTIRE_source_evaluator_iff (n : Nat) (mode : String)
    (before after : StandaloneValidHeaderSharedCaches) (value : Int) :
    validHeaderSourceStrongBody n mode before=(some value,after) ↔ ValidHeaderSourceStrongBodyTrace n mode before value after := by
  constructor
  · intro native
    by_cases zero : n=0
    · have actual : (some (1:Int),before)=(some value,after) := by
        simpa only [validHeaderSourceStrongBody,dite_eq_left zero] using native
      have count : (1:Int)=value := Option.some.inj (congrArg Prod.fst actual)
      have state : before=after := congrArg Prod.snd actual
      subst value
      subst after
      exact .zero zero
    · by_cases someMode : mode="some"
      · have call : standaloneValidHeaderSharedSomeQuery (List.replicate n 1) before=(some value,after) := by
          simpa only [validHeaderSourceStrongBody,dite_eq_right zero,ite_eq_left someMode] using native
        exact .someBranch zero someMode value after call
      · have actual : (validHeaderSourceStrongEnumeration n (by omega) mode,before)=(some value,after) := by
          simpa only [validHeaderSourceStrongBody,dite_eq_right zero,ite_eq_right someMode] using native
        have call := congrArg Prod.fst actual
        have state : before=after := congrArg Prod.snd actual
        subst after
        exact .enumeration (by omega) someMode value
          ((valid_header_source_strong_enumeration_ENTIRE_source_evaluator_iff n (by omega) mode value).mp call)
  · intro trace
    cases trace with
    | zero empty =>
        rw [validHeaderSourceStrongBody,dite_eq_left empty]
    | someBranch nonzero someMode value after call =>
        rw [validHeaderSourceStrongBody,dite_eq_right nonzero,ite_eq_left someMode]
        exact call
    | enumeration positive notSome value execution =>
        rw [validHeaderSourceStrongBody,dite_eq_right (by omega),ite_eq_right notSome]
        exact Prod.ext ((valid_header_source_strong_enumeration_ENTIRE_source_evaluator_iff n positive mode value).mpr execution) rfl

inductive ValidHeaderSourceStrongCachedTrace (n : Nat) (mode : String) (before : StandaloneValidHeaderStrongSomeCaches) :
    Int → StandaloneValidHeaderStrongSomeCaches → Prop
  | hit (value : Int) (found : before.1.lookup (n,mode)=some value) :
      ValidHeaderSourceStrongCachedTrace n mode before value before
  | miss (value : Int) (after : StandaloneValidHeaderSharedCaches) (missing : before.1.lookup (n,mode)=none)
      (body : ValidHeaderSourceStrongBodyTrace n mode before.2 value after) :
      ValidHeaderSourceStrongCachedTrace n mode before value
        (standaloneValidHeaderStrongMemoStore (n,mode) value before.1,after)

theorem valid_header_source_strong_cached_ENTIRE_source_evaluator_iff (n : Nat) (mode : String)
    (before after : StandaloneValidHeaderStrongSomeCaches) (value : Int) :
    validHeaderSourceStrongCachedQuery n mode before=(some value,after) ↔ ValidHeaderSourceStrongCachedTrace n mode before value after := by
  constructor
  · intro native
    cases found : before.1.lookup (n,mode) with
    | some stored =>
        have actual : (some stored,before)=(some value,after) := by
          simpa only [validHeaderSourceStrongCachedQuery,found] using native
        have count : stored=value := Option.some.inj (congrArg Prod.fst actual)
        have state : before=after := congrArg Prod.snd actual
        subst stored
        subst after
        exact .hit value found
    | none =>
        cases body : (validHeaderSourceStrongBody n mode before.2).1 with
        | none =>
            simp only [validHeaderSourceStrongCachedQuery,found,body] at native
            have impossible := congrArg Prod.fst native
            cases impossible
        | some stored =>
            have actual : (some stored,(standaloneValidHeaderStrongMemoStore (n,mode) stored before.1,
                (validHeaderSourceStrongBody n mode before.2).2))=(some value,after) := by
              simpa only [validHeaderSourceStrongCachedQuery,found,body] using native
            have count : stored=value := Option.some.inj (congrArg Prod.fst actual)
            have state : (standaloneValidHeaderStrongMemoStore (n,mode) stored before.1,
                (validHeaderSourceStrongBody n mode before.2).2)=after := congrArg Prod.snd actual
            subst stored
            subst after
            have call : validHeaderSourceStrongBody n mode before.2=
                (some value,(validHeaderSourceStrongBody n mode before.2).2) := Prod.ext body rfl
            exact .miss value _ found ((valid_header_source_strong_body_ENTIRE_source_evaluator_iff n mode _ _ value).mp call)
  · intro trace
    cases trace with
    | hit found => rw [validHeaderSourceStrongCachedQuery,found]
    | miss shared missing body =>
        have call := (valid_header_source_strong_body_ENTIRE_source_evaluator_iff n mode _ _ value).mpr body
        simp only [validHeaderSourceStrongCachedQuery,missing,call]

def ValidHeaderSourceSharedStrongFullModels {Other : Type} (state : ValidHeaderSourceSharedT2MState Other) : Prop :=
  ValidHeaderSourceSharedT2MModels state ∧ ValidHeaderSourceStrongFullCachesModels state.t2m

def validHeaderSourceSharedStrongQuery {Other : Type} (n : Nat) (mode : String)
    (state : ValidHeaderSourceSharedT2MState Other) : Option Int × ValidHeaderSourceSharedT2MState Other :=
  let result := validHeaderSourceStrongCachedQuery n mode state.t2m
  (result.1,{state with t2m:=result.2})

theorem valid_header_source_shared_strong_ENTIRE_SAME_live_emitted_T2M_views {Other : Type}
    (n : Nat) (mode : String) (state : ValidHeaderSourceSharedT2MState Other) :
    let updated := (validHeaderSourceSharedStrongQuery n mode state).2
    (validHeaderSourceSharedT2MView updated).elections.2.2=(validHeaderSourceStrongCachedQuery n mode state.t2m).2 ∧
      (validHeaderSourceSharedT2MView updated).strong.2=(validHeaderSourceStrongCachedQuery n mode state.t2m).2 := ⟨rfl,rfl⟩

theorem valid_header_source_shared_strong_ENTIRE_ALL_modes_original_counts_and_context {Other : Type}
    (n : Nat) (mode : String) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceSharedStrongFullModels state) :
    (validHeaderSourceSharedStrongQuery n mode state).1=some (validHeaderSourceStrongLiteralValue n mode) ∧
      ValidHeaderSourceSharedStrongFullModels (validHeaderSourceSharedStrongQuery n mode state).2 := by
  have result := valid_header_source_strong_cached_ENTIRE_ALL_modes_original_counts_and_context n mode state.t2m models.2
  have someSlice := valid_header_source_strong_full_models_ENTIRE_protected_some_slice _ result.2
  exact ⟨result.1,⟨models.1.1,models.1.2.1,models.1.2.2.1,someSlice,models.1.2.2.2.2.1,models.1.2.2.2.2.2⟩,result.2⟩

theorem valid_header_source_shared_strong_ENTIRE_cold_models {Other : Type} :
    ValidHeaderSourceSharedStrongFullModels (validHeaderSourceSharedT2MInitial (Other:=Other)) := by
  refine ⟨valid_header_source_shared_T2M_ENTIRE_cold_models,?_⟩
  exact valid_header_source_strong_full_caches_ENTIRE_cold_models

/-- ENTIRE actual strong-header count wrapper and literal public cache:
all-order original graph count, native source trace, all mode keys and live
shared context. This does not close unrelated globals/release review. -/
theorem valid_header_source_strong_cached_ENTIRE_original_count_PROGRAM_port (n : Nat) (mode : String)
    (before : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels before) :
    ∃ after, validHeaderSourceStrongCachedQuery n mode before=(some (validHeaderSourceStrongLiteralValue n mode),after) ∧
      ValidHeaderSourceStrongCachedTrace n mode before (validHeaderSourceStrongLiteralValue n mode) after ∧
      ValidHeaderSourceStrongFullCachesModels after := by
  have result := valid_header_source_strong_cached_ENTIRE_ALL_modes_original_counts_and_context n mode before models
  have native : validHeaderSourceStrongCachedQuery n mode before=
      (some (validHeaderSourceStrongLiteralValue n mode),(validHeaderSourceStrongCachedQuery n mode before).2) := Prod.ext result.1 rfl
  exact ⟨_,native,(valid_header_source_strong_cached_ENTIRE_source_evaluator_iff n mode before _ _).mp native,result.2⟩

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

theorem valid_header_source_strong_some_ENTIRE_protected_adapter_full_context (n : Nat)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderStrongSomeCachedQuery n caches).2 := by
  rw [← valid_header_source_strong_cached_ENTIRE_same_some_adapter]
  exact (valid_header_source_strong_cached_ENTIRE_ALL_modes_original_counts_and_context n "some" caches models).2

theorem valid_header_source_election_callback_ENTIRE_full_context (mode : ElectionMode) (n : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : ValidHeaderSourceStrongFullCachesModels state.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderElectionCallback mode n state).2.2 := by
  cases mode with
  | every => exact models
  | some => exact valid_header_source_strong_some_ENTIRE_protected_adapter_full_context n state.2 models

theorem valid_header_source_election_callback_run_ENTIRE_full_context (mode : ElectionMode) (indices : List Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : ValidHeaderSourceStrongFullCachesModels state.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderElectionCallbackRun mode indices state).2.2 := by
  induction indices generalizing state with
  | nil => exact models
  | cons n indices ih =>
      exact ih _ (valid_header_source_election_callback_ENTIRE_full_context mode n state models)

theorem valid_header_source_election_vmode_ENTIRE_full_context (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : ValidHeaderSourceStrongFullCachesModels state.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderElectionVmode mode bound state).2.2 :=
  valid_header_source_election_callback_run_ENTIRE_full_context mode (List.range' 1 bound) state models

theorem valid_header_source_election_signed_compute_ENTIRE_full_context (mode : ElectionMode) (n : Int)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : ValidHeaderSourceStrongFullCachesModels state.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderElectionSignedCompute mode n state).2.2 :=
  valid_header_source_election_vmode_ENTIRE_full_context mode n.toNat state models

theorem valid_header_source_election_raw_body_ENTIRE_full_context (n : Int) (mode : String)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : ValidHeaderSourceStrongFullCachesModels state.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderElectionRawBody n mode state).2.2 := by
  unfold standaloneValidHeaderElectionRawBody
  split
  · exact models
  · cases parsed : standaloneValidHeaderElectionParseMode mode with
    | none => exact models
    | some value => exact valid_header_source_election_signed_compute_ENTIRE_full_context value n state models

theorem valid_header_source_election_cached_ENTIRE_full_context (n : Int) (mode : String)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : ValidHeaderSourceStrongFullCachesModels caches.2.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderElectionCountQuery n mode caches).2.2.2 := by
  unfold standaloneValidHeaderElectionCountQuery
  cases found : caches.1.lookup (n,mode) with
  | some value => exact models
  | none =>
      have body := valid_header_source_election_raw_body_ENTIRE_full_context n mode caches.2 models
      dsimp only
      cases outcome : (standaloneValidHeaderElectionRawBody n mode caches.2).1 with
      | error payload => exact body
      | ok value => exact body

theorem valid_header_source_election_requests_ENTIRE_full_context (keys : List StandaloneValidHeaderElectionCountKey)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : ValidHeaderSourceStrongFullCachesModels caches.2.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderElectionCountRequests keys caches).2.2.2 := by
  induction keys generalizing caches with
  | nil => exact models
  | cons key keys ih => exact ih _ (valid_header_source_election_cached_ENTIRE_full_context key.1 key.2 caches models)

theorem valid_header_source_election_integer_sequence_ENTIRE_full_context (mode : ElectionMode) (nmax : Int)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : ValidHeaderSourceStrongFullCachesModels caches.2.2) :
    ValidHeaderSourceStrongFullCachesModels (oeisLabeledElectionIntegerSequence mode nmax caches).2.2.2 := by
  unfold oeisLabeledElectionIntegerSequence
  split
  · exact models
  · exact valid_header_source_election_requests_ENTIRE_full_context _ caches models

theorem valid_header_source_two_frontend_ENTIRE_full_context (n : Nat)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderStrongTwoFrontend n caches).2 := by
  have result := standalone_valid_header_strong_two_frontend_models n caches
    (valid_header_source_strong_full_models_ENTIRE_protected_some_slice caches models)
  exact ⟨models.1,result.2.2⟩

theorem valid_header_source_frontend_request_ENTIRE_full_context (request : StandaloneValidHeaderStrongFrontendRequest)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderStrongFrontendRequestQuery request caches).2 := by
  cases request with
  | some n => exact valid_header_source_strong_some_ENTIRE_protected_adapter_full_context n caches models
  | two n => exact valid_header_source_two_frontend_ENTIRE_full_context n caches models

theorem valid_header_source_frontend_requests_ENTIRE_full_context (requests : List StandaloneValidHeaderStrongFrontendRequest)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderStrongFrontendRequests requests caches).2 := by
  induction requests generalizing caches with
  | nil => exact models
  | cons request requests ih => exact ih _ (valid_header_source_frontend_request_ENTIRE_full_context request caches models)

theorem valid_header_source_some_integer_sequence_ENTIRE_full_context (nmax : Int)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    ValidHeaderSourceStrongFullCachesModels (oeisStrongSomeHeaderIntegerSequence nmax caches).2 := by
  unfold oeisStrongSomeHeaderIntegerSequence
  split
  · exact models
  · exact valid_header_source_frontend_requests_ENTIRE_full_context _ caches models

theorem valid_header_source_two_integer_sequence_ENTIRE_full_context (nmax : Int)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : ValidHeaderSourceStrongFullCachesModels caches) :
    ValidHeaderSourceStrongFullCachesModels (oeisStrongTwoHeadersIntegerSequence nmax caches).2 := by
  unfold oeisStrongTwoHeadersIntegerSequence
  split
  · exact models
  · exact valid_header_source_frontend_requests_ENTIRE_full_context _ caches models

theorem valid_header_source_no_query_ENTIRE_full_context (n : Nat)
    (caches : StandaloneValidHeaderNoStrongCaches) (models : ValidHeaderSourceStrongFullCachesModels caches.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderNoStrongQuery n caches).2.2 :=
  valid_header_source_strong_some_ENTIRE_protected_adapter_full_context n caches.2 models

theorem valid_header_source_no_requests_ENTIRE_full_context (requests : List Nat)
    (caches : StandaloneValidHeaderNoStrongCaches) (models : ValidHeaderSourceStrongFullCachesModels caches.2) :
    ValidHeaderSourceStrongFullCachesModels (standaloneValidHeaderNoStrongRequests requests caches).2.2 := by
  induction requests generalizing caches with
  | nil => exact models
  | cons n requests ih => exact ih _ (valid_header_source_no_query_ENTIRE_full_context n caches models)

theorem valid_header_source_no_integer_sequence_ENTIRE_full_context (nmax : Int)
    (caches : StandaloneValidHeaderNoStrongCaches) (models : ValidHeaderSourceStrongFullCachesModels caches.2) :
    ValidHeaderSourceStrongFullCachesModels (oeisStrongNoHeaderIntegerSequence nmax caches).2.2 := by
  unfold oeisStrongNoHeaderIntegerSequence
  split
  · exact models
  · exact valid_header_source_no_requests_ENTIRE_full_context _ caches models

/-- The actual selected caller's emitted context retains EVERY mode key,
including the modes unused by that caller. No independent cache equality. -/
theorem valid_header_source_shared_selector_ENTIRE_emitted_full_context {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceStrongFullCachesModels state.t2m) (values : List Int)
    (updated : ValidHeaderSourceSharedT2MState Other) (run : validHeaderSourceSharedT2MQuery key nmax state=some (values,updated)) :
    ValidHeaderSourceStrongFullCachesModels updated.t2m := by
  cases key with
  | electionSome =>
      cases Option.some.inj run
      exact valid_header_source_election_integer_sequence_ENTIRE_full_context .some nmax _ models
  | electionEvery =>
      cases Option.some.inj run
      exact valid_header_source_election_integer_sequence_ENTIRE_full_context .every nmax _ models
  | strongSome =>
      cases Option.some.inj run
      exact valid_header_source_some_integer_sequence_ENTIRE_full_context nmax _ models
  | strongNo =>
      cases Option.some.inj run
      exact valid_header_source_no_integer_sequence_ENTIRE_full_context nmax _ models
  | strongTwo =>
      cases Option.some.inj run
      exact valid_header_source_two_integer_sequence_ENTIRE_full_context nmax _ models
  | selfcore =>
      change Option.map _ (selfcoreSourceActualIntegerSequence nmax state.selfcore)=some (values,updated) at run
      obtain ⟨result,_,same⟩ := Option.map_eq_some_iff.mp run
      cases same
      exact models

theorem valid_header_source_shared_selector_ENTIRE_ALL_six_counts_and_full_context {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceSharedStrongFullModels state) :
    ∃ values updated, validHeaderSourceSharedT2MQuery key nmax state=some (values,updated) ∧
      values=(List.range' (validHeaderCompleteSelectorOffset key)
        (nmax.toNat+1-validHeaderCompleteSelectorOffset key)).map
          (fun n => (validHeaderCompleteSelectorNumber key n : Int)) ∧
      ValidHeaderSourceSharedStrongFullModels updated := by
  obtain ⟨values,updated,run,counted,valid⟩ :=
    valid_header_source_shared_T2M_ENTIRE_ALL_six_original_counts key nmax state models.1
  exact ⟨values,updated,run,counted,valid,
    valid_header_source_shared_selector_ENTIRE_emitted_full_context key nmax state models.2 values updated run⟩

/-- Raw integer/string election caller, using the SAME live source fields.
The already proved zero-before-mode-error ordering is retained. -/
def validHeaderSourceSharedElectionQuery {Other : Type} (n : Int) (mode : String)
    (state : ValidHeaderSourceSharedT2MState Other) : Except String Int × ValidHeaderSourceSharedT2MState Other :=
  let result := standaloneValidHeaderElectionCountQuery n mode (state.electionMemo,(state.everywhere,state.t2m))
  (result.1,{state with electionMemo:=result.2.1,everywhere:=result.2.2.1,t2m:=result.2.2.2})

theorem valid_header_source_shared_election_ENTIRE_raw_counts_and_full_context {Other : Type}
    (n : Int) (mode : String) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceSharedStrongFullModels state) :
    (validHeaderSourceSharedElectionQuery n mode state).1=standaloneValidHeaderElectionRawExpected n mode ∧
      ValidHeaderSourceSharedStrongFullModels (validHeaderSourceSharedElectionQuery n mode state).2 := by
  have oldModels : StandaloneValidHeaderElectionCountCachesModels (state.electionMemo,(state.everywhere,state.t2m)) :=
    ⟨models.1.1,models.1.2.1,models.1.2.2.2.1⟩
  have result := standalone_valid_header_election_count_query_models n mode _ oldModels
  have full := valid_header_source_election_cached_ENTIRE_full_context n mode
    (state.electionMemo,(state.everywhere,state.t2m)) models.2
  exact ⟨result.1,⟨result.2.1,result.2.2.1,models.1.2.2.1,result.2.2.2,
    models.1.2.2.2.2.1,models.1.2.2.2.2.2⟩,full⟩

theorem valid_header_source_shared_election_ENTIRE_invalid_payload_no_write {Other : Type}
    (n : Int) (nonzero : n≠0) (mode : String) (invalid : standaloneValidHeaderElectionParseMode mode=none)
    (state : ValidHeaderSourceSharedT2MState Other) (models : ValidHeaderSourceSharedStrongFullModels state) :
    validHeaderSourceSharedElectionQuery n mode state=(.error mode,state) := by
  have oldModels : StandaloneValidHeaderElectionCountCachesModels (state.electionMemo,(state.everywhere,state.t2m)) :=
    ⟨models.1.1,models.1.2.1,models.1.2.2.2.1⟩
  unfold validHeaderSourceSharedElectionQuery
  rw [standalone_valid_header_election_count_query_invalid_uncached n nonzero mode invalid _ oldModels]

theorem valid_header_source_shared_selector_ENTIRE_literal_known_full_context {Other : Type}
    (name : String) (offset : Nat) (known : standaloneValidHeaderSourceOffsets.lookup name=some offset)
    (nmax : Int) (state : ValidHeaderSourceSharedT2MState Other) (models : ValidHeaderSourceSharedStrongFullModels state) :
    ∃ key values updated, validHeaderCompleteSelectorDictionary.lookup name=some key ∧
      validHeaderCompleteSelectorOffset key=offset ∧
      validHeaderSourceSharedT2MSelector name nmax state=some (.ok (values,updated)) ∧
      values=(List.range' offset (nmax.toNat+1-offset)).map
        (fun n => (validHeaderCompleteSelectorNumber key n : Int)) ∧
      ValidHeaderSourceSharedStrongFullModels updated := by
  rw [valid_header_complete_selector_dictionary_lookup] at known
  cases found : validHeaderCompleteSelectorDictionary.lookup name with
  | none => simp only [found,Option.map_none] at known; cases known
  | some key =>
      have same : validHeaderCompleteSelectorOffset key=offset := by
        simpa only [found,Option.map_some,Option.some.injEq] using known
      obtain ⟨values,updated,run,counted,valid⟩ :=
        valid_header_source_shared_selector_ENTIRE_ALL_six_counts_and_full_context key nmax state models
      refine ⟨key,values,updated,rfl,same,?_,same ▸ counted,valid⟩
      simp only [validHeaderSourceSharedT2MSelector,found,run,Option.map_some]

/-- Histories of actual public calls, including caught source errors.
This is composition of callers, not a new grammar or a whole PROGRAM gate. -/
inductive ValidHeaderSourceSharedCallerRequest where
  | strong (n : Nat) (mode : String)
  | election (n : Int) (mode : String)
  | sequence (name : String) (nmax : Int)

noncomputable def validHeaderSourceSharedCallerExpected : ValidHeaderSourceSharedCallerRequest → Except String (List Int)
  | .strong n mode => .ok [validHeaderSourceStrongLiteralValue n mode]
  | .election n mode => match standaloneValidHeaderElectionRawExpected n mode with
      | .error payload => .error payload
      | .ok value => .ok [value]
  | .sequence name nmax => match validHeaderCompleteSelectorDictionary.lookup name with
      | none => .error ("unknown valid-header sequence: "++name)
      | some key => .ok ((List.range' (validHeaderCompleteSelectorOffset key)
          (nmax.toNat+1-validHeaderCompleteSelectorOffset key)).map
            (fun n => (validHeaderCompleteSelectorNumber key n : Int)))

def validHeaderSourceSharedCallerQuery {Other : Type} : ValidHeaderSourceSharedCallerRequest →
    ValidHeaderSourceSharedT2MState Other → Option (Except String (List Int) × ValidHeaderSourceSharedT2MState Other)
  | .strong n mode,state =>
      let result := validHeaderSourceSharedStrongQuery n mode state
      result.1.map (fun value => (.ok [value],result.2))
  | .election n mode,state =>
      let result := validHeaderSourceSharedElectionQuery n mode state
      some ((match result.1 with | .error payload => .error payload | .ok value => .ok [value]),result.2)
  | .sequence name nmax,state => match validHeaderCompleteSelectorDictionary.lookup name with
      | none => some (.error ("unknown valid-header sequence: "++name),state)
      | some key => (validHeaderSourceSharedT2MQuery key nmax state).map (fun result => (.ok result.1,result.2))

theorem valid_header_source_shared_caller_ENTIRE_original_counts_and_full_context {Other : Type}
    (request : ValidHeaderSourceSharedCallerRequest) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceSharedStrongFullModels state) :
    ∃ updated, validHeaderSourceSharedCallerQuery request state=some (validHeaderSourceSharedCallerExpected request,updated) ∧
      ValidHeaderSourceSharedStrongFullModels updated := by
  cases request with
  | strong n mode =>
      have result := valid_header_source_shared_strong_ENTIRE_ALL_modes_original_counts_and_context n mode state models
      refine ⟨_,?_,result.2⟩
      simp only [validHeaderSourceSharedCallerQuery,validHeaderSourceSharedCallerExpected,result.1,Option.map_some]
  | election n mode =>
      have result := valid_header_source_shared_election_ENTIRE_raw_counts_and_full_context n mode state models
      refine ⟨_,?_,result.2⟩
      simp only [validHeaderSourceSharedCallerQuery,validHeaderSourceSharedCallerExpected,result.1]
  | sequence name nmax =>
      cases found : validHeaderCompleteSelectorDictionary.lookup name with
      | none =>
          refine ⟨state,?_,models⟩
          simp only [validHeaderSourceSharedCallerQuery,validHeaderSourceSharedCallerExpected,found]
      | some key =>
          obtain ⟨values,updated,run,counted,valid⟩ :=
            valid_header_source_shared_selector_ENTIRE_ALL_six_counts_and_full_context key nmax state models
          refine ⟨updated,?_,valid⟩
          simp only [validHeaderSourceSharedCallerQuery,validHeaderSourceSharedCallerExpected,found,run,Option.map_some,counted]

def validHeaderSourceSharedCallerRequests {Other : Type} : List ValidHeaderSourceSharedCallerRequest →
    ValidHeaderSourceSharedT2MState Other → Option (List (Except String (List Int)) × ValidHeaderSourceSharedT2MState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceSharedCallerQuery request state).bind
      (fun first => (validHeaderSourceSharedCallerRequests rest first.2).map
        (fun later => (first.1::later.1,later.2)))

/-- ENTIRE arbitrary warm/cold cross-family histories: raw mode counts,
signed elections, all six literal selectors and errors, ONE live T2M,
with the full literal-mode memo invariant at EVERY call boundary. -/
theorem valid_header_source_shared_callers_ENTIRE_ALL_mixed_family_counts_and_full_context {Other : Type}
    (requests : List ValidHeaderSourceSharedCallerRequest) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceSharedStrongFullModels state) :
    ∃ values updated, validHeaderSourceSharedCallerRequests requests state=some (values,updated) ∧
      values=requests.map validHeaderSourceSharedCallerExpected ∧
      ValidHeaderSourceSharedStrongFullModels updated ∧
      (validHeaderSourceSharedT2MView updated).elections.2.2=updated.t2m ∧
      (validHeaderSourceSharedT2MView updated).strong.2=updated.t2m := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,rfl,models,rfl,rfl⟩
  | cons request rest ih =>
      obtain ⟨next,run,valid⟩ := valid_header_source_shared_caller_ENTIRE_original_counts_and_full_context request state models
      obtain ⟨later,updated,executed,total,finalModels,aliases⟩ := ih next valid
      refine ⟨validHeaderSourceSharedCallerExpected request::later,updated,?_,?_,finalModels,aliases⟩
      · simp only [validHeaderSourceSharedCallerRequests,run,Option.bind_some,executed,Option.map_some]
      · rw [List.map_cons,total]

theorem valid_header_source_shared_callers_ENTIRE_cold_mixed_family_counts {Other : Type}
    (requests : List ValidHeaderSourceSharedCallerRequest) :
    ∃ values updated, validHeaderSourceSharedCallerRequests requests (validHeaderSourceSharedT2MInitial (Other:=Other))=some (values,updated) ∧
      values=requests.map validHeaderSourceSharedCallerExpected ∧
      ValidHeaderSourceSharedStrongFullModels updated ∧
      (validHeaderSourceSharedT2MView updated).elections.2.2=updated.t2m ∧
      (validHeaderSourceSharedT2MView updated).strong.2=updated.t2m :=
  valid_header_source_shared_callers_ENTIRE_ALL_mixed_family_counts_and_full_context requests _
    valid_header_source_shared_strong_ENTIRE_cold_models

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Run the imported DAG evaluator on the d view of the ONE source FMM
dictionary, retaining s/m3/sm3 and every foreign namespace on return. -/
def validHeaderSourceImportedDAGQuery {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMSMSharedCache Other :=
  let before := standaloneValidHeaderFMMSharedProject cache
  let result := standaloneEverywhereDAGSourceQuery n before.dag
  (result.1,standaloneValidHeaderFMMCacheAssemble (result.2.map (fun e => (e.1.2,e.2)))
    before.ssd (standaloneValidHeaderFMMCacheForeign cache))

theorem valid_header_source_imported_DAG_ENTIRE_native_output_and_emitted_view {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    (validHeaderSourceImportedDAGQuery n cache).1=
        (standaloneEverywhereDAGSourceQuery n (standaloneValidHeaderFMMSharedProject cache).dag).1 ∧
      standaloneValidHeaderFMMSharedProject (validHeaderSourceImportedDAGQuery n cache).2=
        ⟨(standaloneEverywhereDAGSourceQuery n (standaloneValidHeaderFMMSharedProject cache).dag).2,
          (standaloneValidHeaderFMMSharedProject cache).ssd⟩ := by
  refine ⟨rfl,?_⟩
  have dag := standalone_everywhere_dag_source_query_count_models n
    (standaloneValidHeaderFMMSharedProject cache).dag models.1.1.1.1
  exact standalone_valid_header_fmm_shared_project_assembled
    ⟨(standaloneEverywhereDAGSourceQuery n (standaloneValidHeaderFMMSharedProject cache).dag).2,
      (standaloneValidHeaderFMMSharedProject cache).ssd⟩ ⟨dag.2,models.1.1.1.2⟩ cache

theorem valid_header_source_imported_DAG_ENTIRE_original_counts_and_full_namespace_models {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneEverywhereDAGCountModels n (validHeaderSourceImportedDAGQuery n cache).1 ∧
      StandaloneValidHeaderFMMSMCacheModels (validHeaderSourceImportedDAGQuery n cache).2 := by
  have dag := standalone_everywhere_dag_source_query_count_models n
    (standaloneValidHeaderFMMSharedProject cache).dag models.1.1.1.1
  exact ⟨dag.1,standalone_valid_header_selfcore_SSD_assemble_complete_SM_models
    ⟨_,(standaloneValidHeaderFMMSharedProject cache).ssd⟩ ⟨dag.2,models.1.1.1.2⟩ cache models⟩

theorem valid_header_source_imported_DAG_ENTIRE_foreign_lookup {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : String × Nat) (foreign : key.1≠"d") :
    (validHeaderSourceImportedDAGQuery n cache).2.lookup key=cache.lookup key := by
  rcases key with ⟨tag,m⟩
  change (standaloneValidHeaderFMMCacheAssemble _ _ (standaloneValidHeaderFMMCacheForeign cache)).lookup (tag,m)=_
  unfold standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append,List.lookup_append,standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_foreign_lookup]
  by_cases single : tag="s"
  · subst tag
    simpa [standaloneValidHeaderFMMSharedProject] using
      standalone_valid_header_fmm_cache_view_lookup "s" cache models.1.1.2.2 m
  · simp only [ite_eq_right foreign,ite_eq_right single,
      ite_eq_right (show ¬(tag="d" ∨ tag="s") from fun hit => hit.elim foreign single),Option.none_or]

/-- Imported count_labeled_flat_strong uses the SAME dictionary, not a
second independently initialized DAG cache. Positive size is its source domain. -/
def validHeaderSourceImportedFlatStrongQuery {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Int × StandaloneValidHeaderFMMSMSharedCache Other :=
  let before := standaloneValidHeaderFMMSharedProject cache
  let result := standaloneEverywhereFlatStrongQuery n before.dag
  (result.1,standaloneValidHeaderFMMCacheAssemble (result.2.map (fun e => (e.1.2,e.2)))
    before.ssd (standaloneValidHeaderFMMCacheForeign cache))

theorem valid_header_source_imported_FS_ENTIRE_actual_selfcore_alias {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    validHeaderSourceImportedFlatStrongQuery (s+1) cache=standaloneValidHeaderSelfcoreFSSharedQuery s cache := rfl

theorem valid_header_source_imported_FS_ENTIRE_original_count_and_full_namespace_models {Other : Type} (n : Nat)
    (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    (validHeaderSourceImportedFlatStrongQuery n cache).1=(FlatStrongNumber n : Int) ∧
      StandaloneValidHeaderFMMSMCacheModels (validHeaderSourceImportedFlatStrongQuery n cache).2 := by
  have index : n-1+1=n := by omega
  rw [← index,valid_header_source_imported_FS_ENTIRE_actual_selfcore_alias]
  exact standalone_valid_header_selfcore_FS_WHOLE_count_and_SM_models (n-1) cache models

theorem valid_header_source_imported_FS_ENTIRE_native_output_and_emitted_view {Other : Type} (n : Nat)
    (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    (validHeaderSourceImportedFlatStrongQuery n cache).1=
        (standaloneEverywhereFlatStrongQuery n (standaloneValidHeaderFMMSharedProject cache).dag).1 ∧
      standaloneValidHeaderFMMSharedProject (validHeaderSourceImportedFlatStrongQuery n cache).2=
        ⟨(standaloneEverywhereFlatStrongQuery n (standaloneValidHeaderFMMSharedProject cache).dag).2,
          (standaloneValidHeaderFMMSharedProject cache).ssd⟩ := by
  refine ⟨rfl,?_⟩
  have result := standalone_everywhere_flat_strong_query_models n positive
    (standaloneValidHeaderFMMSharedProject cache).dag models.1.1.1.1
  exact standalone_valid_header_fmm_shared_project_assembled
    ⟨(standaloneEverywhereFlatStrongQuery n (standaloneValidHeaderFMMSharedProject cache).dag).2,
      (standaloneValidHeaderFMMSharedProject cache).ssd⟩ ⟨result.2,models.1.1.1.2⟩ cache

theorem valid_header_source_imported_DAG_ENTIRE_literal_namespace_lookup {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    Option.map Sum.inl ((standaloneValidHeaderFMMSharedProject cache).dag.lookup ("d",n))=cache.lookup ("d",n) := by
  have encoded (entries : List (Nat × StandaloneEverywhereDAGTable)) :
      (entries.map (fun e => (("d",e.1),e.2))).lookup ("d",n)=entries.lookup n := by
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
        rcases entry with ⟨m,table⟩
        by_cases hit : n=m
        · subst m;simp
        · have miss : (("d":String),n)≠("d",m) := by intro same;exact hit (Prod.mk.inj same).2
          simp [List.lookup_cons,beq_eq_false_iff_ne.mpr hit,beq_eq_false_iff_ne.mpr miss,ih]
  change Option.map Sum.inl (((standaloneValidHeaderFMMCacheView "d" cache).map
    (fun e => (("d",e.1),e.2))).lookup ("d",n))=_
  rw [encoded]
  exact standalone_valid_header_fmm_cache_view_lookup "d" cache models.1.1.2.1 n

theorem valid_header_source_imported_DAG_ENTIRE_original_hit_and_ALL_lookup_unchanged {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache)
    (table : StandaloneEverywhereDAGTable) (found : cache.lookup ("d",n)=some (Sum.inl table)) :
    (validHeaderSourceImportedDAGQuery n cache).1=table ∧
      ∀ key, (validHeaderSourceImportedDAGQuery n cache).2.lookup key=cache.lookup key := by
  have mapped := (valid_header_source_imported_DAG_ENTIRE_literal_namespace_lookup n cache models).trans found
  have projected : (standaloneValidHeaderFMMSharedProject cache).dag.lookup ("d",n)=some table := by
    cases observed : (standaloneValidHeaderFMMSharedProject cache).dag.lookup ("d",n) with
    | none => simp only [observed,Option.map_none] at mapped; cases mapped
    | some value =>
        have same : value=table := by
          simpa only [observed,Option.map_some,Option.some.injEq,Sum.inl.injEq] using mapped
        rw [← same]
  have hit : standaloneEverywhereDAGSourceQuery n (standaloneValidHeaderFMMSharedProject cache).dag=
      (table,(standaloneValidHeaderFMMSharedProject cache).dag) :=
    standalone_everywhere_dag_cache_hit (n+1) n table _ projected
  unfold validHeaderSourceImportedDAGQuery
  dsimp only
  rw [hit]
  refine ⟨rfl,?_⟩
  intro key
  have pairmap : ((standaloneValidHeaderFMMSharedProject cache).dag.map (fun e => (e.1.2,e.2)))=
      standaloneValidHeaderFMMCacheView "d" cache := by
    simp only [standaloneValidHeaderFMMSharedProject,List.map_map,Function.comp_def]
    rw [show (fun x : Nat × StandaloneEverywhereDAGTable => (x.1,x.2))=id from by
      funext x;cases x;rfl,List.map_id]
  dsimp only
  rw [pairmap]
  exact standalone_valid_header_fmm_shared_dictionary_recovery cache models.1.1.2.1 models.1.1.2.2 key

theorem valid_header_source_imported_DAG_ENTIRE_native_parent_key (n : Nat) (state : StandaloneEverywhereDAGState) :
    (standaloneEverywhereDAGSourceQuery n state).2.lookup ("d",n)=some (standaloneEverywhereDAGSourceQuery n state).1 := by
  unfold standaloneEverywhereDAGSourceQuery
  cases found : state.lookup ("d",n) with
  | some table => simp only [standaloneEverywhereDAGQuery,found]
  | none => simp [standaloneEverywhereDAGQuery,found,standaloneEverywhereDAGStore]

theorem valid_header_source_imported_DAG_ENTIRE_actual_emitted_global_key {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    (validHeaderSourceImportedDAGQuery n cache).2.lookup ("d",n)=some (Sum.inl (validHeaderSourceImportedDAGQuery n cache).1) := by
  have updated := (valid_header_source_imported_DAG_ENTIRE_original_counts_and_full_namespace_models n cache models).2
  rw [← valid_header_source_imported_DAG_ENTIRE_literal_namespace_lookup n _ updated,
    (valid_header_source_imported_DAG_ENTIRE_native_output_and_emitted_view n cache models).2,
    valid_header_source_imported_DAG_ENTIRE_native_parent_key]
  rfl

theorem valid_header_source_imported_FS_ENTIRE_singleton_ALL_lookup_unchanged {Other : Type}
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    (validHeaderSourceImportedFlatStrongQuery 1 cache).1=1 ∧
      ∀ key, (validHeaderSourceImportedFlatStrongQuery 1 cache).2.lookup key=cache.lookup key := by
  unfold validHeaderSourceImportedFlatStrongQuery
  dsimp only
  rw [standalone_everywhere_flat_strong_singleton]
  refine ⟨rfl,?_⟩
  intro key
  have pairmap : ((standaloneValidHeaderFMMSharedProject cache).dag.map (fun e => (e.1.2,e.2)))=
      standaloneValidHeaderFMMCacheView "d" cache := by
    simp only [standaloneValidHeaderFMMSharedProject,List.map_map,Function.comp_def]
    rw [show (fun x : Nat × StandaloneEverywhereDAGTable => (x.1,x.2))=id from by
      funext x;cases x;rfl,List.map_id]
  dsimp only
  rw [pairmap]
  exact standalone_valid_header_fmm_shared_dictionary_recovery cache models.1.1.2.1 models.1.1.2.2 key

theorem valid_header_source_imported_FS_ENTIRE_nontrivial_actual_DAG_alias {Other : Type} (n : Nat)
    (nontrivial : 1<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (validHeaderSourceImportedFlatStrongQuery n cache).2=(validHeaderSourceImportedDAGQuery (n-1) cache).2 := by
  unfold validHeaderSourceImportedFlatStrongQuery standaloneEverywhereFlatStrongQuery
  dsimp only
  rw [ite_eq_right (show n≠1 by omega)]
  rfl

theorem valid_header_source_imported_FS_ENTIRE_actual_child_key_then_imported_DAG_hit {Other : Type} (n : Nat)
    (nontrivial : 1<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let updated := (validHeaderSourceImportedFlatStrongQuery n cache).2
    updated.lookup ("d",n-1)=some (Sum.inl (validHeaderSourceImportedDAGQuery (n-1) cache).1) ∧
      (validHeaderSourceImportedDAGQuery (n-1) updated).1=(validHeaderSourceImportedDAGQuery (n-1) cache).1 ∧
      ∀ key, (validHeaderSourceImportedDAGQuery (n-1) updated).2.lookup key=updated.lookup key := by
  have same := valid_header_source_imported_FS_ENTIRE_nontrivial_actual_DAG_alias n nontrivial cache
  dsimp only
  rw [same]
  have emitted := valid_header_source_imported_DAG_ENTIRE_actual_emitted_global_key (n-1) cache models
  have valid := (valid_header_source_imported_DAG_ENTIRE_original_counts_and_full_namespace_models (n-1) cache models).2
  exact ⟨emitted,valid_header_source_imported_DAG_ENTIRE_original_hit_and_ALL_lookup_unchanged (n-1) _ valid _ emitted⟩

/-- Replace only the ONE FMM field; imported _flat_state, all T2M LRUs,
selfcore closed alphabets and physical-context caches retain their views. -/
theorem valid_header_source_shared_FMM_ENTIRE_replace_models {Other : Type}
    (state : ValidHeaderSourceSharedT2MState Other) (models : ValidHeaderSourceSharedStrongFullModels state)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    ValidHeaderSourceSharedStrongFullModels {state with selfcore:={state.selfcore with tables:=cache}} := by
  refine ⟨⟨models.1.1,models.1.2.1,models.1.2.2.1,models.1.2.2.2.1,?_,models.1.2.2.2.2.2⟩,models.2⟩
  exact ⟨models.1.2.2.2.2.1.1,valid,models.1.2.2.2.2.1.2.2⟩

def validHeaderSourceSharedImportedDAGQuery {Other : Type} (n : Nat) (state : ValidHeaderSourceSharedT2MState Other) :
    StandaloneEverywhereDAGTable × ValidHeaderSourceSharedT2MState Other :=
  let result := validHeaderSourceImportedDAGQuery n state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

def validHeaderSourceSharedImportedFSQuery {Other : Type} (s : Nat) (state : ValidHeaderSourceSharedT2MState Other) :
    Int × ValidHeaderSourceSharedT2MState Other :=
  let result := validHeaderSourceImportedFlatStrongQuery (s+1) state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

theorem valid_header_source_shared_imported_DAG_ENTIRE_original_counts_and_ALL_context {Other : Type} (n : Nat)
    (state : ValidHeaderSourceSharedT2MState Other) (models : ValidHeaderSourceSharedStrongFullModels state) :
    StandaloneEverywhereDAGCountModels n (validHeaderSourceSharedImportedDAGQuery n state).1 ∧
      ValidHeaderSourceSharedStrongFullModels (validHeaderSourceSharedImportedDAGQuery n state).2 := by
  have result := valid_header_source_imported_DAG_ENTIRE_original_counts_and_full_namespace_models
    n state.selfcore.tables models.1.2.2.2.2.1.2.1
  exact ⟨result.1,valid_header_source_shared_FMM_ENTIRE_replace_models state models _ result.2⟩

theorem valid_header_source_shared_imported_FS_ENTIRE_original_count_and_ALL_context {Other : Type} (s : Nat)
    (state : ValidHeaderSourceSharedT2MState Other) (models : ValidHeaderSourceSharedStrongFullModels state) :
    (validHeaderSourceSharedImportedFSQuery s state).1=(FlatStrongNumber (s+1) : Int) ∧
      ValidHeaderSourceSharedStrongFullModels (validHeaderSourceSharedImportedFSQuery s state).2 := by
  have result := valid_header_source_imported_FS_ENTIRE_original_count_and_full_namespace_models
    (s+1) (by omega) state.selfcore.tables models.1.2.2.2.2.1.2.1
  exact ⟨result.1,valid_header_source_shared_FMM_ENTIRE_replace_models state models _ result.2⟩

theorem valid_header_source_shared_imported_FS_ENTIRE_SAME_local_selfcore_live_cache {Other : Type} (s : Nat)
    (state : ValidHeaderSourceSharedT2MState Other) :
    (validHeaderSourceSharedImportedFSQuery s state).1=(standaloneValidHeaderSelfcoreFSSharedQuery s state.selfcore.tables).1 ∧
      (validHeaderSourceSharedImportedFSQuery s state).2.selfcore.tables=
        (standaloneValidHeaderSelfcoreFSSharedQuery s state.selfcore.tables).2 ∧
      (validHeaderSourceSharedImportedFSQuery s state).2.everywhere=state.everywhere ∧
      (validHeaderSourceSharedImportedFSQuery s state).2.t2m=state.t2m ∧
      (validHeaderSourceSharedImportedFSQuery s state).2.selfcore.alphabet=state.selfcore.alphabet ∧
      (validHeaderSourceSharedImportedFSQuery s state).2.selfcore.contexts=state.selfcore.contexts :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Actual source _flat_state and _fmm_state are different dictionaries.
Every election call retains the selfcore/FMM field, including its imports. -/
theorem valid_header_source_shared_election_ENTIRE_FMM_frame {Other : Type} (n : Int) (mode : String)
    (state : ValidHeaderSourceSharedT2MState Other) :
    (validHeaderSourceSharedElectionQuery n mode state).2.selfcore=state.selfcore := rfl

theorem valid_header_source_shared_selector_ENTIRE_nonselfcore_FMM_frame {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (notSelfcore : key≠.selfcore) (nmax : Int)
    (state : ValidHeaderSourceSharedT2MState Other) (values : List Int) (updated : ValidHeaderSourceSharedT2MState Other)
    (run : validHeaderSourceSharedT2MQuery key nmax state=some (values,updated)) :
    updated.selfcore=state.selfcore := by
  cases key with
  | electionSome => cases Option.some.inj run;rfl
  | electionEvery => cases Option.some.inj run;rfl
  | strongSome => cases Option.some.inj run;rfl
  | strongNo => cases Option.some.inj run;rfl
  | strongTwo => cases Option.some.inj run;rfl
  | selfcore => exact False.elim (notSelfcore rfl)

inductive ValidHeaderSourceImportedCallerRequest where
  | dag (n : Nat)
  | flatStrong (s : Nat)
  | caller (request : ValidHeaderSourceSharedCallerRequest)

abbrev ValidHeaderSourceImportedCallerValue :=
  Sum StandaloneEverywhereDAGTable (Sum Int (Except String (List Int)))

noncomputable def ValidHeaderSourceImportedCallerValueModels :
    ValidHeaderSourceImportedCallerRequest → ValidHeaderSourceImportedCallerValue → Prop
  | .dag n,value => ∃ table, value=Sum.inl table ∧ StandaloneEverywhereDAGCountModels n table
  | .flatStrong s,value => value=Sum.inr (Sum.inl (FlatStrongNumber (s+1) : Int))
  | .caller request,value => value=Sum.inr (Sum.inr (validHeaderSourceSharedCallerExpected request))

def validHeaderSourceImportedCallerQuery {Other : Type} : ValidHeaderSourceImportedCallerRequest →
    ValidHeaderSourceSharedT2MState Other → Option (ValidHeaderSourceImportedCallerValue × ValidHeaderSourceSharedT2MState Other)
  | .dag n,state => let result := validHeaderSourceSharedImportedDAGQuery n state
      some (Sum.inl result.1,result.2)
  | .flatStrong s,state => let result := validHeaderSourceSharedImportedFSQuery s state
      some (Sum.inr (Sum.inl result.1),result.2)
  | .caller request,state => (validHeaderSourceSharedCallerQuery request state).map
      (fun result => (Sum.inr (Sum.inr result.1),result.2))

theorem valid_header_source_imported_caller_ENTIRE_original_counts_and_ALL_context {Other : Type}
    (request : ValidHeaderSourceImportedCallerRequest) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceSharedStrongFullModels state) :
    ∃ value updated, validHeaderSourceImportedCallerQuery request state=some (value,updated) ∧
      ValidHeaderSourceImportedCallerValueModels request value ∧ ValidHeaderSourceSharedStrongFullModels updated := by
  cases request with
  | dag n =>
      have result := valid_header_source_shared_imported_DAG_ENTIRE_original_counts_and_ALL_context n state models
      exact ⟨_,_,rfl,⟨_,rfl,result.1⟩,result.2⟩
  | flatStrong s =>
      have result := valid_header_source_shared_imported_FS_ENTIRE_original_count_and_ALL_context s state models
      exact ⟨_,_,rfl,congrArg (fun value : Int => Sum.inr (Sum.inl value)) result.1,result.2⟩
  | caller request =>
      obtain ⟨updated,run,valid⟩ := valid_header_source_shared_caller_ENTIRE_original_counts_and_full_context request state models
      refine ⟨_,updated,?_,rfl,valid⟩
      simp only [validHeaderSourceImportedCallerQuery,run,Option.map_some]

def validHeaderSourceImportedCallerRequests {Other : Type} : List ValidHeaderSourceImportedCallerRequest →
    ValidHeaderSourceSharedT2MState Other → Option (List ValidHeaderSourceImportedCallerValue × ValidHeaderSourceSharedT2MState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceImportedCallerQuery request state).bind
      (fun first => (validHeaderSourceImportedCallerRequests rest first.2).map
        (fun later => (first.1::later.1,later.2)))

inductive ValidHeaderSourceImportedCallerHistoryModels :
    List ValidHeaderSourceImportedCallerRequest → List ValidHeaderSourceImportedCallerValue → Prop
  | nil : ValidHeaderSourceImportedCallerHistoryModels [] []
  | cons {request : ValidHeaderSourceImportedCallerRequest} {requests : List ValidHeaderSourceImportedCallerRequest}
      {value : ValidHeaderSourceImportedCallerValue} {values : List ValidHeaderSourceImportedCallerValue}
      (first : ValidHeaderSourceImportedCallerValueModels request value)
      (later : ValidHeaderSourceImportedCallerHistoryModels requests values) :
      ValidHeaderSourceImportedCallerHistoryModels (request::requests) (value::values)

/-- Arbitrary imported/local public histories use ONE actual d/s/m3/sm3
field. Full original counts and every modeled cache survive each call;
the imported flat dictionary stays a separate field throughout. -/
theorem valid_header_source_imported_callers_ENTIRE_ALL_mixed_original_counts_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceImportedCallerRequest) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceSharedStrongFullModels state) :
    ∃ values updated, validHeaderSourceImportedCallerRequests requests state=some (values,updated) ∧
      ValidHeaderSourceImportedCallerHistoryModels requests values ∧
      ValidHeaderSourceSharedStrongFullModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,ValidHeaderSourceImportedCallerHistoryModels.nil,models⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ :=
        valid_header_source_imported_caller_ENTIRE_original_counts_and_ALL_context request state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih next valid
      refine ⟨first::later,updated,?_,ValidHeaderSourceImportedCallerHistoryModels.cons counted total,lastModels⟩
      simp only [validHeaderSourceImportedCallerRequests,run,Option.bind_some,executed,Option.map_some]

theorem valid_header_source_imported_DAG_ENTIRE_ALL_original_sparse_dictionary_getters {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneEverywhereDAGStored n (validHeaderSourceImportedDAGQuery n cache).1 ∧
      ∀ k l, ((validHeaderSourceImportedDAGQuery n cache).1.lookup (k,l)).getD 0=(DAGSourceSinkNumber n k l : Int) := by
  have stored := (standalone_everywhere_dag_query_stored (n+1) n (by omega)
    (standaloneValidHeaderFMMSharedProject cache).dag models.1.1.1.1.1).1
  have counted := (valid_header_source_imported_DAG_ENTIRE_original_counts_and_full_namespace_models n cache models).1
  have actualStored : StandaloneEverywhereDAGStored n (validHeaderSourceImportedDAGQuery n cache).1 := stored
  refine ⟨actualStored,?_⟩
  intro k l
  rw [← standalone_everywhere_dag_dictionary_lookup _ actualStored.1,
    standalone_everywhere_dag_count_lookup n _ counted,dag_source_sink_table_exact]

theorem valid_header_source_imported_callers_ENTIRE_cold_mixed_original_counts_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceImportedCallerRequest) :
    ∃ values updated, validHeaderSourceImportedCallerRequests requests (validHeaderSourceSharedT2MInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceImportedCallerHistoryModels requests values ∧
      ValidHeaderSourceSharedStrongFullModels updated :=
  valid_header_source_imported_callers_ENTIRE_ALL_mixed_original_counts_and_live_context requests _
    valid_header_source_shared_strong_ENTIRE_cold_models

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Literal Counter initialization followed by subtract, retaining zero
and negative entries and the keys introduced by subtract itself. -/
def validHeaderSourceSubCounter (weights selected : List Nat) : FiniteWeightedTable Nat :=
  standaloneValidHeaderCounterLoop
    (weights.map (fun w => (w,1)) ++ selected.map (fun w => (w,-1))) []

theorem valid_header_source_sub_counter_ENTIRE_unique (weights selected : List Nat) :
    ((validHeaderSourceSubCounter weights selected).map Prod.fst).Nodup :=
  standalone_valid_header_counter_loop_unique _ [] List.nodup_nil

theorem valid_header_source_sub_counter_ENTIRE_actual_signed_read (weights selected : List Nat) (mass : Nat) :
    standaloneCfgDictionaryRead (validHeaderSourceSubCounter weights selected) mass=
      (weights.count mass : Int)-(selected.count mass : Int) := by
  have observed (word : List Nat) (delta : Int) :
      weightedTableObservation (word.map (fun w => (w,delta)))
        (fun w => if w=mass then 1 else 0)=(word.count mass : Int)*delta := by
    simp only [weightedTableObservation,List.map_map,Function.comp_def]
    change (word.map (fun w => delta*(if w=mass then 1 else 0))).sum=_
    induction word with
    | nil => simp
    | cons w word ih =>
        by_cases same : w=mass <;>
          simp [same,ih,Int.add_mul,Int.add_comm]
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (valid_header_source_sub_counter_ENTIRE_unique weights selected)]
  change weightedTableObservation (validHeaderSourceSubCounter weights selected) (fun w => if w=mass then 1 else 0)=_
  rw [validHeaderSourceSubCounter,standalone_valid_header_counter_loop_observation]
  simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.zero_add,List.map_append,List.sum_append]
  change weightedTableObservation (weights.map (fun w => (w,(1:Int)))) (fun w => if w=mass then 1 else 0)+
    weightedTableObservation (selected.map (fun w => (w,(-1:Int)))) (fun w => if w=mass then 1 else 0)=_
  rw [observed,observed]
  omega

def validHeaderSourceSubWord (weights selected : List Nat) : List Nat :=
  let counter := validHeaderSourceSubCounter weights selected
  expandMassHistogram (sortedMassList (counter.map Prod.fst)) id
    (fun mass => (standaloneCfgDictionaryRead counter mass).toNat)

theorem valid_header_source_sub_counter_ENTIRE_absent_read (table : FiniteWeightedTable Nat) (mass : Nat)
    (absent : mass∉table.map Prod.fst) : standaloneCfgDictionaryRead table mass=0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
      have different : entry.1≠mass := by intro same;apply absent;exact List.mem_map.mpr ⟨entry,List.mem_cons_self,same⟩
      rw [standaloneCfgDictionaryRead,ite_eq_right different]
      exact ih (fun member => absent (List.mem_cons_of_mem entry.1 member))

theorem valid_header_source_sub_word_ENTIRE_ALL_counts (weights selected : List Nat) (mass : Nat) :
    (validHeaderSourceSubWord weights selected).count mass=weights.count mass-selected.count mass := by
  let counter := validHeaderSourceSubCounter weights selected
  let keys := sortedMassList (counter.map Prod.fst)
  have unique : keys.Nodup := (sorted_mass_list_permutation _).symm.nodup
    (valid_header_source_sub_counter_ENTIRE_unique weights selected)
  change (expandMassHistogram keys id (fun w => (standaloneCfgDictionaryRead counter w).toNat)).count mass=_
  rw [expand_mass_histogram_count]
  by_cases member : mass∈keys
  · have terms : (keys.map (fun w => if id w=mass then (standaloneCfgDictionaryRead counter w).toNat else 0))=
        keys.map (fun w => if w=mass then (standaloneCfgDictionaryRead counter mass).toNat else 0) := by
      apply List.map_congr_left
      intro w _
      by_cases same : w=mass <;> simp only [id_eq,same,ite_true,ite_false]
    rw [terms,sum_map_single_weight unique mass member]
    have read := valid_header_source_sub_counter_ENTIRE_actual_signed_read weights selected mass
    change (standaloneCfgDictionaryRead counter mass).toNat=_
    dsimp only [counter] at read ⊢
    rw [read]
    omega
  · have absent : mass∉counter.map Prod.fst := fun inside => member ((sorted_mass_list_permutation _).mem_iff.mpr inside)
    have zero := valid_header_source_sub_counter_ENTIRE_absent_read counter mass absent
    have terms : (keys.map (fun w => if id w=mass then (standaloneCfgDictionaryRead counter w).toNat else 0))=keys.map (fun _ => 0) := by
      apply List.map_congr_left
      intro w inside
      rw [ite_eq_right (show id w≠mass from fun same => member (same ▸ inside))]
    rw [terms,sum_map_zero_weights]
    have read := valid_header_source_sub_counter_ENTIRE_actual_signed_read weights selected mass
    change standaloneCfgDictionaryRead counter mass=_ at read
    rw [zero] at read
    omega

theorem valid_header_source_sub_word_ENTIRE_ordered_expansion (keys : List Nat) (counts : Nat → Nat)
    (ordered : keys.Pairwise (· ≤ ·)) : (expandMassHistogram keys id counts).Pairwise (· ≤ ·) := by
  induction keys with
  | nil => exact List.Pairwise.nil
  | cons key keys ih =>
      have bounds := List.pairwise_cons.mp ordered
      change (List.replicate (counts key) key ++ expandMassHistogram keys id counts).Pairwise (· ≤ ·)
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)),ih bounds.2,?_⟩
      intro a member b emitted
      have first := (List.mem_replicate.mp member).2
      obtain ⟨last,inside,present⟩ := List.mem_flatMap.mp emitted
      have second := (List.mem_replicate.mp present).2
      rw [first,second]
      exact bounds.1 last inside

theorem valid_header_source_sub_word_ENTIRE_ordered (weights selected : List Nat) :
    (validHeaderSourceSubWord weights selected).Pairwise (· ≤ ·) :=
  valid_header_source_sub_word_ENTIRE_ordered_expansion _ _ (sorted_mass_list_ordered _)

theorem valid_header_source_sub_word_ENTIRE_compact_remainder_counts (weights selected : List Nat) (mass : Nat) :
    (compactMassRemainder weights selected).count mass=weights.count mass-selected.count mass := by
  rw [compactMassRemainder,(sorted_mass_list_permutation _).count_eq,expand_mass_histogram_count]
  simp only [id_eq]
  by_cases member : mass∈sortedMassValues weights
  · have terms : ((sortedMassValues weights).map (fun w => if w=mass then weights.count w-selected.count w else 0))=
        (sortedMassValues weights).map (fun w => if w=mass then weights.count mass-selected.count mass else 0) := by
      apply List.map_congr_left
      intro w _
      by_cases same : w=mass <;> simp only [same,ite_true,ite_false]
    rw [terms,sum_map_single_weight (sorted_mass_values_nodup weights) mass member]
  · have zero : weights.count mass=0 := List.count_eq_zero.mpr (fun inside => member ((mem_sorted_mass_values weights).mpr inside))
    have terms : ((sortedMassValues weights).map (fun w => if w=mass then weights.count w-selected.count w else 0))=
        (sortedMassValues weights).map (fun _ => 0) := by
      apply List.map_congr_left
      intro w inside
      rw [ite_eq_right (show w≠mass from fun same => member (same ▸ inside))]
    rw [terms,sum_map_zero_weights,zero,Nat.zero_sub]

/-- ENTIRE literal _t2_sub output tuple, including signed subtract,
unknown selected keys, zero/negative counts and actual sorted emission.
The complete tuple equals the protected independent remainder operator. -/
theorem valid_header_source_sub_word_ENTIRE_actual_SOURCE_native_remainder (weights selected : List Nat) :
    validHeaderSourceSubWord weights selected=compactMassRemainder weights selected := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (valid_header_source_sub_word_ENTIRE_ordered weights selected) (sorted_mass_list_ordered _)
  apply List.perm_iff_count.mpr
  intro mass
  exact (valid_header_source_sub_word_ENTIRE_ALL_counts weights selected mass).trans
    (valid_header_source_sub_word_ENTIRE_compact_remainder_counts weights selected mass).symm

/-- Thus every independently chosen physical subset has the EXACT source
remainder word, with every original position retained in its complement. -/
theorem valid_header_source_sub_word_ENTIRE_actual_physical_complement (weights : List Nat)
    (allowed : Fin weights.length → Prop) :
    validHeaderSourceSubWord weights (sortedMassList
        ((subtypeListing (finListing weights.length) allowed).elements.map
          (fun i => weights[i.val.val]'i.val.isLt)))=
      sortedMassList ((subtypeListing (finListing weights.length) (fun i => ¬allowed i)).elements.map
        (fun i => weights[i.val.val]'i.val.isLt)) := by
  rw [valid_header_source_sub_word_ENTIRE_actual_SOURCE_native_remainder]
  exact (compact_counter_remainder_actual weights allowed).symm

theorem valid_header_source_sub_word_ENTIRE_actual_native_call_operator :
    validHeaderSourceSubWord=standaloneValidHeaderSubtract := by
  funext weights selected
  exact (valid_header_source_sub_word_ENTIRE_actual_SOURCE_native_remainder weights selected).trans
    (standalone_valid_header_subtract_exact weights selected).symm

def validHeaderSourceSubsetPairs (weights : List Nat) : List (List Nat × List Nat × Nat) :=
  (standaloneValidHeaderSubs weights).map (fun choice =>
    (choice.1,validHeaderSourceSubWord weights choice.1,choice.2))

theorem valid_header_source_subset_pairs_ENTIRE_actual_native_call_operator :
    validHeaderSourceSubsetPairs=standaloneValidHeaderSubsetPairs := by
  funext weights
  unfold validHeaderSourceSubsetPairs standaloneValidHeaderSubsetPairs
  rw [valid_header_source_sub_word_ENTIRE_actual_native_call_operator]

/-- ENTIRE actual subset/subtract source loop, one term per physical
independent subset with its exact complement and full binomial factor. -/
theorem valid_header_source_subset_pairs_ENTIRE_ALL_physical_position_sum (weights : List Nat)
    (observe : List Nat → List Nat → Int) :
    ((validHeaderSourceSubsetPairs weights).map (fun choice =>
      (choice.2.2 : Int)*observe choice.1 choice.2.1)).sum=
      ((predicateListing (finListing weights.length).elements
        (finListing weights.length).complete).elements.map (fun selected =>
          observe (sortedMassList ((subtypeListing (finListing weights.length) selected).elements.map
            (fun i => weights[i.val.val]'i.val.isLt)))
            (sortedMassList ((subtypeListing (finListing weights.length) (fun i => ¬selected i)).elements.map
              (fun i => weights[i.val.val]'i.val.isLt))))).sum := by
  rw [valid_header_source_subset_pairs_ENTIRE_actual_native_call_operator]
  exact standalone_valid_header_subset_pairs_whole_position_sum weights observe

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Provenance of the actual _selfcore_state dictionary, separate from
its value invariant: only successful five-kind closed calls create keys. -/
def ValidHeaderSourceSelfcoreClosedOwned (state : StandaloneValidHeaderSelfcoreAlphabetState) : Prop :=
  (state.map Prod.fst).Nodup ∧ ∀ entry∈state,
    entry.1.1="closed" ∧ entry.1.2.1∈["A","M","Is","FS","FL"]

def ValidHeaderSourceSelfcoreClosedModels (state : StandaloneValidHeaderSelfcoreAlphabetState) : Prop :=
  StandaloneValidHeaderSelfcoreAlphabetStateModels state ∧ ValidHeaderSourceSelfcoreClosedOwned state

def validHeaderSourceSelfcoreClosedQuery {Other : Type} (kind : String) (s : Nat)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    Except String StandaloneValidHeaderSelfcoreAlphabetValue × StandaloneValidHeaderSelfcoreAlphabetState ×
      StandaloneValidHeaderFMMSMSharedCache Other :=
  match state.lookup ("closed",kind,s) with
  | some value => (.ok value,state,cache)
  | none => match standaloneValidHeaderSelfcoreAlphabetBody kind s cache with
      | none => (.error kind,state,cache)
      | some computed => (.ok computed.1,standaloneValidHeaderSelfcoreAlphabetStore kind s computed.1 state,computed.2)

theorem valid_header_source_selfcore_closed_ENTIRE_native_option_adapter {Other : Type} (kind : String) (s : Nat)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderSelfcoreTableQuery kind s state cache=
      (validHeaderSourceSelfcoreClosedQuery kind s state cache).1.toOption.map (fun value =>
        (value,(validHeaderSourceSelfcoreClosedQuery kind s state cache).2.1,
          (validHeaderSourceSelfcoreClosedQuery kind s state cache).2.2)) := by
  unfold standaloneValidHeaderSelfcoreTableQuery validHeaderSourceSelfcoreClosedQuery
  cases found : state.lookup ("closed",kind,s) with
  | some value => rfl
  | none => cases body : standaloneValidHeaderSelfcoreAlphabetBody kind s cache <;> rfl

theorem valid_header_source_selfcore_closed_ENTIRE_actual_hit_BEFORE_kind_validation {Other : Type}
    (kind : String) (s : Nat) (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (found : state.lookup ("closed",kind,s)=some value) :
    validHeaderSourceSelfcoreClosedQuery kind s state cache=(.ok value,state,cache) := by
  rw [validHeaderSourceSelfcoreClosedQuery,found]

theorem valid_header_source_selfcore_closed_ENTIRE_unknown_body_no_call {Other : Type}
    (kind : String) (unknown : kind∉["A","M","Is","FS","FL"]) (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderSelfcoreAlphabetBody kind s cache=none := by
  have a : kind≠"A" := fun same => unknown (same ▸ List.mem_cons_self)
  have m : kind≠"M" := fun same => unknown (same ▸ (by simp))
  have i : kind≠"Is" := fun same => unknown (same ▸ (by simp))
  have f : kind≠"FS" := fun same => unknown (same ▸ (by simp))
  have l : kind≠"FL" := fun same => unknown (same ▸ (by simp))
  simp only [standaloneValidHeaderSelfcoreAlphabetBody,ite_eq_right a,ite_eq_right m,
    ite_eq_right i,ite_eq_right f,ite_eq_right l]

theorem valid_header_source_selfcore_closed_ENTIRE_unknown_miss_exact_error {Other : Type}
    (kind : String) (unknown : kind∉["A","M","Is","FS","FL"]) (s : Nat)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (missing : state.lookup ("closed",kind,s)=none) :
    validHeaderSourceSelfcoreClosedQuery kind s state cache=(.error kind,state,cache) := by
  rw [validHeaderSourceSelfcoreClosedQuery,missing,
    valid_header_source_selfcore_closed_ENTIRE_unknown_body_no_call kind unknown]

theorem valid_header_source_selfcore_closed_ENTIRE_owned_lookup_kind
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (owned : ValidHeaderSourceSelfcoreClosedOwned state)
    (kind : String) (s : Nat) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (found : state.lookup ("closed",kind,s)=some value) : kind∈["A","M","Is","FS","FL"] := by
  obtain ⟨before,after,same,_⟩ := List.lookup_eq_some_iff.mp found
  exact (owned.2 (("closed",kind,s),value) (by rw [same];simp)).2

theorem valid_header_source_selfcore_closed_ENTIRE_owned_unknown_exact_error {Other : Type}
    (kind : String) (unknown : kind∉["A","M","Is","FS","FL"]) (s : Nat)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (owned : ValidHeaderSourceSelfcoreClosedOwned state)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    validHeaderSourceSelfcoreClosedQuery kind s state cache=(.error kind,state,cache) := by
  cases found : state.lookup ("closed",kind,s) with
  | none => exact valid_header_source_selfcore_closed_ENTIRE_unknown_miss_exact_error kind unknown s state cache found
  | some value => exact False.elim (unknown (valid_header_source_selfcore_closed_ENTIRE_owned_lookup_kind state owned kind s value found))

theorem valid_header_source_selfcore_closed_ENTIRE_store_provenance (kind : String) (s : Nat)
    (known : kind∈["A","M","Is","FS","FL"]) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (owned : ValidHeaderSourceSelfcoreClosedOwned state) :
    ValidHeaderSourceSelfcoreClosedOwned (standaloneValidHeaderSelfcoreAlphabetStore kind s value state) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry,filtered,same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same,bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) owned.1
  · intro entry member
    rcases List.mem_cons.mp member with same | previous
    · subst entry;exact ⟨rfl,known⟩
    · exact owned.2 entry (List.mem_filter.mp previous).1

def ValidHeaderSourceSelfcoreClosedResultModels (kind : String) (s : Nat) :
    Except String StandaloneValidHeaderSelfcoreAlphabetValue → Prop
  | .error payload => payload=kind ∧ kind∉["A","M","Is","FS","FL"]
  | .ok value => StandaloneValidHeaderSelfcoreAlphabetValueModels kind s value

theorem valid_header_source_selfcore_closed_ENTIRE_ALL_kind_original_counts_errors_and_context {Other : Type}
    (kind : String) (s : Nat) (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (models : ValidHeaderSourceSelfcoreClosedModels state) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    ValidHeaderSourceSelfcoreClosedResultModels kind s (validHeaderSourceSelfcoreClosedQuery kind s state cache).1 ∧
      ValidHeaderSourceSelfcoreClosedModels (validHeaderSourceSelfcoreClosedQuery kind s state cache).2.1 ∧
      StandaloneValidHeaderFMMSMCacheModels (validHeaderSourceSelfcoreClosedQuery kind s state cache).2.2 := by
  by_cases known : kind∈["A","M","Is","FS","FL"]
  · cases found : state.lookup ("closed",kind,s) with
    | some value =>
        rw [valid_header_source_selfcore_closed_ENTIRE_actual_hit_BEFORE_kind_validation kind s state cache value found]
        exact ⟨models.1 kind s value known found,models,valid⟩
    | none =>
        obtain ⟨value,updated,body,counted,cacheValid⟩ :=
          standalone_valid_header_selfcore_alphabet_actual_five_body_count_cache_models kind s known cache valid
        rw [validHeaderSourceSelfcoreClosedQuery,found,body]
        exact ⟨counted,⟨standalone_valid_header_selfcore_alphabet_store_models kind s value state models.1 counted,
          valid_header_source_selfcore_closed_ENTIRE_store_provenance kind s known value state models.2⟩,cacheValid⟩
  · rw [valid_header_source_selfcore_closed_ENTIRE_owned_unknown_exact_error kind known s state models.2 cache]
    exact ⟨⟨rfl,known⟩,models,valid⟩

theorem valid_header_source_selfcore_closed_ENTIRE_foreign_lookup {Other : Type} (kind : String) (s : Nat)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (key : StandaloneValidHeaderSelfcoreTableKey) (different : key≠("closed",kind,s)) :
    (validHeaderSourceSelfcoreClosedQuery kind s state cache).2.1.lookup key=state.lookup key := by
  unfold validHeaderSourceSelfcoreClosedQuery
  cases found : state.lookup ("closed",kind,s) with
  | some value => rfl
  | none =>
      cases body : standaloneValidHeaderSelfcoreAlphabetBody kind s cache with
      | none => rfl
      | some computed => exact standalone_valid_header_selfcore_alphabet_store_foreign_lookup kind s computed.1 state key different

theorem valid_header_source_selfcore_closed_ENTIRE_actual_success_emitted_key {Other : Type}
    (kind : String) (s : Nat) (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (success : (validHeaderSourceSelfcoreClosedQuery kind s state cache).1=.ok value) :
    (validHeaderSourceSelfcoreClosedQuery kind s state cache).2.1.lookup ("closed",kind,s)=some value := by
  cases found : state.lookup ("closed",kind,s) with
  | some stored =>
      simp only [validHeaderSourceSelfcoreClosedQuery,found] at success ⊢
      exact congrArg some (Except.ok.inj success)
  | none =>
      cases body : standaloneValidHeaderSelfcoreAlphabetBody kind s cache with
      | none => simp only [validHeaderSourceSelfcoreClosedQuery,found,body] at success;cases success
      | some computed =>
          simp only [validHeaderSourceSelfcoreClosedQuery,found,body] at success ⊢
          rw [← Except.ok.inj success]
          simp [standaloneValidHeaderSelfcoreAlphabetStore]

theorem valid_header_source_selfcore_closed_ENTIRE_actual_success_repeat {Other : Type}
    (kind : String) (s : Nat) (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (success : (validHeaderSourceSelfcoreClosedQuery kind s state cache).1=.ok value) :
    let result := validHeaderSourceSelfcoreClosedQuery kind s state cache
    validHeaderSourceSelfcoreClosedQuery kind s result.2.1 result.2.2=(.ok value,result.2.1,result.2.2) :=
  valid_header_source_selfcore_closed_ENTIRE_actual_hit_BEFORE_kind_validation kind s _ _ value
    (valid_header_source_selfcore_closed_ENTIRE_actual_success_emitted_key kind s state cache value success)

inductive ValidHeaderSourceSelfcoreClosedHistoryModels :
    List (String × Nat) → List (Except String StandaloneValidHeaderSelfcoreAlphabetValue) → Prop
  | nil : ValidHeaderSourceSelfcoreClosedHistoryModels [] []
  | cons {request : String × Nat} {requests : List (String × Nat)}
      {value : Except String StandaloneValidHeaderSelfcoreAlphabetValue}
      {values : List (Except String StandaloneValidHeaderSelfcoreAlphabetValue)}
      (first : ValidHeaderSourceSelfcoreClosedResultModels request.1 request.2 value)
      (later : ValidHeaderSourceSelfcoreClosedHistoryModels requests values) :
      ValidHeaderSourceSelfcoreClosedHistoryModels (request::requests) (value::values)

def validHeaderSourceSelfcoreClosedRequests {Other : Type} : List (String × Nat) →
    StandaloneValidHeaderSelfcoreAlphabetState → StandaloneValidHeaderFMMSMSharedCache Other →
    List (Except String StandaloneValidHeaderSelfcoreAlphabetValue) × StandaloneValidHeaderSelfcoreAlphabetState ×
      StandaloneValidHeaderFMMSMSharedCache Other
  | [],state,cache => ([],state,cache)
  | request::requests,state,cache =>
      let first := validHeaderSourceSelfcoreClosedQuery request.1 request.2 state cache
      let later := validHeaderSourceSelfcoreClosedRequests requests first.2.1 first.2.2
      (first.1::later.1,later.2)

/-- ALL literal kinds, ALL sizes, arbitrary complete histories: original
five-kind counts or exact caught ValueError, with actual closed provenance
and the SAME complete imported/local FMM namespace at EVERY boundary. -/
theorem valid_header_source_selfcore_closed_ENTIRE_ALL_mixed_history_original_counts_errors_and_context {Other : Type}
    (requests : List (String × Nat)) (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (models : ValidHeaderSourceSelfcoreClosedModels state) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    ValidHeaderSourceSelfcoreClosedHistoryModels requests (validHeaderSourceSelfcoreClosedRequests requests state cache).1 ∧
      ValidHeaderSourceSelfcoreClosedModels (validHeaderSourceSelfcoreClosedRequests requests state cache).2.1 ∧
      StandaloneValidHeaderFMMSMCacheModels (validHeaderSourceSelfcoreClosedRequests requests state cache).2.2 := by
  induction requests generalizing state cache with
  | nil => exact ⟨.nil,models,valid⟩
  | cons request requests ih =>
      have first := valid_header_source_selfcore_closed_ENTIRE_ALL_kind_original_counts_errors_and_context request.1 request.2 state models cache valid
      have later := ih _ first.2.1 _ first.2.2
      exact ⟨.cons first.1 later.1,later.2⟩

theorem valid_header_source_selfcore_closed_ENTIRE_cold_models : ValidHeaderSourceSelfcoreClosedModels [] :=
  ⟨standalone_valid_header_selfcore_alphabet_empty_state_models,List.nodup_nil,fun _ member => by cases member⟩

theorem valid_header_source_selfcore_closed_ENTIRE_cold_ALL_mixed_history {Other : Type} (requests : List (String × Nat)) :
    ValidHeaderSourceSelfcoreClosedHistoryModels requests
        (validHeaderSourceSelfcoreClosedRequests requests [] ([] : StandaloneValidHeaderFMMSMSharedCache Other)).1 ∧
      ValidHeaderSourceSelfcoreClosedModels
        (validHeaderSourceSelfcoreClosedRequests requests [] ([] : StandaloneValidHeaderFMMSMSharedCache Other)).2.1 ∧
      StandaloneValidHeaderFMMSMCacheModels
        (validHeaderSourceSelfcoreClosedRequests requests [] ([] : StandaloneValidHeaderFMMSMSharedCache Other)).2.2 :=
  valid_header_source_selfcore_closed_ENTIRE_ALL_mixed_history_original_counts_errors_and_context requests []
    valid_header_source_selfcore_closed_ENTIRE_cold_models [] standalone_valid_header_fmm_sm3_memo_cold_models

end ReducibleFlow.Formal

set_option autoImplicit false
namespace ReducibleFlow.Formal

def validHeaderSourceHelperMemoStore {K V : Type} [BEq K] (key : K) (value : V) (memo : List (K × V)) : List (K × V) :=
  (key,value)::memo.filter (fun entry => entry.1!=key)

theorem valid_header_source_helper_memo_ENTIRE_lookup {K V : Type} [BEq K] [LawfulBEq K]
    (correct : K → V → Prop) (memo : List (K × V)) (models : MarkedTowerSourceMemoModels correct memo)
    (key : K) (value : V) (found : memo.lookup key=some value) : correct key value := by
  obtain ⟨before,after,same,_⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 (key,value) (by rw [same];simp)

theorem valid_header_source_helper_memo_ENTIRE_store {K V : Type} [BEq K] [LawfulBEq K]
    (correct : K → V → Prop) (memo : List (K × V)) (models : MarkedTowerSourceMemoModels correct memo)
    (key : K) (value : V) (valid : correct key value) :
    MarkedTowerSourceMemoModels correct (validHeaderSourceHelperMemoStore key value memo) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry,filtered,same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same,bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) models.1
  · intro entry member
    rcases List.mem_cons.mp member with same | previous
    · subst entry;exact valid
    · exact models.2 entry (List.mem_filter.mp previous).1

/-- ONE live CID context, four separate source LRUs and the actual two
diagnostic counters. The core is a projection, never a second stored copy. -/
structure ValidHeaderSourceSelfcoreEffectsState where
  core : StandaloneValidHeaderSelfcoreContextState
  liftMemo : List ((Nat × Nat × Nat) × Int)
  tupleMemo : List ((Nat × Nat) × List (List Nat))
  optionMemo : List ((Nat × Nat) × List (List Nat × Nat))
  packedMemo : List ((Nat × Nat × Nat) × List (Nat × Nat × Nat))
  hits : Nat
  misses : Nat

def ValidHeaderSourceSelfcoreHelperModels (state : ValidHeaderSourceSelfcoreEffectsState) : Prop :=
  MarkedTowerSourceMemoModels (fun key value => value=standaloneValidHeaderSelfcoreLift key.1 key.2.1 key.2.2) state.liftMemo ∧
  MarkedTowerSourceMemoModels (fun key value => value=standaloneValidHeaderSelfcoreHists key.1 key.2) state.tupleMemo ∧
  MarkedTowerSourceMemoModels (fun key value => value=standaloneValidHeaderSelfcoreHistOptions key.1 key.2) state.optionMemo ∧
  MarkedTowerSourceMemoModels (fun key value => standaloneValidHeaderSelfcoreHistPackedOptions key.1 key.2.1 key.2.2=some value) state.packedMemo

def validHeaderSourceSelfcoreLiftQuery (t a b : Nat) (state : ValidHeaderSourceSelfcoreEffectsState) :
    Int × ValidHeaderSourceSelfcoreEffectsState :=
  match state.liftMemo.lookup (t,a,b) with
  | some value => (value,state)
  | none => let value := standaloneValidHeaderSelfcoreLift t a b
      (value,{state with liftMemo:=validHeaderSourceHelperMemoStore (t,a,b) value state.liftMemo})

theorem valid_header_source_selfcore_lift_memo_ENTIRE_value_models_and_frame (t a b : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    (validHeaderSourceSelfcoreLiftQuery t a b state).1=standaloneValidHeaderSelfcoreLift t a b ∧
      ValidHeaderSourceSelfcoreHelperModels (validHeaderSourceSelfcoreLiftQuery t a b state).2 ∧
      (validHeaderSourceSelfcoreLiftQuery t a b state).2.core=state.core ∧
      (validHeaderSourceSelfcoreLiftQuery t a b state).2.hits=state.hits ∧
      (validHeaderSourceSelfcoreLiftQuery t a b state).2.misses=state.misses := by
  cases found : state.liftMemo.lookup (t,a,b) with
  | some value =>
      rw [validHeaderSourceSelfcoreLiftQuery,found]
      dsimp only
      exact ⟨valid_header_source_helper_memo_ENTIRE_lookup _ _ models.1 _ value found,models,rfl,rfl,rfl⟩
  | none =>
      rw [validHeaderSourceSelfcoreLiftQuery,found]
      dsimp only
      exact ⟨rfl,⟨valid_header_source_helper_memo_ENTIRE_store _ _ models.1 _ _ rfl,models.2⟩,rfl,rfl,rfl⟩

def validHeaderSourceSelfcoreTupleQuery (q parts : Nat) (state : ValidHeaderSourceSelfcoreEffectsState) :
    List (List Nat) × ValidHeaderSourceSelfcoreEffectsState :=
  match state.tupleMemo.lookup (q,parts) with
  | some value => (value,state)
  | none => let value := standaloneValidHeaderSelfcoreHists q parts
      (value,{state with tupleMemo:=validHeaderSourceHelperMemoStore (q,parts) value state.tupleMemo})

theorem valid_header_source_selfcore_tuple_memo_ENTIRE_value_models_and_frame (q parts : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    (validHeaderSourceSelfcoreTupleQuery q parts state).1=standaloneValidHeaderSelfcoreHists q parts ∧
      ValidHeaderSourceSelfcoreHelperModels (validHeaderSourceSelfcoreTupleQuery q parts state).2 ∧
      (validHeaderSourceSelfcoreTupleQuery q parts state).2.core=state.core ∧
      (validHeaderSourceSelfcoreTupleQuery q parts state).2.hits=state.hits ∧
      (validHeaderSourceSelfcoreTupleQuery q parts state).2.misses=state.misses := by
  cases found : state.tupleMemo.lookup (q,parts) with
  | some value =>
      rw [validHeaderSourceSelfcoreTupleQuery,found]
      dsimp only
      exact ⟨valid_header_source_helper_memo_ENTIRE_lookup _ _ models.2.1 _ value found,models,rfl,rfl,rfl⟩
  | none =>
      rw [validHeaderSourceSelfcoreTupleQuery,found]
      dsimp only
      exact ⟨rfl,⟨models.1,valid_header_source_helper_memo_ENTIRE_store _ _ models.2.1 _ _ rfl,models.2.2⟩,rfl,rfl,rfl⟩

def validHeaderSourceSelfcoreOptionQuery (q parts : Nat) (state : ValidHeaderSourceSelfcoreEffectsState) :
    List (List Nat × Nat) × ValidHeaderSourceSelfcoreEffectsState :=
  match state.optionMemo.lookup (q,parts) with
  | some value => (value,state)
  | none => let tuples := validHeaderSourceSelfcoreTupleQuery q parts state
      let value := tuples.1.map (fun h => (h,standaloneValidHeaderSelfcoreHistWeight q h))
      (value,{tuples.2 with optionMemo:=validHeaderSourceHelperMemoStore (q,parts) value tuples.2.optionMemo})

theorem valid_header_source_selfcore_option_memo_ENTIRE_value_models_and_frame (q parts : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    (validHeaderSourceSelfcoreOptionQuery q parts state).1=standaloneValidHeaderSelfcoreHistOptions q parts ∧
      ValidHeaderSourceSelfcoreHelperModels (validHeaderSourceSelfcoreOptionQuery q parts state).2 ∧
      (validHeaderSourceSelfcoreOptionQuery q parts state).2.core=state.core ∧
      (validHeaderSourceSelfcoreOptionQuery q parts state).2.hits=state.hits ∧
      (validHeaderSourceSelfcoreOptionQuery q parts state).2.misses=state.misses := by
  cases found : state.optionMemo.lookup (q,parts) with
  | some value =>
      rw [validHeaderSourceSelfcoreOptionQuery,found]
      dsimp only
      exact ⟨valid_header_source_helper_memo_ENTIRE_lookup _ _ models.2.2.1 _ value found,models,rfl,rfl,rfl⟩
  | none =>
      rw [validHeaderSourceSelfcoreOptionQuery,found]
      dsimp only
      have tuples := valid_header_source_selfcore_tuple_memo_ENTIRE_value_models_and_frame q parts state models
      have count : (validHeaderSourceSelfcoreTupleQuery q parts state).1.map
          (fun h => (h,standaloneValidHeaderSelfcoreHistWeight q h))=standaloneValidHeaderSelfcoreHistOptions q parts := by
        rw [tuples.1];rfl
      exact ⟨count,⟨tuples.2.1.1,tuples.2.1.2.1,
        valid_header_source_helper_memo_ENTIRE_store _ _ tuples.2.1.2.2.1 _ _ count,tuples.2.1.2.2.2⟩,tuples.2.2⟩

def validHeaderSourceSelfcorePackedQuery (q parts base : Nat) (state : ValidHeaderSourceSelfcoreEffectsState) :
    Option (List (Nat × Nat × Nat)) × ValidHeaderSourceSelfcoreEffectsState :=
  match state.packedMemo.lookup (q,parts,base) with
  | some value => (some value,state)
  | none => let options := validHeaderSourceSelfcoreOptionQuery q parts state
      if 0<parts then
        let value := options.1.map (fun entry =>
          (entry.1.getLastD 0,entry.2,standaloneValidHeaderSelfcorePackLoop base entry.1.dropLast))
        (some value,{options.2 with packedMemo:=validHeaderSourceHelperMemoStore (q,parts,base) value options.2.packedMemo})
      else (none,options.2)

theorem valid_header_source_selfcore_packed_memo_ENTIRE_value_models_and_frame (q parts base : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    (validHeaderSourceSelfcorePackedQuery q parts base state).1=standaloneValidHeaderSelfcoreHistPackedOptions q parts base ∧
      ValidHeaderSourceSelfcoreHelperModels (validHeaderSourceSelfcorePackedQuery q parts base state).2 ∧
      (validHeaderSourceSelfcorePackedQuery q parts base state).2.core=state.core ∧
      (validHeaderSourceSelfcorePackedQuery q parts base state).2.hits=state.hits ∧
      (validHeaderSourceSelfcorePackedQuery q parts base state).2.misses=state.misses := by
  cases found : state.packedMemo.lookup (q,parts,base) with
  | some value =>
      rw [validHeaderSourceSelfcorePackedQuery,found]
      dsimp only
      exact ⟨(valid_header_source_helper_memo_ENTIRE_lookup _ _ models.2.2.2 _ value found).symm,models,rfl,rfl,rfl⟩
  | none =>
      have options := valid_header_source_selfcore_option_memo_ENTIRE_value_models_and_frame q parts state models
      rw [validHeaderSourceSelfcorePackedQuery,found]
      dsimp only
      by_cases positive : 0<parts
      · rw [ite_eq_left positive]
        have count : standaloneValidHeaderSelfcoreHistPackedOptions q parts base=some
            ((validHeaderSourceSelfcoreOptionQuery q parts state).1.map (fun entry =>
              (entry.1.getLastD 0,entry.2,standaloneValidHeaderSelfcorePackLoop base entry.1.dropLast))) := by
          rw [standaloneValidHeaderSelfcoreHistPackedOptions,ite_eq_left positive,options.1]
        exact ⟨count.symm,⟨options.2.1.1,options.2.1.2.1,options.2.1.2.2.1,
          valid_header_source_helper_memo_ENTIRE_store _ _ options.2.1.2.2.2 _ _ count⟩,options.2.2⟩
      · rw [ite_eq_right positive]
        exact ⟨by rw [standaloneValidHeaderSelfcoreHistPackedOptions,ite_eq_right positive],options.2⟩

def validHeaderSourceSelfcoreEffectsItems : List (Nat × Nat × Nat) → StandaloneValidHeaderSelfcoreContextRow → Nat →
    (Nat → Nat → ValidHeaderSourceSelfcoreEffectsState → Int × ValidHeaderSourceSelfcoreEffectsState) →
    ValidHeaderSourceSelfcoreEffectsState → Int × ValidHeaderSourceSelfcoreEffectsState
  | [],_row,_code,_query,state => (0,state)
  | option::rest,row,code,query,state =>
      let step := standaloneValidHeaderSelfcoreBoundaryStep row.base (row.depth-1) code row.q option.1 option.2.2
      if standaloneValidHeaderSelfcoreContextShotGuard (row.depth-1) row.previousShot step.1 then
        let lift := validHeaderSourceSelfcoreLiftQuery row.t step.1 step.2.1 state
        if lift.1≠0 then
          let child := query row.parent.toNat step.2.2 lift.2
          let later := validHeaderSourceSelfcoreEffectsItems rest row code query child.2
          ((option.2.1 : Int)*lift.1*child.1+later.1,later.2)
        else validHeaderSourceSelfcoreEffectsItems rest row code query lift.2
      else validHeaderSourceSelfcoreEffectsItems rest row code query state

def validHeaderSourceSelfcoreEffectsQuery : Nat → ValidHeaderSourceSelfcoreEffectsState → Nat → Nat →
    Int × ValidHeaderSourceSelfcoreEffectsState
  | 0,state,_cid,_code => (0,state)
  | fuel+1,state,cid,code =>
      match standaloneValidHeaderSelfcoreCidCacheRead state.core cid code with
      | some value => (value,{state with hits:=state.hits+1})
      | none =>
          let missed := {state with misses:=state.misses+1}
          match state.core.contexts[cid]? with
          | none => (0,missed)
          | some row => if row.depth=0 then
              (1,{missed with core:=standaloneValidHeaderSelfcoreCidCacheStore state.core cid code 1})
            else
              let packed := validHeaderSourceSelfcorePackedQuery row.q row.depth row.base missed
              let computed := validHeaderSourceSelfcoreEffectsItems (packed.1.getD []) row code
                (fun parent nextCode nextState => validHeaderSourceSelfcoreEffectsQuery fuel nextState parent nextCode) packed.2
              (computed.1,{computed.2 with core:=standaloneValidHeaderSelfcoreCidCacheStore computed.2.core cid code computed.1})

theorem valid_header_source_selfcore_effects_items_ENTIRE_native_projection
    (options : List (Nat × Nat × Nat)) (row : StandaloneValidHeaderSelfcoreContextRow) (code : Nat)
    (query : Nat → Nat → ValidHeaderSourceSelfcoreEffectsState → Int × ValidHeaderSourceSelfcoreEffectsState)
    (native : Nat → Nat → StandaloneValidHeaderSelfcoreContextState → Int × StandaloneValidHeaderSelfcoreContextState)
    (child : ∀ parent nextCode state, ValidHeaderSourceSelfcoreHelperModels state →
      (query parent nextCode state).1=(native parent nextCode state.core).1 ∧
      (query parent nextCode state).2.core=(native parent nextCode state.core).2 ∧
      ValidHeaderSourceSelfcoreHelperModels (query parent nextCode state).2)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    (validHeaderSourceSelfcoreEffectsItems options row code query state).1=
        (standaloneValidHeaderSelfcoreCidMemoItems options row code native state.core).1 ∧
      (validHeaderSourceSelfcoreEffectsItems options row code query state).2.core=
        (standaloneValidHeaderSelfcoreCidMemoItems options row code native state.core).2 ∧
      ValidHeaderSourceSelfcoreHelperModels (validHeaderSourceSelfcoreEffectsItems options row code query state).2 := by
  induction options generalizing state with
  | nil => exact ⟨rfl,rfl,models⟩
  | cons option rest ih =>
      let step := standaloneValidHeaderSelfcoreBoundaryStep row.base (row.depth-1) code row.q option.1 option.2.2
      rw [validHeaderSourceSelfcoreEffectsItems,standaloneValidHeaderSelfcoreCidMemoItems]
      dsimp only
      by_cases guard : standaloneValidHeaderSelfcoreContextShotGuard (row.depth-1) row.previousShot step.1=true
      · rw [guard]
        simp only [ite_true]
        have lift := valid_header_source_selfcore_lift_memo_ENTIRE_value_models_and_frame row.t step.1 step.2.1 state models
        rw [lift.1]
        by_cases nonzero : standaloneValidHeaderSelfcoreLift row.t step.1 step.2.1≠0
        · rw [ite_eq_left nonzero,ite_eq_left nonzero]
          have recursive := child row.parent.toNat step.2.2 _ lift.2.1
          have later := ih _ recursive.2.2
          rw [lift.2.2.1] at recursive
          rw [recursive.2.1] at later
          exact ⟨by rw [recursive.1,later.1],later.2⟩
        · rw [ite_eq_right nonzero,ite_eq_right nonzero]
          have later := ih _ lift.2.1
          rw [lift.2.2.1] at later
          exact later
      · have falseGuard : standaloneValidHeaderSelfcoreContextShotGuard (row.depth-1) row.previousShot step.1=false :=
          Bool.eq_false_iff.mpr guard
        rw [falseGuard]
        exact ih state models

theorem valid_header_source_selfcore_effects_query_ENTIRE_native_projection (fuel : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) (cid code : Nat) :
    (validHeaderSourceSelfcoreEffectsQuery fuel state cid code).1=
        (standaloneValidHeaderSelfcoreCidMemoQuery fuel state.core cid code).1 ∧
      (validHeaderSourceSelfcoreEffectsQuery fuel state cid code).2.core=
        (standaloneValidHeaderSelfcoreCidMemoQuery fuel state.core cid code).2 ∧
      ValidHeaderSourceSelfcoreHelperModels (validHeaderSourceSelfcoreEffectsQuery fuel state cid code).2 := by
  induction fuel generalizing state cid code with
  | zero => exact ⟨rfl,rfl,models⟩
  | succ fuel ih =>
      rw [validHeaderSourceSelfcoreEffectsQuery,standaloneValidHeaderSelfcoreCidMemoQuery]
      cases found : standaloneValidHeaderSelfcoreCidCacheRead state.core cid code with
      | some value => exact ⟨rfl,rfl,models⟩
      | none =>
          dsimp only
          cases present : state.core.contexts[cid]? with
          | none => exact ⟨rfl,rfl,models⟩
          | some row =>
              dsimp only
              by_cases root : row.depth=0
              · rw [ite_eq_left root,ite_eq_left root]
                exact ⟨rfl,rfl,models⟩
              · rw [ite_eq_right root,ite_eq_right root]
                dsimp only
                have missedModels : ValidHeaderSourceSelfcoreHelperModels {state with misses:=state.misses+1} := models
                have packed := valid_header_source_selfcore_packed_memo_ENTIRE_value_models_and_frame row.q row.depth row.base
                  {state with misses:=state.misses+1} missedModels
                have items := valid_header_source_selfcore_effects_items_ENTIRE_native_projection
                  ((validHeaderSourceSelfcorePackedQuery row.q row.depth row.base {state with misses:=state.misses+1}).1.getD []) row code
                  (fun parent nextCode nextState => validHeaderSourceSelfcoreEffectsQuery fuel nextState parent nextCode)
                  (fun parent nextCode nextState => standaloneValidHeaderSelfcoreCidMemoQuery fuel nextState parent nextCode)
                  (fun parent nextCode nextState nextModels => ih nextState nextModels parent nextCode) _ packed.2.1
                rw [packed.1,packed.2.2.1] at items
                rw [packed.1]
                exact ⟨items.1,by rw [items.2.1,items.1],items.2.2⟩

theorem valid_header_source_selfcore_effects_ENTIRE_actual_CID_hit_counter (fuel : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (cid code : Nat) (value : Int)
    (found : standaloneValidHeaderSelfcoreCidCacheRead state.core cid code=some value) :
    validHeaderSourceSelfcoreEffectsQuery (fuel+1) state cid code=(value,{state with hits:=state.hits+1}) := by
  rw [validHeaderSourceSelfcoreEffectsQuery,found]

theorem valid_header_source_selfcore_effects_ENTIRE_actual_root_miss_counter (fuel : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (cid code : Nat)
    (missing : standaloneValidHeaderSelfcoreCidCacheRead state.core cid code=none)
    (row : StandaloneValidHeaderSelfcoreContextRow) (present : state.core.contexts[cid]?=some row) (root : row.depth=0) :
    validHeaderSourceSelfcoreEffectsQuery (fuel+1) state cid code=
      (1,{state with misses:=state.misses+1,core:=standaloneValidHeaderSelfcoreCidCacheStore state.core cid code 1}) := by
  rw [validHeaderSourceSelfcoreEffectsQuery,missing]
  dsimp only
  rw [present]
  dsimp only
  rw [ite_eq_left root]

def validHeaderSourceSelfcoreEffectsFsumQuery (qgts : List (List Nat)) (degrees : List Nat) (base : Option Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) : Int × ValidHeaderSourceSelfcoreEffectsState :=
  let radix := base.getD (max 2 (1+(qgts.map (fun row => row.headD 0)).sum))
  let context := standaloneValidHeaderSelfcoreContextQuery qgts degrees radix state.core
  validHeaderSourceSelfcoreEffectsQuery (context.1+1) {state with core:=context.2} context.1 0

/-- Context interning, actual sufficient CID recursion, all four LRUs and
both counters. Entire numeric value AND emitted core equal the protected
native fsum; no child-evaluator/count oracle premise remains. -/
theorem valid_header_source_selfcore_effects_fsum_ENTIRE_native_projection
    (qgts : List (List Nat)) (degrees : List Nat) (base : Option Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    (validHeaderSourceSelfcoreEffectsFsumQuery qgts degrees base state).1=
        (standaloneValidHeaderSelfcoreFsumMemoQuery qgts degrees base state.core).1 ∧
      (validHeaderSourceSelfcoreEffectsFsumQuery qgts degrees base state).2.core=
        (standaloneValidHeaderSelfcoreFsumMemoQuery qgts degrees base state.core).2 ∧
      ValidHeaderSourceSelfcoreHelperModels (validHeaderSourceSelfcoreEffectsFsumQuery qgts degrees base state).2 := by
  let radix := base.getD (max 2 (1+(qgts.map (fun row => row.headD 0)).sum))
  let context := standaloneValidHeaderSelfcoreContextQuery qgts degrees radix state.core
  exact valid_header_source_selfcore_effects_query_ENTIRE_native_projection (context.1+1)
    {state with core:=context.2} models context.1 0

def ValidHeaderSourceSelfcoreEffectsModels (state : ValidHeaderSourceSelfcoreEffectsState) : Prop :=
  ValidHeaderSourceSelfcoreHelperModels state ∧ StandaloneValidHeaderSelfcoreContextOwned state.core ∧
    StandaloneValidHeaderSelfcoreContextUniqueIds state.core ∧ StandaloneValidHeaderSelfcoreCidCacheModels state.core

theorem valid_header_source_selfcore_effects_fsum_ENTIRE_ALL_warm_counts_and_context
    (qgts : List (List Nat)) (degrees : List Nat) (base : Option Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreEffectsModels state) :
    (validHeaderSourceSelfcoreEffectsFsumQuery qgts degrees base state).1=
        standaloneValidHeaderSelfcoreFsumPacked
          (base.getD (max 2 (1+(qgts.map (fun row => row.headD 0)).sum))) qgts degrees ∧
      ValidHeaderSourceSelfcoreEffectsModels (validHeaderSourceSelfcoreEffectsFsumQuery qgts degrees base state).2 := by
  have projection := valid_header_source_selfcore_effects_fsum_ENTIRE_native_projection qgts degrees base state models.1
  have native := standalone_valid_header_selfcore_actual_fsum_query_WHOLE_warm_models qgts degrees base state.core
    models.2.1 models.2.2.1 models.2.2.2
  exact ⟨projection.1.trans native.1,projection.2.2,projection.2.1.symm ▸ native.2⟩

theorem valid_header_source_selfcore_effects_fsum_ENTIRE_original_raw_count_and_context
    (n : Nat) (qgts : List (List Nat)) (degrees : List Nat)
    (budget : standaloneValidHeaderSelfcorePrefixQMass (qgts.zip degrees)≤n)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreEffectsModels state) :
    (validHeaderSourceSelfcoreEffectsFsumQuery qgts degrees (some (n+1)) state).1=
        standaloneValidHeaderSelfcoreFsumRaw qgts degrees ∧
      ValidHeaderSourceSelfcoreEffectsModels (validHeaderSourceSelfcoreEffectsFsumQuery qgts degrees (some (n+1)) state).2 := by
  have result := valid_header_source_selfcore_effects_fsum_ENTIRE_ALL_warm_counts_and_context qgts degrees (some (n+1)) state models
  exact ⟨result.1.trans (standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal n qgts degrees budget),result.2⟩

def validHeaderSourceSelfcoreEffectsInitial : ValidHeaderSourceSelfcoreEffectsState :=
  ⟨⟨[],[],[]⟩,[],[],[],[],0,0⟩

theorem valid_header_source_selfcore_effects_ENTIRE_cold_models :
    ValidHeaderSourceSelfcoreEffectsModels validHeaderSourceSelfcoreEffectsInitial :=
  ⟨⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,
    marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩,
    standalone_valid_header_selfcore_context_empty_owned,standalone_valid_header_selfcore_context_empty_unique_ids,
    standalone_valid_header_selfcore_cold_context_caches_models⟩

def validHeaderSourceSelfcoreEffectsFsumRequests : List (List (List Nat) × List Nat × Option Nat) →
    ValidHeaderSourceSelfcoreEffectsState → List Int × ValidHeaderSourceSelfcoreEffectsState
  | [],state => ([],state)
  | request::rest,state =>
      let first := validHeaderSourceSelfcoreEffectsFsumQuery request.1 request.2.1 request.2.2 state
      let later := validHeaderSourceSelfcoreEffectsFsumRequests rest first.2
      (first.1::later.1,later.2)

/-- Arbitrary whole fsum histories share the literal helper LRUs and
single core; every result and emitted cache/context remains exact. -/
theorem valid_header_source_selfcore_effects_fsum_ENTIRE_ALL_mixed_history_counts_and_context
    (requests : List (List (List Nat) × List Nat × Option Nat))
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreEffectsModels state) :
    (validHeaderSourceSelfcoreEffectsFsumRequests requests state).1=requests.map (fun request =>
        standaloneValidHeaderSelfcoreFsumPacked
          (request.2.2.getD (max 2 (1+(request.1.map (fun row => row.headD 0)).sum))) request.1 request.2.1) ∧
      ValidHeaderSourceSelfcoreEffectsModels (validHeaderSourceSelfcoreEffectsFsumRequests requests state).2 := by
  induction requests generalizing state with
  | nil => exact ⟨rfl,models⟩
  | cons request rest ih =>
      have first := valid_header_source_selfcore_effects_fsum_ENTIRE_ALL_warm_counts_and_context request.1 request.2.1 request.2.2 state models
      have later := ih _ first.2
      exact ⟨by change _::_=_;rw [first.1,later.1];rfl,later.2⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Public view of the existing private terminal loop, through its actual
zero-middle schedule. No changed old dependency or assumed state identity. -/
def validHeaderSourceSelfcoreNativeTerminalItems (table : FiniteWeightedTable Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) (base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) : Int × StandaloneValidHeaderSelfcoreContextState :=
  let result := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) false 0 0 table base ⟨0,by omega⟩ history degrees state
  (result.1,result.2.2)

theorem valid_header_source_selfcore_native_terminal_ENTIRE_nil (history : StandaloneValidHeaderSelfcoreMidHistory)
    (degrees : List Nat) (base : Nat) (state : StandaloneValidHeaderSelfcoreContextState) :
    validHeaderSourceSelfcoreNativeTerminalItems [] history degrees base state=(0,state) := by
  unfold validHeaderSourceSelfcoreNativeTerminalItems
  dsimp only
  rw [standaloneValidHeaderSelfcoreMidMemoRec]
  rfl

theorem valid_header_source_selfcore_native_terminal_ENTIRE_cons (entry : Nat × Int) (rest : FiniteWeightedTable Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) (base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) :
    validHeaderSourceSelfcoreNativeTerminalItems (entry::rest) history degrees base state=
      let child := standaloneValidHeaderSelfcoreFsumMemoQuery (history++[[entry.1]]) degrees (some base) state
      let later := validHeaderSourceSelfcoreNativeTerminalItems rest history degrees base child.2
      (entry.2*child.1+later.1,later.2) := by
  unfold validHeaderSourceSelfcoreNativeTerminalItems
  dsimp only
  rw [standaloneValidHeaderSelfcoreMidMemoRec]
  rw [standaloneValidHeaderSelfcoreMidMemoRec]
  rfl

theorem valid_header_source_selfcore_native_terminal_ENTIRE_schedule (entryMark : Bool) (size : Nat)
    (flat : Int) (inner : FiniteWeightedTable Nat) (base : Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) :
    let result := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) entryMark size flat inner base ⟨0,by omega⟩ history degrees state
    (result.1,result.2.2)=validHeaderSourceSelfcoreNativeTerminalItems
      (if entryMark then (List.range (size+2)).map (fun q => (q,flat*(Binomial (size+1) q : Int))) else inner)
      history degrees base state := by
  unfold validHeaderSourceSelfcoreNativeTerminalItems
  dsimp only
  rw [standaloneValidHeaderSelfcoreMidMemoRec]
  rw [standaloneValidHeaderSelfcoreMidMemoRec]
  rfl

def validHeaderSourceSelfcoreTerminalEffectsItems : FiniteWeightedTable Nat →
    StandaloneValidHeaderSelfcoreMidHistory → List Nat → Nat → ValidHeaderSourceSelfcoreEffectsState →
    Int × ValidHeaderSourceSelfcoreEffectsState
  | [],_history,_degrees,_base,state => (0,state)
  | entry::rest,history,degrees,base,state =>
      let child := validHeaderSourceSelfcoreEffectsFsumQuery (history++[[entry.1]]) degrees (some base) state
      let later := validHeaderSourceSelfcoreTerminalEffectsItems rest history degrees base child.2
      (entry.2*child.1+later.1,later.2)

theorem valid_header_source_selfcore_terminal_effects_ENTIRE_native_projection (table : FiniteWeightedTable Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) (base : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    (validHeaderSourceSelfcoreTerminalEffectsItems table history degrees base state).1=
        (validHeaderSourceSelfcoreNativeTerminalItems table history degrees base state.core).1 ∧
      (validHeaderSourceSelfcoreTerminalEffectsItems table history degrees base state).2.core=
        (validHeaderSourceSelfcoreNativeTerminalItems table history degrees base state.core).2 ∧
      ValidHeaderSourceSelfcoreHelperModels (validHeaderSourceSelfcoreTerminalEffectsItems table history degrees base state).2 := by
  induction table generalizing state with
  | nil => rw [valid_header_source_selfcore_native_terminal_ENTIRE_nil];exact ⟨rfl,rfl,models⟩
  | cons entry rest ih =>
      rw [validHeaderSourceSelfcoreTerminalEffectsItems,valid_header_source_selfcore_native_terminal_ENTIRE_cons]
      dsimp only
      have first := valid_header_source_selfcore_effects_fsum_ENTIRE_native_projection (history++[[entry.1]]) degrees (some base) state models
      have later := ih _ first.2.2
      rw [first.2.1] at later
      exact ⟨by rw [first.1,later.1],later.2⟩

def validHeaderSourceSelfcoreTerminalEffectsSchedule (entryMark : Bool) (size : Nat) (flat : Int)
    (inner : FiniteWeightedTable Nat) (base : Nat) (history : StandaloneValidHeaderSelfcoreMidHistory)
    (degrees : List Nat) (state : ValidHeaderSourceSelfcoreEffectsState) : Int × ValidHeaderSourceSelfcoreEffectsState :=
  validHeaderSourceSelfcoreTerminalEffectsItems
    (if entryMark then (List.range (size+2)).map (fun q => (q,flat*(Binomial (size+1) q : Int))) else inner)
    history degrees base state

theorem valid_header_source_selfcore_terminal_schedule_effects_ENTIRE_native_projection (entryMark : Bool) (size : Nat)
    (flat : Int) (inner : FiniteWeightedTable Nat) (base : Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    let result := validHeaderSourceSelfcoreTerminalEffectsSchedule entryMark size flat inner base history degrees state
    let native := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) entryMark size flat inner base ⟨0,by omega⟩ history degrees state.core
    (result.1,result.2.core)=(native.1,native.2.2) ∧ ValidHeaderSourceSelfcoreHelperModels result.2 := by
  have result := valid_header_source_selfcore_terminal_effects_ENTIRE_native_projection
    (if entryMark then (List.range (size+2)).map (fun q => (q,flat*(Binomial (size+1) q : Int))) else inner) history degrees base state models
  have schedule := valid_header_source_selfcore_native_terminal_ENTIRE_schedule entryMark size flat inner base history degrees state.core
  exact ⟨(Prod.ext result.1 result.2.1).trans schedule.symm,result.2.2⟩

structure ValidHeaderSourceSelfcoreCallerState (Other : Type) where
  alphabet : StandaloneValidHeaderSelfcoreAlphabetState
  tables : StandaloneValidHeaderFMMSMSharedCache Other
  effects : ValidHeaderSourceSelfcoreEffectsState

def validHeaderSourceSelfcoreCallerView {Other : Type} (state : ValidHeaderSourceSelfcoreCallerState Other) :
    StandaloneValidHeaderSelfcoreMidQueryState Other := ⟨state.alphabet,state.tables,state.effects.core⟩

def validHeaderSourceSelfcoreCallerMidView {Other : Type} (result : Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other) :
    Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other :=
  (result.1,result.2.1,validHeaderSourceSelfcoreCallerView result.2.2)

def ValidHeaderSourceSelfcoreMidRefines {Other : Type}
    (result : Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other))
    (native : Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other)) : Prop :=
  result.map validHeaderSourceSelfcoreCallerMidView=native ∧
    ∀ value, result=some value → ValidHeaderSourceSelfcoreHelperModels value.2.2.effects

def validHeaderSourceSelfcoreTerminalEffectsQuery {Other : Type} (entryMark : Bool) (size base : Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other) :=
  if entryMark then
    (standaloneValidHeaderSelfcoreTableQuery "FS" size state.alphabet state.tables).bind (fun computed =>
      match computed.1 with
      | Sum.inr (Sum.inr scalar) =>
          let result := validHeaderSourceSelfcoreTerminalEffectsSchedule true size scalar [] base history degrees state.effects
          some (result.1,degrees,⟨computed.2.1,computed.2.2,result.2⟩)
      | _ => none)
  else
    (standaloneValidHeaderSelfcoreTableQuery "Is" size state.alphabet state.tables).bind (fun computed =>
      match computed.1 with
      | Sum.inr (Sum.inl table) =>
          let result := validHeaderSourceSelfcoreTerminalEffectsSchedule false size 0 table base history degrees state.effects
          some (result.1,degrees,⟨computed.2.1,computed.2.2,result.2⟩)
      | _ => none)

theorem valid_header_source_selfcore_terminal_query_effects_ENTIRE_native_projection {Other : Type}
    (entryMark : Bool) (size base : Nat) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreMidRefines (validHeaderSourceSelfcoreTerminalEffectsQuery entryMark size base history degrees state)
      ((standaloneValidHeaderSelfcoreMidTerminalQuery entryMark size base history degrees
        state.alphabet state.tables state.effects.core).map (fun result =>
          (result.1,degrees,⟨result.2.1,result.2.2.1,result.2.2.2⟩))) := by
  cases entryMark with
  | false =>
      cases found : standaloneValidHeaderSelfcoreTableQuery "Is" size state.alphabet state.tables with
      | none =>
          constructor
          · simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,standaloneValidHeaderSelfcoreMidTerminalQuery,Bool.false_eq_true,ite_false,found,Option.bind_none,Option.map_none]
          · intro value success;simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,Bool.false_eq_true,ite_false,found,Option.bind_none] at success;cases success
      | some computed =>
          rcases computed with ⟨payload,alphabet,cache⟩
          cases payload with
          | inl wrong =>
              constructor
              · simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,standaloneValidHeaderSelfcoreMidTerminalQuery,Bool.false_eq_true,ite_false,found,Option.bind_some,Option.map_none]
              · intro value success;simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,Bool.false_eq_true,ite_false,found,Option.bind_some] at success;cases success
          | inr payload =>
              cases payload with
              | inr wrong =>
                  constructor
                  · simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,standaloneValidHeaderSelfcoreMidTerminalQuery,Bool.false_eq_true,ite_false,found,Option.bind_some,Option.map_none]
                  · intro value success;simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,Bool.false_eq_true,ite_false,found,Option.bind_some] at success;cases success
              | inl table =>
                  have result := valid_header_source_selfcore_terminal_schedule_effects_ENTIRE_native_projection false size 0 table base history degrees state.effects models
                  constructor
                  · simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,standaloneValidHeaderSelfcoreMidTerminalQuery,Bool.false_eq_true,ite_false,found,Option.bind_some,Option.map_some]
                    apply congrArg some
                    exact congrArg (fun pair : Int × StandaloneValidHeaderSelfcoreContextState =>
                      (pair.1,degrees,(⟨alphabet,cache,pair.2⟩ : StandaloneValidHeaderSelfcoreMidQueryState Other))) result.1
                  · intro value success
                    simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,Bool.false_eq_true,ite_false,found,Option.bind_some,Option.some.injEq] at success
                    cases success
                    exact result.2
  | true =>
      cases found : standaloneValidHeaderSelfcoreTableQuery "FS" size state.alphabet state.tables with
      | none =>
          constructor
          · simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,found,Option.bind_none,Option.map_none]
          · intro value success;simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,ite_true,found,Option.bind_none] at success;cases success
      | some computed =>
          rcases computed with ⟨payload,alphabet,cache⟩
          cases payload with
          | inl wrong =>
              constructor
              · simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,found,Option.bind_some,Option.map_none]
              · intro value success;simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,ite_true,found,Option.bind_some] at success;cases success
          | inr payload =>
              cases payload with
              | inl wrong =>
                  constructor
                  · simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,found,Option.bind_some,Option.map_none]
                  · intro value success;simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,ite_true,found,Option.bind_some] at success;cases success
              | inr scalar =>
                  have result := valid_header_source_selfcore_terminal_schedule_effects_ENTIRE_native_projection true size scalar [] base history degrees state.effects models
                  constructor
                  · simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,found,Option.bind_some,Option.map_some]
                    apply congrArg some
                    exact congrArg (fun pair : Int × StandaloneValidHeaderSelfcoreContextState =>
                      (pair.1,degrees,(⟨alphabet,cache,pair.2⟩ : StandaloneValidHeaderSelfcoreMidQueryState Other))) result.1
                  · intro value success
                    simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,ite_true,found,Option.bind_some,Option.some.injEq] at success
                    cases success
                    exact result.2


def validHeaderSourceSelfcoreMidEffectsItems {Other : Type} :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey → StandaloneValidHeaderSelfcoreMidHistory → List Nat →
    (StandaloneValidHeaderSelfcoreMidHistory → List Nat → ValidHeaderSourceSelfcoreCallerState Other →
      Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other)) →
    ValidHeaderSourceSelfcoreCallerState Other → Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other)
  | [],_history,degrees,_next,state => some (0,degrees,state)
  | entry::rest,history,degrees,next,state =>
    (next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state).bind (fun child =>
      (validHeaderSourceSelfcoreMidEffectsItems rest history child.2.1.dropLast next child.2.2).map
        (fun later => (entry.2*child.1+later.1,later.2)))

theorem valid_header_source_selfcore_mid_items_effects_ENTIRE_native_projection {Other : Type}
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (next : StandaloneValidHeaderSelfcoreMidHistory → List Nat → ValidHeaderSourceSelfcoreCallerState Other →
      Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other))
    (nativeNext : StandaloneValidHeaderSelfcoreMidHistory → List Nat → StandaloneValidHeaderSelfcoreMidQueryState Other →
      Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other))
    (correct : ∀ h d s, ValidHeaderSourceSelfcoreHelperModels s.effects →
      ValidHeaderSourceSelfcoreMidRefines (next h d s) (nativeNext h d (validHeaderSourceSelfcoreCallerView s)))
    (state : ValidHeaderSourceSelfcoreCallerState Other) (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreMidRefines (validHeaderSourceSelfcoreMidEffectsItems table history degrees next state)
      (standaloneValidHeaderSelfcoreMidQueryItems table history degrees nativeNext (validHeaderSourceSelfcoreCallerView state)) := by
  induction table generalizing degrees state with
  | nil => exact ⟨rfl,by intro value equal;cases equal;exact models⟩
  | cons entry rest ih =>
      have first := correct (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state models
      cases found : next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state with
      | none =>
          have bridge := first.1
          rw [found,Option.map_none] at bridge
          constructor
          · rw [validHeaderSourceSelfcoreMidEffectsItems,standaloneValidHeaderSelfcoreMidQueryItems,found,←bridge]
            rfl
          · intro value equal
            rw [validHeaderSourceSelfcoreMidEffectsItems,found,Option.bind_none] at equal
            cases equal
      | some child =>
          have bridge := first.1
          rw [found,Option.map_some] at bridge
          have later := ih child.2.1.dropLast child.2.2 (first.2 child found)
          cases finished : validHeaderSourceSelfcoreMidEffectsItems rest history child.2.1.dropLast next child.2.2 with
          | none =>
              have laterBridge := later.1
              rw [finished,Option.map_none] at laterBridge
              constructor
              · rw [validHeaderSourceSelfcoreMidEffectsItems,standaloneValidHeaderSelfcoreMidQueryItems,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceSelfcoreCallerMidView,finished,←laterBridge,Option.map_none]
              · intro value equal
                rw [validHeaderSourceSelfcoreMidEffectsItems,found,Option.bind_some,finished,Option.map_none] at equal
                cases equal
          | some result =>
              have laterBridge := later.1
              rw [finished,Option.map_some] at laterBridge
              constructor
              · rw [validHeaderSourceSelfcoreMidEffectsItems,standaloneValidHeaderSelfcoreMidQueryItems,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceSelfcoreCallerMidView,finished,←laterBridge,Option.map_some]
              · intro value equal
                rw [validHeaderSourceSelfcoreMidEffectsItems,found,Option.bind_some,finished,Option.map_some] at equal
                cases equal
                exact later.2 result finished

def validHeaderSourceSelfcoreMidEffectsRec {Other : Type} (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) :
    Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other) :=
  if terminal : j.val=k then
    validHeaderSourceSelfcoreTerminalEffectsQuery entryMark (sizes k) base history degrees state
  else (standaloneValidHeaderSelfcoreTableQuery "M" (sizes j.val) state.alphabet state.tables).bind (fun computed =>
    match computed.1 with
    | Sum.inl table => validHeaderSourceSelfcoreMidEffectsItems table history degrees
        (fun h d s => validHeaderSourceSelfcoreMidEffectsRec k sizes entryMark base ⟨j.val+1,by omega⟩ h d s)
        ⟨computed.2.1,computed.2.2,state.effects⟩
    | _ => none)
termination_by k-j.val

theorem valid_header_source_selfcore_mid_rec_effects_ENTIRE_native_projection {Other : Type}
    (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat) (j : Fin (k+1))
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreMidRefines (validHeaderSourceSelfcoreMidEffectsRec k sizes entryMark base j history degrees state)
      (standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base j history degrees (validHeaderSourceSelfcoreCallerView state)) := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance → ∀ history degrees (state : ValidHeaderSourceSelfcoreCallerState Other),
      ValidHeaderSourceSelfcoreHelperModels state.effects →
      ValidHeaderSourceSelfcoreMidRefines (validHeaderSourceSelfcoreMidEffectsRec k sizes entryMark base index history degrees state)
        (standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base index history degrees (validHeaderSourceSelfcoreCallerView state)) := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
        intro index measured history degrees state models
        by_cases terminal : index.val=k
        · rw [validHeaderSourceSelfcoreMidEffectsRec.eq_def,standaloneValidHeaderSelfcoreMidQueryRec.eq_def]
          simp only [dite_eq_left terminal,validHeaderSourceSelfcoreCallerView]
          exact valid_header_source_selfcore_terminal_query_effects_ENTIRE_native_projection entryMark (sizes k) base history degrees state models
        · have bounded : index.val+1<k+1 := by omega
          have less : k-(index.val+1)<distance := by omega
          have child := fun h d s m => ih _ less ⟨index.val+1,bounded⟩ rfl h d s m
          rw [validHeaderSourceSelfcoreMidEffectsRec.eq_def,standaloneValidHeaderSelfcoreMidQueryRec.eq_def]
          simp only [dite_eq_right terminal,validHeaderSourceSelfcoreCallerView]
          cases found : standaloneValidHeaderSelfcoreTableQuery "M" (sizes index.val) state.alphabet state.tables with
          | none => exact ⟨rfl,by intro value equal;cases equal⟩
          | some computed =>
              rcases computed with ⟨payload,alphabet,cache⟩
              cases payload with
              | inr wrong => exact ⟨rfl,by intro value equal;cases equal⟩
              | inl table =>
                  exact valid_header_source_selfcore_mid_items_effects_ENTIRE_native_projection table history degrees _ _ child
                    ⟨alphabet,cache,state.effects⟩ models
  exact all (k-j.val) j rfl history degrees state models

def validHeaderSourceSelfcoreMidEffectsWholeQuery {Other : Type} (n k : Nat) (positive : 0<k)
    (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) :
    Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other) :=
  validHeaderSourceSelfcoreMidEffectsRec k sizes entryMark (n+1) ⟨1,by omega⟩ [] [initialDegree] state

theorem valid_header_source_selfcore_mid_whole_effects_ENTIRE_native_projection {Other : Type}
    (n k : Nat) (positive : 0<k) (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreMidRefines (validHeaderSourceSelfcoreMidEffectsWholeQuery n k positive sizes entryMark initialDegree state)
      (standaloneValidHeaderSelfcoreMidWholeQuery n k positive sizes entryMark initialDegree (validHeaderSourceSelfcoreCallerView state)) :=
  valid_header_source_selfcore_mid_rec_effects_ENTIRE_native_projection k sizes entryMark (n+1) _ [] [initialDegree] state models


def validHeaderSourceSelfcoreCallerResultView {Value Other : Type} (result : Value × ValidHeaderSourceSelfcoreCallerState Other) :
    Value × StandaloneValidHeaderSelfcoreMidQueryState Other := (result.1,validHeaderSourceSelfcoreCallerView result.2)

def ValidHeaderSourceSelfcoreCallerRefines {Value Other : Type}
    (result : Option (Value × ValidHeaderSourceSelfcoreCallerState Other))
    (native : Option (Value × StandaloneValidHeaderSelfcoreMidQueryState Other)) : Prop :=
  result.map validHeaderSourceSelfcoreCallerResultView=native ∧
    ∀ value, result=some value → ValidHeaderSourceSelfcoreHelperModels value.2.effects

theorem valid_header_source_selfcore_caller_effects_ENTIRE_map_projection {Other : Type}
    (f : Int → Int) (result : Option (Int × ValidHeaderSourceSelfcoreCallerState Other))
    (native : Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other))
    (correct : ValidHeaderSourceSelfcoreCallerRefines result native) :
    ValidHeaderSourceSelfcoreCallerRefines (result.map (fun r => (f r.1,r.2))) (native.map (fun r => (f r.1,r.2))) := by
  constructor
  · rw [Option.map_map,←correct.1,Option.map_map];rfl
  · intro value success
    cases found : result with
    | none => rw [found,Option.map_none] at success;cases success
    | some pair =>
        rw [found,Option.map_some] at success
        cases success
        exact correct.2 pair found

def validHeaderSourceSelfcoreAEffectsItems {Other : Type} (n depth : Nat) (row : List Nat) (flag : Bool) :
    FiniteWeightedTable Nat → ValidHeaderSourceSelfcoreCallerState Other →
    Option (Int × ValidHeaderSourceSelfcoreCallerState Other)
  | [],state => some (0,state)
  | entry::rest,state =>
    (validHeaderSourceSelfcoreMidEffectsWholeQuery n (depth+1) (by omega)
      (fun index => (row[index]?.getD 1)-1) flag entry.1 state).bind (fun child =>
      (validHeaderSourceSelfcoreAEffectsItems n depth row flag rest child.2.2).map
        (fun later => (entry.2*child.1+later.1,later.2)))

theorem valid_header_source_selfcore_A_items_effects_ENTIRE_native_projection {Other : Type}
    (n depth : Nat) (row : List Nat) (flag : Bool) (table : FiniteWeightedTable Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreCallerRefines (validHeaderSourceSelfcoreAEffectsItems n depth row flag table state)
      (selfcoreSourceActualAItems n depth row flag table (validHeaderSourceSelfcoreCallerView state)) := by
  induction table generalizing state with
  | nil => exact ⟨rfl,by intro value equal;cases equal;exact models⟩
  | cons entry rest ih =>
      have first := valid_header_source_selfcore_mid_whole_effects_ENTIRE_native_projection n (depth+1) (by omega)
        (fun index => (row[index]?.getD 1)-1) flag entry.1 state models
      cases found : validHeaderSourceSelfcoreMidEffectsWholeQuery n (depth+1) (by omega)
          (fun index => (row[index]?.getD 1)-1) flag entry.1 state with
      | none =>
          have bridge := first.1
          rw [found,Option.map_none] at bridge
          constructor
          · rw [validHeaderSourceSelfcoreAEffectsItems,selfcoreSourceActualAItems,found,←bridge];rfl
          · intro value equal
            rw [validHeaderSourceSelfcoreAEffectsItems,found,Option.bind_none] at equal
            cases equal
      | some child =>
          have bridge := first.1
          rw [found,Option.map_some] at bridge
          have later := ih child.2.2 (first.2 child found)
          cases finished : validHeaderSourceSelfcoreAEffectsItems n depth row flag rest child.2.2 with
          | none =>
              have laterBridge := later.1
              rw [finished,Option.map_none] at laterBridge
              constructor
              · rw [validHeaderSourceSelfcoreAEffectsItems,selfcoreSourceActualAItems,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceSelfcoreCallerMidView,finished,←laterBridge,Option.map_none]
              · intro value equal
                rw [validHeaderSourceSelfcoreAEffectsItems,found,Option.bind_some,finished,Option.map_none] at equal
                cases equal
          | some result =>
              have laterBridge := later.1
              rw [finished,Option.map_some] at laterBridge
              constructor
              · rw [validHeaderSourceSelfcoreAEffectsItems,selfcoreSourceActualAItems,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceSelfcoreCallerMidView,validHeaderSourceSelfcoreCallerResultView,finished,←laterBridge,Option.map_some]
              · intro value equal
                rw [validHeaderSourceSelfcoreAEffectsItems,found,Option.bind_some,finished,Option.map_some] at equal
                cases equal
                exact later.2 result finished

def validHeaderSourceSelfcoreSizeRowEffectsQuery {Other : Type} (n depth : Nat) (row : List Nat) (flag : Bool)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Option (Int × ValidHeaderSourceSelfcoreCallerState Other) :=
  (standaloneValidHeaderSelfcoreTableQuery "A" ((row[0]?.getD 1)-1) state.alphabet state.tables).bind
    (fun result => match result.1 with
      | Sum.inr (Sum.inl table) =>
        (validHeaderSourceSelfcoreAEffectsItems n depth row flag table ⟨result.2.1,result.2.2,state.effects⟩).map
          (fun later => (selfcoreSourceLiteralLabelFactor n depth flag row*later.1,later.2))
      | _ => none)

theorem valid_header_source_selfcore_size_row_effects_ENTIRE_native_projection {Other : Type}
    (n depth : Nat) (row : List Nat) (flag : Bool) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreCallerRefines (validHeaderSourceSelfcoreSizeRowEffectsQuery n depth row flag state)
      (selfcoreSourceActualSizeRowQuery n depth row flag (validHeaderSourceSelfcoreCallerView state)) := by
  unfold validHeaderSourceSelfcoreSizeRowEffectsQuery selfcoreSourceActualSizeRowQuery
  dsimp only [validHeaderSourceSelfcoreCallerView]
  cases found : standaloneValidHeaderSelfcoreTableQuery "A" ((row[0]?.getD 1)-1) state.alphabet state.tables with
  | none => exact ⟨rfl,by intro value equal;cases equal⟩
  | some computed =>
      rcases computed with ⟨payload,alphabet,cache⟩
      cases payload with
      | inl wrong => exact ⟨rfl,by intro value equal;cases equal⟩
      | inr payload =>
          cases payload with
          | inr wrong => exact ⟨rfl,by intro value equal;cases equal⟩
          | inl table =>
              exact valid_header_source_selfcore_caller_effects_ENTIRE_map_projection
                (fun value => selfcoreSourceLiteralLabelFactor n depth flag row*value) _ _
                (valid_header_source_selfcore_A_items_effects_ENTIRE_native_projection n depth row flag table
                  ⟨alphabet,cache,state.effects⟩ models)

def validHeaderSourceSelfcoreSumEffectsQuery {Item Other : Type}
    (query : Item → ValidHeaderSourceSelfcoreCallerState Other → Option (Int × ValidHeaderSourceSelfcoreCallerState Other)) :
    List Item → ValidHeaderSourceSelfcoreCallerState Other → Option (Int × ValidHeaderSourceSelfcoreCallerState Other)
  | [],state => some (0,state)
  | item::rest,state => (query item state).bind (fun first =>
      (validHeaderSourceSelfcoreSumEffectsQuery query rest first.2).map
        (fun later => (first.1+later.1,later.2)))

theorem valid_header_source_selfcore_sum_effects_ENTIRE_native_projection {Item Other : Type}
    (query : Item → ValidHeaderSourceSelfcoreCallerState Other → Option (Int × ValidHeaderSourceSelfcoreCallerState Other))
    (nativeQuery : Item → StandaloneValidHeaderSelfcoreMidQueryState Other → Option (Int × StandaloneValidHeaderSelfcoreMidQueryState Other))
    (correct : ∀ item state, ValidHeaderSourceSelfcoreHelperModels state.effects →
      ValidHeaderSourceSelfcoreCallerRefines (query item state) (nativeQuery item (validHeaderSourceSelfcoreCallerView state)))
    (items : List Item) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreCallerRefines (validHeaderSourceSelfcoreSumEffectsQuery query items state)
      (selfcoreSourceActualSumQuery nativeQuery items (validHeaderSourceSelfcoreCallerView state)) := by
  induction items generalizing state with
  | nil => exact ⟨rfl,by intro value equal;cases equal;exact models⟩
  | cons item rest ih =>
      have first := correct item state models
      cases found : query item state with
      | none =>
          have bridge := first.1
          rw [found,Option.map_none] at bridge
          constructor
          · rw [validHeaderSourceSelfcoreSumEffectsQuery,selfcoreSourceActualSumQuery,found,←bridge];rfl
          · intro value equal
            rw [validHeaderSourceSelfcoreSumEffectsQuery,found,Option.bind_none] at equal
            cases equal
      | some child =>
          have bridge := first.1
          rw [found,Option.map_some] at bridge
          have later := ih child.2 (first.2 child found)
          cases finished : validHeaderSourceSelfcoreSumEffectsQuery query rest child.2 with
          | none =>
              have laterBridge := later.1
              rw [finished,Option.map_none] at laterBridge
              constructor
              · rw [validHeaderSourceSelfcoreSumEffectsQuery,selfcoreSourceActualSumQuery,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceSelfcoreCallerResultView,finished,←laterBridge,Option.map_none]
              · intro value equal
                rw [validHeaderSourceSelfcoreSumEffectsQuery,found,Option.bind_some,finished,Option.map_none] at equal
                cases equal
          | some result =>
              have laterBridge := later.1
              rw [finished,Option.map_some] at laterBridge
              constructor
              · rw [validHeaderSourceSelfcoreSumEffectsQuery,selfcoreSourceActualSumQuery,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceSelfcoreCallerResultView,finished,←laterBridge,Option.map_some]
              · intro value equal
                rw [validHeaderSourceSelfcoreSumEffectsQuery,found,Option.bind_some,finished,Option.map_some] at equal
                cases equal
                exact later.2 result finished

def validHeaderSourceSelfcoreDepthEffectsQuery {Other : Type} (n depth : Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Option (Int × ValidHeaderSourceSelfcoreCallerState Other) :=
  validHeaderSourceSelfcoreSumEffectsQuery
    (fun row state => if 2≤row.getD (depth+1) 0 then
      validHeaderSourceSelfcoreSumEffectsQuery (fun flag state => validHeaderSourceSelfcoreSizeRowEffectsQuery n depth row flag state)
        [true,false] state
      else some (0,state))
    (selfcoreSourcePositiveCompositions (depth+2) n) state

theorem valid_header_source_selfcore_depth_effects_ENTIRE_native_projection {Other : Type}
    (n depth : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreCallerRefines (validHeaderSourceSelfcoreDepthEffectsQuery n depth state)
      (selfcoreSourceActualDepthQuery n depth (validHeaderSourceSelfcoreCallerView state)) := by
  unfold validHeaderSourceSelfcoreDepthEffectsQuery selfcoreSourceActualDepthQuery
  refine valid_header_source_selfcore_sum_effects_ENTIRE_native_projection _ _ ?_ _ state models
  intro row current valid
  by_cases fat : 2≤row.getD (depth+1) 0
  · simp only [ite_eq_left fat]
    exact valid_header_source_selfcore_sum_effects_ENTIRE_native_projection _ _
      (fun flag current valid => valid_header_source_selfcore_size_row_effects_ENTIRE_native_projection n depth row flag current valid)
      [true,false] current valid
  · simp only [ite_eq_right fat]
    exact ⟨rfl,by intro value equal;cases equal;exact valid⟩

def validHeaderSourceSelfcoreWholeEffectsQuery {Other : Type} (n : Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Option (Int × ValidHeaderSourceSelfcoreCallerState Other) :=
  (standaloneValidHeaderSelfcoreTableQuery "FL" n state.alphabet state.tables).bind
    (fun result => match result.1 with
      | Sum.inr (Sum.inr flat) =>
        (validHeaderSourceSelfcoreSumEffectsQuery (fun k state => validHeaderSourceSelfcoreDepthEffectsQuery n (k-1) state)
          (List.range' 1 (n-2)) ⟨result.2.1,result.2.2,state.effects⟩).map
            (fun later => (flat+later.1,later.2))
      | _ => none)

theorem valid_header_source_selfcore_whole_effects_ENTIRE_native_projection {Other : Type}
    (n : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreCallerRefines (validHeaderSourceSelfcoreWholeEffectsQuery n state)
      (selfcoreSourceActualWholeQuery n (validHeaderSourceSelfcoreCallerView state)) := by
  unfold validHeaderSourceSelfcoreWholeEffectsQuery selfcoreSourceActualWholeQuery
  dsimp only [validHeaderSourceSelfcoreCallerView]
  cases found : standaloneValidHeaderSelfcoreTableQuery "FL" n state.alphabet state.tables with
  | none => exact ⟨rfl,by intro value equal;cases equal⟩
  | some computed =>
      rcases computed with ⟨payload,alphabet,cache⟩
      cases payload with
      | inl wrong => exact ⟨rfl,by intro value equal;cases equal⟩
      | inr payload =>
          cases payload with
          | inl wrong => exact ⟨rfl,by intro value equal;cases equal⟩
          | inr flat =>
              exact valid_header_source_selfcore_caller_effects_ENTIRE_map_projection (fun value => flat+value) _ _
                (valid_header_source_selfcore_sum_effects_ENTIRE_native_projection _ _
                  (fun k current valid => valid_header_source_selfcore_depth_effects_ENTIRE_native_projection n (k-1) current valid)
                  (List.range' 1 (n-2)) ⟨alphabet,cache,state.effects⟩ models)

def ValidHeaderSourceSelfcoreCallerModels {Other : Type} (state : ValidHeaderSourceSelfcoreCallerState Other) : Prop :=
  StandaloneValidHeaderSelfcoreMidQueryModels (validHeaderSourceSelfcoreCallerView state) ∧
    StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet ∧ ValidHeaderSourceSelfcoreHelperModels state.effects

theorem valid_header_source_selfcore_whole_effects_ENTIRE_original_count_and_context {Other : Type}
    (n : Nat) (domain : 2≤n) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreCallerModels state) :
    ∃ value updated, validHeaderSourceSelfcoreWholeEffectsQuery n state=some (value,updated) ∧
      value=(OeisLabeledSelfcoreNumber n : Int) ∧ ValidHeaderSourceSelfcoreCallerModels updated := by
  obtain ⟨value,native,run,counted,valid,zero⟩ :=
    selfcore_source_actual_CANONICAL_ALL_orders_execution_count_models n domain (validHeaderSourceSelfcoreCallerView state) models.1 models.2.1
  have refined := valid_header_source_selfcore_whole_effects_ENTIRE_native_projection n state models.2.2
  have projected := refined.1
  rw [run] at projected
  cases actual : validHeaderSourceSelfcoreWholeEffectsQuery n state with
  | none => rw [actual,Option.map_none] at projected;cases projected
  | some result =>
      rw [actual,Option.map_some,Option.some.injEq] at projected
      have valueEq := congrArg Prod.fst projected
      have stateEq := congrArg Prod.snd projected
      dsimp only [validHeaderSourceSelfcoreCallerResultView] at valueEq stateEq
      refine ⟨result.1,result.2,rfl,valueEq.trans counted,?_,?_,refined.2 result actual⟩
      · change StandaloneValidHeaderSelfcoreMidQueryModels (validHeaderSourceSelfcoreCallerView result.2)
        rw [stateEq];exact valid
      · change StandaloneValidHeaderSelfcoreIsZeroCacheModels (validHeaderSourceSelfcoreCallerView result.2).alphabet
        rw [stateEq];exact zero


def validHeaderSourceSelfcoreCountEffectsRequests {Other : Type} : List Nat →
    ValidHeaderSourceSelfcoreCallerState Other → Option (List Int × ValidHeaderSourceSelfcoreCallerState Other)
  | [],state => some ([],state)
  | n::rest,state => (validHeaderSourceSelfcoreWholeEffectsQuery n state).bind (fun first =>
      (validHeaderSourceSelfcoreCountEffectsRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

theorem valid_header_source_selfcore_requests_effects_ENTIRE_native_projection {Other : Type}
    (orders : List Nat) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreCallerRefines (validHeaderSourceSelfcoreCountEffectsRequests orders state)
      (selfcoreSourceActualCountRequests orders (validHeaderSourceSelfcoreCallerView state)) := by
  induction orders generalizing state with
  | nil => exact ⟨rfl,by intro value equal;cases equal;exact models⟩
  | cons n rest ih =>
      have first := valid_header_source_selfcore_whole_effects_ENTIRE_native_projection n state models
      cases found : validHeaderSourceSelfcoreWholeEffectsQuery n state with
      | none =>
          have bridge := first.1
          rw [found,Option.map_none] at bridge
          constructor
          · rw [validHeaderSourceSelfcoreCountEffectsRequests,selfcoreSourceActualCountRequests,found,←bridge];rfl
          · intro value equal
            rw [validHeaderSourceSelfcoreCountEffectsRequests,found,Option.bind_none] at equal
            cases equal
      | some child =>
          have bridge := first.1
          rw [found,Option.map_some] at bridge
          have later := ih child.2 (first.2 child found)
          cases finished : validHeaderSourceSelfcoreCountEffectsRequests rest child.2 with
          | none =>
              have laterBridge := later.1
              rw [finished,Option.map_none] at laterBridge
              constructor
              · rw [validHeaderSourceSelfcoreCountEffectsRequests,selfcoreSourceActualCountRequests,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceSelfcoreCallerResultView,finished,←laterBridge,Option.map_none]
              · intro value equal
                rw [validHeaderSourceSelfcoreCountEffectsRequests,found,Option.bind_some,finished,Option.map_none] at equal
                cases equal
          | some result =>
              have laterBridge := later.1
              rw [finished,Option.map_some] at laterBridge
              constructor
              · rw [validHeaderSourceSelfcoreCountEffectsRequests,selfcoreSourceActualCountRequests,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceSelfcoreCallerResultView,finished,←laterBridge,Option.map_some]
              · intro value equal
                rw [validHeaderSourceSelfcoreCountEffectsRequests,found,Option.bind_some,finished,Option.map_some] at equal
                cases equal
                exact later.2 result finished

theorem valid_header_source_selfcore_requests_effects_ENTIRE_original_counts_and_context {Other : Type}
    (orders : List Nat) (domain : ∀n,n∈orders → 2≤n) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreCallerModels state) :
    ∃ values updated, validHeaderSourceSelfcoreCountEffectsRequests orders state=some (values,updated) ∧
      values=orders.map (fun n => (OeisLabeledSelfcoreNumber n : Int)) ∧ ValidHeaderSourceSelfcoreCallerModels updated := by
  induction orders generalizing state with
  | nil => exact ⟨[],state,rfl,rfl,models⟩
  | cons n rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ :=
        valid_header_source_selfcore_whole_effects_ENTIRE_original_count_and_context n (domain n (by simp)) state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih
        (fun n member => domain n (List.mem_cons_of_mem _ member)) next valid
      refine ⟨first::later,updated,?_,?_,lastModels⟩
      · rw [validHeaderSourceSelfcoreCountEffectsRequests,run,Option.bind_some,executed,Option.map_some]
      · rw [List.map_cons,counted,total]

def validHeaderSourceSelfcoreSequenceEffectsQuery {Other : Type} (nmax : Int)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Option (List Int × ValidHeaderSourceSelfcoreCallerState Other) :=
  if nmax<2 then some ([],state)
  else validHeaderSourceSelfcoreCountEffectsRequests (List.range' 2 (nmax.toNat-1)) state

theorem valid_header_source_selfcore_sequence_effects_ENTIRE_native_projection {Other : Type}
    (nmax : Int) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    ValidHeaderSourceSelfcoreCallerRefines (validHeaderSourceSelfcoreSequenceEffectsQuery nmax state)
      (selfcoreSourceActualIntegerSequence nmax (validHeaderSourceSelfcoreCallerView state)) := by
  unfold validHeaderSourceSelfcoreSequenceEffectsQuery selfcoreSourceActualIntegerSequence
  by_cases empty : nmax<2
  · rw [ite_eq_left empty,ite_eq_left empty]
    exact ⟨rfl,by intro value equal;cases equal;exact models⟩
  · rw [ite_eq_right empty,ite_eq_right empty]
    exact valid_header_source_selfcore_requests_effects_ENTIRE_native_projection _ state models

theorem valid_header_source_selfcore_sequence_effects_ENTIRE_original_counts_and_context {Other : Type}
    (nmax : Int) (state : ValidHeaderSourceSelfcoreCallerState Other) (models : ValidHeaderSourceSelfcoreCallerModels state) :
    ∃ values updated, validHeaderSourceSelfcoreSequenceEffectsQuery nmax state=some (values,updated) ∧
      values=(List.range' 2 (nmax.toNat-1)).map (fun n => (OeisLabeledSelfcoreNumber n : Int)) ∧
      ValidHeaderSourceSelfcoreCallerModels updated := by
  unfold validHeaderSourceSelfcoreSequenceEffectsQuery
  by_cases empty : nmax<2
  · have zero : nmax.toNat-1=0 := by omega
    rw [ite_eq_left empty,zero]
    exact ⟨[],state,rfl,rfl,models⟩
  · rw [ite_eq_right empty]
    exact valid_header_source_selfcore_requests_effects_ENTIRE_original_counts_and_context _
      (fun n member => ((selfcore_source_actual_integer_ENTIRE_inclusive_range nmax n).mp member).1) state models

def validHeaderSourceSelfcoreSignedEffectsQuery {Other : Type} (n : Int)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Option (Except Int (Int × ValidHeaderSourceSelfcoreCallerState Other)) :=
  if n<2 then some (.error n) else (validHeaderSourceSelfcoreWholeEffectsQuery n.toNat state).map Except.ok

def validHeaderSourceSelfcoreSignedEffectsView {Other : Type}
    (result : Except Int (Int × ValidHeaderSourceSelfcoreCallerState Other)) :
    Except Int (Int × StandaloneValidHeaderSelfcoreMidQueryState Other) :=
  match result with
  | .error n => .error n
  | .ok pair => .ok (validHeaderSourceSelfcoreCallerResultView pair)

theorem valid_header_source_selfcore_signed_effects_ENTIRE_native_projection {Other : Type}
    (n : Int) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.effects) :
    (validHeaderSourceSelfcoreSignedEffectsQuery n state).map validHeaderSourceSelfcoreSignedEffectsView=
      selfcoreSourceActualSignedCountQuery n (validHeaderSourceSelfcoreCallerView state) := by
  unfold validHeaderSourceSelfcoreSignedEffectsQuery selfcoreSourceActualSignedCountQuery
  by_cases invalid : n<2
  · rw [ite_eq_left invalid,ite_eq_left invalid];rfl
  · rw [ite_eq_right invalid,ite_eq_right invalid,Option.map_map]
    have projected := (valid_header_source_selfcore_whole_effects_ENTIRE_native_projection n.toNat state models).1
    rw [←projected,Option.map_map];rfl

theorem valid_header_source_selfcore_signed_effects_ENTIRE_error {Other : Type}
    (n : Int) (invalid : n<2) (state : ValidHeaderSourceSelfcoreCallerState Other) :
    validHeaderSourceSelfcoreSignedEffectsQuery n state=some (.error n) := by
  rw [validHeaderSourceSelfcoreSignedEffectsQuery,ite_eq_left invalid]

theorem valid_header_source_selfcore_signed_effects_ENTIRE_original_count_and_context {Other : Type}
    (n : Int) (domain : 2≤n) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (models : ValidHeaderSourceSelfcoreCallerModels state) :
    ∃ value updated, validHeaderSourceSelfcoreSignedEffectsQuery n state=some (.ok (value,updated)) ∧
      value=(OeisLabeledSelfcoreNumber n.toNat : Int) ∧ ValidHeaderSourceSelfcoreCallerModels updated := by
  obtain ⟨value,updated,run,counted,valid⟩ :=
    valid_header_source_selfcore_whole_effects_ENTIRE_original_count_and_context n.toNat (by omega) state models
  exact ⟨value,updated,by rw [validHeaderSourceSelfcoreSignedEffectsQuery,ite_eq_right (by omega),run,Option.map_some],counted,valid⟩

def validHeaderSourceSelfcoreCallerInitial {Other : Type} : ValidHeaderSourceSelfcoreCallerState Other :=
  ⟨[],[],validHeaderSourceSelfcoreEffectsInitial⟩

theorem valid_header_source_selfcore_caller_effects_ENTIRE_cold_models {Other : Type} :
    ValidHeaderSourceSelfcoreCallerModels (validHeaderSourceSelfcoreCallerInitial (Other:=Other)) :=
  ⟨(selfcore_source_actual_initial_state_models (Other:=Other)).1,
    (selfcore_source_actual_initial_state_models (Other:=Other)).2,
    valid_header_source_selfcore_effects_ENTIRE_cold_models.1⟩


/-- The same instrumented recursive execution restores the actual mutable degree
vector; no degree restoration premise or hypothetical child callback is supplied. -/
theorem valid_header_source_selfcore_mid_whole_effects_ENTIRE_execution_and_degree_restore {Other : Type}
    (n k : Nat) (positive : 0<k) (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (models : ValidHeaderSourceSelfcoreCallerModels state) :
    ∃ value updated, validHeaderSourceSelfcoreMidEffectsWholeQuery n k positive sizes entryMark initialDegree state=
      some (value,[initialDegree],updated) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels (validHeaderSourceSelfcoreCallerView updated) ∧
      ValidHeaderSourceSelfcoreHelperModels updated.effects := by
  obtain ⟨value,native,run,valid⟩ := standalone_valid_header_selfcore_mid_actual_WHOLE_query_models
    n k positive sizes entryMark initialDegree (validHeaderSourceSelfcoreCallerView state) models.1
  have refined := valid_header_source_selfcore_mid_whole_effects_ENTIRE_native_projection n k positive sizes entryMark initialDegree state models.2.2
  have projected := refined.1
  rw [run] at projected
  cases actual : validHeaderSourceSelfcoreMidEffectsWholeQuery n k positive sizes entryMark initialDegree state with
  | none => rw [actual,Option.map_none] at projected;cases projected
  | some result =>
      rw [actual,Option.map_some,Option.some.injEq] at projected
      have degrees := congrArg (fun pair : Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other => pair.2.1) projected
      have context := congrArg (fun pair : Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other => pair.2.2) projected
      dsimp only [validHeaderSourceSelfcoreCallerMidView] at degrees context
      refine ⟨result.1,result.2.2,?_,?_,refined.2 result actual⟩
      · rw [←degrees]
      · rw [context];exact valid

theorem valid_header_source_selfcore_whole_effects_ENTIRE_ALL_orders_cold_original_count {Other : Type}
    (n : Nat) (domain : 2≤n) :
    ∃ value updated, validHeaderSourceSelfcoreWholeEffectsQuery n (validHeaderSourceSelfcoreCallerInitial (Other:=Other))=some (value,updated) ∧
      value=(OeisLabeledSelfcoreNumber n : Int) ∧ ValidHeaderSourceSelfcoreCallerModels updated :=
  valid_header_source_selfcore_whole_effects_ENTIRE_original_count_and_context n domain _
    valid_header_source_selfcore_caller_effects_ENTIRE_cold_models

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- The source globals have one T2M dictionary and one instrumented selfcore
context. Imported FMM tables occupy that same selfcore field; the election
flat dictionary remains its separate original field. -/
structure ValidHeaderSourceGlobalEffectsState (Other : Type) where
  electionMemo : StandaloneValidHeaderElectionCountMemo
  everywhere : StandaloneEverywhereFlatState
  robinson : StandaloneValidHeaderStrongRobinsonCaches
  t2m : StandaloneValidHeaderStrongSomeCaches
  selfcore : ValidHeaderSourceSelfcoreCallerState Other

def validHeaderSourceGlobalEffectsView {Other : Type} (state : ValidHeaderSourceGlobalEffectsState Other) :
    ValidHeaderSourceSharedT2MState Other :=
  ⟨state.electionMemo,state.everywhere,state.robinson,state.t2m,validHeaderSourceSelfcoreCallerView state.selfcore⟩

def validHeaderSourceGlobalEffectsResultView {Value Other : Type}
    (result : Value × ValidHeaderSourceGlobalEffectsState Other) : Value × ValidHeaderSourceSharedT2MState Other :=
  (result.1,validHeaderSourceGlobalEffectsView result.2)

def ValidHeaderSourceGlobalEffectsModels {Other : Type} (state : ValidHeaderSourceGlobalEffectsState Other) : Prop :=
  ValidHeaderSourceSharedStrongFullModels (validHeaderSourceGlobalEffectsView state) ∧
    ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects

def ValidHeaderSourceGlobalEffectsRefines {Value Other : Type}
    (result : Option (Value × ValidHeaderSourceGlobalEffectsState Other))
    (native : Option (Value × ValidHeaderSourceSharedT2MState Other)) : Prop :=
  result.map validHeaderSourceGlobalEffectsResultView=native ∧
    ∀ value, result=some value → ValidHeaderSourceSelfcoreHelperModels value.2.selfcore.effects

theorem valid_header_source_global_effects_ENTIRE_map_projection {Value Next Other : Type}
    (f : Value → Next) (result : Option (Value × ValidHeaderSourceGlobalEffectsState Other))
    (native : Option (Value × ValidHeaderSourceSharedT2MState Other))
    (correct : ValidHeaderSourceGlobalEffectsRefines result native) :
    ValidHeaderSourceGlobalEffectsRefines (result.map (fun r => (f r.1,r.2))) (native.map (fun r => (f r.1,r.2))) := by
  constructor
  · rw [Option.map_map,←correct.1,Option.map_map];rfl
  · intro value success
    cases found : result with
    | none => rw [found,Option.map_none] at success;cases success
    | some pair =>
        rw [found,Option.map_some] at success
        cases success
        exact correct.2 pair found

/-- Actual six callers; the selfcore branch invokes the complete instrumented
runtime at each term, rather than replaying it after an old execution. -/
def validHeaderSourceGlobalEffectsSequenceQuery {Other : Type} (key : ValidHeaderCompleteSelectorKey) (nmax : Int)
    (state : ValidHeaderSourceGlobalEffectsState Other) : Option (List Int × ValidHeaderSourceGlobalEffectsState Other) :=
  match key with
  | .electionSome =>
      let result := oeisLabeledElectionIntegerSequence .some nmax (state.electionMemo,(state.everywhere,state.t2m))
      some (result.1,{state with electionMemo := result.2.1, everywhere := result.2.2.1,t2m := result.2.2.2})
  | .electionEvery =>
      let result := oeisLabeledElectionIntegerSequence .every nmax (state.electionMemo,(state.everywhere,state.t2m))
      some (result.1,{state with electionMemo := result.2.1, everywhere := result.2.2.1,t2m := result.2.2.2})
  | .strongSome =>
      let result := oeisStrongSomeHeaderIntegerSequence nmax state.t2m
      some (result.1,{state with t2m := result.2})
  | .strongNo =>
      let result := oeisStrongNoHeaderIntegerSequence nmax (state.robinson,state.t2m)
      some (result.1,{state with robinson := result.2.1,t2m := result.2.2})
  | .strongTwo =>
      let result := oeisStrongTwoHeadersIntegerSequence nmax state.t2m
      some (result.1,{state with t2m := result.2})
  | .selfcore =>
      (validHeaderSourceSelfcoreSequenceEffectsQuery nmax state.selfcore).map
        (fun result => (result.1,{state with selfcore := result.2}))

theorem valid_header_source_global_sequence_effects_ENTIRE_native_projection {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects) :
    ValidHeaderSourceGlobalEffectsRefines (validHeaderSourceGlobalEffectsSequenceQuery key nmax state)
      (validHeaderSourceSharedT2MQuery key nmax (validHeaderSourceGlobalEffectsView state)) := by
  cases key with
  | electionSome => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | electionEvery => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | strongSome => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | strongNo => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | strongTwo => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | selfcore =>
      have refined := valid_header_source_selfcore_sequence_effects_ENTIRE_native_projection nmax state.selfcore models
      constructor
      · unfold validHeaderSourceGlobalEffectsSequenceQuery validHeaderSourceSharedT2MQuery
        dsimp only [validHeaderSourceGlobalEffectsView]
        rw [Option.map_map,←refined.1,Option.map_map];rfl
      · intro value success
        obtain ⟨pair,run,same⟩ := Option.map_eq_some_iff.mp success
        cases same
        exact refined.2 pair run

def validHeaderSourceGlobalEffectsStrongQuery {Other : Type} (n : Nat) (mode : String)
    (state : ValidHeaderSourceGlobalEffectsState Other) : Option Int × ValidHeaderSourceGlobalEffectsState Other :=
  let result := validHeaderSourceStrongCachedQuery n mode state.t2m
  (result.1,{state with t2m:=result.2})

def validHeaderSourceGlobalEffectsElectionQuery {Other : Type} (n : Int) (mode : String)
    (state : ValidHeaderSourceGlobalEffectsState Other) : Except String Int × ValidHeaderSourceGlobalEffectsState Other :=
  let result := standaloneValidHeaderElectionCountQuery n mode (state.electionMemo,(state.everywhere,state.t2m))
  (result.1,{state with electionMemo:=result.2.1,everywhere:=result.2.2.1,t2m:=result.2.2.2})

theorem valid_header_source_global_strong_effects_ENTIRE_native_projection_and_frame {Other : Type}
    (n : Nat) (mode : String) (state : ValidHeaderSourceGlobalEffectsState Other) :
    validHeaderSourceGlobalEffectsResultView (validHeaderSourceGlobalEffectsStrongQuery n mode state)=
        validHeaderSourceSharedStrongQuery n mode (validHeaderSourceGlobalEffectsView state) ∧
      (validHeaderSourceGlobalEffectsStrongQuery n mode state).2.selfcore=state.selfcore := ⟨rfl,rfl⟩

theorem valid_header_source_global_election_effects_ENTIRE_native_projection_and_frame {Other : Type}
    (n : Int) (mode : String) (state : ValidHeaderSourceGlobalEffectsState Other) :
    validHeaderSourceGlobalEffectsResultView (validHeaderSourceGlobalEffectsElectionQuery n mode state)=
        validHeaderSourceSharedElectionQuery n mode (validHeaderSourceGlobalEffectsView state) ∧
      (validHeaderSourceGlobalEffectsElectionQuery n mode state).2.selfcore=state.selfcore := ⟨rfl,rfl⟩

def validHeaderSourceGlobalEffectsCallerQuery {Other : Type} : ValidHeaderSourceSharedCallerRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (Except String (List Int) × ValidHeaderSourceGlobalEffectsState Other)
  | .strong n mode,state =>
      let result := validHeaderSourceGlobalEffectsStrongQuery n mode state
      result.1.map (fun value => (.ok [value],result.2))
  | .election n mode,state =>
      let result := validHeaderSourceGlobalEffectsElectionQuery n mode state
      some ((match result.1 with | .error payload => .error payload | .ok value => .ok [value]),result.2)
  | .sequence name nmax,state => match validHeaderCompleteSelectorDictionary.lookup name with
      | none => some (.error ("unknown valid-header sequence: "++name),state)
      | some key => (validHeaderSourceGlobalEffectsSequenceQuery key nmax state).map (fun result => (.ok result.1,result.2))

theorem valid_header_source_global_caller_effects_ENTIRE_native_projection {Other : Type}
    (request : ValidHeaderSourceSharedCallerRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects) :
    ValidHeaderSourceGlobalEffectsRefines (validHeaderSourceGlobalEffectsCallerQuery request state)
      (validHeaderSourceSharedCallerQuery request (validHeaderSourceGlobalEffectsView state)) := by
  cases request with
  | strong n mode =>
      constructor
      · unfold validHeaderSourceGlobalEffectsCallerQuery validHeaderSourceSharedCallerQuery
        rw [Option.map_map];rfl
      · intro value success
        obtain ⟨number,_,same⟩ := Option.map_eq_some_iff.mp success
        cases same
        exact models
  | election n mode => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | sequence name nmax =>
      simp only [validHeaderSourceGlobalEffectsCallerQuery,validHeaderSourceSharedCallerQuery]
      cases found : validHeaderCompleteSelectorDictionary.lookup name with
      | none => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
      | some key =>
          exact valid_header_source_global_effects_ENTIRE_map_projection Except.ok _ _
            (valid_header_source_global_sequence_effects_ENTIRE_native_projection key nmax state models)

/-- Imported DAG/FS uses the SAME d/s/m3/sm3 cache as instrumented selfcore.
The helper LRUs, diagnostics, context and separate election flat state are framed. -/
def validHeaderSourceGlobalEffectsDAGQuery {Other : Type} (n : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    StandaloneEverywhereDAGTable × ValidHeaderSourceGlobalEffectsState Other :=
  let result := validHeaderSourceImportedDAGQuery n state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

def validHeaderSourceGlobalEffectsFSQuery {Other : Type} (s : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    Int × ValidHeaderSourceGlobalEffectsState Other :=
  let result := validHeaderSourceImportedFlatStrongQuery (s+1) state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

theorem valid_header_source_global_imported_effects_ENTIRE_native_projection_and_frame {Other : Type}
    (n s : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    validHeaderSourceGlobalEffectsResultView (validHeaderSourceGlobalEffectsDAGQuery n state)=
        validHeaderSourceSharedImportedDAGQuery n (validHeaderSourceGlobalEffectsView state) ∧
      validHeaderSourceGlobalEffectsResultView (validHeaderSourceGlobalEffectsFSQuery s state)=
        validHeaderSourceSharedImportedFSQuery s (validHeaderSourceGlobalEffectsView state) ∧
      (validHeaderSourceGlobalEffectsDAGQuery n state).2.selfcore.effects=state.selfcore.effects ∧
      (validHeaderSourceGlobalEffectsFSQuery s state).2.selfcore.effects=state.selfcore.effects ∧
      (validHeaderSourceGlobalEffectsDAGQuery n state).2.everywhere=state.everywhere ∧
      (validHeaderSourceGlobalEffectsFSQuery s state).2.everywhere=state.everywhere := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def validHeaderSourceGlobalEffectsImportedQuery {Other : Type} : ValidHeaderSourceImportedCallerRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (ValidHeaderSourceImportedCallerValue × ValidHeaderSourceGlobalEffectsState Other)
  | .dag n,state => let result := validHeaderSourceGlobalEffectsDAGQuery n state
      some (Sum.inl result.1,result.2)
  | .flatStrong s,state => let result := validHeaderSourceGlobalEffectsFSQuery s state
      some (Sum.inr (Sum.inl result.1),result.2)
  | .caller request,state => (validHeaderSourceGlobalEffectsCallerQuery request state).map
      (fun result => (Sum.inr (Sum.inr result.1),result.2))

theorem valid_header_source_global_imported_effects_ENTIRE_native_projection {Other : Type}
    (request : ValidHeaderSourceImportedCallerRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects) :
    ValidHeaderSourceGlobalEffectsRefines (validHeaderSourceGlobalEffectsImportedQuery request state)
      (validHeaderSourceImportedCallerQuery request (validHeaderSourceGlobalEffectsView state)) := by
  cases request with
  | dag n => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | flatStrong s => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | caller request =>
      exact valid_header_source_global_effects_ENTIRE_map_projection (fun v => Sum.inr (Sum.inr v)) _ _
        (valid_header_source_global_caller_effects_ENTIRE_native_projection request state models)

theorem valid_header_source_global_imported_effects_ENTIRE_original_counts_and_ALL_context {Other : Type}
    (request : ValidHeaderSourceImportedCallerRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalEffectsModels state) :
    ∃ value updated, validHeaderSourceGlobalEffectsImportedQuery request state=some (value,updated) ∧
      ValidHeaderSourceImportedCallerValueModels request value ∧ ValidHeaderSourceGlobalEffectsModels updated := by
  obtain ⟨value,native,run,counted,valid⟩ := valid_header_source_imported_caller_ENTIRE_original_counts_and_ALL_context
    request (validHeaderSourceGlobalEffectsView state) models.1
  have refined := valid_header_source_global_imported_effects_ENTIRE_native_projection request state models.2
  have projected := refined.1
  rw [run] at projected
  cases actual : validHeaderSourceGlobalEffectsImportedQuery request state with
  | none => rw [actual,Option.map_none] at projected;cases projected
  | some result =>
      rw [actual,Option.map_some,Option.some.injEq] at projected
      have valueEq := congrArg Prod.fst projected
      have stateEq := congrArg Prod.snd projected
      dsimp only [validHeaderSourceGlobalEffectsResultView] at valueEq stateEq
      refine ⟨result.1,result.2,rfl,?_,?_,refined.2 result actual⟩
      · rw [valueEq];exact counted
      · rw [stateEq];exact valid


/-- Direct count_labeled_selfcores, including a caught ValueError. The complete
emitted selfcore runtime is installed only on successful source execution. -/
def validHeaderSourceGlobalEffectsSelfcoreQuery {Other : Type} (n : Int)
    (state : ValidHeaderSourceGlobalEffectsState Other) : Option (Except Int Int × ValidHeaderSourceGlobalEffectsState Other) :=
  if n<2 then some (.error n,state)
  else (validHeaderSourceSelfcoreWholeEffectsQuery n.toNat state.selfcore).map
    (fun result => (.ok result.1,{state with selfcore:=result.2}))

def validHeaderSourceGlobalNativeSelfcoreQuery {Other : Type} (n : Int)
    (state : ValidHeaderSourceSharedT2MState Other) : Option (Except Int Int × ValidHeaderSourceSharedT2MState Other) :=
  if n<2 then some (.error n,state)
  else (selfcoreSourceActualWholeQuery n.toNat state.selfcore).map
    (fun result => (.ok result.1,{state with selfcore:=result.2}))

theorem valid_header_source_global_selfcore_effects_ENTIRE_native_projection {Other : Type}
    (n : Int) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects) :
    ValidHeaderSourceGlobalEffectsRefines (validHeaderSourceGlobalEffectsSelfcoreQuery n state)
      (validHeaderSourceGlobalNativeSelfcoreQuery n (validHeaderSourceGlobalEffectsView state)) := by
  unfold validHeaderSourceGlobalEffectsSelfcoreQuery validHeaderSourceGlobalNativeSelfcoreQuery
  by_cases invalid : n<2
  · rw [ite_eq_left invalid,ite_eq_left invalid]
    exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  · rw [ite_eq_right invalid,ite_eq_right invalid]
    have refined := valid_header_source_selfcore_whole_effects_ENTIRE_native_projection n.toNat state.selfcore models
    constructor
    · dsimp only [validHeaderSourceGlobalEffectsView]
      rw [Option.map_map,←refined.1,Option.map_map];rfl
    · intro value success
      obtain ⟨pair,run,same⟩ := Option.map_eq_some_iff.mp success
      cases same
      exact refined.2 pair run

theorem valid_header_source_global_native_selfcore_ENTIRE_original_count_and_context {Other : Type}
    (n : Int) (state : ValidHeaderSourceSharedT2MState Other) (models : ValidHeaderSourceSharedStrongFullModels state) :
    ∃ value updated, validHeaderSourceGlobalNativeSelfcoreQuery n state=some (value,updated) ∧
      value=(if n<2 then .error n else .ok (OeisLabeledSelfcoreNumber n.toNat : Int)) ∧
      ValidHeaderSourceSharedStrongFullModels updated := by
  unfold validHeaderSourceGlobalNativeSelfcoreQuery
  by_cases invalid : n<2
  · rw [ite_eq_left invalid,ite_eq_left invalid]
    exact ⟨_,state,rfl,rfl,models⟩
  · rw [ite_eq_right invalid,ite_eq_right invalid]
    obtain ⟨value,next,run,counted,valid,zero⟩ := selfcore_source_actual_CANONICAL_ALL_orders_execution_count_models
      n.toNat (by omega) state.selfcore models.1.2.2.2.2.1 models.1.2.2.2.2.2
    refine ⟨.ok value,{state with selfcore:=next},?_,congrArg Except.ok counted,?_,models.2⟩
    · rw [run,Option.map_some]
    · exact ⟨models.1.1,models.1.2.1,models.1.2.2.1,models.1.2.2.2.1,valid,zero⟩

inductive ValidHeaderSourceGlobalEffectsRequest where
  | imported (request : ValidHeaderSourceImportedCallerRequest)
  | selfcore (n : Int)

abbrev ValidHeaderSourceGlobalEffectsValue := Sum ValidHeaderSourceImportedCallerValue (Except Int Int)

noncomputable def ValidHeaderSourceGlobalEffectsValueModels :
    ValidHeaderSourceGlobalEffectsRequest → ValidHeaderSourceGlobalEffectsValue → Prop
  | .imported request,value => ∃ result, value=Sum.inl result ∧ ValidHeaderSourceImportedCallerValueModels request result
  | .selfcore n,value => value=Sum.inr (if n<2 then .error n else .ok (OeisLabeledSelfcoreNumber n.toNat : Int))

def validHeaderSourceGlobalEffectsQuery {Other : Type} : ValidHeaderSourceGlobalEffectsRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (ValidHeaderSourceGlobalEffectsValue × ValidHeaderSourceGlobalEffectsState Other)
  | .imported request,state => (validHeaderSourceGlobalEffectsImportedQuery request state).map
      (fun result => (Sum.inl result.1,result.2))
  | .selfcore n,state => (validHeaderSourceGlobalEffectsSelfcoreQuery n state).map
      (fun result => (Sum.inr result.1,result.2))

def validHeaderSourceGlobalNativeQuery {Other : Type} : ValidHeaderSourceGlobalEffectsRequest →
    ValidHeaderSourceSharedT2MState Other → Option (ValidHeaderSourceGlobalEffectsValue × ValidHeaderSourceSharedT2MState Other)
  | .imported request,state => (validHeaderSourceImportedCallerQuery request state).map
      (fun result => (Sum.inl result.1,result.2))
  | .selfcore n,state => (validHeaderSourceGlobalNativeSelfcoreQuery n state).map
      (fun result => (Sum.inr result.1,result.2))

theorem valid_header_source_global_effects_ENTIRE_ALL_callers_native_projection {Other : Type}
    (request : ValidHeaderSourceGlobalEffectsRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects) :
    ValidHeaderSourceGlobalEffectsRefines (validHeaderSourceGlobalEffectsQuery request state)
      (validHeaderSourceGlobalNativeQuery request (validHeaderSourceGlobalEffectsView state)) := by
  cases request with
  | imported request =>
      exact valid_header_source_global_effects_ENTIRE_map_projection Sum.inl _ _
        (valid_header_source_global_imported_effects_ENTIRE_native_projection request state models)
  | selfcore n =>
      exact valid_header_source_global_effects_ENTIRE_map_projection Sum.inr _ _
        (valid_header_source_global_selfcore_effects_ENTIRE_native_projection n state models)

theorem valid_header_source_global_native_ENTIRE_ALL_callers_original_counts_and_context {Other : Type}
    (request : ValidHeaderSourceGlobalEffectsRequest) (state : ValidHeaderSourceSharedT2MState Other)
    (models : ValidHeaderSourceSharedStrongFullModels state) :
    ∃ value updated, validHeaderSourceGlobalNativeQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalEffectsValueModels request value ∧ ValidHeaderSourceSharedStrongFullModels updated := by
  cases request with
  | imported request =>
      obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_imported_caller_ENTIRE_original_counts_and_ALL_context request state models
      exact ⟨_,updated,by rw [validHeaderSourceGlobalNativeQuery,run,Option.map_some],⟨value,rfl,counted⟩,valid⟩
  | selfcore n =>
      obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_global_native_selfcore_ENTIRE_original_count_and_context n state models
      exact ⟨_,updated,by rw [validHeaderSourceGlobalNativeQuery,run,Option.map_some],congrArg Sum.inr counted,valid⟩

theorem valid_header_source_global_effects_ENTIRE_ALL_callers_original_counts_and_context {Other : Type}
    (request : ValidHeaderSourceGlobalEffectsRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalEffectsModels state) :
    ∃ value updated, validHeaderSourceGlobalEffectsQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalEffectsValueModels request value ∧ ValidHeaderSourceGlobalEffectsModels updated := by
  obtain ⟨value,native,run,counted,valid⟩ := valid_header_source_global_native_ENTIRE_ALL_callers_original_counts_and_context
    request (validHeaderSourceGlobalEffectsView state) models.1
  have refined := valid_header_source_global_effects_ENTIRE_ALL_callers_native_projection request state models.2
  have projected := refined.1
  rw [run] at projected
  cases actual : validHeaderSourceGlobalEffectsQuery request state with
  | none => rw [actual,Option.map_none] at projected;cases projected
  | some result =>
      rw [actual,Option.map_some,Option.some.injEq] at projected
      have valueEq := congrArg Prod.fst projected
      have stateEq := congrArg Prod.snd projected
      dsimp only [validHeaderSourceGlobalEffectsResultView] at valueEq stateEq
      refine ⟨result.1,result.2,rfl,?_,?_,refined.2 result actual⟩
      · rw [valueEq];exact counted
      · rw [stateEq];exact valid

def validHeaderSourceGlobalEffectsRequests {Other : Type} : List ValidHeaderSourceGlobalEffectsRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (List ValidHeaderSourceGlobalEffectsValue × ValidHeaderSourceGlobalEffectsState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalEffectsQuery request state).bind
      (fun first => (validHeaderSourceGlobalEffectsRequests rest first.2).map
        (fun later => (first.1::later.1,later.2)))

def validHeaderSourceGlobalNativeRequests {Other : Type} : List ValidHeaderSourceGlobalEffectsRequest →
    ValidHeaderSourceSharedT2MState Other → Option (List ValidHeaderSourceGlobalEffectsValue × ValidHeaderSourceSharedT2MState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalNativeQuery request state).bind
      (fun first => (validHeaderSourceGlobalNativeRequests rest first.2).map
        (fun later => (first.1::later.1,later.2)))

theorem valid_header_source_global_effects_ENTIRE_ALL_mixed_history_native_projection {Other : Type}
    (requests : List ValidHeaderSourceGlobalEffectsRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects) :
    ValidHeaderSourceGlobalEffectsRefines (validHeaderSourceGlobalEffectsRequests requests state)
      (validHeaderSourceGlobalNativeRequests requests (validHeaderSourceGlobalEffectsView state)) := by
  induction requests generalizing state with
  | nil => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | cons request rest ih =>
      have first := valid_header_source_global_effects_ENTIRE_ALL_callers_native_projection request state models
      cases found : validHeaderSourceGlobalEffectsQuery request state with
      | none =>
          have bridge := first.1
          rw [found,Option.map_none] at bridge
          constructor
          · rw [validHeaderSourceGlobalEffectsRequests,validHeaderSourceGlobalNativeRequests,found,←bridge];rfl
          · intro value equal
            rw [validHeaderSourceGlobalEffectsRequests,found,Option.bind_none] at equal
            cases equal
      | some child =>
          have bridge := first.1
          rw [found,Option.map_some] at bridge
          have later := ih child.2 (first.2 child found)
          cases finished : validHeaderSourceGlobalEffectsRequests rest child.2 with
          | none =>
              have laterBridge := later.1
              rw [finished,Option.map_none] at laterBridge
              constructor
              · rw [validHeaderSourceGlobalEffectsRequests,validHeaderSourceGlobalNativeRequests,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceGlobalEffectsResultView,finished,←laterBridge,Option.map_none]
              · intro value equal
                rw [validHeaderSourceGlobalEffectsRequests,found,Option.bind_some,finished,Option.map_none] at equal
                cases equal
          | some result =>
              have laterBridge := later.1
              rw [finished,Option.map_some] at laterBridge
              constructor
              · rw [validHeaderSourceGlobalEffectsRequests,validHeaderSourceGlobalNativeRequests,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceGlobalEffectsResultView,finished,←laterBridge,Option.map_some]
              · intro value equal
                rw [validHeaderSourceGlobalEffectsRequests,found,Option.bind_some,finished,Option.map_some] at equal
                cases equal
                exact later.2 result finished

inductive ValidHeaderSourceGlobalEffectsHistoryModels :
    List ValidHeaderSourceGlobalEffectsRequest → List ValidHeaderSourceGlobalEffectsValue → Prop
  | nil : ValidHeaderSourceGlobalEffectsHistoryModels [] []
  | cons {request : ValidHeaderSourceGlobalEffectsRequest} {requests : List ValidHeaderSourceGlobalEffectsRequest}
      {value : ValidHeaderSourceGlobalEffectsValue} {values : List ValidHeaderSourceGlobalEffectsValue}
      (first : ValidHeaderSourceGlobalEffectsValueModels request value)
      (later : ValidHeaderSourceGlobalEffectsHistoryModels requests values) :
      ValidHeaderSourceGlobalEffectsHistoryModels (request::requests) (value::values)

/-- Arbitrary interleavings of imported DAG/FS, signed direct selfcore counts,
raw strong/election calls and all six selectors retain the SAME live runtime.
Every recursive boundary is proved from actual execution, with original counts. -/
theorem valid_header_source_global_effects_ENTIRE_ALL_mixed_history_original_counts_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalEffectsRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalEffectsModels state) :
    ∃ values updated, validHeaderSourceGlobalEffectsRequests requests state=some (values,updated) ∧
      ValidHeaderSourceGlobalEffectsHistoryModels requests values ∧ ValidHeaderSourceGlobalEffectsModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,.nil,models⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ := valid_header_source_global_effects_ENTIRE_ALL_callers_original_counts_and_context request state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih next valid
      refine ⟨first::later,updated,?_,.cons counted total,lastModels⟩
      rw [validHeaderSourceGlobalEffectsRequests,run,Option.bind_some,executed,Option.map_some]

def validHeaderSourceGlobalEffectsInitial {Other : Type} : ValidHeaderSourceGlobalEffectsState Other :=
  let before : ValidHeaderSourceSharedT2MState Other := validHeaderSourceSharedT2MInitial
  ⟨before.electionMemo,before.everywhere,before.robinson,before.t2m,validHeaderSourceSelfcoreCallerInitial⟩

theorem valid_header_source_global_effects_ENTIRE_cold_models {Other : Type} :
    ValidHeaderSourceGlobalEffectsModels (validHeaderSourceGlobalEffectsInitial (Other:=Other)) :=
  ⟨valid_header_source_shared_strong_ENTIRE_cold_models,valid_header_source_selfcore_caller_effects_ENTIRE_cold_models.2.2⟩

theorem valid_header_source_global_effects_ENTIRE_ALL_cold_mixed_history_original_counts_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalEffectsRequest) :
    ∃ values updated, validHeaderSourceGlobalEffectsRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceGlobalEffectsHistoryModels requests values ∧ ValidHeaderSourceGlobalEffectsModels updated :=
  valid_header_source_global_effects_ENTIRE_ALL_mixed_history_original_counts_and_live_context requests _
    valid_header_source_global_effects_ENTIRE_cold_models

theorem valid_header_source_global_effects_ENTIRE_SAME_T2M_and_selfcore_views {Other : Type}
    (state : ValidHeaderSourceGlobalEffectsState Other) :
    (validHeaderSourceSharedT2MView (validHeaderSourceGlobalEffectsView state)).elections.2.2=state.t2m ∧
      (validHeaderSourceSharedT2MView (validHeaderSourceGlobalEffectsView state)).strong.2=state.t2m ∧
      (validHeaderSourceGlobalEffectsView state).selfcore.contexts=state.selfcore.effects.core ∧
      (validHeaderSourceGlobalEffectsView state).selfcore.tables=state.selfcore.tables := ⟨rfl,rfl,rfl,rfl⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Every real alphabet write uses a literal permitted kind. This property
is independent of payload/count correctness and does not assume cache provenance
for the emitted state. -/
theorem valid_header_source_selfcore_table_ENTIRE_execution_preserves_closed_provenance {Other : Type}
    (kind : String) (known : kind∈["A","M","Is","FS","FL"]) (s : Nat)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (owned : ValidHeaderSourceSelfcoreClosedOwned state)
    (result : StandaloneValidHeaderSelfcoreAlphabetValue × StandaloneValidHeaderSelfcoreAlphabetState × StandaloneValidHeaderFMMSMSharedCache Other)
    (executed : standaloneValidHeaderSelfcoreTableQuery kind s state cache=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.1 := by
  cases found : state.lookup ("closed",kind,s) with
  | some value =>
      simp only [standaloneValidHeaderSelfcoreTableQuery,found] at executed
      cases executed
      exact owned
  | none =>
      cases body : standaloneValidHeaderSelfcoreAlphabetBody kind s cache with
      | none => simp only [standaloneValidHeaderSelfcoreTableQuery,found,body,Option.map_none] at executed;cases executed
      | some computed =>
          simp only [standaloneValidHeaderSelfcoreTableQuery,found,body,Option.map_some] at executed
          cases executed
          exact valid_header_source_selfcore_closed_ENTIRE_store_provenance kind s known computed.1 state owned

theorem valid_header_source_selfcore_terminal_effects_ENTIRE_closed_provenance {Other : Type}
    (entryMark : Bool) (size base : Nat) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreTerminalEffectsQuery entryMark size base history degrees state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.2.alphabet := by
  cases entryMark with
  | false =>
      simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,Bool.false_eq_true,ite_false] at executed
      obtain ⟨computed,queried,body⟩ := Option.bind_eq_some_iff.mp executed
      have valid := valid_header_source_selfcore_table_ENTIRE_execution_preserves_closed_provenance "Is" (by simp) size state.alphabet state.tables owned computed queried
      rcases computed with ⟨payload,alphabet,cache⟩
      cases payload with
      | inl wrong => cases body
      | inr payload =>
          cases payload with
          | inr wrong => cases body
          | inl table => cases Option.some.inj body;exact valid
  | true =>
      simp only [validHeaderSourceSelfcoreTerminalEffectsQuery,ite_true] at executed
      obtain ⟨computed,queried,body⟩ := Option.bind_eq_some_iff.mp executed
      have valid := valid_header_source_selfcore_table_ENTIRE_execution_preserves_closed_provenance "FS" (by simp) size state.alphabet state.tables owned computed queried
      rcases computed with ⟨payload,alphabet,cache⟩
      cases payload with
      | inl wrong => cases body
      | inr payload =>
          cases payload with
          | inl wrong => cases body
          | inr scalar => cases Option.some.inj body;exact valid

theorem valid_header_source_selfcore_mid_items_effects_ENTIRE_closed_provenance {Other : Type}
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (next : StandaloneValidHeaderSelfcoreMidHistory → List Nat → ValidHeaderSourceSelfcoreCallerState Other →
      Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other))
    (correct : ∀ h d s, ValidHeaderSourceSelfcoreClosedOwned s.alphabet → ∀ result,
      next h d s=some result → ValidHeaderSourceSelfcoreClosedOwned result.2.2.alphabet)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreMidEffectsItems table history degrees next state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.2.alphabet := by
  induction table generalizing degrees state result with
  | nil => cases Option.some.inj executed;exact owned
  | cons entry rest ih =>
      rw [validHeaderSourceSelfcoreMidEffectsItems] at executed
      obtain ⟨child,first,finished⟩ := Option.bind_eq_some_iff.mp executed
      obtain ⟨later,last,same⟩ := Option.map_eq_some_iff.mp finished
      cases same
      exact ih _ _ (correct _ _ _ owned child first) later last

theorem valid_header_source_selfcore_mid_rec_effects_ENTIRE_closed_provenance {Other : Type}
    (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat) (j : Fin (k+1))
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreMidEffectsRec k sizes entryMark base j history degrees state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.2.alphabet := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance → ∀ history degrees (state : ValidHeaderSourceSelfcoreCallerState Other),
      ValidHeaderSourceSelfcoreClosedOwned state.alphabet → ∀ result,
      validHeaderSourceSelfcoreMidEffectsRec k sizes entryMark base index history degrees state=some result →
      ValidHeaderSourceSelfcoreClosedOwned result.2.2.alphabet := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
        intro index measured history degrees state owned result executed
        rw [validHeaderSourceSelfcoreMidEffectsRec.eq_def] at executed
        by_cases terminal : index.val=k
        · rw [dite_eq_left terminal] at executed
          exact valid_header_source_selfcore_terminal_effects_ENTIRE_closed_provenance entryMark (sizes k) base history degrees state owned result executed
        · rw [dite_eq_right terminal] at executed
          have bounded : index.val+1<k+1 := by omega
          have less : k-(index.val+1)<distance := by omega
          obtain ⟨computed,queried,body⟩ := Option.bind_eq_some_iff.mp executed
          have valid := valid_header_source_selfcore_table_ENTIRE_execution_preserves_closed_provenance "M" (by simp) (sizes index.val) state.alphabet state.tables owned computed queried
          rcases computed with ⟨payload,alphabet,cache⟩
          cases payload with
          | inr wrong => cases body
          | inl table =>
              exact valid_header_source_selfcore_mid_items_effects_ENTIRE_closed_provenance table history degrees _
                (fun h d s m r run => ih _ less ⟨index.val+1,bounded⟩ rfl h d s m r run)
                ⟨alphabet,cache,state.effects⟩ valid result body
  exact all (k-j.val) j rfl history degrees state owned result executed

theorem valid_header_source_selfcore_mid_whole_effects_ENTIRE_closed_provenance {Other : Type}
    (n k : Nat) (positive : 0<k) (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreMidEffectsWholeQuery n k positive sizes entryMark initialDegree state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.2.alphabet :=
  valid_header_source_selfcore_mid_rec_effects_ENTIRE_closed_provenance k sizes entryMark (n+1) _ [] [initialDegree] state owned result executed

theorem valid_header_source_selfcore_A_items_effects_ENTIRE_closed_provenance {Other : Type}
    (n depth : Nat) (row : List Nat) (flag : Bool) (table : FiniteWeightedTable Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : Int × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreAEffectsItems n depth row flag table state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.alphabet := by
  induction table generalizing state result with
  | nil => cases Option.some.inj executed;exact owned
  | cons entry rest ih =>
      rw [validHeaderSourceSelfcoreAEffectsItems] at executed
      obtain ⟨child,first,finished⟩ := Option.bind_eq_some_iff.mp executed
      obtain ⟨later,last,same⟩ := Option.map_eq_some_iff.mp finished
      cases same
      exact ih _ (valid_header_source_selfcore_mid_whole_effects_ENTIRE_closed_provenance n (depth+1) (by omega)
        (fun index => (row[index]?.getD 1)-1) flag entry.1 state owned child first) later last

theorem valid_header_source_selfcore_size_row_effects_ENTIRE_closed_provenance {Other : Type}
    (n depth : Nat) (row : List Nat) (flag : Bool) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet) (result : Int × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreSizeRowEffectsQuery n depth row flag state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.alphabet := by
  unfold validHeaderSourceSelfcoreSizeRowEffectsQuery at executed
  obtain ⟨computed,queried,body⟩ := Option.bind_eq_some_iff.mp executed
  have valid := valid_header_source_selfcore_table_ENTIRE_execution_preserves_closed_provenance "A" (by simp)
    ((row[0]?.getD 1)-1) state.alphabet state.tables owned computed queried
  rcases computed with ⟨payload,alphabet,cache⟩
  cases payload with
  | inl wrong => cases body
  | inr payload =>
      cases payload with
      | inr wrong => cases body
      | inl table =>
          obtain ⟨later,last,same⟩ := Option.map_eq_some_iff.mp body
          cases same
          exact valid_header_source_selfcore_A_items_effects_ENTIRE_closed_provenance n depth row flag table ⟨alphabet,cache,state.effects⟩ valid later last

theorem valid_header_source_selfcore_sum_effects_ENTIRE_closed_provenance {Item Other : Type}
    (query : Item → ValidHeaderSourceSelfcoreCallerState Other → Option (Int × ValidHeaderSourceSelfcoreCallerState Other))
    (correct : ∀ item state, ValidHeaderSourceSelfcoreClosedOwned state.alphabet → ∀ result,
      query item state=some result → ValidHeaderSourceSelfcoreClosedOwned result.2.alphabet)
    (items : List Item) (state : ValidHeaderSourceSelfcoreCallerState Other)
    (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet) (result : Int × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreSumEffectsQuery query items state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.alphabet := by
  induction items generalizing state result with
  | nil => cases Option.some.inj executed;exact owned
  | cons item rest ih =>
      rw [validHeaderSourceSelfcoreSumEffectsQuery] at executed
      obtain ⟨child,first,finished⟩ := Option.bind_eq_some_iff.mp executed
      obtain ⟨later,last,same⟩ := Option.map_eq_some_iff.mp finished
      cases same
      exact ih _ (correct item state owned child first) later last

theorem valid_header_source_selfcore_depth_effects_ENTIRE_closed_provenance {Other : Type}
    (n depth : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : Int × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreDepthEffectsQuery n depth state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.alphabet := by
  unfold validHeaderSourceSelfcoreDepthEffectsQuery at executed
  refine valid_header_source_selfcore_sum_effects_ENTIRE_closed_provenance _ ?_ _ state owned result executed
  intro row current valid later run
  by_cases fat : 2≤row.getD (depth+1) 0
  · rw [ite_eq_left fat] at run
    exact valid_header_source_selfcore_sum_effects_ENTIRE_closed_provenance _
      (fun flag s m r call => valid_header_source_selfcore_size_row_effects_ENTIRE_closed_provenance n depth row flag s m r call)
      [true,false] current valid later run
  · rw [ite_eq_right fat] at run
    cases Option.some.inj run
    exact valid

theorem valid_header_source_selfcore_whole_effects_ENTIRE_closed_provenance {Other : Type}
    (n : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : Int × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreWholeEffectsQuery n state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.alphabet := by
  unfold validHeaderSourceSelfcoreWholeEffectsQuery at executed
  obtain ⟨computed,queried,body⟩ := Option.bind_eq_some_iff.mp executed
  have valid := valid_header_source_selfcore_table_ENTIRE_execution_preserves_closed_provenance "FL" (by simp) n state.alphabet state.tables owned computed queried
  rcases computed with ⟨payload,alphabet,cache⟩
  cases payload with
  | inl wrong => cases body
  | inr payload =>
      cases payload with
      | inl wrong => cases body
      | inr flat =>
          obtain ⟨later,last,same⟩ := Option.map_eq_some_iff.mp body
          cases same
          exact valid_header_source_selfcore_sum_effects_ENTIRE_closed_provenance _
            (fun k s m r call => valid_header_source_selfcore_depth_effects_ENTIRE_closed_provenance n (k-1) s m r call)
            (List.range' 1 (n-2)) ⟨alphabet,cache,state.effects⟩ valid later last


theorem valid_header_source_selfcore_requests_effects_ENTIRE_closed_provenance {Other : Type}
    (orders : List Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : List Int × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreCountEffectsRequests orders state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.alphabet := by
  induction orders generalizing state result with
  | nil => cases Option.some.inj executed;exact owned
  | cons n rest ih =>
      rw [validHeaderSourceSelfcoreCountEffectsRequests] at executed
      obtain ⟨child,first,finished⟩ := Option.bind_eq_some_iff.mp executed
      obtain ⟨later,last,same⟩ := Option.map_eq_some_iff.mp finished
      cases same
      exact ih _ (valid_header_source_selfcore_whole_effects_ENTIRE_closed_provenance n state owned child first) later last

theorem valid_header_source_selfcore_sequence_effects_ENTIRE_closed_provenance {Other : Type}
    (nmax : Int) (state : ValidHeaderSourceSelfcoreCallerState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.alphabet)
    (result : List Int × ValidHeaderSourceSelfcoreCallerState Other)
    (executed : validHeaderSourceSelfcoreSequenceEffectsQuery nmax state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.alphabet := by
  unfold validHeaderSourceSelfcoreSequenceEffectsQuery at executed
  by_cases empty : nmax<2
  · rw [ite_eq_left empty] at executed
    cases Option.some.inj executed
    exact owned
  · rw [ite_eq_right empty] at executed
    exact valid_header_source_selfcore_requests_effects_ENTIRE_closed_provenance _ state owned result executed

theorem valid_header_source_global_sequence_effects_ENTIRE_closed_provenance {Other : Type}
    (key : ValidHeaderCompleteSelectorKey) (nmax : Int) (state : ValidHeaderSourceGlobalEffectsState Other)
    (owned : ValidHeaderSourceSelfcoreClosedOwned state.selfcore.alphabet)
    (result : List Int × ValidHeaderSourceGlobalEffectsState Other)
    (executed : validHeaderSourceGlobalEffectsSequenceQuery key nmax state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.selfcore.alphabet := by
  cases key with
  | electionSome => cases Option.some.inj executed;exact owned
  | electionEvery => cases Option.some.inj executed;exact owned
  | strongSome => cases Option.some.inj executed;exact owned
  | strongNo => cases Option.some.inj executed;exact owned
  | strongTwo => cases Option.some.inj executed;exact owned
  | selfcore =>
      obtain ⟨pair,run,same⟩ := Option.map_eq_some_iff.mp executed
      cases same
      exact valid_header_source_selfcore_sequence_effects_ENTIRE_closed_provenance nmax state.selfcore owned pair run

theorem valid_header_source_global_caller_effects_ENTIRE_closed_provenance {Other : Type}
    (request : ValidHeaderSourceSharedCallerRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (owned : ValidHeaderSourceSelfcoreClosedOwned state.selfcore.alphabet)
    (result : Except String (List Int) × ValidHeaderSourceGlobalEffectsState Other)
    (executed : validHeaderSourceGlobalEffectsCallerQuery request state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.selfcore.alphabet := by
  cases request with
  | strong n mode =>
      obtain ⟨value,_,same⟩ := Option.map_eq_some_iff.mp executed
      cases same
      exact owned
  | election n mode => cases Option.some.inj executed;exact owned
  | sequence name nmax =>
      simp only [validHeaderSourceGlobalEffectsCallerQuery] at executed
      cases found : validHeaderCompleteSelectorDictionary.lookup name with
      | none => rw [found] at executed;cases Option.some.inj executed;exact owned
      | some key =>
          rw [found] at executed
          obtain ⟨pair,run,same⟩ := Option.map_eq_some_iff.mp executed
          cases same
          exact valid_header_source_global_sequence_effects_ENTIRE_closed_provenance key nmax state owned pair run

theorem valid_header_source_global_imported_effects_ENTIRE_closed_provenance {Other : Type}
    (request : ValidHeaderSourceImportedCallerRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (owned : ValidHeaderSourceSelfcoreClosedOwned state.selfcore.alphabet)
    (result : ValidHeaderSourceImportedCallerValue × ValidHeaderSourceGlobalEffectsState Other)
    (executed : validHeaderSourceGlobalEffectsImportedQuery request state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.selfcore.alphabet := by
  cases request with
  | dag n => cases Option.some.inj executed;exact owned
  | flatStrong s => cases Option.some.inj executed;exact owned
  | caller request =>
      obtain ⟨pair,run,same⟩ := Option.map_eq_some_iff.mp executed
      cases same
      exact valid_header_source_global_caller_effects_ENTIRE_closed_provenance request state owned pair run

theorem valid_header_source_global_selfcore_effects_ENTIRE_closed_provenance {Other : Type}
    (n : Int) (state : ValidHeaderSourceGlobalEffectsState Other)
    (owned : ValidHeaderSourceSelfcoreClosedOwned state.selfcore.alphabet)
    (result : Except Int Int × ValidHeaderSourceGlobalEffectsState Other)
    (executed : validHeaderSourceGlobalEffectsSelfcoreQuery n state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.selfcore.alphabet := by
  unfold validHeaderSourceGlobalEffectsSelfcoreQuery at executed
  by_cases invalid : n<2
  · rw [ite_eq_left invalid] at executed
    cases Option.some.inj executed
    exact owned
  · rw [ite_eq_right invalid] at executed
    obtain ⟨pair,run,same⟩ := Option.map_eq_some_iff.mp executed
    cases same
    exact valid_header_source_selfcore_whole_effects_ENTIRE_closed_provenance n.toNat state.selfcore owned pair run

theorem valid_header_source_global_effects_ENTIRE_ALL_callers_closed_provenance {Other : Type}
    (request : ValidHeaderSourceGlobalEffectsRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (owned : ValidHeaderSourceSelfcoreClosedOwned state.selfcore.alphabet)
    (result : ValidHeaderSourceGlobalEffectsValue × ValidHeaderSourceGlobalEffectsState Other)
    (executed : validHeaderSourceGlobalEffectsQuery request state=some result) :
    ValidHeaderSourceSelfcoreClosedOwned result.2.selfcore.alphabet := by
  cases request with
  | imported request =>
      obtain ⟨pair,run,same⟩ := Option.map_eq_some_iff.mp executed
      cases same
      exact valid_header_source_global_imported_effects_ENTIRE_closed_provenance request state owned pair run
  | selfcore n =>
      obtain ⟨pair,run,same⟩ := Option.map_eq_some_iff.mp executed
      cases same
      exact valid_header_source_global_selfcore_effects_ENTIRE_closed_provenance n state owned pair run

def ValidHeaderSourceGlobalClosedModels {Other : Type} (state : ValidHeaderSourceGlobalEffectsState Other) : Prop :=
  ValidHeaderSourceGlobalEffectsModels state ∧ ValidHeaderSourceSelfcoreClosedOwned state.selfcore.alphabet

theorem valid_header_source_global_closed_ENTIRE_ALL_callers_original_counts_context_and_provenance {Other : Type}
    (request : ValidHeaderSourceGlobalEffectsRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ value updated, validHeaderSourceGlobalEffectsQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalEffectsValueModels request value ∧ ValidHeaderSourceGlobalClosedModels updated := by
  obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_global_effects_ENTIRE_ALL_callers_original_counts_and_context request state models.1
  exact ⟨value,updated,run,counted,valid,
    valid_header_source_global_effects_ENTIRE_ALL_callers_closed_provenance request state models.2 (value,updated) run⟩

theorem valid_header_source_selfcore_raw_closed_ENTIRE_preserves_Is_zero_boundary {Other : Type}
    (kind : String) (s : Nat) (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderSelfcoreIsZeroCacheModels state) :
    StandaloneValidHeaderSelfcoreIsZeroCacheModels (validHeaderSourceSelfcoreClosedQuery kind s state cache).2.1 := by
  cases found : state.lookup ("closed",kind,s) with
  | some value => rw [validHeaderSourceSelfcoreClosedQuery,found];exact valid
  | none =>
      cases body : standaloneValidHeaderSelfcoreAlphabetBody kind s cache with
      | none => rw [validHeaderSourceSelfcoreClosedQuery,found,body];exact valid
      | some computed =>
          rw [validHeaderSourceSelfcoreClosedQuery,found,body]
          apply standalone_valid_header_selfcore_alphabet_store_Is_zero_boundary kind s computed.1 state valid
          intro kindEqual sizeEqual
          subst kind
          subst s
          rw [standalone_valid_header_selfcore_Is_zero_literal_alphabet_body] at body
          cases body
          rfl

/-- Raw _sc_table receives and returns the actual live alphabet/FMM fields.
Its errors are caught values; all helper LRUs/counters/core are framed. -/
def validHeaderSourceGlobalRawClosedQuery {Other : Type} (kind : String) (s : Nat)
    (state : ValidHeaderSourceGlobalEffectsState Other) :
    Except String StandaloneValidHeaderSelfcoreAlphabetValue × ValidHeaderSourceGlobalEffectsState Other :=
  let result := validHeaderSourceSelfcoreClosedQuery kind s state.selfcore.alphabet state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with alphabet:=result.2.1,tables:=result.2.2}})

theorem valid_header_source_global_raw_closed_ENTIRE_original_counts_context_and_provenance {Other : Type}
    (kind : String) (s : Nat) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalClosedModels state) :
    ValidHeaderSourceSelfcoreClosedResultModels kind s (validHeaderSourceGlobalRawClosedQuery kind s state).1 ∧
      ValidHeaderSourceGlobalClosedModels (validHeaderSourceGlobalRawClosedQuery kind s state).2 := by
  have previous := models.1.1
  have raw := valid_header_source_selfcore_closed_ENTIRE_ALL_kind_original_counts_errors_and_context kind s state.selfcore.alphabet
    ⟨previous.1.2.2.2.2.1.1,models.2⟩ state.selfcore.tables previous.1.2.2.2.2.1.2.1
  have zero := valid_header_source_selfcore_raw_closed_ENTIRE_preserves_Is_zero_boundary kind s state.selfcore.alphabet state.selfcore.tables previous.1.2.2.2.2.2
  refine ⟨raw.1,⟨?_,models.1.2⟩,raw.2.1.2⟩
  refine ⟨?_,previous.2⟩
  exact ⟨previous.1.1,previous.1.2.1,previous.1.2.2.1,previous.1.2.2.2.1,
    ⟨raw.2.1.1,raw.2.2,previous.1.2.2.2.2.1.2.2⟩,zero⟩

theorem valid_header_source_global_raw_closed_ENTIRE_runtime_and_foreign_frame {Other : Type}
    (kind : String) (s : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    (validHeaderSourceGlobalRawClosedQuery kind s state).2.selfcore.effects=state.selfcore.effects ∧
      (validHeaderSourceGlobalRawClosedQuery kind s state).2.electionMemo=state.electionMemo ∧
      (validHeaderSourceGlobalRawClosedQuery kind s state).2.everywhere=state.everywhere ∧
      (validHeaderSourceGlobalRawClosedQuery kind s state).2.robinson=state.robinson ∧
      (validHeaderSourceGlobalRawClosedQuery kind s state).2.t2m=state.t2m := ⟨rfl,rfl,rfl,rfl,rfl⟩


theorem valid_header_source_global_raw_closed_ENTIRE_actual_hit_BEFORE_kind_validation {Other : Type}
    (kind : String) (s : Nat) (state : ValidHeaderSourceGlobalEffectsState Other)
    (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (found : state.selfcore.alphabet.lookup ("closed",kind,s)=some value) :
    validHeaderSourceGlobalRawClosedQuery kind s state=(.ok value,state) := by
  rw [validHeaderSourceGlobalRawClosedQuery,valid_header_source_selfcore_closed_ENTIRE_actual_hit_BEFORE_kind_validation kind s _ _ value found]

theorem valid_header_source_global_raw_closed_ENTIRE_owned_unknown_error_no_write {Other : Type}
    (kind : String) (unknown : kind∉["A","M","Is","FS","FL"]) (s : Nat)
    (state : ValidHeaderSourceGlobalEffectsState Other) (owned : ValidHeaderSourceSelfcoreClosedOwned state.selfcore.alphabet) :
    validHeaderSourceGlobalRawClosedQuery kind s state=(.error kind,state) := by
  rw [validHeaderSourceGlobalRawClosedQuery,valid_header_source_selfcore_closed_ENTIRE_owned_unknown_exact_error kind unknown s _ owned]

theorem valid_header_source_global_raw_closed_ENTIRE_actual_success_repeat {Other : Type}
    (kind : String) (s : Nat) (state : ValidHeaderSourceGlobalEffectsState Other)
    (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (success : (validHeaderSourceGlobalRawClosedQuery kind s state).1=.ok value) :
    validHeaderSourceGlobalRawClosedQuery kind s (validHeaderSourceGlobalRawClosedQuery kind s state).2=
      (.ok value,(validHeaderSourceGlobalRawClosedQuery kind s state).2) :=
  valid_header_source_global_raw_closed_ENTIRE_actual_hit_BEFORE_kind_validation kind s _ value
    (valid_header_source_selfcore_closed_ENTIRE_actual_success_emitted_key kind s state.selfcore.alphabet state.selfcore.tables value success)

theorem valid_header_source_global_raw_closed_ENTIRE_foreign_lookup {Other : Type}
    (kind : String) (s : Nat) (state : ValidHeaderSourceGlobalEffectsState Other)
    (key : StandaloneValidHeaderSelfcoreTableKey) (different : key≠("closed",kind,s)) :
    (validHeaderSourceGlobalRawClosedQuery kind s state).2.selfcore.alphabet.lookup key=state.selfcore.alphabet.lookup key :=
  valid_header_source_selfcore_closed_ENTIRE_foreign_lookup kind s state.selfcore.alphabet state.selfcore.tables key different

inductive ValidHeaderSourceGlobalClosedRequest where
  | caller (request : ValidHeaderSourceGlobalEffectsRequest)
  | closed (kind : String) (s : Nat)

abbrev ValidHeaderSourceGlobalClosedValue :=
  Sum ValidHeaderSourceGlobalEffectsValue (Except String StandaloneValidHeaderSelfcoreAlphabetValue)

noncomputable def ValidHeaderSourceGlobalClosedValueModels :
    ValidHeaderSourceGlobalClosedRequest → ValidHeaderSourceGlobalClosedValue → Prop
  | .caller request,value => ∃ result, value=Sum.inl result ∧ ValidHeaderSourceGlobalEffectsValueModels request result
  | .closed kind s,value => ∃ result, value=Sum.inr result ∧ ValidHeaderSourceSelfcoreClosedResultModels kind s result

def validHeaderSourceGlobalClosedQuery {Other : Type} : ValidHeaderSourceGlobalClosedRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (ValidHeaderSourceGlobalClosedValue × ValidHeaderSourceGlobalEffectsState Other)
  | .caller request,state => (validHeaderSourceGlobalEffectsQuery request state).map (fun result => (Sum.inl result.1,result.2))
  | .closed kind s,state => let result := validHeaderSourceGlobalRawClosedQuery kind s state
      some (Sum.inr result.1,result.2)

def validHeaderSourceGlobalClosedNativeQuery {Other : Type} : ValidHeaderSourceGlobalClosedRequest →
    ValidHeaderSourceSharedT2MState Other → Option (ValidHeaderSourceGlobalClosedValue × ValidHeaderSourceSharedT2MState Other)
  | .caller request,state => (validHeaderSourceGlobalNativeQuery request state).map (fun result => (Sum.inl result.1,result.2))
  | .closed kind s,state =>
      let result := validHeaderSourceSelfcoreClosedQuery kind s state.selfcore.alphabet state.selfcore.tables
      some (Sum.inr result.1,{state with selfcore:={state.selfcore with alphabet:=result.2.1,tables:=result.2.2}})

theorem valid_header_source_global_closed_ENTIRE_ALL_calls_native_projection {Other : Type}
    (request : ValidHeaderSourceGlobalClosedRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects) :
    ValidHeaderSourceGlobalEffectsRefines (validHeaderSourceGlobalClosedQuery request state)
      (validHeaderSourceGlobalClosedNativeQuery request (validHeaderSourceGlobalEffectsView state)) := by
  cases request with
  | caller request =>
      exact valid_header_source_global_effects_ENTIRE_map_projection Sum.inl _ _
        (valid_header_source_global_effects_ENTIRE_ALL_callers_native_projection request state models)
  | closed kind s => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩

theorem valid_header_source_global_closed_ENTIRE_ALL_calls_original_counts_context_and_provenance {Other : Type}
    (request : ValidHeaderSourceGlobalClosedRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ value updated, validHeaderSourceGlobalClosedQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalClosedValueModels request value ∧ ValidHeaderSourceGlobalClosedModels updated := by
  cases request with
  | caller request =>
      obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_global_closed_ENTIRE_ALL_callers_original_counts_context_and_provenance request state models
      exact ⟨_,updated,by rw [validHeaderSourceGlobalClosedQuery,run,Option.map_some],⟨value,rfl,counted⟩,valid⟩
  | closed kind s =>
      have result := valid_header_source_global_raw_closed_ENTIRE_original_counts_context_and_provenance kind s state models
      exact ⟨_,_,rfl,⟨_,rfl,result.1⟩,result.2⟩

def validHeaderSourceGlobalClosedRequests {Other : Type} : List ValidHeaderSourceGlobalClosedRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (List ValidHeaderSourceGlobalClosedValue × ValidHeaderSourceGlobalEffectsState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalClosedQuery request state).bind
      (fun first => (validHeaderSourceGlobalClosedRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

def validHeaderSourceGlobalClosedNativeRequests {Other : Type} : List ValidHeaderSourceGlobalClosedRequest →
    ValidHeaderSourceSharedT2MState Other → Option (List ValidHeaderSourceGlobalClosedValue × ValidHeaderSourceSharedT2MState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalClosedNativeQuery request state).bind
      (fun first => (validHeaderSourceGlobalClosedNativeRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

theorem valid_header_source_global_closed_ENTIRE_ALL_mixed_history_native_projection {Other : Type}
    (requests : List ValidHeaderSourceGlobalClosedRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceSelfcoreHelperModels state.selfcore.effects) :
    ValidHeaderSourceGlobalEffectsRefines (validHeaderSourceGlobalClosedRequests requests state)
      (validHeaderSourceGlobalClosedNativeRequests requests (validHeaderSourceGlobalEffectsView state)) := by
  induction requests generalizing state with
  | nil => exact ⟨rfl,by intro value success;cases Option.some.inj success;exact models⟩
  | cons request rest ih =>
      have first := valid_header_source_global_closed_ENTIRE_ALL_calls_native_projection request state models
      cases found : validHeaderSourceGlobalClosedQuery request state with
      | none =>
          have bridge := first.1
          rw [found,Option.map_none] at bridge
          constructor
          · rw [validHeaderSourceGlobalClosedRequests,validHeaderSourceGlobalClosedNativeRequests,found,←bridge];rfl
          · intro value equal
            rw [validHeaderSourceGlobalClosedRequests,found,Option.bind_none] at equal
            cases equal
      | some child =>
          have bridge := first.1
          rw [found,Option.map_some] at bridge
          have later := ih child.2 (first.2 child found)
          cases finished : validHeaderSourceGlobalClosedRequests rest child.2 with
          | none =>
              have laterBridge := later.1
              rw [finished,Option.map_none] at laterBridge
              constructor
              · rw [validHeaderSourceGlobalClosedRequests,validHeaderSourceGlobalClosedNativeRequests,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceGlobalEffectsResultView,finished,←laterBridge,Option.map_none]
              · intro value equal
                rw [validHeaderSourceGlobalClosedRequests,found,Option.bind_some,finished,Option.map_none] at equal
                cases equal
          | some result =>
              have laterBridge := later.1
              rw [finished,Option.map_some] at laterBridge
              constructor
              · rw [validHeaderSourceGlobalClosedRequests,validHeaderSourceGlobalClosedNativeRequests,found,←bridge]
                simp only [Option.bind_some,validHeaderSourceGlobalEffectsResultView,finished,←laterBridge,Option.map_some]
              · intro value equal
                rw [validHeaderSourceGlobalClosedRequests,found,Option.bind_some,finished,Option.map_some] at equal
                cases equal
                exact later.2 result finished

inductive ValidHeaderSourceGlobalClosedHistoryModels :
    List ValidHeaderSourceGlobalClosedRequest → List ValidHeaderSourceGlobalClosedValue → Prop
  | nil : ValidHeaderSourceGlobalClosedHistoryModels [] []
  | cons {request : ValidHeaderSourceGlobalClosedRequest} {requests : List ValidHeaderSourceGlobalClosedRequest}
      {value : ValidHeaderSourceGlobalClosedValue} {values : List ValidHeaderSourceGlobalClosedValue}
      (first : ValidHeaderSourceGlobalClosedValueModels request value)
      (later : ValidHeaderSourceGlobalClosedHistoryModels requests values) :
      ValidHeaderSourceGlobalClosedHistoryModels (request::requests) (value::values)

/-- ALL actual public/raw-cache interleavings, with provenance derived at EVERY
boundary by the full recursive execution. The source values, original graph
counts, raw errors and all caches share this single run. -/
theorem valid_header_source_global_closed_ENTIRE_ALL_mixed_original_counts_errors_context_and_provenance {Other : Type}
    (requests : List ValidHeaderSourceGlobalClosedRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ values updated, validHeaderSourceGlobalClosedRequests requests state=some (values,updated) ∧
      ValidHeaderSourceGlobalClosedHistoryModels requests values ∧ ValidHeaderSourceGlobalClosedModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,.nil,models⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ := valid_header_source_global_closed_ENTIRE_ALL_calls_original_counts_context_and_provenance request state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih next valid
      refine ⟨first::later,updated,?_,.cons counted total,lastModels⟩
      rw [validHeaderSourceGlobalClosedRequests,run,Option.bind_some,executed,Option.map_some]

theorem valid_header_source_global_closed_ENTIRE_cold_models {Other : Type} :
    ValidHeaderSourceGlobalClosedModels (validHeaderSourceGlobalEffectsInitial (Other:=Other)) :=
  ⟨valid_header_source_global_effects_ENTIRE_cold_models,valid_header_source_selfcore_closed_ENTIRE_cold_models.2⟩

theorem valid_header_source_global_closed_ENTIRE_ALL_cold_mixed_original_counts_errors_context_and_provenance {Other : Type}
    (requests : List ValidHeaderSourceGlobalClosedRequest) :
    ∃ values updated, validHeaderSourceGlobalClosedRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceGlobalClosedHistoryModels requests values ∧ ValidHeaderSourceGlobalClosedModels updated :=
  valid_header_source_global_closed_ENTIRE_ALL_mixed_original_counts_errors_context_and_provenance requests _
    valid_header_source_global_closed_ENTIRE_cold_models

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Literal Python key shapes: ("root",base) and (parent,qgt,t). -/
abbrev ValidHeaderSourceContextRawKey := Sum (String × Nat) (Nat × List Nat × Nat)
abbrev ValidHeaderSourceContextRawRow := Nat × Nat × Option Nat × Nat × Int × Nat

structure ValidHeaderSourceContextRawState where
  ids : List (ValidHeaderSourceContextRawKey × Nat)
  contexts : List ValidHeaderSourceContextRawRow
  caches : List (FiniteWeightedTable Nat)

def validHeaderSourceContextRawKey (key : StandaloneValidHeaderSelfcoreContextKey) : ValidHeaderSourceContextRawKey :=
  match key with
  | .root base => .inl ("root",base)
  | .child parent qgt t => .inr (parent,qgt,t)

def validHeaderSourceContextRawRow (row : StandaloneValidHeaderSelfcoreContextRow) : ValidHeaderSourceContextRawRow :=
  (row.depth,row.q,row.previousShot,row.t,row.parent,row.base)

def validHeaderSourceContextRawView (state : StandaloneValidHeaderSelfcoreContextState) : ValidHeaderSourceContextRawState :=
  ⟨state.ids.map (fun entry => (validHeaderSourceContextRawKey entry.1,entry.2)),
    state.contexts.map validHeaderSourceContextRawRow,state.caches⟩

theorem valid_header_source_context_raw_ENTIRE_key_injective : Function.Injective validHeaderSourceContextRawKey := by
  intro first second same
  cases first <;> cases second <;> simp_all only [validHeaderSourceContextRawKey,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,true_and]

theorem valid_header_source_context_raw_ENTIRE_lookup
    (entries : List (StandaloneValidHeaderSelfcoreContextKey × Nat)) (key : StandaloneValidHeaderSelfcoreContextKey) :
    (entries.map (fun entry => (validHeaderSourceContextRawKey entry.1,entry.2))).lookup (validHeaderSourceContextRawKey key)=entries.lookup key := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨other,index⟩
      by_cases same : key=other
      · simp only [List.map_cons,List.lookup_cons,same,beq_self_eq_true]
      · have different : validHeaderSourceContextRawKey key≠validHeaderSourceContextRawKey other :=
          fun equal => same (valid_header_source_context_raw_ENTIRE_key_injective equal)
        simp only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr same,beq_eq_false_iff_ne.mpr different,ih]

def validHeaderSourceContextRawIntern (key : ValidHeaderSourceContextRawKey) (row : ValidHeaderSourceContextRawRow)
    (state : ValidHeaderSourceContextRawState) : Nat × ValidHeaderSourceContextRawState :=
  match state.ids.lookup key with
  | some id => (id,state)
  | none => (state.contexts.length,⟨(key,state.contexts.length)::state.ids,state.contexts++[row],state.caches++[[]]⟩)

theorem valid_header_source_context_raw_intern_ENTIRE_representation
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) :
    validHeaderSourceContextRawIntern (validHeaderSourceContextRawKey key) (validHeaderSourceContextRawRow row) (validHeaderSourceContextRawView state)=
      let result := standaloneValidHeaderSelfcoreContextIntern key row state
      (result.1,validHeaderSourceContextRawView result.2) := by
  unfold validHeaderSourceContextRawIntern standaloneValidHeaderSelfcoreContextIntern
  dsimp only [validHeaderSourceContextRawView]
  rw [valid_header_source_context_raw_ENTIRE_lookup]
  cases found : state.ids.lookup key with
  | some id => rfl
  | none => simp only [List.length_map,List.map_cons,List.map_append,List.map_nil]

/-- Streaming source zip/enumerate loop. The processed word determines z and
its previous qgt; an empty current qgt retains the source indexing failure. -/
def validHeaderSourceContextRawWalk : List (List Nat) → List (List Nat) → List Nat → Nat → Nat →
    ValidHeaderSourceContextRawState → Option (Nat × ValidHeaderSourceContextRawState)
  | _done,[],_degrees,parent,_base,state => some (parent,state)
  | _done,_qgts,[],parent,_base,state => some (parent,state)
  | done,qgt::rest,t::degrees,parent,base,state =>
      match qgt with
      | [] => none
      | q::_tail =>
          let previous := done.getLast?.bind (fun row => if 1<row.length then row[1]? else none)
          let current := validHeaderSourceContextRawIntern (.inr (parent,qgt,t))
            (done.length+1,q,previous,t,(parent:Int),base) state
          validHeaderSourceContextRawWalk (done++[qgt]) rest degrees current.1 base current.2

def validHeaderSourceContextRawQuery (qgts : List (List Nat)) (degrees : List Nat) (base : Nat)
    (state : ValidHeaderSourceContextRawState) : Option (Nat × ValidHeaderSourceContextRawState) :=
  let root := validHeaderSourceContextRawIntern (.inl ("root",base)) (0,0,none,0,-1,base) state
  validHeaderSourceContextRawWalk [] qgts degrees root.1 base root.2

theorem valid_header_source_context_raw_walk_ENTIRE_representation (done qgts : List (List Nat)) (degrees : List Nat)
    (valid : ∀ row∈qgts,row≠[]) (parent base : Nat) (state : StandaloneValidHeaderSelfcoreContextState) :
    validHeaderSourceContextRawWalk done qgts degrees parent base (validHeaderSourceContextRawView state)=
      let result := standaloneValidHeaderSelfcoreContextWalk (qgts.zip degrees) done.length done.getLast? parent base state
      some (result.1,validHeaderSourceContextRawView result.2) := by
  induction qgts generalizing done degrees parent state with
  | nil => rfl
  | cons qgt rest ih =>
      cases degrees with
      | nil => rfl
      | cons t degrees =>
          have nonempty := valid qgt List.mem_cons_self
          cases qgt with
          | nil => exact False.elim (nonempty rfl)
          | cons q tail =>
              rw [validHeaderSourceContextRawWalk]
              have child := valid_header_source_context_raw_intern_ENTIRE_representation (.child parent (q::tail) t)
                (standaloneValidHeaderSelfcoreContextChildRow done.length parent (q::tail) t base done.getLast?) state
              change validHeaderSourceContextRawWalk (done++[q::tail]) rest degrees
                (validHeaderSourceContextRawIntern _ _ (validHeaderSourceContextRawView state)).1 base
                (validHeaderSourceContextRawIntern _ _ (validHeaderSourceContextRawView state)).2 = _
              change validHeaderSourceContextRawIntern (.inr (parent,q::tail,t))
                (done.length+1,q,done.getLast?.bind (fun row => if 1<row.length then row[1]? else none),t,(parent:Int),base)
                (validHeaderSourceContextRawView state)=_ at child
              rw [child]
              let native := standaloneValidHeaderSelfcoreContextChildQuery done.length parent (q::tail) t base done.getLast? state
              have later := ih (done++[q::tail]) degrees
                (fun row member => valid row (List.mem_cons_of_mem _ member)) native.1 native.2
              simpa only [native,standaloneValidHeaderSelfcoreContextChildQuery,List.zip_cons_cons,standaloneValidHeaderSelfcoreContextWalk,List.length_append,List.length_singleton,
                List.getLast?_concat] using later

theorem valid_header_source_context_raw_query_ENTIRE_actual_source_representation
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat) (state : StandaloneValidHeaderSelfcoreContextState)
    (valid : ∀ row∈qgts,row≠[]) :
    validHeaderSourceContextRawQuery qgts degrees base (validHeaderSourceContextRawView state)=
      let result := standaloneValidHeaderSelfcoreContextQuery qgts degrees base state
      some (result.1,validHeaderSourceContextRawView result.2) := by
  unfold validHeaderSourceContextRawQuery standaloneValidHeaderSelfcoreContextQuery
  have root := valid_header_source_context_raw_intern_ENTIRE_representation (.root base) (standaloneValidHeaderSelfcoreContextRootRow base) state
  change validHeaderSourceContextRawWalk [] qgts degrees
    (validHeaderSourceContextRawIntern _ _ (validHeaderSourceContextRawView state)).1 base
    (validHeaderSourceContextRawIntern _ _ (validHeaderSourceContextRawView state)).2 = _
  change validHeaderSourceContextRawIntern (.inl ("root",base)) (0,0,none,0,-1,base) (validHeaderSourceContextRawView state)=_ at root
  rw [root]
  exact valid_header_source_context_raw_walk_ENTIRE_representation [] qgts degrees valid _ base _


/-- In the source enumerate loop, z is the length of the processed recovered.
Thus its literal qgts[z-1][1] is exactly the streaming previous-shot read. -/
theorem valid_header_source_context_raw_ENTIRE_previous_SOURCE_index (done rest : List (List Nat)) :
    (if done.length=0 then none else ((done++rest)[done.length-1]?).bind
      (fun row => if 1<row.length then row[1]? else none))=
      done.getLast?.bind (fun row => if 1<row.length then row[1]? else none) := by
  by_cases empty : done.length=0
  · have nil : done=[] := by
      cases done with
      | nil => rfl
      | cons head tail => simp only [List.length_cons,Nat.succ_ne_zero] at empty
    subst done
    rfl
  · rw [ite_eq_right empty,List.getElem?_append_left (by omega),List.getLast?_eq_getElem?]

def validHeaderSourceSelfcoreHistsWord (q parts : Nat) : List (List Nat) :=
  if simple : parts≤1 then [if parts=0 then [] else [q]]
  else (List.range (q+1)).flatMap (fun first =>
    (validHeaderSourceSelfcoreHistsWord (q-first) (parts-1)).map (fun rest => first::rest))
termination_by parts

theorem valid_header_source_selfcore_hists_ENTIRE_literal_ordered_word (q parts : Nat) :
    validHeaderSourceSelfcoreHistsWord q parts=standaloneValidHeaderSelfcoreHists q parts := by
  induction parts generalizing q with
  | zero => rw [validHeaderSourceSelfcoreHistsWord.eq_def,dite_eq_left (by omega),ite_eq_left rfl,standaloneValidHeaderSelfcoreHists]
  | succ parts ih =>
      cases parts with
      | zero => rw [validHeaderSourceSelfcoreHistsWord.eq_def,dite_eq_left (by omega),ite_eq_right (by omega),standaloneValidHeaderSelfcoreHists]
      | succ parts =>
          rw [validHeaderSourceSelfcoreHistsWord.eq_def,dite_eq_right (by omega)]
          simp only [Nat.succ_sub_one,ih]
          rw [standaloneValidHeaderSelfcoreHists]

def validHeaderSourceSelfcorePositiveCompositionWord : Nat → Nat → List (List Nat)
  | _n,0 => []
  | n,1 => [[n]]
  | n,k+2 => (List.range' 1 (((n:Int)-(k+2)+1).toNat)).flatMap (fun first =>
      (validHeaderSourceSelfcorePositiveCompositionWord (n-first) (k+1)).map (fun rest => first::rest))
termination_by _n k => k

theorem valid_header_source_selfcore_compositions_ENTIRE_literal_ordered_word (n arity : Nat) (positive : 0<arity) :
    validHeaderSourceSelfcorePositiveCompositionWord n arity=selfcoreSourcePositiveCompositions arity n := by
  induction arity generalizing n with
  | zero => omega
  | succ arity ih =>
      cases arity with
      | zero => rw [validHeaderSourceSelfcorePositiveCompositionWord,selfcoreSourcePositiveCompositions]
      | succ arity =>
          rw [validHeaderSourceSelfcorePositiveCompositionWord,selfcoreSourcePositiveCompositions]
          have count : (((n:Int)-(arity+2)+1).toNat)=n-(arity+1) := by omega
          rw [count]
          have each : ∀ first, validHeaderSourceSelfcorePositiveCompositionWord (n-first) (arity+1)=
              selfcoreSourcePositiveCompositions (arity+1) (n-first) := fun first => ih (n-first) (by omega)
          simp only [each]

/-- Direct _sc_fsum_context call on the SAME live core arrays. -/
def validHeaderSourceGlobalContextQuery {Other : Type} (qgts : List (List Nat)) (degrees : List Nat) (base : Nat)
    (state : ValidHeaderSourceGlobalEffectsState Other) : Nat × ValidHeaderSourceGlobalEffectsState Other :=
  let result := standaloneValidHeaderSelfcoreContextQuery qgts degrees base state.selfcore.effects.core
  (result.1,{state with selfcore:={state.selfcore with effects:={state.selfcore.effects with core:=result.2}}})

theorem valid_header_source_global_context_ENTIRE_literal_representation_prefix_and_context {Other : Type}
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat) (state : ValidHeaderSourceGlobalEffectsState Other)
    (domain : ∀ row∈qgts,row≠[]) (models : ValidHeaderSourceGlobalClosedModels state) :
    let result := validHeaderSourceGlobalContextQuery qgts degrees base state
    validHeaderSourceContextRawQuery qgts degrees base (validHeaderSourceContextRawView state.selfcore.effects.core)=
        some (result.1,validHeaderSourceContextRawView result.2.selfcore.effects.core) ∧
      StandaloneValidHeaderSelfcoreContextPrefix result.2.selfcore.effects.core base (qgts.zip degrees) result.1 ∧
      ValidHeaderSourceGlobalClosedModels result.2 := by
  have old := models.1.1
  have recovered := standalone_valid_header_selfcore_context_WHOLE_query_prefix_recovery qgts degrees base state.selfcore.effects.core
    old.1.2.2.2.2.1.2.2.1 old.1.2.2.2.2.1.2.2.2.1
  have caches := standalone_valid_header_selfcore_context_WHOLE_warm_query_cache_models qgts degrees base state.selfcore.effects.core
    old.1.2.2.2.2.1.2.2.1 old.1.2.2.2.2.1.2.2.2.1 old.1.2.2.2.2.1.2.2.2.2
  refine ⟨valid_header_source_context_raw_query_ENTIRE_actual_source_representation qgts degrees base _ domain,recovered.1,?_,models.2⟩
  refine ⟨?_,models.1.2⟩
  refine ⟨?_,old.2⟩
  exact ⟨old.1.1,old.1.2.1,old.1.2.2.1,old.1.2.2.2.1,
    ⟨old.1.2.2.2.2.1.1,old.1.2.2.2.2.1.2.1,recovered.2.1,recovered.2.2,caches⟩,old.1.2.2.2.2.2⟩


theorem valid_header_source_selfcore_tuple_memo_ENTIRE_literal_SOURCE_word (q parts : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) (models : ValidHeaderSourceSelfcoreHelperModels state) :
    (validHeaderSourceSelfcoreTupleQuery q parts state).1=validHeaderSourceSelfcoreHistsWord q parts :=
  (valid_header_source_selfcore_tuple_memo_ENTIRE_value_models_and_frame q parts state models).1.trans
    (valid_header_source_selfcore_hists_ENTIRE_literal_ordered_word q parts).symm

theorem valid_header_source_selfcore_depth_effects_ENTIRE_literal_SOURCE_composition_word {Other : Type}
    (n depth : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) :
    validHeaderSourceSelfcoreDepthEffectsQuery n depth state=
      validHeaderSourceSelfcoreSumEffectsQuery
        (fun row state => if 2≤row.getD (depth+1) 0 then
          validHeaderSourceSelfcoreSumEffectsQuery (fun flag state => validHeaderSourceSelfcoreSizeRowEffectsQuery n depth row flag state)
            [true,false] state
          else some (0,state))
        (validHeaderSourceSelfcorePositiveCompositionWord n (depth+2)) state := by
  rw [valid_header_source_selfcore_compositions_ENTIRE_literal_ordered_word n (depth+2) (by omega)]
  rfl

theorem valid_header_source_selfcore_fsum_effects_ENTIRE_literal_SOURCE_context_first_stage
    (qgts : List (List Nat)) (degrees : List Nat) (base : Option Nat) (state : ValidHeaderSourceSelfcoreEffectsState)
    (domain : ∀ row∈qgts,row≠[]) :
    let radix := base.getD (max 2 (1+(qgts.map (fun row => row.headD 0)).sum))
    let context := standaloneValidHeaderSelfcoreContextQuery qgts degrees radix state.core
    validHeaderSourceContextRawQuery qgts degrees radix (validHeaderSourceContextRawView state.core)=
        some (context.1,validHeaderSourceContextRawView context.2) ∧
      validHeaderSourceSelfcoreEffectsFsumQuery qgts degrees base state=
        validHeaderSourceSelfcoreEffectsQuery (context.1+1) {state with core:=context.2} context.1 0 :=
  ⟨valid_header_source_context_raw_query_ENTIRE_actual_source_representation qgts degrees _ state.core domain,rfl⟩

theorem valid_header_source_global_context_ENTIRE_helper_counter_and_other_globals_frame {Other : Type}
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    let updated := (validHeaderSourceGlobalContextQuery qgts degrees base state).2
    {updated.selfcore.effects with core:=state.selfcore.effects.core}=state.selfcore.effects ∧
      updated.selfcore.alphabet=state.selfcore.alphabet ∧ updated.selfcore.tables=state.selfcore.tables ∧
      updated.electionMemo=state.electionMemo ∧ updated.everywhere=state.everywhere ∧
      updated.robinson=state.robinson ∧ updated.t2m=state.t2m := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive ValidHeaderSourceGlobalContextRequest where
  | caller (request : ValidHeaderSourceGlobalClosedRequest)
  | context (qgts : List (List Nat)) (degrees : List Nat) (base : Nat)

def ValidHeaderSourceGlobalContextDomain : ValidHeaderSourceGlobalContextRequest → Prop
  | .caller _ => True
  | .context qgts _ _ => ∀ row∈qgts,row≠[]

abbrev ValidHeaderSourceGlobalContextValue := Sum ValidHeaderSourceGlobalClosedValue Nat

noncomputable def ValidHeaderSourceGlobalContextStepModels {Other : Type} :
    ValidHeaderSourceGlobalContextRequest → ValidHeaderSourceGlobalEffectsState Other →
      ValidHeaderSourceGlobalContextValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .caller request,_before,value,_after => ∃ result,value=Sum.inl result ∧ ValidHeaderSourceGlobalClosedValueModels request result
  | .context qgts degrees base,before,value,after => ∃ cid,value=Sum.inr cid ∧
      StandaloneValidHeaderSelfcoreContextPrefix after.selfcore.effects.core base (qgts.zip degrees) cid ∧
      validHeaderSourceContextRawQuery qgts degrees base (validHeaderSourceContextRawView before.selfcore.effects.core)=
        some (cid,validHeaderSourceContextRawView after.selfcore.effects.core)

def validHeaderSourceGlobalContextCallerQuery {Other : Type} : ValidHeaderSourceGlobalContextRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (ValidHeaderSourceGlobalContextValue × ValidHeaderSourceGlobalEffectsState Other)
  | .caller request,state => (validHeaderSourceGlobalClosedQuery request state).map (fun result => (Sum.inl result.1,result.2))
  | .context qgts degrees base,state => let result := validHeaderSourceGlobalContextQuery qgts degrees base state
      some (Sum.inr result.1,result.2)

theorem valid_header_source_global_context_callers_ENTIRE_original_counts_RAW_context_and_all_models {Other : Type}
    (request : ValidHeaderSourceGlobalContextRequest) (domain : ValidHeaderSourceGlobalContextDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ value updated, validHeaderSourceGlobalContextCallerQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalContextStepModels request state value updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  cases request with
  | caller request =>
      obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_global_closed_ENTIRE_ALL_calls_original_counts_context_and_provenance request state models
      exact ⟨_,updated,by rw [validHeaderSourceGlobalContextCallerQuery,run,Option.map_some],⟨value,rfl,counted⟩,valid⟩
  | context qgts degrees base =>
      have result := valid_header_source_global_context_ENTIRE_literal_representation_prefix_and_context qgts degrees base state domain models
      exact ⟨_,_,rfl,⟨_,rfl,result.2.1,result.1⟩,result.2.2⟩

def validHeaderSourceGlobalContextRequests {Other : Type} : List ValidHeaderSourceGlobalContextRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (List ValidHeaderSourceGlobalContextValue × ValidHeaderSourceGlobalEffectsState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalContextCallerQuery request state).bind
      (fun first => (validHeaderSourceGlobalContextRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

/-- Each certificate records the real state emitted before the next call,
including the exact raw arrays returned at every context-intern boundary. -/
inductive ValidHeaderSourceGlobalContextHistoryModels {Other : Type} :
    List ValidHeaderSourceGlobalContextRequest → ValidHeaderSourceGlobalEffectsState Other →
      List ValidHeaderSourceGlobalContextValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | nil (state : ValidHeaderSourceGlobalEffectsState Other) : ValidHeaderSourceGlobalContextHistoryModels [] state [] state
  | cons {request : ValidHeaderSourceGlobalContextRequest} {requests : List ValidHeaderSourceGlobalContextRequest}
      {before middle after : ValidHeaderSourceGlobalEffectsState Other}
      {value : ValidHeaderSourceGlobalContextValue} {values : List ValidHeaderSourceGlobalContextValue}
      (executed : validHeaderSourceGlobalContextCallerQuery request before=some (value,middle))
      (first : ValidHeaderSourceGlobalContextStepModels request before value middle)
      (later : ValidHeaderSourceGlobalContextHistoryModels requests middle values after) :
      ValidHeaderSourceGlobalContextHistoryModels (request::requests) before (value::values) after

/-- Complete raw intern/public/raw-table/imported histories: literal key/tuple
representation, actual ID/prefix/arrays, ORIGINAL counts/errors and all live
models follow at every emitted boundary in this one execution. -/
theorem valid_header_source_global_context_ENTIRE_ALL_mixed_original_counts_RAW_arrays_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalContextRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalContextDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ values updated, validHeaderSourceGlobalContextRequests requests state=some (values,updated) ∧
      ValidHeaderSourceGlobalContextHistoryModels requests state values updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,.nil state,models⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ := valid_header_source_global_context_callers_ENTIRE_original_counts_RAW_context_and_all_models
        request (domain request List.mem_cons_self) state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih (fun request member => domain request (List.mem_cons_of_mem _ member)) next valid
      refine ⟨first::later,updated,?_,.cons run counted total,lastModels⟩
      rw [validHeaderSourceGlobalContextRequests,run,Option.bind_some,executed,Option.map_some]

theorem valid_header_source_global_context_ENTIRE_ALL_cold_mixed_original_counts_RAW_arrays_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalContextRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalContextDomain request) :
    ∃ values updated, validHeaderSourceGlobalContextRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceGlobalContextHistoryModels requests validHeaderSourceGlobalEffectsInitial values updated ∧ ValidHeaderSourceGlobalClosedModels updated :=
  valid_header_source_global_context_ENTIRE_ALL_mixed_original_counts_RAW_arrays_and_live_context requests domain _
    valid_header_source_global_closed_ENTIRE_cold_models

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

def ValidHeaderSourceSelfcoreHistoryReadable (history : StandaloneValidHeaderSelfcoreMidHistory) : Prop :=
  ∀ row∈history,row≠[]

theorem valid_header_source_selfcore_history_ENTIRE_append_readable
    (history : StandaloneValidHeaderSelfcoreMidHistory) (valid : ValidHeaderSourceSelfcoreHistoryReadable history)
    (row : List Nat) (nonempty : row≠[]) : ValidHeaderSourceSelfcoreHistoryReadable (history++[row]) := by
  intro candidate member
  rcases List.mem_append.mp member with previous | current
  · exact valid candidate previous
  · have same := List.mem_singleton.mp current
    subst candidate
    exact nonempty

/-- Every actual fsum call must satisfy its source indexing domain and the
independent raw context evaluator at the very state received by that call. -/
def ValidHeaderSourceSelfcoreFsumContextEvidence (history : StandaloneValidHeaderSelfcoreMidHistory)
    (degrees : List Nat) (base : Nat) (state : ValidHeaderSourceSelfcoreEffectsState) : Prop :=
  ValidHeaderSourceSelfcoreHistoryReadable history ∧
    let context := standaloneValidHeaderSelfcoreContextQuery history degrees base state.core
    validHeaderSourceContextRawQuery history degrees base (validHeaderSourceContextRawView state.core)=
        some (context.1,validHeaderSourceContextRawView context.2) ∧
      validHeaderSourceSelfcoreEffectsFsumQuery history degrees (some base) state=
        validHeaderSourceSelfcoreEffectsQuery (context.1+1) {state with core:=context.2} context.1 0

theorem valid_header_source_selfcore_fsum_ENTIRE_readable_raw_context
    (history : StandaloneValidHeaderSelfcoreMidHistory) (valid : ValidHeaderSourceSelfcoreHistoryReadable history)
    (degrees : List Nat) (base : Nat) (state : ValidHeaderSourceSelfcoreEffectsState) :
    ValidHeaderSourceSelfcoreFsumContextEvidence history degrees base state :=
  ⟨valid,valid_header_source_selfcore_fsum_effects_ENTIRE_literal_SOURCE_context_first_stage history degrees (some base) state valid⟩

/-- The list and each emitted child state are those of the real terminal loop. -/
def ValidHeaderSourceSelfcoreTerminalContextCalls : FiniteWeightedTable Nat →
    StandaloneValidHeaderSelfcoreMidHistory → List Nat → Nat → ValidHeaderSourceSelfcoreEffectsState → Prop
  | [],_history,_degrees,_base,_state => True
  | entry::rest,history,degrees,base,state =>
      ValidHeaderSourceSelfcoreFsumContextEvidence (history++[[entry.1]]) degrees base state ∧
        ValidHeaderSourceSelfcoreTerminalContextCalls rest history degrees base
          (validHeaderSourceSelfcoreEffectsFsumQuery (history++[[entry.1]]) degrees (some base) state).2

theorem valid_header_source_selfcore_terminal_context_calls_ENTIRE_actual_execution
    (table : FiniteWeightedTable Nat) (history : StandaloneValidHeaderSelfcoreMidHistory)
    (valid : ValidHeaderSourceSelfcoreHistoryReadable history) (degrees : List Nat) (base : Nat)
    (state : ValidHeaderSourceSelfcoreEffectsState) :
    ValidHeaderSourceSelfcoreTerminalContextCalls table history degrees base state := by
  induction table generalizing state with
  | nil => trivial
  | cons entry rest ih =>
      exact ⟨valid_header_source_selfcore_fsum_ENTIRE_readable_raw_context _
        (valid_header_source_selfcore_history_ENTIRE_append_readable history valid [entry.1] (by simp)) degrees base state,ih _⟩

def ValidHeaderSourceSelfcoreTerminalQueryContextCalls {Other : Type} (entryMark : Bool) (size base : Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) : Prop :=
  if entryMark then
    match standaloneValidHeaderSelfcoreTableQuery "FS" size state.alphabet state.tables with
    | some (Sum.inr (Sum.inr scalar),_,_) => ValidHeaderSourceSelfcoreTerminalContextCalls
        ((List.range (size+2)).map (fun q => (q,scalar*(Binomial (size+1) q : Int)))) history degrees base state.effects
    | _ => True
  else
    match standaloneValidHeaderSelfcoreTableQuery "Is" size state.alphabet state.tables with
    | some (Sum.inr (Sum.inl table),_,_) => ValidHeaderSourceSelfcoreTerminalContextCalls table history degrees base state.effects
    | _ => True

theorem valid_header_source_selfcore_terminal_query_context_calls_ENTIRE_actual_execution {Other : Type}
    (entryMark : Bool) (size base : Nat) (history : StandaloneValidHeaderSelfcoreMidHistory)
    (valid : ValidHeaderSourceSelfcoreHistoryReadable history) (degrees : List Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) :
    ValidHeaderSourceSelfcoreTerminalQueryContextCalls entryMark size base history degrees state := by
  cases entryMark with
  | false =>
      simp only [ValidHeaderSourceSelfcoreTerminalQueryContextCalls,Bool.false_eq_true,ite_false]
      cases found : standaloneValidHeaderSelfcoreTableQuery "Is" size state.alphabet state.tables with
      | none => trivial
      | some computed =>
          rcases computed with ⟨payload,alphabet,cache⟩
          cases payload with
          | inl wrong => trivial
          | inr payload =>
              cases payload with
              | inr wrong => trivial
              | inl table => exact valid_header_source_selfcore_terminal_context_calls_ENTIRE_actual_execution table history valid degrees base state.effects
  | true =>
      simp only [ValidHeaderSourceSelfcoreTerminalQueryContextCalls,ite_true]
      cases found : standaloneValidHeaderSelfcoreTableQuery "FS" size state.alphabet state.tables with
      | none => trivial
      | some computed =>
          rcases computed with ⟨payload,alphabet,cache⟩
          cases payload with
          | inl wrong => trivial
          | inr payload =>
              cases payload with
              | inl wrong => trivial
              | inr scalar => exact valid_header_source_selfcore_terminal_context_calls_ENTIRE_actual_execution _ history valid degrees base state.effects

def ValidHeaderSourceSelfcoreMidItemsContextCalls {Other : Type} :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey → StandaloneValidHeaderSelfcoreMidHistory → List Nat →
    (StandaloneValidHeaderSelfcoreMidHistory → List Nat → ValidHeaderSourceSelfcoreCallerState Other →
      Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other)) →
    (StandaloneValidHeaderSelfcoreMidHistory → List Nat → ValidHeaderSourceSelfcoreCallerState Other → Prop) →
    ValidHeaderSourceSelfcoreCallerState Other → Prop
  | [],_history,_degrees,_next,_evidence,_state => True
  | entry::rest,history,degrees,next,evidence,state =>
      evidence (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state ∧
        match next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state with
        | none => True
        | some child => ValidHeaderSourceSelfcoreMidItemsContextCalls rest history child.2.1.dropLast next evidence child.2.2

theorem valid_header_source_selfcore_mid_items_context_calls_ENTIRE_actual_execution {Other : Type}
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (history : StandaloneValidHeaderSelfcoreMidHistory)
    (valid : ValidHeaderSourceSelfcoreHistoryReadable history) (degrees : List Nat)
    (next : StandaloneValidHeaderSelfcoreMidHistory → List Nat → ValidHeaderSourceSelfcoreCallerState Other →
      Option (Int × List Nat × ValidHeaderSourceSelfcoreCallerState Other))
    (evidence : StandaloneValidHeaderSelfcoreMidHistory → List Nat → ValidHeaderSourceSelfcoreCallerState Other → Prop)
    (correct : ∀ h, ValidHeaderSourceSelfcoreHistoryReadable h → ∀ d s,evidence h d s)
    (state : ValidHeaderSourceSelfcoreCallerState Other) :
    ValidHeaderSourceSelfcoreMidItemsContextCalls table history degrees next evidence state := by
  induction table generalizing degrees state with
  | nil => trivial
  | cons entry rest ih =>
      constructor
      · exact correct _ (valid_header_source_selfcore_history_ENTIRE_append_readable history valid [entry.1.1,entry.1.2.1] (by simp)) _ state
      · cases found : next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state with
        | none => trivial
        | some child => exact ih _ _

def ValidHeaderSourceSelfcoreMidContextCalls {Other : Type} (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Prop :=
  if terminal : j.val=k then ValidHeaderSourceSelfcoreTerminalQueryContextCalls entryMark (sizes k) base history degrees state
  else match standaloneValidHeaderSelfcoreTableQuery "M" (sizes j.val) state.alphabet state.tables with
    | some (Sum.inl table,alphabet,cache) => ValidHeaderSourceSelfcoreMidItemsContextCalls table history degrees
        (fun h d s => validHeaderSourceSelfcoreMidEffectsRec k sizes entryMark base ⟨j.val+1,by omega⟩ h d s)
        (fun h d s => ValidHeaderSourceSelfcoreMidContextCalls k sizes entryMark base ⟨j.val+1,by omega⟩ h d s)
        ⟨alphabet,cache,state.effects⟩
    | _ => True
termination_by k-j.val

theorem valid_header_source_selfcore_mid_context_calls_ENTIRE_actual_execution {Other : Type}
    (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat) (j : Fin (k+1))
    (history : StandaloneValidHeaderSelfcoreMidHistory) (valid : ValidHeaderSourceSelfcoreHistoryReadable history)
    (degrees : List Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) :
    ValidHeaderSourceSelfcoreMidContextCalls k sizes entryMark base j history degrees state := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance → ∀ history,
      ValidHeaderSourceSelfcoreHistoryReadable history → ∀ degrees (state : ValidHeaderSourceSelfcoreCallerState Other),
      ValidHeaderSourceSelfcoreMidContextCalls k sizes entryMark base index history degrees state := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
        intro index measured history valid degrees state
        rw [ValidHeaderSourceSelfcoreMidContextCalls.eq_def]
        by_cases terminal : index.val=k
        · rw [dite_eq_left terminal]
          exact valid_header_source_selfcore_terminal_query_context_calls_ENTIRE_actual_execution entryMark (sizes k) base history valid degrees state
        · rw [dite_eq_right terminal]
          have bounded : index.val+1<k+1 := by omega
          have less : k-(index.val+1)<distance := by omega
          cases found : standaloneValidHeaderSelfcoreTableQuery "M" (sizes index.val) state.alphabet state.tables with
          | none => trivial
          | some computed =>
              rcases computed with ⟨payload,alphabet,cache⟩
              cases payload with
              | inr wrong => trivial
              | inl table =>
                  exact valid_header_source_selfcore_mid_items_context_calls_ENTIRE_actual_execution table history valid degrees _ _
                    (fun h m d s => ih _ less ⟨index.val+1,bounded⟩ rfl h m d s) ⟨alphabet,cache,state.effects⟩
  exact all (k-j.val) j rfl history valid degrees state

/-- Empty initial qgt history discharges EVERY actual recursive source indexing
premise, for all sizes, table states, degrees and complete native executions. -/
theorem valid_header_source_selfcore_mid_WHOLE_context_calls_ENTIRE_no_extra_caller_premise {Other : Type}
    (n k : Nat) (positive : 0<k) (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) :
    ValidHeaderSourceSelfcoreMidContextCalls k sizes entryMark (n+1) ⟨1,by omega⟩ [] [initialDegree] state :=
  valid_header_source_selfcore_mid_context_calls_ENTIRE_actual_execution k sizes entryMark (n+1) _ []
    (by intro row member;cases member) [initialDegree] state


def ValidHeaderSourceSelfcoreAContextCalls {Other : Type} (n depth : Nat) (row : List Nat) (flag : Bool) :
    FiniteWeightedTable Nat → ValidHeaderSourceSelfcoreCallerState Other → Prop
  | [],_state => True
  | entry::rest,state =>
      ValidHeaderSourceSelfcoreMidContextCalls (depth+1) (fun index => (row[index]?.getD 1)-1) flag (n+1)
        ⟨1,by omega⟩ [] [entry.1] state ∧
        match validHeaderSourceSelfcoreMidEffectsWholeQuery n (depth+1) (by omega)
            (fun index => (row[index]?.getD 1)-1) flag entry.1 state with
        | none => True
        | some child => ValidHeaderSourceSelfcoreAContextCalls n depth row flag rest child.2.2

theorem valid_header_source_selfcore_A_context_calls_ENTIRE_actual_execution {Other : Type}
    (n depth : Nat) (row : List Nat) (flag : Bool) (table : FiniteWeightedTable Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : ValidHeaderSourceSelfcoreAContextCalls n depth row flag table state := by
  induction table generalizing state with
  | nil => trivial
  | cons entry rest ih =>
      constructor
      · exact valid_header_source_selfcore_mid_WHOLE_context_calls_ENTIRE_no_extra_caller_premise n (depth+1) (by omega) _ flag entry.1 state
      · cases found : validHeaderSourceSelfcoreMidEffectsWholeQuery n (depth+1) (by omega)
            (fun index => (row[index]?.getD 1)-1) flag entry.1 state with
        | none => trivial
        | some child => exact ih _

def ValidHeaderSourceSelfcoreSizeRowContextCalls {Other : Type} (n depth : Nat) (row : List Nat) (flag : Bool)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Prop :=
  match standaloneValidHeaderSelfcoreTableQuery "A" ((row[0]?.getD 1)-1) state.alphabet state.tables with
  | some (Sum.inr (Sum.inl table),alphabet,cache) => ValidHeaderSourceSelfcoreAContextCalls n depth row flag table ⟨alphabet,cache,state.effects⟩
  | _ => True

theorem valid_header_source_selfcore_size_row_context_calls_ENTIRE_actual_execution {Other : Type}
    (n depth : Nat) (row : List Nat) (flag : Bool) (state : ValidHeaderSourceSelfcoreCallerState Other) :
    ValidHeaderSourceSelfcoreSizeRowContextCalls n depth row flag state := by
  unfold ValidHeaderSourceSelfcoreSizeRowContextCalls
  cases found : standaloneValidHeaderSelfcoreTableQuery "A" ((row[0]?.getD 1)-1) state.alphabet state.tables with
  | none => trivial
  | some computed =>
      rcases computed with ⟨payload,alphabet,cache⟩
      cases payload with
      | inl wrong => trivial
      | inr payload =>
          cases payload with
          | inr wrong => trivial
          | inl table => exact valid_header_source_selfcore_A_context_calls_ENTIRE_actual_execution n depth row flag table _

def ValidHeaderSourceSelfcoreSumContextCalls {Item Other : Type}
    (query : Item → ValidHeaderSourceSelfcoreCallerState Other → Option (Int × ValidHeaderSourceSelfcoreCallerState Other))
    (evidence : Item → ValidHeaderSourceSelfcoreCallerState Other → Prop) :
    List Item → ValidHeaderSourceSelfcoreCallerState Other → Prop
  | [],_state => True
  | item::rest,state => evidence item state ∧
      match query item state with
      | none => True
      | some child => ValidHeaderSourceSelfcoreSumContextCalls query evidence rest child.2

theorem valid_header_source_selfcore_sum_context_calls_ENTIRE_actual_execution {Item Other : Type}
    (query : Item → ValidHeaderSourceSelfcoreCallerState Other → Option (Int × ValidHeaderSourceSelfcoreCallerState Other))
    (evidence : Item → ValidHeaderSourceSelfcoreCallerState Other → Prop)
    (correct : ∀ item state,evidence item state) (items : List Item) (state : ValidHeaderSourceSelfcoreCallerState Other) :
    ValidHeaderSourceSelfcoreSumContextCalls query evidence items state := by
  induction items generalizing state with
  | nil => trivial
  | cons item rest ih =>
      constructor
      · exact correct item state
      · cases found : query item state with
        | none => trivial
        | some child => exact ih _

def ValidHeaderSourceSelfcoreDepthContextCalls {Other : Type} (n depth : Nat)
    (state : ValidHeaderSourceSelfcoreCallerState Other) : Prop :=
  ValidHeaderSourceSelfcoreSumContextCalls
    (fun row state => if 2≤row.getD (depth+1) 0 then
      validHeaderSourceSelfcoreSumEffectsQuery (fun flag state => validHeaderSourceSelfcoreSizeRowEffectsQuery n depth row flag state) [true,false] state
      else some (0,state))
    (fun row state => if 2≤row.getD (depth+1) 0 then
      ValidHeaderSourceSelfcoreSumContextCalls (fun flag state => validHeaderSourceSelfcoreSizeRowEffectsQuery n depth row flag state)
        (fun flag state => ValidHeaderSourceSelfcoreSizeRowContextCalls n depth row flag state) [true,false] state
      else True)
    (selfcoreSourcePositiveCompositions (depth+2) n) state

theorem valid_header_source_selfcore_depth_context_calls_ENTIRE_actual_execution {Other : Type}
    (n depth : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) : ValidHeaderSourceSelfcoreDepthContextCalls n depth state := by
  refine valid_header_source_selfcore_sum_context_calls_ENTIRE_actual_execution _ _ ?_ _ state
  intro row current
  by_cases fat : 2≤row.getD (depth+1) 0
  · rw [ite_eq_left fat]
    exact valid_header_source_selfcore_sum_context_calls_ENTIRE_actual_execution _ _
      (fun flag current => valid_header_source_selfcore_size_row_context_calls_ENTIRE_actual_execution n depth row flag current) [true,false] current
  · rw [ite_eq_right fat];trivial

def ValidHeaderSourceSelfcoreWholeContextCalls {Other : Type} (n : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) : Prop :=
  match standaloneValidHeaderSelfcoreTableQuery "FL" n state.alphabet state.tables with
  | some (Sum.inr (Sum.inr _flat),alphabet,cache) =>
      ValidHeaderSourceSelfcoreSumContextCalls (fun k state => validHeaderSourceSelfcoreDepthEffectsQuery n (k-1) state)
        (fun k state => ValidHeaderSourceSelfcoreDepthContextCalls n (k-1) state)
        (List.range' 1 (n-2)) ⟨alphabet,cache,state.effects⟩
  | _ => True

theorem valid_header_source_selfcore_WHOLE_context_calls_ENTIRE_no_extra_caller_premise {Other : Type}
    (n : Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) : ValidHeaderSourceSelfcoreWholeContextCalls n state := by
  unfold ValidHeaderSourceSelfcoreWholeContextCalls
  cases found : standaloneValidHeaderSelfcoreTableQuery "FL" n state.alphabet state.tables with
  | none => trivial
  | some computed =>
      rcases computed with ⟨payload,alphabet,cache⟩
      cases payload with
      | inl wrong => trivial
      | inr payload =>
          cases payload with
          | inl wrong => trivial
          | inr flat =>
              exact valid_header_source_selfcore_sum_context_calls_ENTIRE_actual_execution _ _
                (fun k current => valid_header_source_selfcore_depth_context_calls_ENTIRE_actual_execution n (k-1) current) _ _

/-- The ORIGINAL all-order graph count and every literal context-call contract
belong to this same entire public execution, without a qgt/grammar premise. -/
theorem valid_header_source_selfcore_WHOLE_ENTIRE_original_count_context_and_ALL_literal_intern_calls {Other : Type}
    (n : Nat) (domain : 2≤n) (state : ValidHeaderSourceSelfcoreCallerState Other) (models : ValidHeaderSourceSelfcoreCallerModels state) :
    ∃ value updated, validHeaderSourceSelfcoreWholeEffectsQuery n state=some (value,updated) ∧
      value=(OeisLabeledSelfcoreNumber n : Int) ∧ ValidHeaderSourceSelfcoreCallerModels updated ∧
      ValidHeaderSourceSelfcoreWholeContextCalls n state := by
  obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_selfcore_whole_effects_ENTIRE_original_count_and_context n domain state models
  exact ⟨value,updated,run,counted,valid,valid_header_source_selfcore_WHOLE_context_calls_ENTIRE_no_extra_caller_premise n state⟩

def ValidHeaderSourceSelfcoreRequestsContextCalls {Other : Type} : List Nat → ValidHeaderSourceSelfcoreCallerState Other → Prop
  | [],_state => True
  | n::rest,state => ValidHeaderSourceSelfcoreWholeContextCalls n state ∧
      match validHeaderSourceSelfcoreWholeEffectsQuery n state with
      | none => True
      | some child => ValidHeaderSourceSelfcoreRequestsContextCalls rest child.2

theorem valid_header_source_selfcore_requests_context_calls_ENTIRE_actual_execution {Other : Type}
    (orders : List Nat) (state : ValidHeaderSourceSelfcoreCallerState Other) : ValidHeaderSourceSelfcoreRequestsContextCalls orders state := by
  induction orders generalizing state with
  | nil => trivial
  | cons n rest ih =>
      constructor
      · exact valid_header_source_selfcore_WHOLE_context_calls_ENTIRE_no_extra_caller_premise n state
      · cases found : validHeaderSourceSelfcoreWholeEffectsQuery n state with
        | none => trivial
        | some child => exact ih _

def ValidHeaderSourceSelfcoreSequenceContextCalls {Other : Type} (nmax : Int) (state : ValidHeaderSourceSelfcoreCallerState Other) : Prop :=
  if nmax<2 then True else ValidHeaderSourceSelfcoreRequestsContextCalls (List.range' 2 (nmax.toNat-1)) state

theorem valid_header_source_selfcore_sequence_context_calls_ENTIRE_actual_execution {Other : Type}
    (nmax : Int) (state : ValidHeaderSourceSelfcoreCallerState Other) : ValidHeaderSourceSelfcoreSequenceContextCalls nmax state := by
  unfold ValidHeaderSourceSelfcoreSequenceContextCalls
  by_cases empty : nmax<2
  · rw [ite_eq_left empty];trivial
  · rw [ite_eq_right empty]
    exact valid_header_source_selfcore_requests_context_calls_ENTIRE_actual_execution _ state

def ValidHeaderSourceGlobalSequenceContextCalls {Other : Type} (key : ValidHeaderCompleteSelectorKey) (nmax : Int)
    (state : ValidHeaderSourceGlobalEffectsState Other) : Prop :=
  match key with
  | .selfcore => ValidHeaderSourceSelfcoreSequenceContextCalls nmax state.selfcore
  | _ => True

def ValidHeaderSourceGlobalCallerContextCalls {Other : Type} : ValidHeaderSourceSharedCallerRequest → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .sequence name nmax,state => match validHeaderCompleteSelectorDictionary.lookup name with
      | some key => ValidHeaderSourceGlobalSequenceContextCalls key nmax state
      | none => True
  | _,_state => True

def ValidHeaderSourceGlobalImportedContextCalls {Other : Type} : ValidHeaderSourceImportedCallerRequest → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .caller request,state => ValidHeaderSourceGlobalCallerContextCalls request state
  | _,_state => True

def ValidHeaderSourceGlobalPublicContextCalls {Other : Type} : ValidHeaderSourceGlobalEffectsRequest → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .imported request,state => ValidHeaderSourceGlobalImportedContextCalls request state
  | .selfcore n,state => if n<2 then True else ValidHeaderSourceSelfcoreWholeContextCalls n.toNat state.selfcore

def ValidHeaderSourceGlobalClosedContextCalls {Other : Type} : ValidHeaderSourceGlobalClosedRequest → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .caller request,state => ValidHeaderSourceGlobalPublicContextCalls request state
  | .closed _ _,_state => True

theorem valid_header_source_global_closed_context_calls_ENTIRE_no_extra_caller_premise {Other : Type}
    (request : ValidHeaderSourceGlobalClosedRequest) (state : ValidHeaderSourceGlobalEffectsState Other) :
    ValidHeaderSourceGlobalClosedContextCalls request state := by
  cases request with
  | closed kind size => trivial
  | caller request =>
      cases request with
      | selfcore n =>
          by_cases invalid : n<2
          · simp only [ValidHeaderSourceGlobalClosedContextCalls,ValidHeaderSourceGlobalPublicContextCalls,ite_eq_left invalid]
          · simp only [ValidHeaderSourceGlobalClosedContextCalls,ValidHeaderSourceGlobalPublicContextCalls,ite_eq_right invalid]
            exact valid_header_source_selfcore_WHOLE_context_calls_ENTIRE_no_extra_caller_premise n.toNat state.selfcore
      | imported request =>
          cases request with
          | dag n => trivial
          | flatStrong size => trivial
          | caller request =>
              cases request with
              | strong n mode => trivial
              | election n mode => trivial
              | sequence name nmax =>
                  simp only [ValidHeaderSourceGlobalClosedContextCalls,ValidHeaderSourceGlobalPublicContextCalls,
                    ValidHeaderSourceGlobalImportedContextCalls,ValidHeaderSourceGlobalCallerContextCalls]
                  cases found : validHeaderCompleteSelectorDictionary.lookup name with
                  | none => trivial
                  | some key =>
                      cases key <;> try trivial
                      exact valid_header_source_selfcore_sequence_context_calls_ENTIRE_actual_execution nmax state.selfcore


def ValidHeaderSourceGlobalActualContextCalls {Other : Type} : ValidHeaderSourceGlobalContextRequest → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .caller request,state => ValidHeaderSourceGlobalClosedContextCalls request state
  | .context qgts degrees base,state =>
      let context := standaloneValidHeaderSelfcoreContextQuery qgts degrees base state.selfcore.effects.core
      validHeaderSourceContextRawQuery qgts degrees base (validHeaderSourceContextRawView state.selfcore.effects.core)=
        some (context.1,validHeaderSourceContextRawView context.2)

theorem valid_header_source_global_context_calls_ENTIRE_actual_execution {Other : Type}
    (request : ValidHeaderSourceGlobalContextRequest) (domain : ValidHeaderSourceGlobalContextDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) : ValidHeaderSourceGlobalActualContextCalls request state := by
  cases request with
  | caller request => exact valid_header_source_global_closed_context_calls_ENTIRE_no_extra_caller_premise request state
  | context qgts degrees base => exact valid_header_source_context_raw_query_ENTIRE_actual_source_representation qgts degrees base _ domain

def ValidHeaderSourceGlobalAllActualContextCalls {Other : Type} :
    List ValidHeaderSourceGlobalContextRequest → ValidHeaderSourceGlobalEffectsState Other → Prop
  | [],_state => True
  | request::rest,state => ValidHeaderSourceGlobalActualContextCalls request state ∧
      match validHeaderSourceGlobalContextCallerQuery request state with
      | none => True
      | some child => ValidHeaderSourceGlobalAllActualContextCalls rest child.2

theorem valid_header_source_global_ALL_context_calls_ENTIRE_actual_execution {Other : Type}
    (requests : List ValidHeaderSourceGlobalContextRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalContextDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) : ValidHeaderSourceGlobalAllActualContextCalls requests state := by
  induction requests generalizing state with
  | nil => trivial
  | cons request rest ih =>
      constructor
      · exact valid_header_source_global_context_calls_ENTIRE_actual_execution request (domain request List.mem_cons_self) state
      · cases found : validHeaderSourceGlobalContextCallerQuery request state with
        | none => trivial
        | some child => exact ih (fun r member => domain r (List.mem_cons_of_mem _ member)) _

/-- All actual public/internal raw context calls and original graph counts are
joined over the same stateful history. The domain applies only to an explicitly
requested private context helper; ordinary public calls derive their own domain. -/
theorem valid_header_source_global_ENTIRE_mixed_original_counts_ALL_actual_literal_context_calls {Other : Type}
    (requests : List ValidHeaderSourceGlobalContextRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalContextDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ values updated, validHeaderSourceGlobalContextRequests requests state=some (values,updated) ∧
      ValidHeaderSourceGlobalContextHistoryModels requests state values updated ∧ ValidHeaderSourceGlobalClosedModels updated ∧
      ValidHeaderSourceGlobalAllActualContextCalls requests state := by
  obtain ⟨values,updated,run,counted,valid⟩ := valid_header_source_global_context_ENTIRE_ALL_mixed_original_counts_RAW_arrays_and_live_context requests domain state models
  exact ⟨values,updated,run,counted,valid,valid_header_source_global_ALL_context_calls_ENTIRE_actual_execution requests domain state⟩

/-- No qgt/grammar/context-domain premise remains for ANY actual public/raw-table/
imported history. All internal mid/fsum calls derive it from the empty initial
word and actual one and two entry appends at every recursive step. -/
theorem valid_header_source_global_ENTIRE_ALL_cold_public_original_counts_ALL_actual_literal_context_calls {Other : Type}
    (requests : List ValidHeaderSourceGlobalClosedRequest) :
    let calls := requests.map ValidHeaderSourceGlobalContextRequest.caller
    ∃ values updated, validHeaderSourceGlobalContextRequests calls (validHeaderSourceGlobalEffectsInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceGlobalContextHistoryModels calls validHeaderSourceGlobalEffectsInitial values updated ∧
      ValidHeaderSourceGlobalClosedModels updated ∧ ValidHeaderSourceGlobalAllActualContextCalls calls (validHeaderSourceGlobalEffectsInitial (Other:=Other)) := by
  refine valid_header_source_global_ENTIRE_mixed_original_counts_ALL_actual_literal_context_calls _ ?_ _ valid_header_source_global_closed_ENTIRE_cold_models
  intro call member
  obtain ⟨request,_,same⟩ := List.mem_map.mp member
  cases same
  trivial

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

abbrev ValidHeaderSourceFMMMarkedWorking := StandaloneValidHeaderFMMMarkedTable × StandaloneValidHeaderFMMMarkedState

/-- Source isolated branch, including its real imported DAG call before any
marked remainder call. The working table and state are the actual emitted ones. -/
def validHeaderSourceFMMMarkedIsolated (n k i : Nat) (current : ValidHeaderSourceFMMMarkedWorking) : ValidHeaderSourceFMMMarkedWorking :=
  if 1≤i then
    let child := standaloneValidHeaderFMMMarkedDagQuery (n-k) current.2
    (standaloneValidHeaderFMMMarkedIsolatedRows n k i child.1 current.1,child.2)
  else current

inductive ValidHeaderSourceFMMMarkedCommand where
  | query (n : Nat)
  | fresh (n : Nat)
  | step (n k i : Nat)
  | inner (n k : Nat) (indices : List Nat)
  | outer (n : Nat) (indices : List Nat)

/-- Unfuelled evaluator for the ACTUAL _fmm_msk3 body: own memo first, literal
base row, ascending k/i, source skip guards, isolated DAG call before recursive
marked call, sparse row loops and final own memo write. No count oracle appears. -/
inductive ValidHeaderSourceFMMMarkedEval : ValidHeaderSourceFMMMarkedCommand →
    ValidHeaderSourceFMMMarkedWorking → ValidHeaderSourceFMMMarkedWorking → Prop
  | hit (n : Nat) (state : StandaloneValidHeaderFMMMarkedState) (table : StandaloneValidHeaderFMMMarkedTable)
      (found : state.marked.lookup n=some table) :
      ValidHeaderSourceFMMMarkedEval (.query n) ([],state) (table,state)
  | miss (n : Nat) (state next : StandaloneValidHeaderFMMMarkedState) (table : StandaloneValidHeaderFMMMarkedTable)
      (missing : state.marked.lookup n=none)
      (body : ValidHeaderSourceFMMMarkedEval (.fresh n) ([],state) (table,next)) :
      ValidHeaderSourceFMMMarkedEval (.query n) ([],state) (table,standaloneValidHeaderFMMMarkedStore n table next)
  | one (state : StandaloneValidHeaderFMMMarkedState) :
      ValidHeaderSourceFMMMarkedEval (.fresh 1) ([],state) ([((1,1,0,0),1)],state)
  | fresh (n : Nat) (different : n≠1) (state next : StandaloneValidHeaderFMMMarkedState)
      (table : StandaloneValidHeaderFMMMarkedTable)
      (body : ValidHeaderSourceFMMMarkedEval (.outer n ((List.range n).map (fun k => k+1))) ([],state) (table,next)) :
      ValidHeaderSourceFMMMarkedEval (.fresh n) ([],state) (table,next)
  | skip (n k i : Nat) (current : ValidHeaderSourceFMMMarkedWorking)
      (skipped : standaloneValidHeaderFMMMarkedSkip n k i) :
      ValidHeaderSourceFMMMarkedEval (.step n k i) current current
  | last (n k i : Nat) (current : ValidHeaderSourceFMMMarkedWorking)
      (retained : ¬standaloneValidHeaderFMMMarkedSkip n k i) (terminal : ¬k<n) :
      ValidHeaderSourceFMMMarkedEval (.step n k i) current (validHeaderSourceFMMMarkedIsolated n k i current)
  | recurse (n k i : Nat) (current : ValidHeaderSourceFMMMarkedWorking)
      (retained : ¬standaloneValidHeaderFMMMarkedSkip n k i) (smaller : k<n) (descent : n-k<n)
      (table : StandaloneValidHeaderFMMMarkedTable) (next : StandaloneValidHeaderFMMMarkedState)
      (child : ValidHeaderSourceFMMMarkedEval (.query (n-k)) ([],(validHeaderSourceFMMMarkedIsolated n k i current).2) (table,next)) :
      ValidHeaderSourceFMMMarkedEval (.step n k i) current
        (standaloneValidHeaderFMMMarkedRemainderRows n k i table (validHeaderSourceFMMMarkedIsolated n k i current).1,next)
  | innerNil (n k : Nat) (current : ValidHeaderSourceFMMMarkedWorking) :
      ValidHeaderSourceFMMMarkedEval (.inner n k []) current current
  | innerCons (n k i : Nat) (rest : List Nat) (before middle after : ValidHeaderSourceFMMMarkedWorking)
      (first : ValidHeaderSourceFMMMarkedEval (.step n k i) before middle)
      (later : ValidHeaderSourceFMMMarkedEval (.inner n k rest) middle after) :
      ValidHeaderSourceFMMMarkedEval (.inner n k (i::rest)) before after
  | outerNil (n : Nat) (current : ValidHeaderSourceFMMMarkedWorking) :
      ValidHeaderSourceFMMMarkedEval (.outer n []) current current
  | outerCons (n k : Nat) (rest : List Nat) (before middle after : ValidHeaderSourceFMMMarkedWorking)
      (first : ValidHeaderSourceFMMMarkedEval (.inner n k (List.range (k+1))) before middle)
      (later : ValidHeaderSourceFMMMarkedEval (.outer n rest) middle after) :
      ValidHeaderSourceFMMMarkedEval (.outer n (k::rest)) before after

theorem valid_header_source_fmm_marked_step_ENTIRE_source_evaluator
    (marked : Nat → StandaloneValidHeaderFMMMarkedState → ValidHeaderSourceFMMMarkedWorking)
    (n k i : Nat) (positive : 0<k)
    (correct : ∀ m<n,∀ state,ValidHeaderSourceFMMMarkedEval (.query m) ([],state) (marked m state))
    (current : ValidHeaderSourceFMMMarkedWorking) :
    ValidHeaderSourceFMMMarkedEval (.step n k i) current
      (standaloneValidHeaderFMMMarkedStep standaloneValidHeaderFMMMarkedDagQuery marked n k i current) := by
  by_cases skipped : standaloneValidHeaderFMMMarkedSkip n k i
  · rw [standaloneValidHeaderFMMMarkedStep,ite_eq_left skipped]
    exact .skip n k i current skipped
  · rw [standaloneValidHeaderFMMMarkedStep,ite_eq_right skipped]
    change ValidHeaderSourceFMMMarkedEval (.step n k i) current
      (if k<n then let child := marked (n-k) (validHeaderSourceFMMMarkedIsolated n k i current).2
        (standaloneValidHeaderFMMMarkedRemainderRows n k i child.1 (validHeaderSourceFMMMarkedIsolated n k i current).1,child.2)
       else validHeaderSourceFMMMarkedIsolated n k i current)
    by_cases smaller : k<n
    · rw [ite_eq_left smaller]
      exact .recurse n k i current skipped smaller (by omega) _ _ (correct (n-k) (by omega) _)
    · rw [ite_eq_right smaller]
      exact .last n k i current skipped smaller

theorem valid_header_source_fmm_marked_inner_ENTIRE_source_evaluator
    (marked : Nat → StandaloneValidHeaderFMMMarkedState → ValidHeaderSourceFMMMarkedWorking)
    (n k : Nat) (positive : 0<k)
    (correct : ∀ m<n,∀ state,ValidHeaderSourceFMMMarkedEval (.query m) ([],state) (marked m state))
    (indices : List Nat) (current : ValidHeaderSourceFMMMarkedWorking) :
    ValidHeaderSourceFMMMarkedEval (.inner n k indices) current
      (standaloneValidHeaderFMMMarkedInner standaloneValidHeaderFMMMarkedDagQuery marked n k indices current) := by
  induction indices generalizing current with
  | nil => exact .innerNil n k current
  | cons i rest ih =>
      exact .innerCons n k i rest current _ _
        (valid_header_source_fmm_marked_step_ENTIRE_source_evaluator marked n k i positive correct current) (ih _)

theorem valid_header_source_fmm_marked_outer_ENTIRE_source_evaluator
    (marked : Nat → StandaloneValidHeaderFMMMarkedState → ValidHeaderSourceFMMMarkedWorking) (n : Nat)
    (correct : ∀ m<n,∀ state,ValidHeaderSourceFMMMarkedEval (.query m) ([],state) (marked m state))
    (indices : List Nat) (positive : ∀ k∈indices,0<k) (current : ValidHeaderSourceFMMMarkedWorking) :
    ValidHeaderSourceFMMMarkedEval (.outer n indices) current
      (standaloneValidHeaderFMMMarkedTraversal standaloneValidHeaderFMMMarkedDagQuery marked n indices current) := by
  induction indices generalizing current with
  | nil => exact .outerNil n current
  | cons k rest ih =>
      exact .outerCons n k rest current _ _
        (valid_header_source_fmm_marked_inner_ENTIRE_source_evaluator marked n k (positive k List.mem_cons_self) correct (List.range (k+1)) current)
        (ih (fun k member => positive k (List.mem_cons_of_mem _ member)) _)

theorem valid_header_source_fmm_marked_fresh_ENTIRE_source_evaluator
    (marked : Nat → StandaloneValidHeaderFMMMarkedState → ValidHeaderSourceFMMMarkedWorking) (n : Nat)
    (correct : ∀ m<n,∀ state,ValidHeaderSourceFMMMarkedEval (.query m) ([],state) (marked m state))
    (state : StandaloneValidHeaderFMMMarkedState) :
    ValidHeaderSourceFMMMarkedEval (.fresh n) ([],state)
      (standaloneValidHeaderFMMMarkedFresh standaloneValidHeaderFMMMarkedDagQuery marked n state) := by
  by_cases one : n=1
  · subst n
    rw [standaloneValidHeaderFMMMarkedFresh,ite_eq_left rfl]
    exact .one state
  · rw [standaloneValidHeaderFMMMarkedFresh,ite_eq_right one]
    apply ValidHeaderSourceFMMMarkedEval.fresh n one
    apply valid_header_source_fmm_marked_outer_ENTIRE_source_evaluator marked n correct
    intro k member
    obtain ⟨index,inside,same⟩ := List.mem_map.mp member
    cases same
    omega

/-- Enough fuel disappears from the source semantics: ALL recursive callbacks
are discharged, over the actual caches and every natural graph size. -/
theorem valid_header_source_fmm_marked_memo_ENTIRE_source_evaluator (fuel n : Nat) (enough : n<fuel)
    (state : StandaloneValidHeaderFMMMarkedState) :
    ValidHeaderSourceFMMMarkedEval (.query n) ([],state) (standaloneValidHeaderFMMMarkedMemoQuery fuel n state) := by
  induction fuel generalizing n state with
  | zero => omega
  | succ fuel ih =>
      cases found : state.marked.lookup n with
      | some table =>
          rw [standaloneValidHeaderFMMMarkedMemoQuery,found]
          exact .hit n state table found
      | none =>
          rw [standaloneValidHeaderFMMMarkedMemoQuery,found]
          exact .miss n state _ _ found (valid_header_source_fmm_marked_fresh_ENTIRE_source_evaluator _ n
            (fun m smaller current => ih m (by omega) current) state)

theorem valid_header_source_fmm_marked_ENTIRE_original_counts_getters_cache_and_source_evaluator (n : Nat)
    (state : StandaloneValidHeaderFMMMarkedState) (models : StandaloneValidHeaderFMMMarkedCacheModels state) :
    let result := standaloneValidHeaderFMMMarkedSourceQuery n state
    ValidHeaderSourceFMMMarkedEval (.query n) ([],state) result ∧
      StandaloneValidHeaderFMMMarkedStored result.1 ∧ StandaloneValidHeaderFMMMarkedCountModels n result.1 ∧
      StandaloneValidHeaderFMMMarkedCacheModels result.2 ∧
      ∀ key, (result.1.lookup key).getD 0=(MarkedDAGSourceSinkNumber n key.1 key.2.1 key.2.2.1 key.2.2.2 : Int) := by
  have result := standalone_valid_header_fmm_marked_source_query_models n state models
  exact ⟨valid_header_source_fmm_marked_memo_ENTIRE_source_evaluator (n+1) n (by omega) state,
    result.1,result.2.1,result.2.2,standalone_valid_header_fmm_marked_source_literal_count n state models⟩


def validHeaderSourceFMMMarkedCommandSize : ValidHeaderSourceFMMMarkedCommand → Nat
  | .query n | .fresh n | .step n _ _ | .inner n _ _ | .outer n _ => n

def validHeaderSourceFMMMarkedNativeCommand (fuel : Nat) : ValidHeaderSourceFMMMarkedCommand →
    ValidHeaderSourceFMMMarkedWorking → ValidHeaderSourceFMMMarkedWorking
  | .query n,current => standaloneValidHeaderFMMMarkedMemoQuery (fuel+1) n current.2
  | .fresh n,current => standaloneValidHeaderFMMMarkedFresh standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n current.2
  | .step n k i,current => standaloneValidHeaderFMMMarkedStep standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n k i current
  | .inner n k indices,current => standaloneValidHeaderFMMMarkedInner standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n k indices current
  | .outer n indices,current => standaloneValidHeaderFMMMarkedTraversal standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n indices current

/-- Every finite source derivation has exactly the actual native result at
EVERY sufficient size fuel. This is the reverse evaluator direction, not a
bounded computation substituted for the source semantics. -/
theorem valid_header_source_fmm_marked_eval_ENTIRE_native_execution
    {command : ValidHeaderSourceFMMMarkedCommand} {before after : ValidHeaderSourceFMMMarkedWorking}
    (execution : ValidHeaderSourceFMMMarkedEval command before after) :
    ∀ fuel, validHeaderSourceFMMMarkedCommandSize command≤fuel → validHeaderSourceFMMMarkedNativeCommand fuel command before=after := by
  induction execution with
  | hit n state table found =>
      intro fuel enough
      simp only [validHeaderSourceFMMMarkedNativeCommand,standaloneValidHeaderFMMMarkedMemoQuery,found]
  | miss n state next table missing body ih =>
      intro fuel enough
      have run := ih fuel enough
      change standaloneValidHeaderFMMMarkedFresh standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n state=(table,next) at run
      simp only [validHeaderSourceFMMMarkedNativeCommand,standaloneValidHeaderFMMMarkedMemoQuery,missing,run]
  | one state =>
      intro fuel enough
      rw [validHeaderSourceFMMMarkedNativeCommand,standaloneValidHeaderFMMMarkedFresh,ite_eq_left rfl]
  | fresh n different state next table body ih =>
      intro fuel enough
      have run := ih fuel enough
      change standaloneValidHeaderFMMMarkedTraversal standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n
        ((List.range n).map (fun k => k+1)) ([],state)=(table,next) at run
      rw [validHeaderSourceFMMMarkedNativeCommand,standaloneValidHeaderFMMMarkedFresh,ite_eq_right different]
      exact run
  | skip n k i current skipped =>
      intro fuel enough
      rw [validHeaderSourceFMMMarkedNativeCommand,standaloneValidHeaderFMMMarkedStep,ite_eq_left skipped]
  | last n k i current retained terminal =>
      intro fuel enough
      rw [validHeaderSourceFMMMarkedNativeCommand,standaloneValidHeaderFMMMarkedStep,ite_eq_right retained,ite_eq_right terminal]
      rfl
  | recurse n k i current retained smaller descent table next child ih =>
      intro fuel enough
      change n≤fuel at enough
      have run := ih (fuel-1) (show validHeaderSourceFMMMarkedCommandSize (.query (n-k))≤fuel-1 by change n-k≤fuel-1;omega)
      have positive : 0<fuel := by omega
      change standaloneValidHeaderFMMMarkedMemoQuery (fuel-1+1) (n-k) (validHeaderSourceFMMMarkedIsolated n k i current).2=(table,next) at run
      rw [show fuel-1+1=fuel by omega] at run
      rw [validHeaderSourceFMMMarkedNativeCommand,standaloneValidHeaderFMMMarkedStep,ite_eq_right retained]
      change (if k<n then let query := standaloneValidHeaderFMMMarkedMemoQuery fuel (n-k) (validHeaderSourceFMMMarkedIsolated n k i current).2
        (standaloneValidHeaderFMMMarkedRemainderRows n k i query.1 (validHeaderSourceFMMMarkedIsolated n k i current).1,query.2)
        else validHeaderSourceFMMMarkedIsolated n k i current)=_
      rw [ite_eq_left smaller,run]
  | innerNil n k current => intro fuel enough;rfl
  | innerCons n k i rest before middle after first later ihFirst ihLater =>
      intro fuel enough
      have firstRun := ihFirst fuel enough
      have laterRun := ihLater fuel enough
      change standaloneValidHeaderFMMMarkedStep standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n k i before=middle at firstRun
      change standaloneValidHeaderFMMMarkedInner standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n k rest middle=after at laterRun
      change standaloneValidHeaderFMMMarkedInner standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n k (i::rest) before=after
      rw [standaloneValidHeaderFMMMarkedInner,List.foldl_cons,firstRun]
      exact laterRun
  | outerNil n current => intro fuel enough;rfl
  | outerCons n k rest before middle after first later ihFirst ihLater =>
      intro fuel enough
      have firstRun := ihFirst fuel enough
      have laterRun := ihLater fuel enough
      change standaloneValidHeaderFMMMarkedInner standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n k (List.range (k+1)) before=middle at firstRun
      change standaloneValidHeaderFMMMarkedTraversal standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n rest middle=after at laterRun
      change standaloneValidHeaderFMMMarkedTraversal standaloneValidHeaderFMMMarkedDagQuery (standaloneValidHeaderFMMMarkedMemoQuery fuel) n (k::rest) before=after
      rw [standaloneValidHeaderFMMMarkedTraversal,List.foldl_cons,firstRun]
      exact laterRun

theorem valid_header_source_fmm_marked_ENTIRE_source_evaluator_iff (n : Nat)
    (state : StandaloneValidHeaderFMMMarkedState) (result : ValidHeaderSourceFMMMarkedWorking) :
    standaloneValidHeaderFMMMarkedSourceQuery n state=result ↔ ValidHeaderSourceFMMMarkedEval (.query n) ([],state) result := by
  constructor
  · intro same
    rw [←same]
    exact valid_header_source_fmm_marked_memo_ENTIRE_source_evaluator (n+1) n (by omega) state
  · intro execution
    exact valid_header_source_fmm_marked_eval_ENTIRE_native_execution execution n (Nat.le_refl n)

theorem valid_header_source_fmm_marked_ENTIRE_source_evaluator_deterministic
    {command : ValidHeaderSourceFMMMarkedCommand} {before first second : ValidHeaderSourceFMMMarkedWorking}
    (one : ValidHeaderSourceFMMMarkedEval command before first) (two : ValidHeaderSourceFMMMarkedEval command before second) : first=second :=
  (valid_header_source_fmm_marked_eval_ENTIRE_native_execution one _ (Nat.le_refl _)).symm.trans
    (valid_header_source_fmm_marked_eval_ENTIRE_native_execution two _ (Nat.le_refl _))


theorem valid_header_source_fmm_m3_ENTIRE_full_namespace_models {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSharedM3Query n cache).2 := by
  refine ⟨standalone_valid_header_fmm_shared_m3_joint_models n cache models.1,?_⟩
  intro m payload hit
  have before := standalone_valid_header_fmm_marked_foreign_lookup cache "sm3" m
  have after := standalone_valid_header_fmm_marked_foreign_lookup (standaloneValidHeaderFMMSharedM3Query n cache).2 "sm3" m
  simp only [show ¬("sm3"="d" ∨ "sm3"="m3") by decide,ite_false] at before after
  rw [standalone_valid_header_fmm_shared_m3_foreign_preserved] at after
  rw [after.symm.trans before] at hit
  exact models.2 m payload hit

theorem valid_header_source_fmm_m3_ENTIRE_foreign_lookup {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat) (notD : key.1≠"d") (notM : key.1≠"m3") :
    (standaloneValidHeaderFMMSharedM3Query n cache).2.lookup key=cache.lookup key := by
  rcases key with ⟨tag,m⟩
  have before := standalone_valid_header_fmm_marked_foreign_lookup cache tag m
  have after := standalone_valid_header_fmm_marked_foreign_lookup (standaloneValidHeaderFMMSharedM3Query n cache).2 tag m
  simp only [show ¬(tag="d" ∨ tag="m3") from fun h => h.elim notD notM,ite_false] at before after
  rw [standalone_valid_header_fmm_shared_m3_foreign_preserved] at after
  exact after.symm.trans before

theorem valid_header_source_fmm_m3_ENTIRE_actual_hit_and_ALL_lookup_unchanged {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache)
    (table : StandaloneValidHeaderFMMMarkedTable) (found : cache.lookup ("m3",n)=some (Sum.inr (Sum.inl table))) :
    (standaloneValidHeaderFMMSharedM3Query n cache).1=table ∧
      ∀ key,(standaloneValidHeaderFMMSharedM3Query n cache).2.lookup key=cache.lookup key := by
  have views := standalone_valid_header_fmm_marked_cache_view_lookup cache models.1.2.2.2 n
  obtain ⟨selected,hit,same⟩ := Option.map_eq_some_iff.mp (views.trans found)
  have equal : selected=table := by simpa only [Sum.inr.injEq,Sum.inl.injEq] using same
  subst selected
  have executed : standaloneValidHeaderFMMMarkedSourceQuery n (standaloneValidHeaderFMMMarkedSharedProject cache)=
      (table,standaloneValidHeaderFMMMarkedSharedProject cache) := standalone_valid_header_fmm_marked_cache_hit (n+1) n _ table hit
  unfold standaloneValidHeaderFMMSharedM3Query
  dsimp only
  rw [executed]
  refine ⟨rfl,?_⟩
  intro key
  have pairmap : (standaloneValidHeaderFMMMarkedSharedProject cache).dag.map (fun entry => (entry.1.2,entry.2))=
      standaloneValidHeaderFMMCacheView "d" cache := by
    simp only [standaloneValidHeaderFMMMarkedSharedProject,List.map_map,Function.comp_def]
    rw [show (fun x : Nat × StandaloneEverywhereDAGTable => (x.1,x.2))=id from by funext x;cases x;rfl,List.map_id]
  dsimp only
  rw [pairmap]
  exact standalone_valid_header_fmm_marked_shared_dictionary_recovery cache models.1.2.2.1 models.1.2.2.2 key

theorem valid_header_source_fmm_marked_ENTIRE_actual_emitted_parent_key (n : Nat) (state : StandaloneValidHeaderFMMMarkedState) :
    (standaloneValidHeaderFMMMarkedSourceQuery n state).2.marked.lookup n=some (standaloneValidHeaderFMMMarkedSourceQuery n state).1 := by
  unfold standaloneValidHeaderFMMMarkedSourceQuery
  cases found : state.marked.lookup n with
  | some table => simp only [standaloneValidHeaderFMMMarkedMemoQuery,found]
  | none => simp [standaloneValidHeaderFMMMarkedMemoQuery,found,standaloneValidHeaderFMMMarkedStore]

theorem valid_header_source_fmm_m3_ENTIRE_actual_emitted_global_key {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (standaloneValidHeaderFMMSharedM3Query n cache).2.lookup ("m3",n)=some (Sum.inr (Sum.inl (standaloneValidHeaderFMMSharedM3Query n cache).1)) := by
  unfold standaloneValidHeaderFMMSharedM3Query
  dsimp only
  rw [standaloneValidHeaderFMMMarkedAssemble,List.lookup_append,List.lookup_append,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_marked_encode_lookup]
  simp only [show ¬("m3"="d") by decide,ite_false,ite_true,Option.none_or,
    valid_header_source_fmm_marked_ENTIRE_actual_emitted_parent_key,Option.map_some,Option.some_or]

theorem valid_header_source_fmm_m3_ENTIRE_actual_repeat_hit {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let first := standaloneValidHeaderFMMSharedM3Query n cache
    let second := standaloneValidHeaderFMMSharedM3Query n first.2
    second.1=first.1 ∧ ∀ key,second.2.lookup key=first.2.lookup key :=
  valid_header_source_fmm_m3_ENTIRE_actual_hit_and_ALL_lookup_unchanged n _
    (valid_header_source_fmm_m3_ENTIRE_full_namespace_models n cache models) _
    (valid_header_source_fmm_m3_ENTIRE_actual_emitted_global_key n cache)

/-- Whole actual shared query: original four-statistic physical graph getters,
unfuelled source execution, emitted native cache view and every namespace model. -/
theorem valid_header_source_fmm_m3_ENTIRE_original_counts_source_evaluator_and_ALL_cache {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let result := standaloneValidHeaderFMMSharedM3Query n cache
    ValidHeaderSourceFMMMarkedEval (.query n) ([],standaloneValidHeaderFMMMarkedSharedProject cache)
        (result.1,standaloneValidHeaderFMMMarkedSharedProject result.2) ∧
      StandaloneValidHeaderFMMSMCacheModels result.2 ∧
      ∀ key,(result.1.lookup key).getD 0=(MarkedDAGSourceSinkNumber n key.1 key.2.1 key.2.2.1 key.2.2.2 : Int) := by
  have native := standalone_valid_header_fmm_marked_source_query_models n (standaloneValidHeaderFMMMarkedSharedProject cache) models.1.2.1
  have recovered := standalone_valid_header_fmm_marked_project_assembled
    (standaloneValidHeaderFMMMarkedSourceQuery n (standaloneValidHeaderFMMMarkedSharedProject cache)).2 native.2.2 cache
  refine ⟨?_,valid_header_source_fmm_m3_ENTIRE_full_namespace_models n cache models,
    standalone_valid_header_fmm_shared_m3_literal_count n cache models.1.2⟩
  change ValidHeaderSourceFMMMarkedEval (.query n) ([],standaloneValidHeaderFMMMarkedSharedProject cache)
    ((standaloneValidHeaderFMMMarkedSourceQuery n (standaloneValidHeaderFMMMarkedSharedProject cache)).1,
      standaloneValidHeaderFMMMarkedSharedProject (standaloneValidHeaderFMMSharedM3Query n cache).2)
  unfold standaloneValidHeaderFMMSharedM3Query
  rw [recovered]
  exact valid_header_source_fmm_marked_memo_ENTIRE_source_evaluator (n+1) n (by omega) _

def validHeaderSourceGlobalFMMM3Query {Other : Type} (n : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    StandaloneValidHeaderFMMMarkedTable × ValidHeaderSourceGlobalEffectsState Other :=
  let result := standaloneValidHeaderFMMSharedM3Query n state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

theorem valid_header_source_global_fmm_m3_ENTIRE_original_counts_source_evaluator_and_live_context {Other : Type}
    (n : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    let result := validHeaderSourceGlobalFMMM3Query n state
    ValidHeaderSourceFMMMarkedEval (.query n) ([],standaloneValidHeaderFMMMarkedSharedProject state.selfcore.tables)
        (result.1,standaloneValidHeaderFMMMarkedSharedProject result.2.selfcore.tables) ∧
      ValidHeaderSourceGlobalClosedModels result.2 ∧
      ∀ key,(result.1.lookup key).getD 0=(MarkedDAGSourceSinkNumber n key.1 key.2.1 key.2.2.1 key.2.2.2 : Int) := by
  have cacheModels := models.1.1.1.2.2.2.2.1.2.1
  have result := valid_header_source_fmm_m3_ENTIRE_original_counts_source_evaluator_and_ALL_cache n state.selfcore.tables cacheModels
  refine ⟨result.1,⟨⟨?_,models.1.2⟩,models.2⟩,result.2.2⟩
  exact valid_header_source_shared_FMM_ENTIRE_replace_models (validHeaderSourceGlobalEffectsView state) models.1.1 _ result.2.1

theorem valid_header_source_global_fmm_m3_ENTIRE_other_fields_frame {Other : Type}
    (n : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    let updated := (validHeaderSourceGlobalFMMM3Query n state).2
    updated.selfcore.effects=state.selfcore.effects ∧ updated.selfcore.alphabet=state.selfcore.alphabet ∧
      updated.electionMemo=state.electionMemo ∧ updated.everywhere=state.everywhere ∧
      updated.robinson=state.robinson ∧ updated.t2m=state.t2m := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


inductive ValidHeaderSourceGlobalFMMRequest where
  | caller (request : ValidHeaderSourceGlobalContextRequest)
  | m3 (n : Nat)

def ValidHeaderSourceGlobalFMMDomain : ValidHeaderSourceGlobalFMMRequest → Prop
  | .caller request => ValidHeaderSourceGlobalContextDomain request
  | .m3 _ => True

abbrev ValidHeaderSourceGlobalFMMValue := Sum ValidHeaderSourceGlobalContextValue StandaloneValidHeaderFMMMarkedTable

noncomputable def ValidHeaderSourceGlobalFMMStepModels {Other : Type} :
    ValidHeaderSourceGlobalFMMRequest → ValidHeaderSourceGlobalEffectsState Other →
      ValidHeaderSourceGlobalFMMValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .caller request,before,value,after => ∃ result,value=Sum.inl result ∧
      ValidHeaderSourceGlobalContextStepModels request before result after ∧ ValidHeaderSourceGlobalActualContextCalls request before
  | .m3 n,before,value,after => ∃ table,value=Sum.inr table ∧
      ValidHeaderSourceFMMMarkedEval (.query n) ([],standaloneValidHeaderFMMMarkedSharedProject before.selfcore.tables)
        (table,standaloneValidHeaderFMMMarkedSharedProject after.selfcore.tables) ∧
      ∀ key,(table.lookup key).getD 0=(MarkedDAGSourceSinkNumber n key.1 key.2.1 key.2.2.1 key.2.2.2 : Int)

def validHeaderSourceGlobalFMMCallerQuery {Other : Type} : ValidHeaderSourceGlobalFMMRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (ValidHeaderSourceGlobalFMMValue × ValidHeaderSourceGlobalEffectsState Other)
  | .caller request,state => (validHeaderSourceGlobalContextCallerQuery request state).map (fun result => (Sum.inl result.1,result.2))
  | .m3 n,state => let result := validHeaderSourceGlobalFMMM3Query n state
      some (Sum.inr result.1,result.2)

theorem valid_header_source_global_fmm_callers_ENTIRE_original_counts_evaluators_and_live_context {Other : Type}
    (request : ValidHeaderSourceGlobalFMMRequest) (domain : ValidHeaderSourceGlobalFMMDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ value updated, validHeaderSourceGlobalFMMCallerQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalFMMStepModels request state value updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  cases request with
  | caller request =>
      obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_global_context_callers_ENTIRE_original_counts_RAW_context_and_all_models request domain state models
      exact ⟨_,updated,by rw [validHeaderSourceGlobalFMMCallerQuery,run,Option.map_some],
        ⟨value,rfl,counted,valid_header_source_global_context_calls_ENTIRE_actual_execution request domain state⟩,valid⟩
  | m3 n =>
      have result := valid_header_source_global_fmm_m3_ENTIRE_original_counts_source_evaluator_and_live_context n state models
      exact ⟨_,_,rfl,⟨_,rfl,result.1,result.2.2⟩,result.2.1⟩

def validHeaderSourceGlobalFMMRequests {Other : Type} : List ValidHeaderSourceGlobalFMMRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (List ValidHeaderSourceGlobalFMMValue × ValidHeaderSourceGlobalEffectsState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalFMMCallerQuery request state).bind
      (fun first => (validHeaderSourceGlobalFMMRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

inductive ValidHeaderSourceGlobalFMMHistoryModels {Other : Type} : List ValidHeaderSourceGlobalFMMRequest →
    ValidHeaderSourceGlobalEffectsState Other → List ValidHeaderSourceGlobalFMMValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | nil (state : ValidHeaderSourceGlobalEffectsState Other) : ValidHeaderSourceGlobalFMMHistoryModels [] state [] state
  | cons {request : ValidHeaderSourceGlobalFMMRequest} {requests : List ValidHeaderSourceGlobalFMMRequest}
      {before middle after : ValidHeaderSourceGlobalEffectsState Other}
      {value : ValidHeaderSourceGlobalFMMValue} {values : List ValidHeaderSourceGlobalFMMValue}
      (executed : validHeaderSourceGlobalFMMCallerQuery request before=some (value,middle))
      (first : ValidHeaderSourceGlobalFMMStepModels request before value middle)
      (later : ValidHeaderSourceGlobalFMMHistoryModels requests middle values after) :
      ValidHeaderSourceGlobalFMMHistoryModels (request::requests) before (value::values) after

/-- Literal unfuelled M3 source/count/cache correspondence remains valid through
arbitrary public/context/raw-table/imported interleavings on this SAME runtime. -/
theorem valid_header_source_global_fmm_ENTIRE_ALL_mixed_original_counts_source_evaluators_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalFMMRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalFMMDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ values updated, validHeaderSourceGlobalFMMRequests requests state=some (values,updated) ∧
      ValidHeaderSourceGlobalFMMHistoryModels requests state values updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,.nil state,models⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ := valid_header_source_global_fmm_callers_ENTIRE_original_counts_evaluators_and_live_context request (domain request List.mem_cons_self) state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih (fun request member => domain request (List.mem_cons_of_mem _ member)) next valid
      refine ⟨first::later,updated,?_,.cons run counted total,lastModels⟩
      rw [validHeaderSourceGlobalFMMRequests,run,Option.bind_some,executed,Option.map_some]

theorem valid_header_source_global_fmm_ENTIRE_ALL_cold_mixed_original_counts_source_evaluators_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalFMMRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalFMMDomain request) :
    ∃ values updated, validHeaderSourceGlobalFMMRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceGlobalFMMHistoryModels requests validHeaderSourceGlobalEffectsInitial values updated ∧ ValidHeaderSourceGlobalClosedModels updated :=
  valid_header_source_global_fmm_ENTIRE_ALL_mixed_original_counts_source_evaluators_and_live_context requests domain _
    valid_header_source_global_closed_ENTIRE_cold_models


/-- All source integer subtractions and powers in an ACTUAL marked-remainder
call have the stated natural coordinates. The callee population/support is
derived from the real child query and source cache invariant, not supplied. -/
theorem valid_header_source_fmm_marked_ENTIRE_actual_remainder_integer_operands
    (fuel n k i : Nat) (enough : n≤fuel) (positive : 0<k) (smaller : k<n) (index : i≤k)
    (current : ValidHeaderSourceFMMMarkedWorking) (models : StandaloneValidHeaderFMMMarkedCacheModels current.2) :
    let isolated := validHeaderSourceFMMMarkedIsolated n k i current
    let child := standaloneValidHeaderFMMMarkedMemoQuery fuel (n-k) isolated.2
    ∀ entry∈child.1,
      let key := entry.1
      let mcov := key.1-(if key.2.2.1=0 then 1 else 0)
      let free := n-k-key.1-(if key.2.2.1=0 then 0 else 1)
      (k:Int)-(i:Int)=((k-i:Nat):Int) ∧
      (key.1:Int)-(if key.2.2.1=0 then 1 else 0)=(mcov:Int) ∧
      (n-k:Int)-(key.1:Int)-(if key.2.2.1=0 then 0 else 1)=(free:Int) ∧
      ∀ dh∈(List.range (k-i+1-(if key.2.2.1=0 then 1 else 0))).map
        (fun offset => (if key.2.2.1=0 then 1 else 0)+offset), ∀ ro∈List.range (dh+1),
        ro≤dh ∧ dh≤k-i ∧ (k-i:Int)-(ro:Int)=((k-i-ro:Nat):Int) ∧
          standaloneValidHeaderFMMMarkedShoot (k-i) mcov free dh ro=(MarkedShootingNumber (k-i) mcov free dh ro : Int) := by
  have isolatedModels : StandaloneValidHeaderFMMMarkedCacheModels (validHeaderSourceFMMMarkedIsolated n k i current).2 := by
    by_cases active : 1≤i
    · simpa only [validHeaderSourceFMMMarkedIsolated,ite_eq_left active] using
        (standalone_valid_header_fmm_marked_dag_query_models (n-k) current.2 models).2.2
    · simpa only [validHeaderSourceFMMMarkedIsolated,ite_eq_right active] using models
  have childModels := standalone_valid_header_fmm_marked_memo_query_models fuel (n-k) (by omega)
    (validHeaderSourceFMMMarkedIsolated n k i current).2 isolatedModels
  dsimp only
  intro entry member
  have coordinates := standalone_valid_header_fmm_marked_remainder_coordinates (n-k) entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2
    (childModels.2.1.2 entry member)
  refine ⟨by omega,coordinates.2.1,?_,?_⟩
  · have childSize : (n:Int)-(k:Int)=((n-k:Nat):Int) := by omega
    rw [childSize]
    exact coordinates.2.2
  · intro dh hit ro only
    have bounded := standalone_valid_header_fmm_marked_literal_loop_bounds (k-i) entry.1.2.2.1 dh ro hit only
    refine ⟨bounded.1,bounded.2.1,?_,standalone_valid_header_fmm_marked_shoot_literal_count _ _ _ _ _⟩
    have shooters : (k:Int)-(i:Int)=((k-i:Nat):Int) := by omega
    rw [shooters]
    exact bounded.2.2

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Literal _fmm_ssd: own memo before singleton and imported DAG work, actual
ordered item/degree rows, then the final s namespace write. Fresh source
execution has positive size; n=0 would call a signed negative Python key. -/
inductive ValidHeaderSourceFMMSSDEval : Nat → StandaloneValidHeaderFMMSSDState →
    StandaloneEverywhereDAGTable → StandaloneValidHeaderFMMSSDState → Prop
  | hit (n : Nat) (state : StandaloneValidHeaderFMMSSDState) (table : StandaloneEverywhereDAGTable)
      (found : state.ssd.lookup n=some table) : ValidHeaderSourceFMMSSDEval n state table state
  | one (state : StandaloneValidHeaderFMMSSDState) (missing : state.ssd.lookup 1=none) :
      ValidHeaderSourceFMMSSDEval 1 state [((0,1),1)] (standaloneValidHeaderFMMSSDStore 1 [((0,1),1)] state)
  | fresh (n : Nat) (positive : 0<n) (different : n≠1) (state : StandaloneValidHeaderFMMSSDState) (missing : state.ssd.lookup n=none) :
      ValidHeaderSourceFMMSSDEval n state
        (standaloneValidHeaderFMMSSDRows n (standaloneEverywhereDAGSourceQuery (n-1) state.dag).1 [])
        (standaloneValidHeaderFMMSSDStore n (standaloneValidHeaderFMMSSDRows n (standaloneEverywhereDAGSourceQuery (n-1) state.dag).1 [])
          ⟨(standaloneEverywhereDAGSourceQuery (n-1) state.dag).2,state.ssd⟩)

theorem valid_header_source_fmm_ssd_ENTIRE_source_evaluator_iff (n : Nat) (positive : 0<n)
    (state : StandaloneValidHeaderFMMSSDState) (table : StandaloneEverywhereDAGTable) (updated : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMSSDQuery n state=(table,updated) ↔ ValidHeaderSourceFMMSSDEval n state table updated := by
  constructor
  · intro executed
    cases found : state.ssd.lookup n with
    | some cached =>
        simp only [standaloneValidHeaderFMMSSDQuery,found] at executed
        cases executed
        exact .hit _ _ _ found
    | none =>
        by_cases one : n=1
        · subst n
          simp only [standaloneValidHeaderFMMSSDQuery,found,standaloneValidHeaderFMMSSDFresh,ite_true] at executed
          cases executed
          exact .one state found
        · simp only [standaloneValidHeaderFMMSSDQuery,found,standaloneValidHeaderFMMSSDFresh,ite_eq_right one] at executed
          cases executed
          exact .fresh n positive one state found
  · intro execution
    cases execution with
    | hit n state table found => simp only [standaloneValidHeaderFMMSSDQuery,found]
    | one state missing => simp only [standaloneValidHeaderFMMSSDQuery,missing,standaloneValidHeaderFMMSSDFresh,ite_true]
    | fresh n positive different state missing => simp only [standaloneValidHeaderFMMSSDQuery,missing,standaloneValidHeaderFMMSSDFresh,ite_eq_right different]

def validHeaderSourceFMMSSDSharedQuery {Other : Type} (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMSMSharedCache Other :=
  let result := standaloneValidHeaderFMMSSDQuery n (standaloneValidHeaderFMMSharedProject cache)
  (result.1,standaloneValidHeaderFMMCacheAssemble (result.2.dag.map (fun entry => (entry.1.2,entry.2)))
    result.2.ssd (standaloneValidHeaderFMMCacheForeign cache))

theorem valid_header_source_fmm_ssd_shared_ENTIRE_foreign_lookup {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat) (notD : key.1≠"d") (notS : key.1≠"s") :
    (validHeaderSourceFMMSSDSharedQuery n cache).2.lookup key=cache.lookup key := by
  rcases key with ⟨tag,m⟩
  unfold validHeaderSourceFMMSSDSharedQuery
  dsimp only
  rw [standaloneValidHeaderFMMCacheAssemble,List.lookup_append,List.lookup_append,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD,ite_eq_right notS,
    ite_eq_right (show ¬(tag="d" ∨ tag="s") from fun h => h.elim notD notS),Option.none_or]

theorem valid_header_source_fmm_ssd_shared_ENTIRE_all_namespace_models {Other : Type} (n : Nat) (positive : 0<n)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels (validHeaderSourceFMMSSDSharedQuery n cache).2 := by
  have result := standalone_valid_header_fmm_ssd_query_models n positive (standaloneValidHeaderFMMSharedProject cache) models.1.1.1
  refine ⟨standalone_valid_header_fmm_SSD_assemble_joint_models _ result.2.2 cache models.1,?_⟩
  intro m payload hit
  rw [valid_header_source_fmm_ssd_shared_ENTIRE_foreign_lookup n cache ("sm3",m) (by change "sm3"≠"d";decide) (by change "sm3"≠"s";decide)] at hit
  exact models.2 m payload hit

theorem valid_header_source_fmm_ssd_shared_ENTIRE_original_counts_source_evaluator_and_all_cache {Other : Type}
    (n : Nat) (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let result := validHeaderSourceFMMSSDSharedQuery n cache
    ValidHeaderSourceFMMSSDEval n (standaloneValidHeaderFMMSharedProject cache) result.1 (standaloneValidHeaderFMMSharedProject result.2) ∧
      StandaloneValidHeaderFMMSMCacheModels result.2 ∧
      ∀ d l,(result.1.lookup (d,l)).getD 0=(SingleSourceSinkNumber n d l : Int) := by
  have native := standalone_valid_header_fmm_ssd_query_models n positive (standaloneValidHeaderFMMSharedProject cache) models.1.1.1
  have recovered := standalone_valid_header_fmm_shared_project_assembled
    (standaloneValidHeaderFMMSSDQuery n (standaloneValidHeaderFMMSharedProject cache)).2 native.2.2 cache
  refine ⟨?_,valid_header_source_fmm_ssd_shared_ENTIRE_all_namespace_models n positive cache models,?_⟩
  · change ValidHeaderSourceFMMSSDEval n (standaloneValidHeaderFMMSharedProject cache)
      (standaloneValidHeaderFMMSSDQuery n (standaloneValidHeaderFMMSharedProject cache)).1
      (standaloneValidHeaderFMMSharedProject (validHeaderSourceFMMSSDSharedQuery n cache).2)
    unfold validHeaderSourceFMMSSDSharedQuery
    rw [recovered]
    exact (valid_header_source_fmm_ssd_ENTIRE_source_evaluator_iff n positive _ _ _).mp rfl
  · intro d l
    exact (standalone_valid_header_fmm_ssd_query_dictionary_native n positive _ models.1.1.1 d l).trans
      (single_source_sink_table_exact n d l)

/-- Literal _fmm_ssmsk3: own sm3 memo precedes the actual four-coordinate M3
callee, both degree branches and the source-hit/only-return flags, then store.
A fresh positive size is required by the actual signed child call. -/
inductive ValidHeaderSourceFMMSM3Eval {Other : Type} : Nat → StandaloneValidHeaderFMMSMSharedCache Other →
    StandaloneValidHeaderFMMSingleSourceMarkedTable → StandaloneValidHeaderFMMSMSharedCache Other → Prop
  | hit (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
      (found : cache.lookup ("sm3",n)=some (Sum.inr (Sum.inr (Sum.inl table)))) : ValidHeaderSourceFMMSM3Eval n cache table cache
  | miss (n : Nat) (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (missing : cache.lookup ("sm3",n)=none)
      (child : ValidHeaderSourceFMMMarkedEval (.query (n-1)) ([],standaloneValidHeaderFMMMarkedSharedProject cache)
        ((standaloneValidHeaderFMMSharedM3Query (n-1) cache).1,
          standaloneValidHeaderFMMMarkedSharedProject (standaloneValidHeaderFMMSharedM3Query (n-1) cache).2)) :
      ValidHeaderSourceFMMSM3Eval n cache (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1
        (standaloneValidHeaderFMMSMStore n (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1
          (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).2)

theorem valid_header_source_fmm_sm3_ENTIRE_source_evaluator_iff {Other : Type} (n : Nat) (positive : 0<n)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (updated : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMSMQuery n cache=(table,updated) ↔ ValidHeaderSourceFMMSM3Eval n cache table updated := by
  constructor
  · intro executed
    cases found : cache.lookup ("sm3",n) with
    | none =>
        simp only [standaloneValidHeaderFMMSMQuery,found] at executed
        cases executed
        exact .miss n positive cache found (valid_header_source_fmm_m3_ENTIRE_original_counts_source_evaluator_and_ALL_cache (n-1) cache models).1
    | some payload =>
        obtain ⟨stored,same,_⟩ := models.2 n payload found
        cases same
        simp only [standaloneValidHeaderFMMSMQuery,found] at executed
        cases executed
        exact .hit _ _ _ found
  · intro execution
    cases execution <;> simp_all only [standaloneValidHeaderFMMSMQuery]

theorem valid_header_source_fmm_ENTIRE_literal_dictionary_lookup {K : Type} [DecidableEq K] [BEq K] [LawfulBEq K]
    (table : FiniteWeightedTable K) (key : K) : (table.lookup key).getD 0=standaloneCfgDictionaryRead table key := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨other,value⟩
      by_cases same : key=other
      · subst other
        simp only [List.lookup_cons,beq_self_eq_true,Option.getD_some,standaloneCfgDictionaryRead,ite_true]
      · simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr same,standaloneCfgDictionaryRead,
          ite_eq_right (Ne.symm same),ih]

theorem valid_header_source_fmm_sm3_ENTIRE_original_counts_source_evaluator_and_all_cache {Other : Type}
    (n : Nat) (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let result := standaloneValidHeaderFMMSMQuery n cache
    ValidHeaderSourceFMMSM3Eval n cache result.1 result.2 ∧ StandaloneValidHeaderFMMSMCacheModels result.2 ∧
      ∀ d l e o hit only,(result.1.lookup (d,l,e,hit,o,only)).getD 0=(MarkedSingleSourceNumber n d l e hit o only : Int) := by
  have native := standalone_valid_header_fmm_sm3_memo_query_models n positive cache models
  refine ⟨(valid_header_source_fmm_sm3_ENTIRE_source_evaluator_iff n positive cache models _ _).mp rfl,native.2,?_⟩
  intro d l e o hit only
  rw [valid_header_source_fmm_ENTIRE_literal_dictionary_lookup]
  exact native.1.2.2 d l e o hit only


theorem valid_header_source_fmm_ssd_ENTIRE_actual_emitted_parent_key (n : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    (standaloneValidHeaderFMMSSDQuery n state).2.ssd.lookup n=some (standaloneValidHeaderFMMSSDQuery n state).1 := by
  cases found : state.ssd.lookup n with
  | some table => simp only [standaloneValidHeaderFMMSSDQuery,found]
  | none => simp [standaloneValidHeaderFMMSSDQuery,found,standaloneValidHeaderFMMSSDStore]

theorem valid_header_source_fmm_ssd_shared_ENTIRE_actual_emitted_key {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (validHeaderSourceFMMSSDSharedQuery n cache).2.lookup ("s",n)=some (Sum.inl (validHeaderSourceFMMSSDSharedQuery n cache).1) := by
  unfold validHeaderSourceFMMSSDSharedQuery
  dsimp only
  rw [standaloneValidHeaderFMMCacheAssemble,List.lookup_append,List.lookup_append,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_encode_lookup]
  simp only [show ¬("s"="d") by decide,ite_false,ite_true,Option.none_or,
    valid_header_source_fmm_ssd_ENTIRE_actual_emitted_parent_key,Option.map_some,Option.some_or]

theorem valid_header_source_fmm_ssd_shared_ENTIRE_actual_hit_and_ALL_lookup_unchanged {Other : Type}
    (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache)
    (table : StandaloneEverywhereDAGTable) (found : cache.lookup ("s",n)=some (Sum.inl table)) :
    (validHeaderSourceFMMSSDSharedQuery n cache).1=table ∧
      ∀ key,(validHeaderSourceFMMSSDSharedQuery n cache).2.lookup key=cache.lookup key := by
  have views := standalone_valid_header_fmm_cache_view_lookup "s" cache models.1.1.2.2 n
  obtain ⟨selected,hit,same⟩ := Option.map_eq_some_iff.mp (views.trans found)
  have equal : selected=table := by simpa only [Sum.inl.injEq] using same
  subst selected
  have executed : standaloneValidHeaderFMMSSDQuery n (standaloneValidHeaderFMMSharedProject cache)=
      (table,standaloneValidHeaderFMMSharedProject cache) := by
    simp only [standaloneValidHeaderFMMSSDQuery,standaloneValidHeaderFMMSharedProject,hit]
  unfold validHeaderSourceFMMSSDSharedQuery
  dsimp only
  rw [executed]
  refine ⟨rfl,?_⟩
  intro key
  have pairmap : (standaloneValidHeaderFMMSharedProject cache).dag.map (fun entry => (entry.1.2,entry.2))=
      standaloneValidHeaderFMMCacheView "d" cache := by
    simp only [standaloneValidHeaderFMMSharedProject,List.map_map,Function.comp_def]
    rw [show (fun x : Nat × StandaloneEverywhereDAGTable => (x.1,x.2))=id from by funext x;cases x;rfl,List.map_id]
  dsimp only
  rw [pairmap]
  exact standalone_valid_header_fmm_shared_dictionary_recovery cache models.1.1.2.1 models.1.1.2.2 key

theorem valid_header_source_fmm_ssd_shared_ENTIRE_actual_repeat_hit {Other : Type} (n : Nat) (positive : 0<n)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let first := validHeaderSourceFMMSSDSharedQuery n cache
    let second := validHeaderSourceFMMSSDSharedQuery n first.2
    second.1=first.1 ∧ ∀ key,second.2.lookup key=first.2.lookup key :=
  valid_header_source_fmm_ssd_shared_ENTIRE_actual_hit_and_ALL_lookup_unchanged n _
    (valid_header_source_fmm_ssd_shared_ENTIRE_all_namespace_models n positive cache models) _
    (valid_header_source_fmm_ssd_shared_ENTIRE_actual_emitted_key n cache)

theorem valid_header_source_fmm_sm3_ENTIRE_actual_repeat_hit {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let first := standaloneValidHeaderFMMSMQuery n cache
    standaloneValidHeaderFMMSMQuery n first.2=first :=
  standalone_valid_header_fmm_sm3_memo_hit_before_body n _ _
    (standalone_valid_header_fmm_sm3_memo_written_cell n cache models)

/-- Actual SSD child support and degree word justify every signed subtraction. -/
theorem valid_header_source_fmm_ssd_ENTIRE_actual_child_integer_operands
    (n : Nat) (positive : 0<n) (state : StandaloneValidHeaderFMMSSDState)
    (models : StandaloneValidHeaderFMMSSDCacheModels state) :
    let child := standaloneEverywhereDAGSourceQuery (n-1) state.dag
    ∀ entry∈child.1, (n:Int)-1=((n-1:Nat):Int) ∧
      (n:Int)-1-(entry.1.1:Int)=((n-1-entry.1.1:Nat):Int) ∧
      ∀ d∈(List.range (n-entry.1.1)).map (fun i => entry.1.1+i),
        entry.1.1≤d ∧ d<n ∧ (d:Int)-(entry.1.1:Int)=((d-entry.1.1:Nat):Int) := by
  have child := standalone_everywhere_dag_query_stored (n-1+1) (n-1) (by omega) state.dag models.1.1
  dsimp only
  intro entry member
  have bounds := child.1.2 entry member
  refine ⟨by omega,by omega,?_⟩
  intro d inside
  obtain ⟨offset,hit,same⟩ := List.mem_map.mp inside
  have range := List.mem_range.mp hit
  cases same
  exact ⟨by omega,by omega,by omega⟩

/-- Actual M3 child support discharges both branches' signed binomial operands. -/
theorem valid_header_source_fmm_sm3_ENTIRE_actual_child_integer_operands {Other : Type}
    (n : Nat) (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let child := standaloneValidHeaderFMMSharedM3Query (n-1) cache
    ∀ entry∈child.1,
      0<entry.1.1 ∧ entry.1.1≤n-1 ∧ (n:Int)-1=((n-1:Nat):Int) ∧
      (if entry.1.2.2.1=0 then
        (n:Int)-1-(entry.1.1:Int)=((n-1-entry.1.1:Nat):Int) ∧
        ∀ d∈(List.range (n-entry.1.1)).map (fun i => entry.1.1+i),
          entry.1.1≤d ∧ d<n ∧ (d:Int)-(entry.1.1:Int)=((d-entry.1.1:Nat):Int)
       else (n:Int)-2-(entry.1.1:Int)=((n-2-entry.1.1:Nat):Int) ∧
        ∀ sourceHit∈[false,true],∀ d∈(List.range (n-(entry.1.1+bitValue sourceHit))).map (fun i => entry.1.1+bitValue sourceHit+i),
          entry.1.1+bitValue sourceHit≤d ∧ d<n ∧
          (d:Int)-(entry.1.1:Int)-(bitValue sourceHit:Int)=((d-entry.1.1-bitValue sourceHit:Nat):Int)) := by
  have child := standalone_valid_header_fmm_marked_source_query_models (n-1) (standaloneValidHeaderFMMMarkedSharedProject cache) models.1.2.1
  dsimp only
  intro entry member
  have counted := child.2.1.2 entry member
  have bounds := standalone_valid_header_fmm_marked_native_source_bounds (n-1) entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2 counted
  refine ⟨bounds.1,bounds.2.1,by omega,?_⟩
  by_cases source : entry.1.2.2.1=0
  · rw [ite_eq_left source]
    refine ⟨by omega,?_⟩
    intro d inside
    obtain ⟨offset,hit,same⟩ := List.mem_map.mp inside
    have range := List.mem_range.mp hit
    cases same
    exact ⟨by omega,by omega,by omega⟩
  · rw [ite_eq_right source]
    have strict := bounds.2.2 (show 0<entry.1.2.2.1 by omega)
    refine ⟨by omega,?_⟩
    intro sourceHit _ d inside
    obtain ⟨offset,hit,same⟩ := List.mem_map.mp inside
    have range := List.mem_range.mp hit
    cases same
    exact ⟨by omega,by omega,by omega⟩

def validHeaderSourceGlobalFMMSSDQuery {Other : Type} (n : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    StandaloneEverywhereDAGTable × ValidHeaderSourceGlobalEffectsState Other :=
  let result := validHeaderSourceFMMSSDSharedQuery n state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

def validHeaderSourceGlobalFMMSM3Query {Other : Type} (n : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable × ValidHeaderSourceGlobalEffectsState Other :=
  let result := standaloneValidHeaderFMMSMQuery n state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

theorem valid_header_source_global_fmm_ssd_ENTIRE_original_counts_source_evaluator_and_live_context {Other : Type}
    (n : Nat) (positive : 0<n) (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    let result := validHeaderSourceGlobalFMMSSDQuery n state
    ValidHeaderSourceFMMSSDEval n (standaloneValidHeaderFMMSharedProject state.selfcore.tables) result.1
        (standaloneValidHeaderFMMSharedProject result.2.selfcore.tables) ∧
      ValidHeaderSourceGlobalClosedModels result.2 ∧
      ∀ d l,(result.1.lookup (d,l)).getD 0=(SingleSourceSinkNumber n d l : Int) := by
  have result := valid_header_source_fmm_ssd_shared_ENTIRE_original_counts_source_evaluator_and_all_cache n positive state.selfcore.tables models.1.1.1.2.2.2.2.1.2.1
  refine ⟨result.1,⟨⟨?_,models.1.2⟩,models.2⟩,result.2.2⟩
  exact valid_header_source_shared_FMM_ENTIRE_replace_models (validHeaderSourceGlobalEffectsView state) models.1.1 _ result.2.1

theorem valid_header_source_global_fmm_sm3_ENTIRE_original_counts_source_evaluator_and_live_context {Other : Type}
    (n : Nat) (positive : 0<n) (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    let result := validHeaderSourceGlobalFMMSM3Query n state
    ValidHeaderSourceFMMSM3Eval n state.selfcore.tables result.1 result.2.selfcore.tables ∧
      ValidHeaderSourceGlobalClosedModels result.2 ∧
      ∀ d l e o hit only,(result.1.lookup (d,l,e,hit,o,only)).getD 0=(MarkedSingleSourceNumber n d l e hit o only : Int) := by
  have result := valid_header_source_fmm_sm3_ENTIRE_original_counts_source_evaluator_and_all_cache n positive state.selfcore.tables models.1.1.1.2.2.2.2.1.2.1
  refine ⟨result.1,⟨⟨?_,models.1.2⟩,models.2⟩,result.2.2⟩
  exact valid_header_source_shared_FMM_ENTIRE_replace_models (validHeaderSourceGlobalEffectsView state) models.1.1 _ result.2.1

theorem valid_header_source_global_fmm_ssd_sm3_ENTIRE_other_fields_frame {Other : Type}
    (n : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    ∀ updated∈[(validHeaderSourceGlobalFMMSSDQuery n state).2,(validHeaderSourceGlobalFMMSM3Query n state).2],
      updated.selfcore.effects=state.selfcore.effects ∧ updated.selfcore.alphabet=state.selfcore.alphabet ∧
      updated.electionMemo=state.electionMemo ∧ updated.everywhere=state.everywhere ∧
      updated.robinson=state.robinson ∧ updated.t2m=state.t2m := by
  intro updated member
  rcases List.mem_cons.mp member with same | member
  · subst updated;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have same := List.mem_singleton.mp member
    subst updated;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive ValidHeaderSourceGlobalFMMPositiveRequest where
  | caller (request : ValidHeaderSourceGlobalFMMRequest)
  | ssd (n : Nat)
  | sm3 (n : Nat)

def ValidHeaderSourceGlobalFMMPositiveDomain : ValidHeaderSourceGlobalFMMPositiveRequest → Prop
  | .caller request => ValidHeaderSourceGlobalFMMDomain request
  | .ssd n | .sm3 n => 0<n

abbrev ValidHeaderSourceGlobalFMMPositiveValue := Sum ValidHeaderSourceGlobalFMMValue
  (Sum StandaloneEverywhereDAGTable StandaloneValidHeaderFMMSingleSourceMarkedTable)

noncomputable def ValidHeaderSourceGlobalFMMPositiveStepModels {Other : Type} :
    ValidHeaderSourceGlobalFMMPositiveRequest → ValidHeaderSourceGlobalEffectsState Other →
      ValidHeaderSourceGlobalFMMPositiveValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .caller request,before,value,after => ∃ result,value=Sum.inl result ∧ ValidHeaderSourceGlobalFMMStepModels request before result after
  | .ssd n,before,value,after => ∃ table,value=Sum.inr (Sum.inl table) ∧
      ValidHeaderSourceFMMSSDEval n (standaloneValidHeaderFMMSharedProject before.selfcore.tables) table
        (standaloneValidHeaderFMMSharedProject after.selfcore.tables) ∧
      ∀ d l,(table.lookup (d,l)).getD 0=(SingleSourceSinkNumber n d l : Int)
  | .sm3 n,before,value,after => ∃ table,value=Sum.inr (Sum.inr table) ∧
      ValidHeaderSourceFMMSM3Eval n before.selfcore.tables table after.selfcore.tables ∧
      ∀ d l e o hit only,(table.lookup (d,l,e,hit,o,only)).getD 0=(MarkedSingleSourceNumber n d l e hit o only : Int)

def validHeaderSourceGlobalFMMPositiveCallerQuery {Other : Type} : ValidHeaderSourceGlobalFMMPositiveRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (ValidHeaderSourceGlobalFMMPositiveValue × ValidHeaderSourceGlobalEffectsState Other)
  | .caller request,state => (validHeaderSourceGlobalFMMCallerQuery request state).map (fun result => (Sum.inl result.1,result.2))
  | .ssd n,state => let result := validHeaderSourceGlobalFMMSSDQuery n state
      some (Sum.inr (Sum.inl result.1),result.2)
  | .sm3 n,state => let result := validHeaderSourceGlobalFMMSM3Query n state
      some (Sum.inr (Sum.inr result.1),result.2)

theorem valid_header_source_global_fmm_positive_callers_ENTIRE_original_counts_evaluators_and_live_context {Other : Type}
    (request : ValidHeaderSourceGlobalFMMPositiveRequest) (domain : ValidHeaderSourceGlobalFMMPositiveDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ value updated, validHeaderSourceGlobalFMMPositiveCallerQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalFMMPositiveStepModels request state value updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  cases request with
  | caller request =>
      obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_global_fmm_callers_ENTIRE_original_counts_evaluators_and_live_context request domain state models
      exact ⟨_,updated,by rw [validHeaderSourceGlobalFMMPositiveCallerQuery,run,Option.map_some],⟨value,rfl,counted⟩,valid⟩
  | ssd n =>
      have result := valid_header_source_global_fmm_ssd_ENTIRE_original_counts_source_evaluator_and_live_context n domain state models
      exact ⟨_,_,rfl,⟨_,rfl,result.1,result.2.2⟩,result.2.1⟩
  | sm3 n =>
      have result := valid_header_source_global_fmm_sm3_ENTIRE_original_counts_source_evaluator_and_live_context n domain state models
      exact ⟨_,_,rfl,⟨_,rfl,result.1,result.2.2⟩,result.2.1⟩

def validHeaderSourceGlobalFMMPositiveRequests {Other : Type} : List ValidHeaderSourceGlobalFMMPositiveRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (List ValidHeaderSourceGlobalFMMPositiveValue × ValidHeaderSourceGlobalEffectsState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalFMMPositiveCallerQuery request state).bind
      (fun first => (validHeaderSourceGlobalFMMPositiveRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

inductive ValidHeaderSourceGlobalFMMPositiveHistoryModels {Other : Type} : List ValidHeaderSourceGlobalFMMPositiveRequest →
    ValidHeaderSourceGlobalEffectsState Other → List ValidHeaderSourceGlobalFMMPositiveValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | nil (state : ValidHeaderSourceGlobalEffectsState Other) : ValidHeaderSourceGlobalFMMPositiveHistoryModels [] state [] state
  | cons {request : ValidHeaderSourceGlobalFMMPositiveRequest} {requests : List ValidHeaderSourceGlobalFMMPositiveRequest}
      {before middle after : ValidHeaderSourceGlobalEffectsState Other}
      {value : ValidHeaderSourceGlobalFMMPositiveValue} {values : List ValidHeaderSourceGlobalFMMPositiveValue}
      (executed : validHeaderSourceGlobalFMMPositiveCallerQuery request before=some (value,middle))
      (first : ValidHeaderSourceGlobalFMMPositiveStepModels request before value middle)
      (later : ValidHeaderSourceGlobalFMMPositiveHistoryModels requests middle values after) :
      ValidHeaderSourceGlobalFMMPositiveHistoryModels (request::requests) before (value::values) after

theorem valid_header_source_global_fmm_positive_ENTIRE_ALL_mixed_original_counts_source_evaluators_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalFMMPositiveRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalFMMPositiveDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ values updated, validHeaderSourceGlobalFMMPositiveRequests requests state=some (values,updated) ∧
      ValidHeaderSourceGlobalFMMPositiveHistoryModels requests state values updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,.nil state,models⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ := valid_header_source_global_fmm_positive_callers_ENTIRE_original_counts_evaluators_and_live_context request (domain request List.mem_cons_self) state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih (fun request member => domain request (List.mem_cons_of_mem _ member)) next valid
      refine ⟨first::later,updated,?_,.cons run counted total,lastModels⟩
      rw [validHeaderSourceGlobalFMMPositiveRequests,run,Option.bind_some,executed,Option.map_some]

theorem valid_header_source_global_fmm_positive_ENTIRE_ALL_cold_mixed_original_counts_source_evaluators_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalFMMPositiveRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalFMMPositiveDomain request) :
    ∃ values updated, validHeaderSourceGlobalFMMPositiveRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceGlobalFMMPositiveHistoryModels requests validHeaderSourceGlobalEffectsInitial values updated ∧ ValidHeaderSourceGlobalClosedModels updated :=
  valid_header_source_global_fmm_positive_ENTIRE_ALL_mixed_original_counts_source_evaluators_and_live_context requests domain _
    valid_header_source_global_closed_ENTIRE_cold_models


/-- Every actual shell/first/last-cone caller uses 1+kappa. Its positive
helper domain is derived here, without an additional caller premise. -/
theorem valid_header_source_fmm_ssd_sm3_ENTIRE_actual_cone_size_source_calls {Other : Type}
    (kappa : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    let ssd := validHeaderSourceGlobalFMMSSDQuery (1+kappa) state
    let sm3 := validHeaderSourceGlobalFMMSM3Query (1+kappa) ssd.2
    ValidHeaderSourceFMMSSDEval (1+kappa) (standaloneValidHeaderFMMSharedProject state.selfcore.tables) ssd.1
        (standaloneValidHeaderFMMSharedProject ssd.2.selfcore.tables) ∧
      (∀ d l,(ssd.1.lookup (d,l)).getD 0=(SingleSourceSinkNumber (1+kappa) d l : Int)) ∧
      ValidHeaderSourceFMMSM3Eval (1+kappa) ssd.2.selfcore.tables sm3.1 sm3.2.selfcore.tables ∧
      (∀ d l e o hit only,(sm3.1.lookup (d,l,e,hit,o,only)).getD 0=(MarkedSingleSourceNumber (1+kappa) d l e hit o only : Int)) ∧
      ValidHeaderSourceGlobalClosedModels sm3.2 := by
  have ssd := valid_header_source_global_fmm_ssd_ENTIRE_original_counts_source_evaluator_and_live_context (1+kappa) (by omega) state models
  have sm3 := valid_header_source_global_fmm_sm3_ENTIRE_original_counts_source_evaluator_and_live_context (1+kappa) (by omega)
    (validHeaderSourceGlobalFMMSSDQuery (1+kappa) state).2 ssd.2.1
  exact ⟨ssd.1,ssd.2.2,sm3.1,sm3.2.2,sm3.2.1⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Literal signed portal subtraction, including pool zero. -/
theorem valid_header_source_fmm_ENTIRE_portal_integer_subtraction (pool bit : Nat) (bounded : bit≤1) :
    (((1:Nat)<<<pool : Int)-(bit:Int))=((((1:Nat)<<<pool)-bit:Nat):Int) := by
  have positive : 0<(1:Nat)<<<pool := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_pos (by decide)
  omega

def validHeaderSourceFMMYRows (gamma pool : Nat) (child : StandaloneEverywhereDAGTable) : Int :=
  (child.map (fun entry => entry.2*((1:Nat)<<<(gamma-entry.1.2):Int)*
    ((((1:Nat)<<<pool:Int)-1)^entry.1.1)*((1:Nat)<<<(pool*(gamma-entry.1.1)):Int))).sum

theorem valid_header_source_fmm_y_ENTIRE_literal_integer_rows (gamma pool : Nat) (child : StandaloneEverywhereDAGTable) :
    validHeaderSourceFMMYRows gamma pool child=
      (child.map (fun entry => entry.2*((1:Nat)<<<(gamma-entry.1.2):Int)*
        ((((1:Nat)<<<pool)-1)^entry.1.1:Nat)*((1:Nat)<<<(pool*(gamma-entry.1.1)):Int))).sum := by
  unfold validHeaderSourceFMMYRows
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  have portal := valid_header_source_fmm_ENTIRE_portal_integer_subtraction pool 1 (Nat.le_refl 1)
  simp only [Int.natCast_one] at portal
  rw [portal,Int.natCast_pow]

inductive ValidHeaderSourceFMMConeEval : Nat → StandaloneValidHeaderFMMSSDState →
    Int × StandaloneValidHeaderFMMSSDState → Prop
  | run (m : Nat) (positive : 0<m) (before : StandaloneValidHeaderFMMSSDState)
      (table : StandaloneEverywhereDAGTable) (after : StandaloneValidHeaderFMMSSDState)
      (child : ValidHeaderSourceFMMSSDEval m before table after) :
      ValidHeaderSourceFMMConeEval m before
        ((table.map (fun entry => entry.2*((1:Nat)<<<(m-entry.1.2):Int))).sum,after)

theorem valid_header_source_fmm_cone_ENTIRE_source_evaluator_iff (m : Nat) (positive : 0<m)
    (state : StandaloneValidHeaderFMMSSDState) (result : Int × StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMConeQuery m state=result ↔ ValidHeaderSourceFMMConeEval m state result := by
  constructor
  · intro same
    rw [←same]
    exact .run m positive state _ _ ((valid_header_source_fmm_ssd_ENTIRE_source_evaluator_iff m positive _ _ _).mp rfl)
  · intro execution
    cases execution with
    | run positive before table after child =>
      have ran := (valid_header_source_fmm_ssd_ENTIRE_source_evaluator_iff m positive _ table after).mpr child
      rw [standaloneValidHeaderFMMConeQuery,ran]

inductive ValidHeaderSourceFMMYEval : Nat → Nat → StandaloneValidHeaderFMMSSDState →
    Int × StandaloneValidHeaderFMMSSDState → Prop
  | empty (pool : Nat) (state : StandaloneValidHeaderFMMSSDState) : ValidHeaderSourceFMMYEval 0 pool state (1,state)
  | nonempty (gamma pool : Nat) (nonzero : gamma≠0) (state : StandaloneValidHeaderFMMSSDState) :
      ValidHeaderSourceFMMYEval gamma pool state
        (validHeaderSourceFMMYRows gamma pool (standaloneEverywhereDAGSourceQuery gamma state.dag).1,
          ⟨(standaloneEverywhereDAGSourceQuery gamma state.dag).2,state.ssd⟩)

theorem valid_header_source_fmm_y_ENTIRE_source_evaluator_iff (gamma pool : Nat)
    (state : StandaloneValidHeaderFMMSSDState) (result : Int × StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMYQuery gamma pool state=result ↔ ValidHeaderSourceFMMYEval gamma pool state result := by
  constructor
  · intro same
    rw [←same]
    by_cases empty : gamma=0
    · subst gamma
      exact .empty pool state
    · rw [standaloneValidHeaderFMMYQuery,ite_eq_right empty]
      dsimp only
      rw [←valid_header_source_fmm_y_ENTIRE_literal_integer_rows]
      exact .nonempty gamma pool empty state
  · intro execution
    cases execution with
    | empty pool state => rfl
    | nonempty gamma pool nonzero state =>
      rw [standaloneValidHeaderFMMYQuery,ite_eq_right nonzero,valid_header_source_fmm_y_ENTIRE_literal_integer_rows]

/-- Actual source arithmetic uses integers; no clamp enters the shell product. -/
def validHeaderSourceFMMShellFactor (c : Nat) (delta : Int) (skipcone0 : Bool)
    (sufg : Nat) (cell : (Nat × Nat) × Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Int × StandaloneValidHeaderFMMSSDState :=
  let p := (c:Int)+(sufg:Int)+delta
  if p<0 then (0,state) else
    let cone := if skipcone0=true ∧ cell.2=0 then (1,state) else standaloneValidHeaderFMMConeQuery (1+cell.1.1) state
    let y := standaloneValidHeaderFMMYQuery cell.1.2 p.toNat cone.2
    (cone.1*y.1*(((1:Nat)<<<p.toNat:Int)-(if cell.1.2=0 then 1 else 0)),y.2)

inductive ValidHeaderSourceFMMShellFactorEval (c : Nat) (delta : Int) (skipcone0 : Bool) :
    Nat → ((Nat × Nat) × Nat) → StandaloneValidHeaderFMMSSDState → Int × StandaloneValidHeaderFMMSSDState → Prop
  | negative (sufg : Nat) (cell : (Nat × Nat) × Nat) (state : StandaloneValidHeaderFMMSSDState)
      (rejected : (c:Int)+(sufg:Int)+delta<0) : ValidHeaderSourceFMMShellFactorEval c delta skipcone0 sufg cell state (0,state)
  | skip (sufg : Nat) (cell : (Nat × Nat) × Nat) (state after : StandaloneValidHeaderFMMSSDState) (y : Int)
      (accepted : ¬(c:Int)+(sufg:Int)+delta<0) (skipped : skipcone0=true ∧ cell.2=0)
      (limbo : ValidHeaderSourceFMMYEval cell.1.2 ((c:Int)+(sufg:Int)+delta).toNat state (y,after)) :
      ValidHeaderSourceFMMShellFactorEval c delta skipcone0 sufg cell state
        (1*y*(((1:Nat)<<<((c:Int)+(sufg:Int)+delta).toNat:Int)-(if cell.1.2=0 then 1 else 0)),after)
  | cone (sufg : Nat) (cell : (Nat × Nat) × Nat) (before middle after : StandaloneValidHeaderFMMSSDState) (cf y : Int)
      (accepted : ¬(c:Int)+(sufg:Int)+delta<0) (retained : ¬(skipcone0=true ∧ cell.2=0))
      (cone : ValidHeaderSourceFMMConeEval (1+cell.1.1) before (cf,middle))
      (limbo : ValidHeaderSourceFMMYEval cell.1.2 ((c:Int)+(sufg:Int)+delta).toNat middle (y,after)) :
      ValidHeaderSourceFMMShellFactorEval c delta skipcone0 sufg cell before
        (cf*y*(((1:Nat)<<<((c:Int)+(sufg:Int)+delta).toNat:Int)-(if cell.1.2=0 then 1 else 0)),after)

theorem valid_header_source_fmm_shell_factor_ENTIRE_source_evaluator_iff (c : Nat) (delta : Int) (skipcone0 : Bool)
    (sufg : Nat) (cell : (Nat × Nat) × Nat) (state : StandaloneValidHeaderFMMSSDState)
    (result : Int × StandaloneValidHeaderFMMSSDState) :
    validHeaderSourceFMMShellFactor c delta skipcone0 sufg cell state=result ↔
      ValidHeaderSourceFMMShellFactorEval c delta skipcone0 sufg cell state result := by
  constructor
  · intro same
    rw [←same]
    by_cases negative : (c:Int)+(sufg:Int)+delta<0
    · rw [validHeaderSourceFMMShellFactor,ite_eq_left negative]
      exact .negative sufg cell state negative
    · rw [validHeaderSourceFMMShellFactor,ite_eq_right negative]
      by_cases skip : skipcone0=true ∧ cell.2=0
      · rw [ite_eq_left skip]
        exact .skip sufg cell state _ _ negative skip ((valid_header_source_fmm_y_ENTIRE_source_evaluator_iff _ _ _ _).mp rfl)
      · rw [ite_eq_right skip]
        exact .cone sufg cell state _ _ _ _ negative skip
          ((valid_header_source_fmm_cone_ENTIRE_source_evaluator_iff _ (by omega) _ _).mp rfl)
          ((valid_header_source_fmm_y_ENTIRE_source_evaluator_iff _ _ _ _).mp rfl)
  · intro execution
    cases execution with
    | negative rejected => rw [validHeaderSourceFMMShellFactor,ite_eq_left rejected]
    | skip after y accepted skipped limbo =>
      rw [validHeaderSourceFMMShellFactor,ite_eq_right accepted,ite_eq_left skipped]
      dsimp only
      rw [(valid_header_source_fmm_y_ENTIRE_source_evaluator_iff _ _ _ _).mpr limbo]
    | cone middle after cf y accepted retained cone limbo =>
      rw [validHeaderSourceFMMShellFactor,ite_eq_right accepted,ite_eq_right retained,
        (valid_header_source_fmm_cone_ENTIRE_source_evaluator_iff _ (by omega) _ _).mpr cone]
      dsimp only
      rw [(valid_header_source_fmm_y_ENTIRE_source_evaluator_iff _ _ _ _).mpr limbo]

/-- Derive the natural representation from graph counts; the signed source
factor has the SAME emitted state and never needs a computational clamp. -/
theorem valid_header_source_fmm_shell_factor_ENTIRE_native_integer_and_cache (c : Nat) (delta : Int) (skipcone0 : Bool)
    (sufg : Nat) (cell : (Nat × Nat) × Nat) (state : StandaloneValidHeaderFMMSSDState)
    (models : StandaloneValidHeaderFMMSSDCacheModels state) :
    validHeaderSourceFMMShellFactor c delta skipcone0 sufg cell state=
      (((standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).1:Int),
        (standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).2) := by
  by_cases negative : (c:Int)+(sufg:Int)+delta<0
  · simp only [validHeaderSourceFMMShellFactor,standaloneValidHeaderFMMShellFactorQuery,ite_eq_left negative,Int.natCast_zero]
  · have cone := standalone_valid_header_fmm_cone_query_models (1+cell.1.1) (by omega) state models
    have nonnegative : 0≤(flatMarkedConeNative (1+cell.1.1)) := by
      rw [Nat.add_comm 1 cell.1.1,←flat_marked_cone_native_count]
      exact Int.natCast_nonneg _
    have bit : (if cell.1.2=0 then 1 else 0:Nat)≤1 := by split <;> omega
    have portal : (((1:Nat)<<<((c:Int)+(sufg:Int)+delta).toNat:Int)-(if cell.1.2=0 then 1 else 0:Int))=
        ((((1:Nat)<<<((c:Int)+(sufg:Int)+delta).toNat)-(if cell.1.2=0 then 1 else 0):Nat):Int) := by
      have raw := valid_header_source_fmm_ENTIRE_portal_integer_subtraction ((c:Int)+(sufg:Int)+delta).toNat _ bit
      by_cases empty : cell.1.2=0 <;> simpa only [empty,ite_true,ite_false,Int.natCast_one,Int.natCast_zero] using raw
    by_cases skip : skipcone0=true ∧ cell.2=0
    · have y := standalone_valid_header_fmm_y_query_models cell.1.2 ((c:Int)+(sufg:Int)+delta).toNat state models
      simp only [validHeaderSourceFMMShellFactor,standaloneValidHeaderFMMShellFactorQuery,ite_eq_right negative,ite_eq_left skip]
      rw [y.1,Int.toNat_natCast,portal]
      simp only [Int.natCast_mul,Int.natCast_one,Int.toNat_one]
    · have y := standalone_valid_header_fmm_y_query_models cell.1.2 ((c:Int)+(sufg:Int)+delta).toNat
        (standaloneValidHeaderFMMConeQuery (1+cell.1.1) state).2 cone.2
      simp only [validHeaderSourceFMMShellFactor,standaloneValidHeaderFMMShellFactorQuery,ite_eq_right negative,ite_eq_right skip]
      rw [y.1,Int.toNat_natCast,cone.1,portal]
      simp only [Int.natCast_mul,Int.toNat_of_nonneg nonnegative]


/-- Literal reverse shell traversal, with a signed working product. Rejection
precedes all calls; zero exits retain the caches already emitted by this cell. -/
def validHeaderSourceFMMShellLoop : List ((Nat × Nat) × Nat) → Nat → Int → Bool →
    Nat → Int → StandaloneValidHeaderFMMSSDState → Int × StandaloneValidHeaderFMMSSDState
  | [],_,_,_,_,w,state => (w,state)
  | cell::rest,c,delta,skipcone0,sufg,w,state =>
      if (c:Int)+(sufg:Int)+delta<0 then (0,state) else
        let factor := validHeaderSourceFMMShellFactor c delta skipcone0 sufg cell state
        let next := w*factor.1
        if next=0 then (0,factor.2) else
          validHeaderSourceFMMShellLoop rest c delta skipcone0 (sufg+cell.1.2) next factor.2

inductive ValidHeaderSourceFMMShellLoopEval (c : Nat) (delta : Int) (skipcone0 : Bool) :
    List ((Nat × Nat) × Nat) → Nat → Int → StandaloneValidHeaderFMMSSDState → Int × StandaloneValidHeaderFMMSSDState → Prop
  | nil (sufg : Nat) (w : Int) (state : StandaloneValidHeaderFMMSSDState) :
      ValidHeaderSourceFMMShellLoopEval c delta skipcone0 [] sufg w state (w,state)
  | negative (cell : (Nat × Nat) × Nat) (rest : List ((Nat × Nat) × Nat)) (sufg : Nat) (w : Int)
      (state : StandaloneValidHeaderFMMSSDState) (rejected : (c:Int)+(sufg:Int)+delta<0) :
      ValidHeaderSourceFMMShellLoopEval c delta skipcone0 (cell::rest) sufg w state (0,state)
  | zero (cell : (Nat × Nat) × Nat) (rest : List ((Nat × Nat) × Nat)) (sufg : Nat) (w factor : Int)
      (before middle : StandaloneValidHeaderFMMSSDState) (accepted : ¬(c:Int)+(sufg:Int)+delta<0)
      (first : ValidHeaderSourceFMMShellFactorEval c delta skipcone0 sufg cell before (factor,middle)) (vanishes : w*factor=0) :
      ValidHeaderSourceFMMShellLoopEval c delta skipcone0 (cell::rest) sufg w before (0,middle)
  | advance (cell : (Nat × Nat) × Nat) (rest : List ((Nat × Nat) × Nat)) (sufg : Nat) (w factor : Int)
      (before middle : StandaloneValidHeaderFMMSSDState) (result : Int × StandaloneValidHeaderFMMSSDState)
      (accepted : ¬(c:Int)+(sufg:Int)+delta<0)
      (first : ValidHeaderSourceFMMShellFactorEval c delta skipcone0 sufg cell before (factor,middle)) (retained : w*factor≠0)
      (later : ValidHeaderSourceFMMShellLoopEval c delta skipcone0 rest (sufg+cell.1.2) (w*factor) middle result) :
      ValidHeaderSourceFMMShellLoopEval c delta skipcone0 (cell::rest) sufg w before result

theorem valid_header_source_fmm_shell_loop_ENTIRE_source_execution (cells : List ((Nat × Nat) × Nat))
    (c : Nat) (delta : Int) (skipcone0 : Bool) (sufg : Nat) (w : Int) (state : StandaloneValidHeaderFMMSSDState) :
    ValidHeaderSourceFMMShellLoopEval c delta skipcone0 cells sufg w state
      (validHeaderSourceFMMShellLoop cells c delta skipcone0 sufg w state) := by
  induction cells generalizing sufg w state with
  | nil => exact .nil sufg w state
  | cons cell rest ih =>
    by_cases negative : (c:Int)+(sufg:Int)+delta<0
    · rw [validHeaderSourceFMMShellLoop,ite_eq_left negative]
      exact .negative cell rest sufg w state negative
    · rw [validHeaderSourceFMMShellLoop,ite_eq_right negative]
      have first := (valid_header_source_fmm_shell_factor_ENTIRE_source_evaluator_iff c delta skipcone0 sufg cell state _).mp rfl
      by_cases zero : w*(validHeaderSourceFMMShellFactor c delta skipcone0 sufg cell state).1=0
      · rw [ite_eq_left zero]
        exact .zero cell rest sufg w _ state _ negative first zero
      · rw [ite_eq_right zero]
        exact .advance cell rest sufg w _ state _ _ negative first zero (ih _ _ _)

theorem valid_header_source_fmm_shell_eval_ENTIRE_native_execution {c : Nat} {delta : Int} {skipcone0 : Bool}
    {cells : List ((Nat × Nat) × Nat)} {sufg : Nat} {w : Int} {state : StandaloneValidHeaderFMMSSDState}
    {result : Int × StandaloneValidHeaderFMMSSDState}
    (execution : ValidHeaderSourceFMMShellLoopEval c delta skipcone0 cells sufg w state result) :
    validHeaderSourceFMMShellLoop cells c delta skipcone0 sufg w state=result := by
  induction execution with
  | nil sufg w state => rfl
  | negative cell rest sufg w state rejected => rw [validHeaderSourceFMMShellLoop,ite_eq_left rejected]
  | zero cell rest sufg w factor before middle accepted first vanishes =>
    rw [validHeaderSourceFMMShellLoop,ite_eq_right accepted,
      (valid_header_source_fmm_shell_factor_ENTIRE_source_evaluator_iff _ _ _ _ _ _ _).mpr first]
    dsimp only
    rw [ite_eq_left vanishes]
  | advance cell rest sufg w factor before middle result accepted first retained later ih =>
    rw [validHeaderSourceFMMShellLoop,ite_eq_right accepted,
      (valid_header_source_fmm_shell_factor_ENTIRE_source_evaluator_iff _ _ _ _ _ _ _).mpr first]
    dsimp only
    rw [ite_eq_right retained]
    exact ih

theorem valid_header_source_fmm_shell_loop_ENTIRE_source_evaluator_iff (cells : List ((Nat × Nat) × Nat))
    (c : Nat) (delta : Int) (skipcone0 : Bool) (sufg : Nat) (w : Int) (state : StandaloneValidHeaderFMMSSDState)
    (result : Int × StandaloneValidHeaderFMMSSDState) :
    validHeaderSourceFMMShellLoop cells c delta skipcone0 sufg w state=result ↔
      ValidHeaderSourceFMMShellLoopEval c delta skipcone0 cells sufg w state result := by
  constructor
  · intro same
    rw [←same]
    exact valid_header_source_fmm_shell_loop_ENTIRE_source_execution cells c delta skipcone0 sufg w state
  · exact valid_header_source_fmm_shell_eval_ENTIRE_native_execution

theorem valid_header_source_fmm_shell_loop_ENTIRE_integer_product_and_cache (cells : List ((Nat × Nat) × Nat))
    (c : Nat) (delta : Int) (skipcone0 : Bool) (sufg w : Nat) (state : StandaloneValidHeaderFMMSSDState)
    (models : StandaloneValidHeaderFMMSSDCacheModels state) :
    validHeaderSourceFMMShellLoop cells c delta skipcone0 sufg (w:Int) state=
      (((standaloneValidHeaderFMMShellLoopQuery cells c delta skipcone0 sufg w state).1:Int),
        (standaloneValidHeaderFMMShellLoopQuery cells c delta skipcone0 sufg w state).2) := by
  induction cells generalizing sufg w state with
  | nil => rfl
  | cons cell rest ih =>
    by_cases negative : (c:Int)+(sufg:Int)+delta<0
    · simp only [validHeaderSourceFMMShellLoop,standaloneValidHeaderFMMShellLoopQuery,ite_eq_left negative,Int.natCast_zero]
    · have first := valid_header_source_fmm_shell_factor_ENTIRE_native_integer_and_cache c delta skipcone0 sufg cell state models
      have model := standalone_valid_header_fmm_shell_factor_query_models c delta skipcone0 sufg cell state models
      rw [validHeaderSourceFMMShellLoop,standaloneValidHeaderFMMShellLoopQuery,ite_eq_right negative,ite_eq_right negative,first]
      dsimp only
      rw [←Int.natCast_mul]
      by_cases zero : w*(standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).1=0
      · simp only [zero,Int.natCast_zero,ite_true]
      · simp only [Int.natCast_eq_zero,zero,ite_false]
        exact ih (sufg+cell.1.2) (w*(standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).1)
          (standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).2 model.2

def validHeaderSourceFMMShellQuery (kg : List (Nat × Nat)) (c : Nat) (delta : Int) (skipcone0 : Bool)
    (state : StandaloneValidHeaderFMMSSDState) : Int × StandaloneValidHeaderFMMSSDState :=
  validHeaderSourceFMMShellLoop kg.zipIdx.reverse c delta skipcone0 0 1 state

theorem valid_header_source_fmm_shell_ENTIRE_native_integer_and_source_evaluator (kg : List (Nat × Nat))
    (c : Nat) (delta : Int) (skipcone0 : Bool) (state : StandaloneValidHeaderFMMSSDState)
    (models : StandaloneValidHeaderFMMSSDCacheModels state) :
    let result := validHeaderSourceFMMShellQuery kg c delta skipcone0 state
    ValidHeaderSourceFMMShellLoopEval c delta skipcone0 kg.zipIdx.reverse 0 1 state result ∧
      result.1=(standaloneValidHeaderFMMShellSource kg c delta skipcone0:Int) ∧
      result.2=(standaloneValidHeaderFMMShellQuery kg c delta skipcone0 state).2 ∧
      StandaloneValidHeaderFMMSSDCacheModels result.2 := by
  have exactRun := valid_header_source_fmm_shell_loop_ENTIRE_integer_product_and_cache kg.zipIdx.reverse c delta skipcone0 0 1 state models
  have counted := standalone_valid_header_fmm_shell_query_models kg c delta skipcone0 state models
  refine ⟨valid_header_source_fmm_shell_loop_ENTIRE_source_execution _ _ _ _ _ _ _,?_,?_,?_⟩
  · exact (congrArg (fun r : Int × StandaloneValidHeaderFMMSSDState => r.1) exactRun).trans (congrArg Int.ofNat counted.1)
  · exact congrArg (fun r : Int × StandaloneValidHeaderFMMSSDState => r.2) exactRun
  · rw [show (validHeaderSourceFMMShellQuery kg c delta skipcone0 state).2=(standaloneValidHeaderFMMShellQuery kg c delta skipcone0 state).2 from
      congrArg (fun r : Int × StandaloneValidHeaderFMMSSDState => r.2) exactRun]
    exact counted.2

/-- The signed pool/exponents used at actual source calls have their genuine
integer values; support comes from the real queried original graph tables. -/
theorem valid_header_source_fmm_cone_y_ENTIRE_actual_shift_operands
    (m gamma pool : Nat) (positive : 0<m) (state : StandaloneValidHeaderFMMSSDState)
    (models : StandaloneValidHeaderFMMSSDCacheModels state) :
    (∀ entry∈(standaloneValidHeaderFMMSSDQuery m state).1,
      (m:Int)-(entry.1.2:Int)=((m-entry.1.2:Nat):Int)) ∧
    (∀ entry∈(standaloneEverywhereDAGSourceQuery gamma state.dag).1,
      (gamma:Int)-(entry.1.2:Int)=((gamma-entry.1.2:Nat):Int) ∧
      (gamma:Int)-(entry.1.1:Int)=((gamma-entry.1.1:Nat):Int) ∧
      (pool:Int)*((gamma:Int)-(entry.1.1:Int))=((pool*(gamma-entry.1.1):Nat):Int)) := by
  have ssd := standalone_valid_header_fmm_ssd_query_models m positive state models
  have dag := standalone_everywhere_dag_query_stored (gamma+1) gamma (by omega) state.dag models.1.1
  constructor
  · intro entry member
    have bound := ssd.1.2 entry member
    omega
  · intro entry member
    have bound := dag.1.2 entry member
    have source : (gamma:Int)-(entry.1.1:Int)=((gamma-entry.1.1:Nat):Int) := by omega
    refine ⟨by omega,source,?_⟩
    rw [source,Int.natCast_mul]


def validHeaderSourceFMMSSDAssemble {Other : Type} (state : StandaloneValidHeaderFMMSSDState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : StandaloneValidHeaderFMMSMSharedCache Other :=
  standaloneValidHeaderFMMCacheAssemble (state.dag.map (fun entry => (entry.1.2,entry.2))) state.ssd
    (standaloneValidHeaderFMMCacheForeign cache)

theorem valid_header_source_fmm_SSD_assemble_ENTIRE_foreign_lookup {Other : Type}
    (state : StandaloneValidHeaderFMMSSDState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (key : String × Nat) (notD : key.1≠"d") (notS : key.1≠"s") :
    (validHeaderSourceFMMSSDAssemble state cache).lookup key=cache.lookup key := by
  rcases key with ⟨tag,m⟩
  rw [validHeaderSourceFMMSSDAssemble,standaloneValidHeaderFMMCacheAssemble,List.lookup_append,List.lookup_append,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD,ite_eq_right notS,
    ite_eq_right (show ¬(tag="d" ∨ tag="s") from fun h => h.elim notD notS),Option.none_or]

theorem valid_header_source_fmm_SSD_assemble_ENTIRE_ALL_namespace_models {Other : Type}
    (state : StandaloneValidHeaderFMMSSDState) (stateModels : StandaloneValidHeaderFMMSSDCacheModels state)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels (validHeaderSourceFMMSSDAssemble state cache) := by
  refine ⟨standalone_valid_header_fmm_SSD_assemble_joint_models state stateModels cache models.1,?_⟩
  intro m payload found
  rw [valid_header_source_fmm_SSD_assemble_ENTIRE_foreign_lookup state cache ("sm3",m)
    (by change "sm3"≠"d";decide) (by change "sm3"≠"s";decide)] at found
  exact models.2 m payload found

theorem valid_header_source_fmm_SSD_assemble_ENTIRE_original_ALL_lookup {Other : Type}
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : String × Nat) :
    (validHeaderSourceFMMSSDAssemble (standaloneValidHeaderFMMSharedProject cache) cache).lookup key=cache.lookup key := by
  have pairmap : (standaloneValidHeaderFMMSharedProject cache).dag.map (fun entry => (entry.1.2,entry.2))=
      standaloneValidHeaderFMMCacheView "d" cache := by
    simp only [standaloneValidHeaderFMMSharedProject,List.map_map,Function.comp_def]
    rw [show (fun x : Nat × StandaloneEverywhereDAGTable => (x.1,x.2))=id from by funext x;cases x;rfl,List.map_id]
  unfold validHeaderSourceFMMSSDAssemble
  rw [pairmap]
  exact standalone_valid_header_fmm_shared_dictionary_recovery cache models.1.1.2.1 models.1.1.2.2 key

def validHeaderSourceFMMShellSharedQuery {Other : Type} (kg : List (Nat × Nat)) (c : Nat) (delta : Int)
    (skipcone0 : Bool) (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Int × StandaloneValidHeaderFMMSMSharedCache Other :=
  let result := validHeaderSourceFMMShellQuery kg c delta skipcone0 (standaloneValidHeaderFMMSharedProject cache)
  (result.1,validHeaderSourceFMMSSDAssemble result.2 cache)

/-- ALL signed pool shifts and both skip modes, with no desired-shape or
positive-pool premise. Negative pools retain the source's early rejection. -/
theorem valid_header_source_fmm_shell_shared_ENTIRE_source_product_and_ALL_cache {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (delta : Int) (skipcone0 : Bool)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let result := validHeaderSourceFMMShellSharedQuery kg c delta skipcone0 cache
    ValidHeaderSourceFMMShellLoopEval c delta skipcone0 kg.zipIdx.reverse 0 1
        (standaloneValidHeaderFMMSharedProject cache) (result.1,standaloneValidHeaderFMMSharedProject result.2) ∧
      result.1=(standaloneValidHeaderFMMShellSource kg c delta skipcone0:Int) ∧
      StandaloneValidHeaderFMMSMCacheModels result.2 ∧
      ∀ key,key.1≠"d" → key.1≠"s" → result.2.lookup key=cache.lookup key := by
  have native := valid_header_source_fmm_shell_ENTIRE_native_integer_and_source_evaluator kg c delta skipcone0
    (standaloneValidHeaderFMMSharedProject cache) models.1.1.1
  have recovered := standalone_valid_header_fmm_shared_project_assembled
    (validHeaderSourceFMMShellQuery kg c delta skipcone0 (standaloneValidHeaderFMMSharedProject cache)).2 native.2.2.2 cache
  refine ⟨?_,native.2.1,valid_header_source_fmm_SSD_assemble_ENTIRE_ALL_namespace_models _ native.2.2.2 cache models,?_⟩
  · change ValidHeaderSourceFMMShellLoopEval c delta skipcone0 kg.zipIdx.reverse 0 1
      (standaloneValidHeaderFMMSharedProject cache)
      ((validHeaderSourceFMMShellQuery kg c delta skipcone0 (standaloneValidHeaderFMMSharedProject cache)).1,
        standaloneValidHeaderFMMSharedProject (validHeaderSourceFMMSSDAssemble _ cache))
    rw [validHeaderSourceFMMSSDAssemble,recovered]
    exact native.1
  · exact valid_header_source_fmm_SSD_assemble_ENTIRE_foreign_lookup _ cache

/-- Original graph population, with the ACTUAL returned core's pool, pins and
full fixed-core shell graph fiber. No replacement grammar population is used. -/
theorem valid_header_source_fmm_shell_shared_ENTIRE_original_fixed_core_graph_count {L P : Type}
    (n : Nat) (limbos : FiniteListing L) (cores : FiniteListing P) {entry focus : P}
    (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus)
    {Other : Type} (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let pool := (subtypeListing cores (fun p => p=entry ∨ ¬Reach (deleteVertex core.val entry) focus p)).elements.length
    (validHeaderSourceFMMShellSharedQuery [(n,limbos.elements.length)] pool 0 false cache).1=
      (finiteCardinality ⟨flatMarkedFixedCoreShellListing (sumListing unitListing (finListing n))
        limbos cores (portal:=.inl ()) core valid⟩:Int) := by
  dsimp only
  rw [(valid_header_source_fmm_shell_shared_ENTIRE_source_product_and_ALL_cache _ _ _ _ cache models).2.1,
    flat_marked_fixed_core_shell_native_count n limbos cores core valid]
  apply congrArg Int.ofNat
  unfold standaloneValidHeaderFMMShellSource
  rw [standalone_valid_header_fmm_shell_loop_exact]
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.reverse_cons,List.reverse_nil,List.nil_append,
    standaloneValidHeaderFMMShellProduct,Nat.one_mul,Nat.mul_one]
  simpa only [Nat.add_zero,Nat.add_comm 1 n] using
    standalone_valid_header_fmm_shell_factor_unshifted
      (subtypeListing cores (fun p => p=entry ∨ ¬Reach (deleteVertex core.val entry) focus p)).elements.length 0 ((n,limbos.elements.length),0)

/-- Unrefined ALL-depth product agrees with the proved recursive original
fiber, while signed/skip variants keep the literal source product. -/
theorem valid_header_source_fmm_shell_shared_ENTIRE_unshifted_recursive_native {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    (FlatStrongNumber c:Int)*(validHeaderSourceFMMShellSharedQuery kg c 0 false cache).1=(flatMarkedRecursiveNativeProduct kg c:Int) := by
  rw [(valid_header_source_fmm_shell_shared_ENTIRE_source_product_and_ALL_cache kg c 0 false cache models).2.1,
    ←Int.natCast_mul,standalone_valid_header_fmm_shell_source_native]

def validHeaderSourceGlobalFMMShellQuery {Other : Type} (kg : List (Nat × Nat)) (c : Nat) (delta : Int)
    (skipcone0 : Bool) (state : ValidHeaderSourceGlobalEffectsState Other) : Int × ValidHeaderSourceGlobalEffectsState Other :=
  let result := validHeaderSourceFMMShellSharedQuery kg c delta skipcone0 state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

theorem valid_header_source_global_fmm_shell_ENTIRE_source_product_and_live_context {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (delta : Int) (skipcone0 : Bool)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    let result := validHeaderSourceGlobalFMMShellQuery kg c delta skipcone0 state
    ValidHeaderSourceFMMShellLoopEval c delta skipcone0 kg.zipIdx.reverse 0 1
        (standaloneValidHeaderFMMSharedProject state.selfcore.tables)
        (result.1,standaloneValidHeaderFMMSharedProject result.2.selfcore.tables) ∧
      result.1=(standaloneValidHeaderFMMShellSource kg c delta skipcone0:Int) ∧ ValidHeaderSourceGlobalClosedModels result.2 := by
  have native := valid_header_source_fmm_shell_shared_ENTIRE_source_product_and_ALL_cache kg c delta skipcone0 state.selfcore.tables models.1.1.1.2.2.2.2.1.2.1
  refine ⟨native.1,native.2.1,⟨⟨?_,models.1.2⟩,models.2⟩⟩
  exact valid_header_source_shared_FMM_ENTIRE_replace_models (validHeaderSourceGlobalEffectsView state) models.1.1 _ native.2.2.1

theorem valid_header_source_global_fmm_shell_ENTIRE_other_fields_frame {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (delta : Int) (skipcone0 : Bool) (state : ValidHeaderSourceGlobalEffectsState Other) :
    let updated := (validHeaderSourceGlobalFMMShellQuery kg c delta skipcone0 state).2
    updated.selfcore.effects=state.selfcore.effects ∧ updated.selfcore.alphabet=state.selfcore.alphabet ∧
      updated.electionMemo=state.electionMemo ∧ updated.everywhere=state.everywhere ∧
      updated.robinson=state.robinson ∧ updated.t2m=state.t2m := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive ValidHeaderSourceGlobalShellRequest where
  | caller (request : ValidHeaderSourceGlobalFMMPositiveRequest)
  | shell (kg : List (Nat × Nat)) (c : Nat) (delta : Int) (skipcone0 : Bool)

def ValidHeaderSourceGlobalShellDomain : ValidHeaderSourceGlobalShellRequest → Prop
  | .caller request => ValidHeaderSourceGlobalFMMPositiveDomain request
  | .shell _ _ _ _ => True

abbrev ValidHeaderSourceGlobalShellValue := Sum ValidHeaderSourceGlobalFMMPositiveValue Int

noncomputable def ValidHeaderSourceGlobalShellStepModels {Other : Type} :
    ValidHeaderSourceGlobalShellRequest → ValidHeaderSourceGlobalEffectsState Other →
      ValidHeaderSourceGlobalShellValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .caller request,before,value,after => ∃ result,value=Sum.inl result ∧ ValidHeaderSourceGlobalFMMPositiveStepModels request before result after
  | .shell kg c delta skipcone0,before,value,after => ∃ result,value=Sum.inr result ∧
      ValidHeaderSourceFMMShellLoopEval c delta skipcone0 kg.zipIdx.reverse 0 1
        (standaloneValidHeaderFMMSharedProject before.selfcore.tables)
        (result,standaloneValidHeaderFMMSharedProject after.selfcore.tables) ∧
      result=(standaloneValidHeaderFMMShellSource kg c delta skipcone0:Int)

def validHeaderSourceGlobalShellCallerQuery {Other : Type} : ValidHeaderSourceGlobalShellRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (ValidHeaderSourceGlobalShellValue × ValidHeaderSourceGlobalEffectsState Other)
  | .caller request,state => (validHeaderSourceGlobalFMMPositiveCallerQuery request state).map (fun result => (Sum.inl result.1,result.2))
  | .shell kg c delta skipcone0,state => let result := validHeaderSourceGlobalFMMShellQuery kg c delta skipcone0 state
      some (Sum.inr result.1,result.2)

theorem valid_header_source_global_shell_callers_ENTIRE_source_products_and_live_context {Other : Type}
    (request : ValidHeaderSourceGlobalShellRequest) (domain : ValidHeaderSourceGlobalShellDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ value updated, validHeaderSourceGlobalShellCallerQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalShellStepModels request state value updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  cases request with
  | caller request =>
      obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_global_fmm_positive_callers_ENTIRE_original_counts_evaluators_and_live_context request domain state models
      exact ⟨_,updated,by rw [validHeaderSourceGlobalShellCallerQuery,run,Option.map_some],⟨value,rfl,counted⟩,valid⟩
  | shell kg c delta skipcone0 =>
      have result := valid_header_source_global_fmm_shell_ENTIRE_source_product_and_live_context kg c delta skipcone0 state models
      exact ⟨_,_,rfl,⟨_,rfl,result.1,result.2.1⟩,result.2.2⟩

def validHeaderSourceGlobalShellRequests {Other : Type} : List ValidHeaderSourceGlobalShellRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (List ValidHeaderSourceGlobalShellValue × ValidHeaderSourceGlobalEffectsState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalShellCallerQuery request state).bind
      (fun first => (validHeaderSourceGlobalShellRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

inductive ValidHeaderSourceGlobalShellHistoryModels {Other : Type} : List ValidHeaderSourceGlobalShellRequest →
    ValidHeaderSourceGlobalEffectsState Other → List ValidHeaderSourceGlobalShellValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | nil (state : ValidHeaderSourceGlobalEffectsState Other) : ValidHeaderSourceGlobalShellHistoryModels [] state [] state
  | cons {request : ValidHeaderSourceGlobalShellRequest} {requests : List ValidHeaderSourceGlobalShellRequest}
      {before middle after : ValidHeaderSourceGlobalEffectsState Other}
      {value : ValidHeaderSourceGlobalShellValue} {values : List ValidHeaderSourceGlobalShellValue}
      (executed : validHeaderSourceGlobalShellCallerQuery request before=some (value,middle))
      (first : ValidHeaderSourceGlobalShellStepModels request before value middle)
      (later : ValidHeaderSourceGlobalShellHistoryModels requests middle values after) :
      ValidHeaderSourceGlobalShellHistoryModels (request::requests) before (value::values) after

theorem valid_header_source_global_shell_ENTIRE_ALL_mixed_source_products_counts_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalShellRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalShellDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ values updated, validHeaderSourceGlobalShellRequests requests state=some (values,updated) ∧
      ValidHeaderSourceGlobalShellHistoryModels requests state values updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,.nil state,models⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ := valid_header_source_global_shell_callers_ENTIRE_source_products_and_live_context request (domain request List.mem_cons_self) state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih (fun request member => domain request (List.mem_cons_of_mem _ member)) next valid
      refine ⟨first::later,updated,?_,.cons run counted total,lastModels⟩
      rw [validHeaderSourceGlobalShellRequests,run,Option.bind_some,executed,Option.map_some]

theorem valid_header_source_global_shell_ENTIRE_ALL_cold_mixed_source_products_counts_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalShellRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalShellDomain request) :
    ∃ values updated, validHeaderSourceGlobalShellRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceGlobalShellHistoryModels requests validHeaderSourceGlobalEffectsInitial values updated ∧ ValidHeaderSourceGlobalClosedModels updated :=
  valid_header_source_global_shell_ENTIRE_ALL_mixed_source_products_counts_and_live_context requests domain _
    valid_header_source_global_closed_ENTIRE_cold_models

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- _fmm_conefacT singleton returns before any SSD call; otherwise the actual
SSD evaluator precedes its ordered d,d+1 writes with no zero-add guard. -/
inductive ValidHeaderSourceFMMConeTEval : Nat → StandaloneValidHeaderFMMSSDState →
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState → Prop
  | one (state : StandaloneValidHeaderFMMSSDState) : ValidHeaderSourceFMMConeTEval 1 state ([(1,1)],state)
  | many (m : Nat) (positive : 0<m) (different : m≠1) (before after : StandaloneValidHeaderFMMSSDState)
      (table : StandaloneEverywhereDAGTable) (child : ValidHeaderSourceFMMSSDEval m before table after)
      (operands : ∀ entry∈table,(m:Int)-(entry.1.2:Int)-1=((m-entry.1.2-1:Nat):Int)) :
      ValidHeaderSourceFMMConeTEval m before (standaloneValidHeaderFMMConeDegreeRows m table [],after)

theorem valid_header_source_fmm_coneT_ENTIRE_source_evaluator_iff (m : Nat) (positive : 0<m)
    (state : StandaloneValidHeaderFMMSSDState) (models : StandaloneValidHeaderFMMSSDCacheModels state)
    (result : FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMConeDegreeQuery m state=result ↔ ValidHeaderSourceFMMConeTEval m state result := by
  constructor
  · intro same
    rw [←same]
    by_cases one : m=1
    · subst m
      exact .one state
    · rw [standaloneValidHeaderFMMConeDegreeQuery,ite_eq_right one]
      exact .many m positive one state _ _ ((valid_header_source_fmm_ssd_ENTIRE_source_evaluator_iff m positive _ _ _).mp rfl)
        (standalone_valid_header_fmm_cone_degree_source_shift_safe m (by omega) state models)
  · intro execution
    cases execution with
    | one state => rfl
    | many m positive different before after table child operands =>
      rw [standaloneValidHeaderFMMConeDegreeQuery,ite_eq_right different,
        (valid_header_source_fmm_ssd_ENTIRE_source_evaluator_iff m positive _ _ _).mpr child]

def validHeaderSourceFMMConeTSharedQuery {Other : Type} (m : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let result := standaloneValidHeaderFMMConeDegreeQuery m (standaloneValidHeaderFMMSharedProject cache)
  (result.1,validHeaderSourceFMMSSDAssemble result.2 cache)

theorem valid_header_source_fmm_coneT_shared_ENTIRE_original_getters_source_evaluator_ALL_cache {Other : Type}
    (m : Nat) (positive : 0<m) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let result := validHeaderSourceFMMConeTSharedQuery m cache
    ValidHeaderSourceFMMConeTEval m (standaloneValidHeaderFMMSharedProject cache)
        (result.1,standaloneValidHeaderFMMSharedProject result.2) ∧
      StandaloneValidHeaderFMMSMCacheModels result.2 ∧
      ∀ j,(result.1.lookup j).getD 0=flatMarkedConePortalNative m j := by
  have native := standalone_valid_header_fmm_cone_degree_query_models m positive
    (standaloneValidHeaderFMMSharedProject cache) models.1.1.1 (fun _ => 0)
  have recovered := standalone_valid_header_fmm_shared_project_assembled
    (standaloneValidHeaderFMMConeDegreeQuery m (standaloneValidHeaderFMMSharedProject cache)).2 native.2.2 cache
  refine ⟨?_,valid_header_source_fmm_SSD_assemble_ENTIRE_ALL_namespace_models _ native.2.2 cache models,?_⟩
  · change ValidHeaderSourceFMMConeTEval m (standaloneValidHeaderFMMSharedProject cache)
      ((standaloneValidHeaderFMMConeDegreeQuery m (standaloneValidHeaderFMMSharedProject cache)).1,
        standaloneValidHeaderFMMSharedProject (validHeaderSourceFMMSSDAssemble _ cache))
    rw [validHeaderSourceFMMSSDAssemble,recovered]
    exact (valid_header_source_fmm_coneT_ENTIRE_source_evaluator_iff m positive _ models.1.1.1 _).mp rfl
  · exact standalone_valid_header_fmm_cone_degree_query_dictionary_native m positive _ models.1.1.1

theorem valid_header_source_fmm_coneT_shared_ENTIRE_original_physical_portal_degree_count {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let result := validHeaderSourceFMMConeTSharedQuery (k+1) cache
    ValidHeaderSourceFMMConeTEval (k+1) (standaloneValidHeaderFMMSharedProject cache)
        (result.1,standaloneValidHeaderFMMSharedProject result.2) ∧
      StandaloneValidHeaderFMMSMCacheModels result.2 ∧
      ∀ j,(result.1.lookup j).getD 0=
        (flatMarkedConePortalDegreeCount (sumListing unitListing (finListing k)) (.inl ()) j:Int) := by
  have result := valid_header_source_fmm_coneT_shared_ENTIRE_original_getters_source_evaluator_ALL_cache (k+1) (by omega) cache models
  exact ⟨result.1,result.2.1,fun j => (result.2.2 j).trans (flat_marked_cone_portal_all_positive_native_count k j).symm⟩

theorem valid_header_source_fmm_coneT_shared_ENTIRE_singleton_no_query_ALL_lookup {Other : Type}
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    (validHeaderSourceFMMConeTSharedQuery 1 cache).1=[(1,1)] ∧
      ∀ key,(validHeaderSourceFMMConeTSharedQuery 1 cache).2.lookup key=cache.lookup key :=
  ⟨rfl,valid_header_source_fmm_SSD_assemble_ENTIRE_original_ALL_lookup cache models⟩

theorem valid_header_source_fmm_coneT_shared_ENTIRE_foreign_lookup {Other : Type}
    (m : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1≠"d") (notS : key.1≠"s") :
    (validHeaderSourceFMMConeTSharedQuery m cache).2.lookup key=cache.lookup key :=
  valid_header_source_fmm_SSD_assemble_ENTIRE_foreign_lookup _ cache key notD notS

/-- Source domain/shift bounds follow the REAL child and its original graph
support, including the vacuous c1/M3(0) boundary; no support oracle is supplied. -/
theorem valid_header_source_fmm_fsp1_ENTIRE_actual_integer_operands {Other : Type}
    (c : Nat) (positive : 0<c) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    ∀ entry∈(standaloneValidHeaderFMMSharedM3Query (c-1) cache).1,
      (c:Int)-1=((c-1:Nat):Int) ∧
      (c:Int)-1-(entry.1.2.1:Int)-(entry.1.2.2.2:Int)=((c-1-entry.1.2.1-entry.1.2.2.2:Nat):Int) ∧
      (c:Int)-1-(entry.1.1:Int)=((c-1-entry.1.1:Nat):Int) ∧
      (entry.1.2.2.1≠0 → (c:Int)-1-(entry.1.1:Int)-1=((c-1-entry.1.1-1:Nat):Int)) := by
  intro entry member
  have child := standalone_valid_header_fmm_shared_m3_complete_models (c-1) cache models.1.2
  have budget := standalone_valid_header_fmm_return_core_signed_budgets (c-1) entry.1 (child.2.1.2 entry member)
  have size : (c:Int)-1=((c-1:Nat):Int) := by omega
  exact ⟨size,by rw [size];exact budget.1,by rw [size];exact budget.2.1,fun other => by rw [size];exact budget.2.2 other⟩

/-- Source FSP1 uses the REAL shared four-coordinate M3 callee. The return
rows keep full q, ordered optional root shots, add guards and deferred choices. -/
inductive ValidHeaderSourceFMMFSP1Eval {Other : Type} : Nat → StandaloneValidHeaderFMMSMSharedCache Other →
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMSMSharedCache Other → Prop
  | run (c : Nat) (positive : 0<c) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
      (child : ValidHeaderSourceFMMMarkedEval (.query (c-1)) ([],standaloneValidHeaderFMMMarkedSharedProject cache)
        ((standaloneValidHeaderFMMSharedM3Query (c-1) cache).1,
          standaloneValidHeaderFMMMarkedSharedProject (standaloneValidHeaderFMMSharedM3Query (c-1) cache).2))
      (operands : ∀ entry∈(standaloneValidHeaderFMMSharedM3Query (c-1) cache).1,
        (c:Int)-1=((c-1:Nat):Int) ∧
        (c:Int)-1-(entry.1.2.1:Int)-(entry.1.2.2.2:Int)=((c-1-entry.1.2.1-entry.1.2.2.2:Nat):Int) ∧
        (c:Int)-1-(entry.1.1:Int)=((c-1-entry.1.1:Nat):Int) ∧
        (entry.1.2.2.1≠0 → (c:Int)-1-(entry.1.1:Int)-1=((c-1-entry.1.1-1:Nat):Int))) :
      ValidHeaderSourceFMMFSP1Eval c cache
        (standaloneValidHeaderFMMReturnCoreRows c (standaloneValidHeaderFMMSharedM3Query (c-1) cache).1 [],
          (standaloneValidHeaderFMMSharedM3Query (c-1) cache).2)

theorem valid_header_source_fmm_fsp1_ENTIRE_source_evaluator_iff {Other : Type} (c : Nat) (positive : 0<c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache)
    (result : StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMReturnCoreQuery c cache=result ↔ ValidHeaderSourceFMMFSP1Eval c cache result := by
  constructor
  · intro same
    rw [←same]
    exact .run c positive cache (valid_header_source_fmm_m3_ENTIRE_original_counts_source_evaluator_and_ALL_cache (c-1) cache models).1
      (valid_header_source_fmm_fsp1_ENTIRE_actual_integer_operands c positive cache models)
  · intro execution
    cases execution
    rfl

theorem valid_header_source_fmm_fsp1_ENTIRE_source_native_observations_ALL_cache {Other : Type}
    (c : Nat) (positive : 0<c) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let result := standaloneValidHeaderFMMReturnCoreQuery c cache
    ValidHeaderSourceFMMFSP1Eval c cache result ∧ StandaloneValidHeaderFMMSMCacheModels result.2 ∧
      ∀ observe,weightedTableObservation result.1 observe=standaloneValidHeaderFMMMarkedCountObservation (c-1)
        (fun key => standaloneValidHeaderFMMReturnCoreWeight c key observe) :=
  ⟨(valid_header_source_fmm_fsp1_ENTIRE_source_evaluator_iff c positive cache models _).mp rfl,
    valid_header_source_fmm_m3_ENTIRE_full_namespace_models (c-1) cache models,
    fun observe => (standalone_valid_header_fmm_return_core_query_native c cache models.1.2 observe).1⟩

/-- ENTIRE original return-core graph population and ALL full (q,ro) getters
join the SAME source execution and emitted common cache, at every size. -/
theorem valid_header_source_fmm_fsp1_ENTIRE_original_graph_getters_source_evaluator_ALL_cache {V Other : Type}
    (vertices : FiniteListing V) (r : V) (c : Nat) (size : vertices.elements.length=c-1)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    let result := standaloneValidHeaderFMMReturnCoreQuery c cache
    ValidHeaderSourceFMMFSP1Eval c cache result ∧ StandaloneValidHeaderFMMSMCacheModels result.2 ∧
      weightedTableObservation result.1 (fun _ => 1)=(finiteCardinality ⟨flatMarkedReturnCoreGraphListing vertices r⟩:Int) ∧
      ∀ key,(result.1.lookup key).getD 0=(flatMarkedReturnCoreCount vertices r key:Int) := by
  have occupied := finite_listing_positive vertices r
  have native := valid_header_source_fmm_fsp1_ENTIRE_source_native_observations_ALL_cache c (by omega) cache models
  exact ⟨native.1,native.2.1,flat_marked_return_core_FSP1_WHOLE_original_count vertices r c size cache models.1.2,
    flat_marked_return_core_FSP1_WHOLE_original_dictionary vertices r c size cache models.1.2⟩

theorem valid_header_source_fmm_fsp1_ENTIRE_foreign_lookup {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat) (notD : key.1≠"d") (notM : key.1≠"m3") :
    (standaloneValidHeaderFMMReturnCoreQuery c cache).2.lookup key=cache.lookup key :=
  valid_header_source_fmm_m3_ENTIRE_foreign_lookup (c-1) cache key notD notM

def validHeaderSourceGlobalFMMConeTQuery {Other : Type} (m : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    FiniteWeightedTable Nat × ValidHeaderSourceGlobalEffectsState Other :=
  let result := validHeaderSourceFMMConeTSharedQuery m state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

def validHeaderSourceGlobalFMMFSP1Query {Other : Type} (c : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    StandaloneEverywhereDAGTable × ValidHeaderSourceGlobalEffectsState Other :=
  let result := standaloneValidHeaderFMMReturnCoreQuery c state.selfcore.tables
  (result.1,{state with selfcore:={state.selfcore with tables:=result.2}})

theorem valid_header_source_global_fmm_coneT_ENTIRE_original_getters_source_and_live_context {Other : Type}
    (m : Nat) (positive : 0<m) (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    let result := validHeaderSourceGlobalFMMConeTQuery m state
    ValidHeaderSourceFMMConeTEval m (standaloneValidHeaderFMMSharedProject state.selfcore.tables)
        (result.1,standaloneValidHeaderFMMSharedProject result.2.selfcore.tables) ∧
      ValidHeaderSourceGlobalClosedModels result.2 ∧ ∀ j,(result.1.lookup j).getD 0=flatMarkedConePortalNative m j := by
  have native := valid_header_source_fmm_coneT_shared_ENTIRE_original_getters_source_evaluator_ALL_cache m positive state.selfcore.tables models.1.1.1.2.2.2.2.1.2.1
  refine ⟨native.1,⟨⟨?_,models.1.2⟩,models.2⟩,native.2.2⟩
  exact valid_header_source_shared_FMM_ENTIRE_replace_models (validHeaderSourceGlobalEffectsView state) models.1.1 _ native.2.1

theorem valid_header_source_global_fmm_fsp1_ENTIRE_source_native_observations_and_live_context {Other : Type}
    (c : Nat) (positive : 0<c) (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    let result := validHeaderSourceGlobalFMMFSP1Query c state
    ValidHeaderSourceFMMFSP1Eval c state.selfcore.tables (result.1,result.2.selfcore.tables) ∧
      ValidHeaderSourceGlobalClosedModels result.2 ∧
      ∀ observe,weightedTableObservation result.1 observe=standaloneValidHeaderFMMMarkedCountObservation (c-1)
        (fun key => standaloneValidHeaderFMMReturnCoreWeight c key observe) := by
  have native := valid_header_source_fmm_fsp1_ENTIRE_source_native_observations_ALL_cache c positive state.selfcore.tables models.1.1.1.2.2.2.2.1.2.1
  refine ⟨native.1,⟨⟨?_,models.1.2⟩,models.2⟩,native.2.2⟩
  exact valid_header_source_shared_FMM_ENTIRE_replace_models (validHeaderSourceGlobalEffectsView state) models.1.1 _ native.2.1

theorem valid_header_source_global_fmm_refined_ENTIRE_other_fields_frame {Other : Type}
    (m c : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) :
    ∀ updated∈[(validHeaderSourceGlobalFMMConeTQuery m state).2,(validHeaderSourceGlobalFMMFSP1Query c state).2],
      updated.selfcore.effects=state.selfcore.effects ∧ updated.selfcore.alphabet=state.selfcore.alphabet ∧
      updated.electionMemo=state.electionMemo ∧ updated.everywhere=state.everywhere ∧
      updated.robinson=state.robinson ∧ updated.t2m=state.t2m := by
  intro updated member
  rcases List.mem_cons.mp member with same | member
  · subst updated;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have same := List.mem_singleton.mp member
    subst updated;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive ValidHeaderSourceGlobalRefinedRequest where
  | caller (request : ValidHeaderSourceGlobalShellRequest)
  | coneT (m : Nat)
  | fsp1 (c : Nat)

def ValidHeaderSourceGlobalRefinedDomain : ValidHeaderSourceGlobalRefinedRequest → Prop
  | .caller request => ValidHeaderSourceGlobalShellDomain request
  | .coneT m => 0<m
  | .fsp1 c => 0<c

abbrev ValidHeaderSourceGlobalRefinedValue := Sum ValidHeaderSourceGlobalShellValue
  (Sum (FiniteWeightedTable Nat) StandaloneEverywhereDAGTable)

noncomputable def ValidHeaderSourceGlobalRefinedStepModels {Other : Type} :
    ValidHeaderSourceGlobalRefinedRequest → ValidHeaderSourceGlobalEffectsState Other →
      ValidHeaderSourceGlobalRefinedValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | .caller request,before,value,after => ∃ result,value=Sum.inl result ∧ ValidHeaderSourceGlobalShellStepModels request before result after
  | .coneT m,before,value,after => ∃ table,value=Sum.inr (Sum.inl table) ∧
      ValidHeaderSourceFMMConeTEval m (standaloneValidHeaderFMMSharedProject before.selfcore.tables)
        (table,standaloneValidHeaderFMMSharedProject after.selfcore.tables) ∧
      ∀ j,(table.lookup j).getD 0=flatMarkedConePortalNative m j
  | .fsp1 c,before,value,after => ∃ table,value=Sum.inr (Sum.inr table) ∧
      ValidHeaderSourceFMMFSP1Eval c before.selfcore.tables (table,after.selfcore.tables) ∧
      ∀ observe,weightedTableObservation table observe=standaloneValidHeaderFMMMarkedCountObservation (c-1)
        (fun key => standaloneValidHeaderFMMReturnCoreWeight c key observe)

def validHeaderSourceGlobalRefinedCallerQuery {Other : Type} : ValidHeaderSourceGlobalRefinedRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (ValidHeaderSourceGlobalRefinedValue × ValidHeaderSourceGlobalEffectsState Other)
  | .caller request,state => (validHeaderSourceGlobalShellCallerQuery request state).map (fun result => (Sum.inl result.1,result.2))
  | .coneT m,state => let result := validHeaderSourceGlobalFMMConeTQuery m state
      some (Sum.inr (Sum.inl result.1),result.2)
  | .fsp1 c,state => let result := validHeaderSourceGlobalFMMFSP1Query c state
      some (Sum.inr (Sum.inr result.1),result.2)

theorem valid_header_source_global_refined_callers_ENTIRE_source_original_counts_and_live_context {Other : Type}
    (request : ValidHeaderSourceGlobalRefinedRequest) (domain : ValidHeaderSourceGlobalRefinedDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ value updated, validHeaderSourceGlobalRefinedCallerQuery request state=some (value,updated) ∧
      ValidHeaderSourceGlobalRefinedStepModels request state value updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  cases request with
  | caller request =>
      obtain ⟨value,updated,run,counted,valid⟩ := valid_header_source_global_shell_callers_ENTIRE_source_products_and_live_context request domain state models
      exact ⟨_,updated,by rw [validHeaderSourceGlobalRefinedCallerQuery,run,Option.map_some],⟨value,rfl,counted⟩,valid⟩
  | coneT m =>
      have result := valid_header_source_global_fmm_coneT_ENTIRE_original_getters_source_and_live_context m domain state models
      exact ⟨_,_,rfl,⟨_,rfl,result.1,result.2.2⟩,result.2.1⟩
  | fsp1 c =>
      have result := valid_header_source_global_fmm_fsp1_ENTIRE_source_native_observations_and_live_context c domain state models
      exact ⟨_,_,rfl,⟨_,rfl,result.1,result.2.2⟩,result.2.1⟩

def validHeaderSourceGlobalRefinedRequests {Other : Type} : List ValidHeaderSourceGlobalRefinedRequest →
    ValidHeaderSourceGlobalEffectsState Other → Option (List ValidHeaderSourceGlobalRefinedValue × ValidHeaderSourceGlobalEffectsState Other)
  | [],state => some ([],state)
  | request::rest,state => (validHeaderSourceGlobalRefinedCallerQuery request state).bind
      (fun first => (validHeaderSourceGlobalRefinedRequests rest first.2).map (fun later => (first.1::later.1,later.2)))

inductive ValidHeaderSourceGlobalRefinedHistoryModels {Other : Type} : List ValidHeaderSourceGlobalRefinedRequest →
    ValidHeaderSourceGlobalEffectsState Other → List ValidHeaderSourceGlobalRefinedValue → ValidHeaderSourceGlobalEffectsState Other → Prop
  | nil (state : ValidHeaderSourceGlobalEffectsState Other) : ValidHeaderSourceGlobalRefinedHistoryModels [] state [] state
  | cons {request : ValidHeaderSourceGlobalRefinedRequest} {requests : List ValidHeaderSourceGlobalRefinedRequest}
      {before middle after : ValidHeaderSourceGlobalEffectsState Other}
      {value : ValidHeaderSourceGlobalRefinedValue} {values : List ValidHeaderSourceGlobalRefinedValue}
      (executed : validHeaderSourceGlobalRefinedCallerQuery request before=some (value,middle))
      (first : ValidHeaderSourceGlobalRefinedStepModels request before value middle)
      (later : ValidHeaderSourceGlobalRefinedHistoryModels requests middle values after) :
      ValidHeaderSourceGlobalRefinedHistoryModels (request::requests) before (value::values) after

theorem valid_header_source_global_refined_ENTIRE_ALL_mixed_source_original_counts_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalRefinedRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalRefinedDomain request)
    (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalClosedModels state) :
    ∃ values updated, validHeaderSourceGlobalRefinedRequests requests state=some (values,updated) ∧
      ValidHeaderSourceGlobalRefinedHistoryModels requests state values updated ∧ ValidHeaderSourceGlobalClosedModels updated := by
  induction requests generalizing state with
  | nil => exact ⟨[],state,rfl,.nil state,models⟩
  | cons request rest ih =>
      obtain ⟨first,next,run,counted,valid⟩ := valid_header_source_global_refined_callers_ENTIRE_source_original_counts_and_live_context request (domain request List.mem_cons_self) state models
      obtain ⟨later,updated,executed,total,lastModels⟩ := ih (fun request member => domain request (List.mem_cons_of_mem _ member)) next valid
      refine ⟨first::later,updated,?_,.cons run counted total,lastModels⟩
      rw [validHeaderSourceGlobalRefinedRequests,run,Option.bind_some,executed,Option.map_some]

theorem valid_header_source_global_refined_ENTIRE_ALL_cold_mixed_source_original_counts_and_live_context {Other : Type}
    (requests : List ValidHeaderSourceGlobalRefinedRequest) (domain : ∀ request∈requests,ValidHeaderSourceGlobalRefinedDomain request) :
    ∃ values updated, validHeaderSourceGlobalRefinedRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))=some (values,updated) ∧
      ValidHeaderSourceGlobalRefinedHistoryModels requests validHeaderSourceGlobalEffectsInitial values updated ∧ ValidHeaderSourceGlobalClosedModels updated :=
  valid_header_source_global_refined_ENTIRE_ALL_mixed_source_original_counts_and_live_context requests domain _
    valid_header_source_global_closed_ENTIRE_cold_models

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Exact source operands needed by BOTH refined P2 factors. This invariant
will be derived from actual SM3 stores and preserved on memo hits. -/
def ValidHeaderSourceFMMSM3KeySafe (n : Nat) (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) : Prop :=
  key.2.1+key.2.2.2.2.1+1≤n ∧ bitValue key.2.2.2.1≤key.1

def ValidHeaderSourceFMMSM3TableSafe (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) : Prop :=
  ∀ entry∈table,ValidHeaderSourceFMMSM3KeySafe n entry.1

def ValidHeaderSourceFMMSM3CacheSafe {Other : Type} (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Prop :=
  ∀ n table,cache.lookup ("sm3",n)=some (Sum.inr (Sum.inr (Sum.inl table))) → ValidHeaderSourceFMMSM3TableSafe n table

def ValidHeaderSourceFMMSafeModels {Other : Type} (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMSMCacheModels cache ∧ ValidHeaderSourceFMMSM3CacheSafe cache

theorem valid_header_source_fmm_sm3_add_ENTIRE_safe_keys (n : Nat)
    (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) (weight : Int) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (newKey : ValidHeaderSourceFMMSM3KeySafe n key) (oldKeys : ValidHeaderSourceFMMSM3TableSafe n table) :
    ValidHeaderSourceFMMSM3TableSafe n (standaloneValidHeaderFMMSingleSourceMarkedAdd key weight table) := by
  unfold standaloneValidHeaderFMMSingleSourceMarkedAdd
  split
  · exact oldKeys
  · exact weighted_table_insert_preserves_key_property (key,weight) table (ValidHeaderSourceFMMSM3KeySafe n) newKey oldKeys

theorem valid_header_source_fmm_sm3_degree_ENTIRE_safe_keys (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (hit : Bool) (d : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (budget : entry.1.2.1+entry.1.2.2.2+1≤n)
    (covered : (if entry.1.2.2.1=0 then 1 else bitValue hit)≤d) (oldKeys : ValidHeaderSourceFMMSM3TableSafe n table) :
    ValidHeaderSourceFMMSM3TableSafe n (standaloneValidHeaderFMMSingleSourceMarkedDegree n entry hit d table) := by
  unfold standaloneValidHeaderFMMSingleSourceMarkedDegree
  by_cases source : entry.1.2.2.1=0
  · rw [ite_eq_left source]
    apply valid_header_source_fmm_sm3_add_ENTIRE_safe_keys n _ _ table _ oldKeys
    exact ⟨budget,by simpa only [ValidHeaderSourceFMMSM3KeySafe,bitValue,ite_eq_left source] using covered⟩
  · rw [ite_eq_right source]
    apply valid_header_source_fmm_sm3_add_ENTIRE_safe_keys n _ _ table _ oldKeys
    exact ⟨budget,by simpa only [ite_eq_right source] using covered⟩

theorem valid_header_source_fmm_sm3_degrees_ENTIRE_safe_keys (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (hit : Bool) (degrees : List Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (budget : entry.1.2.1+entry.1.2.2.2+1≤n)
    (covered : ∀ d∈degrees,(if entry.1.2.2.1=0 then 1 else bitValue hit)≤d)
    (oldKeys : ValidHeaderSourceFMMSM3TableSafe n table) :
    ValidHeaderSourceFMMSM3TableSafe n (standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry hit degrees table) := by
  induction degrees generalizing table with
  | nil => exact oldKeys
  | cons d rest ih =>
    exact ih _ (fun d member => covered d (List.mem_cons_of_mem _ member))
      (valid_header_source_fmm_sm3_degree_ENTIRE_safe_keys n entry hit d table budget (covered d List.mem_cons_self) oldKeys)

theorem valid_header_source_fmm_sm3_item_ENTIRE_actual_graph_safe_keys (n : Nat) (positive : 0<n)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (physical : 0<markedDAGSourceSinkTable (n-1) entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2)
    (oldKeys : ValidHeaderSourceFMMSM3TableSafe n table) :
    ValidHeaderSourceFMMSM3TableSafe n (standaloneValidHeaderFMMSingleSourceMarkedItem n table entry) := by
  have sources := standalone_valid_header_fmm_marked_native_source_bounds (n-1) entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2 physical
  have budget : entry.1.2.1+entry.1.2.2.2+1≤n := by
    by_cases bound : entry.1.2.1+entry.1.2.2.2≤n-1
    · omega
    · have impossible := standalone_valid_header_fmm_marked_sink_monopoly_invalid (n-1) entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2 (by omega)
      omega
  unfold standaloneValidHeaderFMMSingleSourceMarkedItem
  by_cases source : entry.1.2.2.1=0
  · rw [ite_eq_left source]
    apply valid_header_source_fmm_sm3_degrees_ENTIRE_safe_keys n entry true _ table budget _ oldKeys
    intro d member
    obtain ⟨offset,inside,same⟩ := List.mem_map.mp member
    cases same
    rw [ite_eq_left source]
    omega
  · rw [ite_eq_right source]
    have each : ∀ hit current,ValidHeaderSourceFMMSM3TableSafe n current →
        ValidHeaderSourceFMMSM3TableSafe n (standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry hit
          ((List.range (n-(entry.1.1+bitValue hit))).map (fun i => entry.1.1+bitValue hit+i)) current) := by
      intro hit current safe
      apply valid_header_source_fmm_sm3_degrees_ENTIRE_safe_keys n entry hit _ current budget _ safe
      intro d member
      obtain ⟨offset,inside,same⟩ := List.mem_map.mp member
      cases same
      rw [ite_eq_right source]
      omega
    simp only [List.foldl_cons,List.foldl_nil]
    exact each true _ (each false table oldKeys)

theorem valid_header_source_fmm_sm3_produce_ENTIRE_actual_graph_safe_keys (n : Nat) (positive : 0<n)
    (child : StandaloneValidHeaderFMMMarkedTable) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (physical : ∀ entry∈child,0<markedDAGSourceSinkTable (n-1) entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2)
    (oldKeys : ValidHeaderSourceFMMSM3TableSafe n table) :
    ValidHeaderSourceFMMSM3TableSafe n (standaloneValidHeaderFMMSingleSourceMarkedProduce n child table) := by
  induction child generalizing table with
  | nil => exact oldKeys
  | cons entry rest ih =>
    exact ih _ (fun entry member => physical entry (List.mem_cons_of_mem _ member))
      (valid_header_source_fmm_sm3_item_ENTIRE_actual_graph_safe_keys n positive entry table (physical entry List.mem_cons_self) oldKeys)

theorem valid_header_source_fmm_sm3_fresh_ENTIRE_actual_child_safe_keys {Other : Type}
    (n : Nat) (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : StandaloneValidHeaderFMMSMCacheModels cache) :
    ValidHeaderSourceFMMSM3TableSafe n (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1 := by
  have child := standalone_valid_header_fmm_shared_m3_complete_models (n-1) cache models.1.2
  exact valid_header_source_fmm_sm3_produce_ENTIRE_actual_graph_safe_keys n positive _ [] child.2.1.2 (fun entry member => by cases member)

theorem valid_header_source_fmm_sm3_safe_ENTIRE_foreign_transport {Other : Type}
    (before after : StandaloneValidHeaderFMMSMSharedCache Other) (safe : ValidHeaderSourceFMMSM3CacheSafe before)
    (same : ∀ n,after.lookup ("sm3",n)=before.lookup ("sm3",n)) : ValidHeaderSourceFMMSM3CacheSafe after := by
  intro n table found
  rw [same n] at found
  exact safe n table found

theorem valid_header_source_fmm_m3_ENTIRE_preserves_SM3_safe_keys {Other : Type}
    (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (safe : ValidHeaderSourceFMMSM3CacheSafe cache) :
    ValidHeaderSourceFMMSM3CacheSafe (standaloneValidHeaderFMMSharedM3Query n cache).2 :=
  valid_header_source_fmm_sm3_safe_ENTIRE_foreign_transport _ _ safe (fun m =>
    valid_header_source_fmm_m3_ENTIRE_foreign_lookup n cache ("sm3",m) (by change "sm3"≠"d";decide) (by change "sm3"≠"m3";decide))

theorem valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_SM3_safe_keys {Other : Type}
    (state : StandaloneValidHeaderFMMSSDState) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (safe : ValidHeaderSourceFMMSM3CacheSafe cache) :
    ValidHeaderSourceFMMSM3CacheSafe (validHeaderSourceFMMSSDAssemble state cache) :=
  valid_header_source_fmm_sm3_safe_ENTIRE_foreign_transport _ _ safe (fun m =>
    valid_header_source_fmm_SSD_assemble_ENTIRE_foreign_lookup state cache ("sm3",m) (by change "sm3"≠"d";decide) (by change "sm3"≠"s";decide))

theorem valid_header_source_fmm_sm3_store_ENTIRE_other_lookup {Other : Type} (n : Nat)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (key : String × Nat) (different : key≠("sm3",n)) :
    (standaloneValidHeaderFMMSMStore n table cache).lookup key=cache.lookup key := by
  have filtered : (cache.filter (fun entry => entry.1!=("sm3",n))).lookup key=cache.lookup key := by
    induction cache with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨entryKey,payload⟩
      by_cases removed : entryKey=("sm3",n)
      · simp [removed,List.lookup_cons,beq_eq_false_iff_ne.mpr different,ih]
      · simp [removed,List.lookup_cons,ih]
  simp only [standaloneValidHeaderFMMSMStore,List.lookup_cons,beq_eq_false_iff_ne.mpr different,filtered]

theorem valid_header_source_fmm_sm3_store_ENTIRE_safe_keys {Other : Type} (n : Nat)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (tableSafe : ValidHeaderSourceFMMSM3TableSafe n table)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (safe : ValidHeaderSourceFMMSM3CacheSafe cache) :
    ValidHeaderSourceFMMSM3CacheSafe (standaloneValidHeaderFMMSMStore n table cache) := by
  intro m stored found
  by_cases same : m=n
  · subst m
    have equal : stored=table := by simpa only [standaloneValidHeaderFMMSMStore,List.lookup_cons,beq_self_eq_true,
      Option.some.injEq,Sum.inr.injEq,Sum.inl.injEq] using found.symm
    cases equal
    exact tableSafe
  · rw [valid_header_source_fmm_sm3_store_ENTIRE_other_lookup n table cache ("sm3",m) (by intro equal;exact same (Prod.mk.inj equal).2)] at found
    exact safe m stored found

theorem valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models {Other : Type}
    (n : Nat) (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    let result := standaloneValidHeaderFMMSMQuery n cache
    ValidHeaderSourceFMMSM3TableSafe n result.1 ∧ ValidHeaderSourceFMMSafeModels result.2 := by
  have counted := (standalone_valid_header_fmm_sm3_memo_query_models n positive cache models.1).2
  refine ⟨?_,counted,?_⟩
  all_goals
    cases found : cache.lookup ("sm3",n) with
    | none =>
      simp only [standaloneValidHeaderFMMSMQuery,found]
      first
      | exact valid_header_source_fmm_sm3_fresh_ENTIRE_actual_child_safe_keys n positive cache models.1
      | exact valid_header_source_fmm_sm3_store_ENTIRE_safe_keys n _
          (valid_header_source_fmm_sm3_fresh_ENTIRE_actual_child_safe_keys n positive cache models.1) _
          (valid_header_source_fmm_m3_ENTIRE_preserves_SM3_safe_keys (n-1) cache models.2)
    | some payload =>
      obtain ⟨table,equal,_⟩ := models.1.2 n payload found
      cases equal
      simp only [standaloneValidHeaderFMMSMQuery,found]
      first | exact models.2 n table found | exact models.2

theorem valid_header_source_fmm_ENTIRE_cold_safe_models {Other : Type} : ValidHeaderSourceFMMSafeModels (Other:=Other) [] :=
  ⟨standalone_valid_header_fmm_sm3_memo_cold_models,fun n table found => by cases found⟩


theorem valid_header_source_fmm_m3_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMSharedM3Query n cache).2 :=
  ⟨valid_header_source_fmm_m3_ENTIRE_full_namespace_models n cache models.1,
    valid_header_source_fmm_m3_ENTIRE_preserves_SM3_safe_keys n cache models.2⟩

theorem valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_safe_models {Other : Type}
    (state : StandaloneValidHeaderFMMSSDState) (stateModels : StandaloneValidHeaderFMMSSDCacheModels state)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (validHeaderSourceFMMSSDAssemble state cache) :=
  ⟨valid_header_source_fmm_SSD_assemble_ENTIRE_ALL_namespace_models state stateModels cache models.1,
    valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_SM3_safe_keys state cache models.2⟩

theorem valid_header_source_fmm_ssd_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (validHeaderSourceFMMSSDSharedQuery n cache).2 :=
  valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_safe_models _
    (standalone_valid_header_fmm_ssd_query_models n positive _ models.1.1.1.1).2.2 cache models

theorem valid_header_source_fmm_coneT_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (positive : 0<n) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (validHeaderSourceFMMConeTSharedQuery n cache).2 :=
  valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_safe_models _
    (standalone_valid_header_fmm_cone_degree_query_models n positive _ models.1.1.1.1 (fun _ => 0)).2.2 cache models

theorem valid_header_source_fmm_shell_ENTIRE_preserves_safe_models {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (delta : Int) (skipcone0 : Bool)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (validHeaderSourceFMMShellSharedQuery kg c delta skipcone0 cache).2 :=
  valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_safe_models _
    (valid_header_source_fmm_shell_ENTIRE_native_integer_and_source_evaluator kg c delta skipcone0 _ models.1.1.1.1).2.2.2 cache models

/-- These are exactly the signed source exponent and reduced-key subtraction,
proved for ACTUAL queried SM3 rows, before either P2 loop can evaluate them. -/
theorem valid_header_source_fmm_P2_ENTIRE_actual_SM3_integer_operands {Other : Type}
    (m : Nat) (positive : 0<m) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ∀ entry∈(standaloneValidHeaderFMMSMQuery m cache).1,
      (m:Int)-(entry.1.2.1:Int)-(entry.1.2.2.2.2.1:Int)-1=((m-entry.1.2.1-entry.1.2.2.2.2.1-1:Nat):Int) ∧
      (entry.1.1:Int)-(bitValue entry.1.2.2.2.1:Int)=((entry.1.1-bitValue entry.1.2.2.2.1:Nat):Int) := by
  have actual := valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models m positive cache models
  intro entry member
  have bounds := actual.1 entry member
  dsimp only [ValidHeaderSourceFMMSM3KeySafe] at bounds
  exact ⟨by omega,by omega⟩

inductive ValidHeaderSourceFMMP2Eval {Other : Type} : Nat → StandaloneValidHeaderFMMSMSharedCache Other →
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other → Prop
  | run (m : Nat) (positive : 0<m) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
      (child : ValidHeaderSourceFMMSM3Eval m cache (standaloneValidHeaderFMMSMQuery m cache).1 (standaloneValidHeaderFMMSMQuery m cache).2)
      (operands : ∀ entry∈(standaloneValidHeaderFMMSMQuery m cache).1,
        (m:Int)-(entry.1.2.1:Int)-(entry.1.2.2.2.2.1:Int)-1=((m-entry.1.2.1-entry.1.2.2.2.2.1-1:Nat):Int) ∧
        (entry.1.1:Int)-(bitValue entry.1.2.2.2.1:Int)=((entry.1.1-bitValue entry.1.2.2.2.1:Nat):Int)) :
      ValidHeaderSourceFMMP2Eval m cache (standaloneValidHeaderFMMP2Rows m (standaloneValidHeaderFMMSMQuery m cache).1 [],
        (standaloneValidHeaderFMMSMQuery m cache).2)

inductive ValidHeaderSourceFMMP2bMEval {Other : Type} : Nat → StandaloneValidHeaderFMMSMSharedCache Other →
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other → Prop
  | run (m : Nat) (positive : 0<m) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
      (child : ValidHeaderSourceFMMSM3Eval m cache (standaloneValidHeaderFMMSMQuery m cache).1 (standaloneValidHeaderFMMSMQuery m cache).2)
      (operands : ∀ entry∈(standaloneValidHeaderFMMSMQuery m cache).1,
        (m:Int)-(entry.1.2.1:Int)-(entry.1.2.2.2.2.1:Int)-1=((m-entry.1.2.1-entry.1.2.2.2.2.1-1:Nat):Int) ∧
        (entry.1.1:Int)-(bitValue entry.1.2.2.2.1:Int)=((entry.1.1-bitValue entry.1.2.2.2.1:Nat):Int)) :
      ValidHeaderSourceFMMP2bMEval m cache (standaloneValidHeaderFMMP2bMRows m (standaloneValidHeaderFMMSMQuery m cache).1 [],
        (standaloneValidHeaderFMMSMQuery m cache).2)

theorem valid_header_source_fmm_P2_ENTIRE_source_evaluator_iff {Other : Type} (m : Nat) (positive : 0<m)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache)
    (result : FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMP2Query m cache=result ↔ ValidHeaderSourceFMMP2Eval m cache result := by
  constructor
  · intro same
    rw [←same]
    exact .run m positive cache
      (valid_header_source_fmm_sm3_ENTIRE_original_counts_source_evaluator_and_all_cache m positive cache models.1).1
      (valid_header_source_fmm_P2_ENTIRE_actual_SM3_integer_operands m positive cache models)
  · intro execution
    cases execution
    rfl

theorem valid_header_source_fmm_P2bM_ENTIRE_source_evaluator_iff {Other : Type} (m : Nat) (positive : 0<m)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache)
    (result : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMP2bMQuery m cache=result ↔ ValidHeaderSourceFMMP2bMEval m cache result := by
  constructor
  · intro same
    rw [←same]
    exact .run m positive cache
      (valid_header_source_fmm_sm3_ENTIRE_original_counts_source_evaluator_and_all_cache m positive cache models.1).1
      (valid_header_source_fmm_P2_ENTIRE_actual_SM3_integer_operands m positive cache models)
  · intro execution
    cases execution
    rfl

theorem valid_header_source_fmm_P2_ENTIRE_original_graph_shooter_getters_source_ALL_cache {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    let result := standaloneValidHeaderFMMP2Query (k+2) cache
    ValidHeaderSourceFMMP2Eval (k+2) cache result ∧ ValidHeaderSourceFMMSafeModels result.2 ∧
      ∀ q,(result.1.lookup q).getD 0=
        (finiteCardinality ⟨subtypeListing (flatMarkedP2WholeShooterListing k) (fun code =>
          graphInDegree (sumListing unitListing (optionListing (finListing k))) code.1.val.val.val (.inr none)=q)⟩:Int) := by
  refine ⟨(valid_header_source_fmm_P2_ENTIRE_source_evaluator_iff (k+2) (by omega) cache models _).mp rfl,
    (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models (k+2) (by omega) cache models).2,?_⟩
  intro q
  rw [valid_header_source_fmm_ENTIRE_literal_dictionary_lookup]
  exact standalone_valid_header_fmm_P2_query_ALL_literal_q_default_dictionary k cache models.1 q

theorem valid_header_source_fmm_P2bM_ENTIRE_original_graph_shooter_observation_source_ALL_cache {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    let result := standaloneValidHeaderFMMP2bMQuery (k+2) cache
    ValidHeaderSourceFMMP2bMEval (k+2) cache result ∧ ValidHeaderSourceFMMSafeModels result.2 ∧
      ∀ observe,weightedTableObservation result.1 observe=
        ((flatMarkedP2WholeShooterListing k).elements.map (fun code =>
          observe (flatMarkedP2bMPhysicalSourceKey (optionListing (finListing k)) none code.1 code.2))).sum :=
  ⟨(valid_header_source_fmm_P2bM_ENTIRE_source_evaluator_iff (k+2) (by omega) cache models _).mp rfl,
    (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models (k+2) (by omega) cache models).2,
    fun observe => (standalone_valid_header_fmm_P2bM_query_WHOLE_literal_graph_shooter_count k cache models.1 observe).1⟩


theorem valid_header_source_fmm_P2bM_ENTIRE_original_ALL_triple_getters_source_ALL_cache {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    let result := standaloneValidHeaderFMMP2bMQuery (k+2) cache
    ValidHeaderSourceFMMP2bMEval (k+2) cache result ∧ ValidHeaderSourceFMMSafeModels result.2 ∧
      ∀ key,(result.1.lookup key).getD 0=
        (selectionSize (flatMarkedP2WholeShooterListing k).elements (fun code =>
          flatMarkedP2bMPhysicalSourceKey (optionListing (finListing k)) none code.1 code.2=key):Int) :=
  ⟨(valid_header_source_fmm_P2bM_ENTIRE_source_evaluator_iff (k+2) (by omega) cache models _).mp rfl,
    (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models (k+2) (by omega) cache models).2,
    standalone_valid_header_fmm_P2bM_query_ALL_triple_native_default0_getters k cache models.1⟩

/-- Actual private helper calls, including all valid positive sizes (1+k).
There is no count callback or grammar premise in this execution language. -/
inductive ValidHeaderSourceFMMPrimitiveRequest where
  | m3 (n : Nat)
  | ssd (k : Nat)
  | sm3 (k : Nat)
  | coneT (k : Nat)
  | fsp1 (k : Nat)
  | shell (kg : List (Nat × Nat)) (c : Nat) (delta : Int) (skipcone0 : Bool)
  | p2 (k : Nat)
  | p2bM (k : Nat)

def validHeaderSourceFMMPrimitiveCacheQuery {Other : Type} : ValidHeaderSourceFMMPrimitiveRequest →
    StandaloneValidHeaderFMMSMSharedCache Other → StandaloneValidHeaderFMMSMSharedCache Other
  | .m3 n,cache => (standaloneValidHeaderFMMSharedM3Query n cache).2
  | .ssd k,cache => (validHeaderSourceFMMSSDSharedQuery (1+k) cache).2
  | .sm3 k,cache => (standaloneValidHeaderFMMSMQuery (1+k) cache).2
  | .coneT k,cache => (validHeaderSourceFMMConeTSharedQuery (1+k) cache).2
  | .fsp1 k,cache => (standaloneValidHeaderFMMReturnCoreQuery (1+k) cache).2
  | .shell kg c delta skipcone0,cache => (validHeaderSourceFMMShellSharedQuery kg c delta skipcone0 cache).2
  | .p2 k,cache => (standaloneValidHeaderFMMP2Query (1+k) cache).2
  | .p2bM k,cache => (standaloneValidHeaderFMMP2bMQuery (1+k) cache).2

theorem valid_header_source_fmm_primitive_ENTIRE_actual_calls_preserve_safe_models {Other : Type}
    (request : ValidHeaderSourceFMMPrimitiveRequest) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (validHeaderSourceFMMPrimitiveCacheQuery request cache) := by
  cases request with
  | m3 n => exact valid_header_source_fmm_m3_ENTIRE_preserves_safe_models n cache models
  | ssd k => exact valid_header_source_fmm_ssd_ENTIRE_preserves_safe_models (1+k) (by omega) cache models
  | sm3 k => exact (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models (1+k) (by omega) cache models).2
  | coneT k => exact valid_header_source_fmm_coneT_ENTIRE_preserves_safe_models (1+k) (by omega) cache models
  | fsp1 k => exact valid_header_source_fmm_m3_ENTIRE_preserves_safe_models (1+k-1) cache models
  | shell kg c delta skipcone0 => exact valid_header_source_fmm_shell_ENTIRE_preserves_safe_models kg c delta skipcone0 cache models
  | p2 k => exact (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models (1+k) (by omega) cache models).2
  | p2bM k => exact (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models (1+k) (by omega) cache models).2

/-- Reachability in the actual shared dictionary, starting empty. Its
invariant is a theorem below, not a constructor premise. -/
inductive ValidHeaderSourceFMMSafeReachable {Other : Type} : StandaloneValidHeaderFMMSMSharedCache Other → Prop
  | cold : ValidHeaderSourceFMMSafeReachable []
  | step (request : ValidHeaderSourceFMMPrimitiveRequest) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
      (earlier : ValidHeaderSourceFMMSafeReachable cache) :
      ValidHeaderSourceFMMSafeReachable (validHeaderSourceFMMPrimitiveCacheQuery request cache)

theorem valid_header_source_fmm_reachable_ENTIRE_derive_original_models_and_safe_keys {Other : Type}
    {cache : StandaloneValidHeaderFMMSMSharedCache Other} (reached : ValidHeaderSourceFMMSafeReachable cache) :
    ValidHeaderSourceFMMSafeModels cache := by
  induction reached with
  | cold => exact valid_header_source_fmm_ENTIRE_cold_safe_models
  | step request cache earlier ih => exact valid_header_source_fmm_primitive_ENTIRE_actual_calls_preserve_safe_models request cache ih

def validHeaderSourceFMMPrimitiveRequests {Other : Type} : List ValidHeaderSourceFMMPrimitiveRequest →
    StandaloneValidHeaderFMMSMSharedCache Other → StandaloneValidHeaderFMMSMSharedCache Other
  | [],cache => cache
  | request::rest,cache => validHeaderSourceFMMPrimitiveRequests rest (validHeaderSourceFMMPrimitiveCacheQuery request cache)

theorem valid_header_source_fmm_primitive_histories_ENTIRE_ALL_actual_emitted_cache_keys {Other : Type}
    (requests : List ValidHeaderSourceFMMPrimitiveRequest) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (reached : ValidHeaderSourceFMMSafeReachable cache) :
    ValidHeaderSourceFMMSafeReachable (validHeaderSourceFMMPrimitiveRequests requests cache) ∧
      ValidHeaderSourceFMMSafeModels (validHeaderSourceFMMPrimitiveRequests requests cache) := by
  have reachable : ValidHeaderSourceFMMSafeReachable (validHeaderSourceFMMPrimitiveRequests requests cache) := by
    induction requests generalizing cache with
    | nil => exact reached
    | cons request rest ih => exact ih _ (.step request cache reached)
  exact ⟨reachable,valid_header_source_fmm_reachable_ENTIRE_derive_original_models_and_safe_keys reachable⟩

/-- The actual helper history supplies every cache/key premise; P2 then
executes its REAL SM3 callee and retains its exact original full-q counts. -/
theorem valid_header_source_fmm_P2_ENTIRE_ALL_cold_helper_histories_source_original_getters {Other : Type}
    (requests : List ValidHeaderSourceFMMPrimitiveRequest) (k : Nat) :
    let cache := validHeaderSourceFMMPrimitiveRequests (Other:=Other) requests []
    let result := standaloneValidHeaderFMMP2Query (k+2) cache
    ValidHeaderSourceFMMP2Eval (k+2) cache result ∧ ValidHeaderSourceFMMSafeModels result.2 ∧
      ∀ q,(result.1.lookup q).getD 0=
        (finiteCardinality ⟨subtypeListing (flatMarkedP2WholeShooterListing k) (fun code =>
          graphInDegree (sumListing unitListing (optionListing (finListing k))) code.1.val.val.val (.inr none)=q)⟩:Int) :=
  valid_header_source_fmm_P2_ENTIRE_original_graph_shooter_getters_source_ALL_cache k _
    (valid_header_source_fmm_primitive_histories_ENTIRE_ALL_actual_emitted_cache_keys requests [] .cold).2

theorem valid_header_source_fmm_P2bM_ENTIRE_ALL_cold_helper_histories_source_original_triple_getters {Other : Type}
    (requests : List ValidHeaderSourceFMMPrimitiveRequest) (k : Nat) :
    let cache := validHeaderSourceFMMPrimitiveRequests (Other:=Other) requests []
    let result := standaloneValidHeaderFMMP2bMQuery (k+2) cache
    ValidHeaderSourceFMMP2bMEval (k+2) cache result ∧ ValidHeaderSourceFMMSafeModels result.2 ∧
      ∀ key,(result.1.lookup key).getD 0=
        (selectionSize (flatMarkedP2WholeShooterListing k).elements (fun code =>
          flatMarkedP2bMPhysicalSourceKey (optionListing (finListing k)) none code.1 code.2=key):Int) :=
  valid_header_source_fmm_P2bM_ENTIRE_original_ALL_triple_getters_source_ALL_cache k _
    (valid_header_source_fmm_primitive_histories_ENTIRE_ALL_actual_emitted_cache_keys requests [] .cold).2

/-- The history updates only the EXISTING live FMM field. Embedding complete
original FL/A/Is/M and public callers into these histories remains a separate
required clause; no raw/public support preservation is assumed here. -/
def validHeaderSourceGlobalFMMPrimitiveQuery {Other : Type} (request : ValidHeaderSourceFMMPrimitiveRequest)
    (state : ValidHeaderSourceGlobalEffectsState Other) : ValidHeaderSourceGlobalEffectsState Other :=
  {state with selfcore:={state.selfcore with tables:=validHeaderSourceFMMPrimitiveCacheQuery request state.selfcore.tables}}

theorem valid_header_source_global_fmm_primitive_ENTIRE_original_models_and_reachable_keys {Other : Type}
    (request : ValidHeaderSourceFMMPrimitiveRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalClosedModels state) (reached : ValidHeaderSourceFMMSafeReachable state.selfcore.tables) :
    let result := validHeaderSourceGlobalFMMPrimitiveQuery request state
    ValidHeaderSourceGlobalClosedModels result ∧ ValidHeaderSourceFMMSafeReachable result.selfcore.tables := by
  have safe := valid_header_source_fmm_primitive_ENTIRE_actual_calls_preserve_safe_models request state.selfcore.tables
    (valid_header_source_fmm_reachable_ENTIRE_derive_original_models_and_safe_keys reached)
  refine ⟨⟨⟨?_,models.1.2⟩,models.2⟩,.step request state.selfcore.tables reached⟩
  exact valid_header_source_shared_FMM_ENTIRE_replace_models (validHeaderSourceGlobalEffectsView state) models.1.1 _ safe.1

theorem valid_header_source_global_fmm_primitive_ENTIRE_other_fields_frame {Other : Type}
    (request : ValidHeaderSourceFMMPrimitiveRequest) (state : ValidHeaderSourceGlobalEffectsState Other) :
    let updated := validHeaderSourceGlobalFMMPrimitiveQuery request state
    updated.selfcore.effects=state.selfcore.effects ∧ updated.selfcore.alphabet=state.selfcore.alphabet ∧
      updated.electionMemo=state.electionMemo ∧ updated.everywhere=state.everywhere ∧
      updated.robinson=state.robinson ∧ updated.t2m=state.t2m := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end ReducibleFlow.Formal


set_option autoImplicit false
namespace ReducibleFlow.Formal

theorem valid_header_source_fmm_FL_ENTIRE_preserves_safe_models {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMSharedMarkedQuery n cache).2 :=
  valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_safe_models _
    (standalone_valid_header_fmm_marked_query_models n _ models.1.1.1.1).2 cache models

theorem valid_header_source_fmm_A_ENTIRE_preserves_safe_models {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMASharedQuery s cache).2 :=
  valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_safe_models _
    (standalone_valid_header_fmm_A_query_native s 0 _ models.1.1.1.1).2 cache models

/-- The actual shared Is core stage: M3 first, all ordered completion rows,
then the genuine D/S assembly. No desired-shape premise is required here. -/
theorem valid_header_source_fmm_Is_core_ENTIRE_preserves_safe_models {Other : Type}
    (kg : List (Nat × Nat)) (c mult : Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMSharedIsCoreQuery kg c mult table cache).2 := by
  have child := valid_header_source_fmm_m3_ENTIRE_preserves_safe_models (c-1) cache models
  have rows := standalone_valid_header_fmm_Is_core_rows_query_models kg c mult
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table
    (standaloneValidHeaderFMMSharedProject (standaloneValidHeaderFMMReturnCoreQuery c cache).2) child.1.1.1.1 (fun _ => 0)
  exact valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_safe_models _ rows.2 _ child

theorem valid_header_source_fmm_Is_core_shape_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache).2 := by
  unfold standaloneValidHeaderFMMIsCoreShapeQuery
  split
  · exact valid_header_source_fmm_Is_core_ENTIRE_preserves_safe_models _ _ _ table cache models
  · exact models

theorem valid_header_source_fmm_Is_last_loop_ENTIRE_preserves_safe_models {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMSharedIsLastLoopQuery kg c cache).2 :=
  ⟨(standalone_valid_header_fmm_shared_Is_last_loop_joint_sm3_models kg c cache models.1).2,
    valid_header_source_fmm_sm3_safe_ENTIRE_foreign_transport _ _ models.2 (fun m =>
      standalone_valid_header_fmm_shared_Is_last_loop_foreign_lookup kg c cache ("sm3",m)
        (by change "sm3"≠"d";decide) (by change "sm3"≠"s";decide))⟩

theorem valid_header_source_fmm_M_last_loop_ENTIRE_preserves_safe_models {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMSharedMLastLoopQuery kg c cache).2 :=
  ⟨(standalone_valid_header_fmm_shared_M_last_loop_joint_sm3_models kg c cache models.1).2,
    valid_header_source_fmm_sm3_safe_ENTIRE_foreign_transport _ _ models.2 (fun m =>
      standalone_valid_header_fmm_shared_M_last_loop_foreign_lookup kg c cache ("sm3",m)
        (by change "sm3"≠"d";decide) (by change "sm3"≠"s";decide))⟩

theorem valid_header_source_fmm_Is_last_rows_ENTIRE_preserves_safe_models {Other : Type}
    (kg : List (Nat × Nat)) (c lastConeSize mult : Nat) (positive : 0<lastConeSize) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMIsLastRowsQuery kg c lastConeSize mult table cache).2 :=
  (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models lastConeSize positive _
    (valid_header_source_fmm_Is_last_loop_ENTIRE_preserves_safe_models kg c cache models)).2

theorem valid_header_source_fmm_M_last_rows_ENTIRE_preserves_safe_models {Other : Type}
    (kg : List (Nat × Nat)) (c lastConeSize mult : Nat) (positive : 0<lastConeSize)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMLastRowsQuery kg c lastConeSize mult cone table cache).2 :=
  (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models lastConeSize positive _
    (valid_header_source_fmm_M_last_loop_ENTIRE_preserves_safe_models kg c cache models)).2

theorem valid_header_source_fmm_core_coefficient_ENTIRE_preserves_safe_models {Other : Type}
    (c : Nat) (positive : 0<c) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache).2 :=
  ⟨(standalone_valid_header_fmm_M_last_core_coefficient_models c positive cache models.1).2,
    valid_header_source_fmm_sm3_safe_ENTIRE_foreign_transport _ _ models.2 (fun m =>
      standalone_valid_header_fmm_M_last_core_coefficient_foreign_lookup c cache ("sm3",m)
        (by change "sm3"≠"d";decide) (by change "sm3"≠"s";decide))⟩

theorem valid_header_source_fmm_M_single_coefficient_ENTIRE_preserves_safe_models {Other : Type}
    (g c : Nat) (positive : 0<c) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMSingleCoefficientQuery g c cache).2 :=
  ⟨(standalone_valid_header_fmm_M_single_coefficient_query_models g c positive cache models.1).2,
    valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_SM3_safe_keys
      (standaloneValidHeaderFMMYQuery g c
        ⟨(standaloneEverywhereFlatStrongQuery c (standaloneValidHeaderFMMSharedProject cache).dag).2,
          (standaloneValidHeaderFMMSharedProject cache).ssd⟩).2 cache models.2⟩

theorem valid_header_source_fmm_M_single_rows_ENTIRE_preserves_safe_models {Other : Type}
    (n k g c : Nat) (positive : 0<c) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMSingleRowsQuery n k g c table cache).2 :=
  (valid_header_source_fmm_sm3_ENTIRE_query_safe_keys_and_ALL_models (1+k) (by omega) _
    (valid_header_source_fmm_M_single_coefficient_ENTIRE_preserves_safe_models g c positive cache models)).2

theorem valid_header_source_fmm_M_last_shared_rows_ENTIRE_preserves_safe_models {Other : Type}
    (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat) (positive : 0<c)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMLastSharedRowsQuery n a b rest k g c cone table cache).2 :=
  valid_header_source_fmm_M_last_rows_ENTIRE_preserves_safe_models _ c (1+k) _ (by omega) cone table _
    (valid_header_source_fmm_core_coefficient_ENTIRE_preserves_safe_models c positive cache models)

theorem valid_header_source_fmm_M_last_shared_shape_ENTIRE_preserves_safe_models {Other : Type}
    (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat) (positive : 0<c)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMLastSharedShapeQuery n a b rest k g c cone table cache).2 := by
  unfold standaloneValidHeaderFMMMLastSharedShapeQuery
  split
  · exact valid_header_source_fmm_M_last_shared_rows_ENTIRE_preserves_safe_models n a b rest k g c positive cone table cache models
  · exact models

/-- ONE first-T call followed by the actual guarded core rows, retaining the
same live shared dictionary at each stage. -/
theorem valid_header_source_fmm_M_prepared_ENTIRE_preserves_safe_models {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache).2.2 := by
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) (standaloneValidHeaderFMMSharedProject cache)
  let prepared := validHeaderSourceFMMSSDAssemble coned.2 cache
  have first : ValidHeaderSourceFMMSafeModels prepared := valid_header_source_fmm_coneT_ENTIRE_preserves_safe_models (1+k) (by omega) cache models
  by_cases active : 2≤c
  · have cores := valid_header_source_fmm_m3_ENTIRE_preserves_safe_models (c-1) prepared first
    have rows := standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c
      ((flatMarkedLabelsNative (n-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) coned.1
      (standaloneValidHeaderFMMReturnCoreQuery c prepared).1 table
      (standaloneValidHeaderFMMSharedProject (standaloneValidHeaderFMMReturnCoreQuery c prepared).2) cores.1.1.1.1 (fun _ => 0)
    unfold standaloneValidHeaderFMMMShapePreparedQuery
    rw [ite_eq_left active]
    exact valid_header_source_fmm_SSD_assemble_ENTIRE_preserves_safe_models _ rows.2 _ cores
  · unfold standaloneValidHeaderFMMMShapePreparedQuery
    rw [ite_eq_right active]
    exact first

theorem valid_header_source_fmm_M_shape_ENTIRE_preserves_safe_models {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (positive : 0<c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMShapeQuery n k g rest c table cache).2 := by
  have first := valid_header_source_fmm_M_prepared_ENTIRE_preserves_safe_models n k g rest c table cache models
  unfold standaloneValidHeaderFMMMShapeQuery
  generalize same : standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache=prepared at first ⊢
  dsimp only
  split
  · split
    · exact valid_header_source_fmm_M_single_rows_ENTIRE_preserves_safe_models n k g c positive prepared.2.1 prepared.2.2 first
    · exact first
  · exact valid_header_source_fmm_M_last_shared_shape_ENTIRE_preserves_safe_models n k g _ _ _ c positive prepared.1 prepared.2.1 prepared.2.2 first


theorem valid_header_source_fmm_Is_last_shape_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (shape : List (Nat × Nat) × Nat) (positive : 0<shape.2) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMIsLastShapeQuery n shape table cache).2 := by
  change ValidHeaderSourceFMMSafeModels ((match shape.1.reverse with
    | [] => (table,cache)
    | (k,g)::reversedFront => if 1≤k then
      let core := standaloneValidHeaderFMMMLastCoreCoefficientQuery shape.2 cache
      standaloneValidHeaderFMMIsLastRowsQuery shape.1 shape.2 (1+k)
        ((flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups reversedFront.reverse k g shape.2)).getD 0*core.1) table core.2
      else (table,cache)).2)
  have first := valid_header_source_fmm_core_coefficient_ENTIRE_preserves_safe_models shape.2 positive cache models
  generalize same : standaloneValidHeaderFMMMLastCoreCoefficientQuery shape.2 cache=core at first ⊢
  split
  · exact models
  · rename_i k g reversedFront equation
    split
    · exact valid_header_source_fmm_Is_last_rows_ENTIRE_preserves_safe_models shape.1 shape.2 (1+k) _ (by omega) table core.2 first
    · exact models

theorem valid_header_source_fmm_Is_shape_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (shape : List (Nat × Nat) × Nat) (positive : 0<shape.2) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMIsShapeQuery n shape table cache).2 :=
  valid_header_source_fmm_Is_last_shape_ENTIRE_preserves_safe_models n shape positive _ _
    (valid_header_source_fmm_Is_core_shape_ENTIRE_preserves_safe_models n shape table cache models)

theorem valid_header_source_fmm_Is_shapes_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (shapes : List (List (Nat × Nat) × Nat)) (positive : ∀ shape∈shapes,0<shape.2)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMIsShapesQuery n shapes table cache).2 := by
  induction shapes generalizing table cache with
  | nil => exact models
  | cons shape rest ih =>
    exact ih (fun shape member => positive shape (List.mem_cons_of_mem _ member)) _ _
      (valid_header_source_fmm_Is_shape_ENTIRE_preserves_safe_models n shape (positive shape List.mem_cons_self) table cache models)

/-- Positivity is DERIVED at every actual enumerated shape; public Is size0
and all guarded branches are retained, not replaced by a caller hypothesis. -/
theorem valid_header_source_fmm_Is_ENTIRE_actual_all_sizes_preserve_safe_models {Other : Type}
    (s : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMIsBranchesQuery s [] cache).2 :=
  valid_header_source_fmm_Is_shapes_ENTIRE_preserves_safe_models (s+2) (flatMarkedShapes (s+2))
    (fun shape member => ((flat_marked_shapes_mem_iff (s+2) shape.1 shape.2).mp member).2.1) [] cache models

theorem valid_header_source_fmm_M_shape_item_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (shape : List (Nat × Nat) × Nat) (positive : 0<shape.2)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMShapeItemQuery n shape table cache).2 := by
  unfold standaloneValidHeaderFMMMShapeItemQuery
  split
  · exact models
  · exact valid_header_source_fmm_M_shape_ENTIRE_preserves_safe_models n _ _ _ shape.2 positive table cache models

theorem valid_header_source_fmm_M_shapes_ENTIRE_preserves_safe_models {Other : Type}
    (n : Nat) (shapes : List (List (Nat × Nat) × Nat)) (positive : ∀ shape∈shapes,0<shape.2)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMShapesQuery n shapes table cache).2 := by
  induction shapes generalizing table cache with
  | nil => exact models
  | cons shape rest ih =>
    exact ih (fun shape member => positive shape (List.mem_cons_of_mem _ member)) _ _
      (valid_header_source_fmm_M_shape_item_ENTIRE_preserves_safe_models n shape (positive shape List.mem_cons_self) table cache models)

theorem valid_header_source_fmm_M_ENTIRE_actual_DEPTH_FIRST_preserves_safe_models {Other : Type}
    (s : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderFMMMQuery s cache).2 := by
  unfold standaloneValidHeaderFMMMQuery
  rw [flat_marked_shapes_source_port]
  exact valid_header_source_fmm_M_shapes_ENTIRE_preserves_safe_models (s+3) (flatMarkedShapes (s+3))
    (fun shape member => ((flat_marked_shapes_mem_iff (s+3) shape.1 shape.2).mp member).2.1) [] cache models

theorem valid_header_source_fmm_FS_ENTIRE_preserves_safe_models {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (standaloneValidHeaderSelfcoreFSSharedQuery s cache).2 :=
  ⟨(standalone_valid_header_selfcore_FS_WHOLE_count_and_SM_models s cache models.1).2,
    valid_header_source_fmm_sm3_safe_ENTIRE_foreign_transport _ _ models.2 (fun m =>
      standalone_valid_header_selfcore_FS_foreign_lookup s cache ("sm3",m)
        (by change "sm3"≠"d";decide) (by change "sm3"≠"s";decide))⟩

/-- Exact five-kind producer dispatch on the original common FMM field.
All actual shape-derived domains are discharged above. Unknown kinds retain
None and own-memo hits are handled separately by the caller below. -/
theorem valid_header_source_selfcore_alphabet_body_ENTIRE_actual_safe_models {Other : Type}
    (kind : String) (s : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (models : ValidHeaderSourceFMMSafeModels cache) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (updated : StandaloneValidHeaderFMMSMSharedCache Other)
    (ran : standaloneValidHeaderSelfcoreAlphabetBody kind s cache=some (value,updated)) :
    ValidHeaderSourceFMMSafeModels updated := by
  unfold standaloneValidHeaderSelfcoreAlphabetBody at ran
  split at ran
  · cases ran
    exact valid_header_source_fmm_A_ENTIRE_preserves_safe_models s cache models
  · split at ran
    · cases ran
      exact valid_header_source_fmm_M_ENTIRE_actual_DEPTH_FIRST_preserves_safe_models s cache models
    · split at ran
      · cases ran
        exact valid_header_source_fmm_Is_ENTIRE_actual_all_sizes_preserve_safe_models s cache models
      · split at ran
        · cases ran
          exact valid_header_source_fmm_FS_ENTIRE_preserves_safe_models s cache models
        · split at ran
          · cases ran
            exact valid_header_source_fmm_FL_ENTIRE_preserves_safe_models s cache models
          · cases ran


/-- The source's own closed-key hit occurs BEFORE kind validation. Every
successful miss uses the complete five-kind body proved safe above. -/
theorem valid_header_source_selfcore_closed_ENTIRE_ALL_kinds_preserve_FMM_safe_models {Other : Type}
    (kind : String) (s : Nat) (alphabet : StandaloneValidHeaderSelfcoreAlphabetState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (models : ValidHeaderSourceFMMSafeModels cache) :
    ValidHeaderSourceFMMSafeModels (validHeaderSourceSelfcoreClosedQuery kind s alphabet cache).2.2 := by
  unfold validHeaderSourceSelfcoreClosedQuery
  cases found : alphabet.lookup ("closed",kind,s) with
  | some value => exact models
  | none =>
    cases body : standaloneValidHeaderSelfcoreAlphabetBody kind s cache with
    | none => exact models
    | some result =>
      exact valid_header_source_selfcore_alphabet_body_ENTIRE_actual_safe_models kind s cache models result.1 result.2 body

/-- Original global models AND the newly derived source-key invariant, on the
same original FMM field. The complete initial state proves both below. -/
def ValidHeaderSourceGlobalSafeModels {Other : Type} (state : ValidHeaderSourceGlobalEffectsState Other) : Prop :=
  ValidHeaderSourceGlobalClosedModels state ∧ ValidHeaderSourceFMMSM3CacheSafe state.selfcore.tables

theorem valid_header_source_global_ENTIRE_cold_safe_models {Other : Type} :
    ValidHeaderSourceGlobalSafeModels (validHeaderSourceGlobalEffectsInitial (Other:=Other)) :=
  ⟨valid_header_source_global_closed_ENTIRE_cold_models,(valid_header_source_fmm_ENTIRE_cold_safe_models (Other:=Other)).2⟩

theorem valid_header_source_global_raw_closed_ENTIRE_original_counts_and_safe_cache {Other : Type}
    (kind : String) (s : Nat) (state : ValidHeaderSourceGlobalEffectsState Other) (models : ValidHeaderSourceGlobalSafeModels state) :
    let result := validHeaderSourceGlobalRawClosedQuery kind s state
    ValidHeaderSourceSelfcoreClosedResultModels kind s result.1 ∧ ValidHeaderSourceGlobalSafeModels result.2 := by
  have original := valid_header_source_global_raw_closed_ENTIRE_original_counts_context_and_provenance kind s state models.1
  have safe := valid_header_source_selfcore_closed_ENTIRE_ALL_kinds_preserve_FMM_safe_models kind s state.selfcore.alphabet state.selfcore.tables
    ⟨models.1.1.1.1.2.2.2.2.1.2.1,models.2⟩
  exact ⟨original.1,original.2,safe.2⟩

theorem valid_header_source_global_primitive_ENTIRE_preserves_safe_models {Other : Type}
    (request : ValidHeaderSourceFMMPrimitiveRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalSafeModels state) :
    ValidHeaderSourceGlobalSafeModels (validHeaderSourceGlobalFMMPrimitiveQuery request state) := by
  have safe := valid_header_source_fmm_primitive_ENTIRE_actual_calls_preserve_safe_models request state.selfcore.tables
    ⟨models.1.1.1.1.2.2.2.2.1.2.1,models.2⟩
  refine ⟨⟨⟨?_,models.1.1.2⟩,models.1.2⟩,safe.2⟩
  exact valid_header_source_shared_FMM_ENTIRE_replace_models (validHeaderSourceGlobalEffectsView state) models.1.1.1 _ safe.1

inductive ValidHeaderSourceGlobalClosedSafeRequest where
  | closed (kind : String) (s : Nat)
  | helper (request : ValidHeaderSourceFMMPrimitiveRequest)

def validHeaderSourceGlobalClosedSafeQuery {Other : Type} : ValidHeaderSourceGlobalClosedSafeRequest →
    ValidHeaderSourceGlobalEffectsState Other → ValidHeaderSourceGlobalEffectsState Other
  | .closed kind s,state => (validHeaderSourceGlobalRawClosedQuery kind s state).2
  | .helper request,state => validHeaderSourceGlobalFMMPrimitiveQuery request state

theorem valid_header_source_global_closed_safe_callers_ENTIRE_original_models_and_keys {Other : Type}
    (request : ValidHeaderSourceGlobalClosedSafeRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalSafeModels state) :
    ValidHeaderSourceGlobalSafeModels (validHeaderSourceGlobalClosedSafeQuery request state) := by
  cases request with
  | closed kind s => exact (valid_header_source_global_raw_closed_ENTIRE_original_counts_and_safe_cache kind s state models).2
  | helper request => exact valid_header_source_global_primitive_ENTIRE_preserves_safe_models request state models

def validHeaderSourceGlobalClosedSafeRequests {Other : Type} : List ValidHeaderSourceGlobalClosedSafeRequest →
    ValidHeaderSourceGlobalEffectsState Other → ValidHeaderSourceGlobalEffectsState Other
  | [],state => state
  | request::rest,state => validHeaderSourceGlobalClosedSafeRequests rest (validHeaderSourceGlobalClosedSafeQuery request state)

theorem valid_header_source_global_closed_safe_histories_ENTIRE_ALL_actual_models_and_keys {Other : Type}
    (requests : List ValidHeaderSourceGlobalClosedSafeRequest) (state : ValidHeaderSourceGlobalEffectsState Other)
    (models : ValidHeaderSourceGlobalSafeModels state) :
    ValidHeaderSourceGlobalSafeModels (validHeaderSourceGlobalClosedSafeRequests requests state) := by
  induction requests generalizing state with
  | nil => exact models
  | cons request rest ih =>
    exact ih _ (valid_header_source_global_closed_safe_callers_ENTIRE_original_models_and_keys request state models)

/-- ALL original closed producer calls, own-key hits and unknown-kind errors
interleave with helper calls. Safety at every actual prefix is derived from
the original empty global runtime, not supplied by a grammar/support premise. -/
theorem valid_header_source_global_closed_safe_histories_ENTIRE_ALL_cold_actual_models_and_keys {Other : Type}
    (requests : List ValidHeaderSourceGlobalClosedSafeRequest) :
    ValidHeaderSourceGlobalSafeModels (validHeaderSourceGlobalClosedSafeRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))) :=
  valid_header_source_global_closed_safe_histories_ENTIRE_ALL_actual_models_and_keys requests _ valid_header_source_global_ENTIRE_cold_safe_models

/-- The next actual P2 call now joins original physical graph/shooter getters
after arbitrary COMPLETE FL/A/Is/M/FS closed calls and memo/error histories. -/
theorem valid_header_source_global_P2_ENTIRE_ALL_cold_closed_histories_original_source_getters {Other : Type}
    (requests : List ValidHeaderSourceGlobalClosedSafeRequest) (k : Nat) :
    let state := validHeaderSourceGlobalClosedSafeRequests requests (validHeaderSourceGlobalEffectsInitial (Other:=Other))
    let result := standaloneValidHeaderFMMP2Query (k+2) state.selfcore.tables
    ValidHeaderSourceFMMP2Eval (k+2) state.selfcore.tables result ∧ ValidHeaderSourceFMMSafeModels result.2 ∧
      ∀ q,(result.1.lookup q).getD 0=
        (finiteCardinality ⟨subtypeListing (flatMarkedP2WholeShooterListing k) (fun code =>
          graphInDegree (sumListing unitListing (optionListing (finListing k))) code.1.val.val.val (.inr none)=q)⟩:Int) := by
  have models := valid_header_source_global_closed_safe_histories_ENTIRE_ALL_cold_actual_models_and_keys (Other:=Other) requests
  exact valid_header_source_fmm_P2_ENTIRE_original_graph_shooter_getters_source_ALL_cache k _
    ⟨models.1.1.1.1.2.2.2.2.1.2.1,models.2⟩

end ReducibleFlow.Formal
