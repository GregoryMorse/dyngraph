module
public import ElectionRMTCyclicOrientedGraphProducts
public import ElectionSharedPartsNativeRuntimePart03
import all ElectionSharedPartsNativeRuntimePart03

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionRootedCycleMemoCacheQuery (state : ElectionRootedCycleCache) (bound : Nat) : ElectionRootedCycleCacheReply :=
  match state.series with
  | none=>
    let reply:=electionRootedCycleMemoCacheMiss state bound
    {reply with effects:=.readSeries none::reply.effects}
  | some cached=>
    let degree:=state.degree.getD (-1)
    if (bound:Int)≤degree then
      ⟨state,electionRationalCycleDegreeFilter bound cached,[.readSeries (some cached),.readDegree degree]⟩
    else
      let reply:=electionRootedCycleMemoCacheMiss state bound
      {reply with effects:=.readSeries (some cached)::.readDegree degree::reply.effects}

theorem election_rooted_cycle_MEMO_ENTIRE_literal_body_CACHE_query_IS_SAME_actual_shared_ROOTED_query
    (state : ElectionRootedCycleCache) (bound : Nat) :
    electionRootedCycleMemoCacheQuery state bound=electionRootedCycleCacheQuery state bound := by
  have miss:electionRootedCycleMemoCacheMiss state bound=electionRootedCycleCacheMiss state bound:=by
    unfold electionRootedCycleMemoCacheMiss
    rw [election_rooted_cycle_MEMO_ENTIRE_actual_COMPLETE_T_M_C_BODY_with_LOCAL_CACHES_returns_original_WHOLE_result]
    rfl
  cases series:state.series with
  | none=>simp only [electionRootedCycleMemoCacheQuery,electionRootedCycleCacheQuery,series,miss]
  | some cached=>
    simp only [electionRootedCycleMemoCacheQuery,electionRootedCycleCacheQuery,series]
    split <;> simp only [miss]

/-- END-TO-END the actual recursive powers/products caches, complete
source body, global short circuit, exact effects and ALL original graph
coefficients after EVERY existing shared rooted-cache history. -/
theorem election_PROGRAM_ROOTED_MEMO_ENTIRE_actual_BODY_LOCAL_DICTIONARIES_GLOBAL_CACHE_ALL_HISTORIES_original_GRAPH_counts
    (requests : List Nat) (bound : Nat) (profile : NumericCycleProfile) :
    let state:=electionRootedCycleCacheHistory requests
    let reply:=electionRootedCycleMemoCacheQuery state bound
    reply=electionRootedCycleCacheQuery state bound ∧
    electionRationalCycleGet reply.value (unrestrictedCycleProfileWord profile)=
      (if numericCycleProfileWeight profile≤bound then electionOriginalRootedCycleCoefficient profile else 0) ∧
    reply.effects.foldl electionRootedCycleCacheApplyEffect state=reply.cache ∧
    ElectionRootedCycleCacheCanonical reply.cache := by
  dsimp only
  rw [election_rooted_cycle_MEMO_ENTIRE_literal_body_CACHE_query_IS_SAME_actual_shared_ROOTED_query]
  exact ⟨rfl,election_rooted_cache_ENTIRE_ALL_histories_original_graph_get requests bound profile,
    election_rooted_cache_ENTIRE_actual_effects_store _ _,
    election_rooted_cache_ENTIRE_query_preserves_actual_source_state _
      (election_rooted_cache_ENTIRE_ALL_histories_actual_source_state requests) bound⟩


-- FR1234: literal signed rooted-cycle body, memo dictionaries, all integer cache histories and exact original native caller bridge. Aggregate PROGRAM/release OPEN.

theorem election_rooted_SIGNED_nat_degree_comparison (first second : Nat) :
    ((first:Int)≤(second:Int))↔first≤second := by omega

/-- The signed cutoff is compared to the actual tuple degree. In
particular, degree zero does NOT pass a negative cutoff. -/
def electionRootedSignedClean (bound : Int) (table : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  table.filter (fun entry=>decide (entry.2≠0 ∧ (entry.1.sum:Int)≤bound))

def electionRootedSignedAdd (bound : Int) (tables : List ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRootedSignedClean bound (electionRationalCycleAccumulate (tables.flatMap id) [])

def electionRootedSignedScale (bound : Int) (table : ElectionRationalCycleTable) (scalar : Rat) : ElectionRationalCycleTable :=
  electionRootedSignedClean bound (table.map (fun entry=>(entry.1,scalar*entry.2)))

def electionRootedSignedMul (bound : Int) (first second : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  let terms:=first.flatMap (fun p=>(second.filter (fun q=>decide (((p.1.sum+q.1.sum:Nat):Int)≤bound))).map
    (fun q=>(sortedMassList (p.1++q.1),p.2*q.2)))
  electionRootedSignedClean bound (electionRationalCycleAccumulate terms [])

def electionRootedSignedAdams (bound : Int) (table : ElectionRationalCycleTable) (period : Nat) : ElectionRationalCycleTable :=
  electionRootedSignedClean bound
    ((table.filter (fun entry=>decide (((entry.1.sum*period:Nat):Int)≤bound))).map
      (fun entry=>(electionPowerSumAdamsKey period entry.1,entry.2)))

theorem election_rooted_SIGNED_helpers_at_NATURAL_cutoff_ARE_exact_existing_operations
    (bound : Nat) (table second : ElectionRationalCycleTable) (tables : List ElectionRationalCycleTable)
    (scalar : Rat) (period : Nat) :
    electionRootedSignedClean (bound:Int) table=electionRationalCycleClean bound table ∧
    electionRootedSignedAdd (bound:Int) tables=electionRationalCycleAdd bound tables ∧
    electionRootedSignedScale (bound:Int) table scalar=electionRationalCycleScale bound table scalar ∧
    electionRootedSignedMul (bound:Int) table second=electionRationalCycleMul bound table second ∧
    electionRootedSignedAdams (bound:Int) table period=electionRationalCycleAdams bound table period := by
  simp only [electionRootedSignedClean,electionRootedSignedAdd,electionRootedSignedScale,
    electionRootedSignedMul,electionRootedSignedAdams,electionRationalCycleClean,electionRationalCycleAdd,
    electionRationalCycleScale,electionRationalCycleMul,electionRationalCycleMulTerms,electionRationalCycleAdams,
    election_rooted_SIGNED_nat_degree_comparison,and_self]

theorem election_rooted_SIGNED_clean_NEGATIVE_cutoff_removes_EVERY_tuple
    (bound : Int) (negative : bound<0) (table : ElectionRationalCycleTable) :
    electionRootedSignedClean bound table=[] := by
  induction table with
  | nil=>rfl
  | cons entry rest ih=>
    have excluded:¬(entry.2≠0 ∧ (entry.1.sum:Int)≤bound):=by omega
    simp only [electionRootedSignedClean,List.filter_cons,decide_eq_false excluded]
    exact ih

def electionRootedSignedExp0State (bound : Int) (content : ElectionRationalCycleTable) :
    Nat→ElectionRationalCycleTable × ElectionRationalCycleTable
  | 0=>(electionRationalCycleOne,electionRationalCycleOne)
  | steps+1=>
    let stored:=electionRootedSignedExp0State bound content steps
    let power:=electionRootedSignedMul bound stored.1 content
    (power,electionRootedSignedAdd bound [stored.2,electionRootedSignedScale bound power (mkRat 1 (Factorial (steps+1)))])

def electionRootedSignedExp0 (bound : Int) (content : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  (electionRootedSignedExp0State bound content bound.toNat).2

def electionRootedSignedMsetExponentState (bound : Int) (content : ElectionRationalCycleTable) : Nat→ElectionRationalCycleTable
  | 0=>[]
  | steps+1=>electionRootedSignedAdd bound
      [electionRootedSignedMsetExponentState bound content steps,
       electionRootedSignedScale bound (electionRootedSignedAdams bound content (steps+1)) (mkRat 1 (steps+1))]

def electionRootedSignedMset (bound : Int) (content : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRootedSignedExp0 bound (electionRootedSignedMsetExponentState bound content bound.toNat)

theorem election_rooted_SIGNED_exp0_state_NATURAL_exact (bound steps : Nat) (content : ElectionRationalCycleTable) :
    electionRootedSignedExp0State (bound:Int) content steps=electionRationalCycleExp0State bound content steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    simp only [electionRootedSignedExp0State,ih,electionRootedSignedMul,electionRootedSignedAdd,electionRootedSignedScale,
      electionRootedSignedClean,election_rooted_SIGNED_nat_degree_comparison]
    rfl

theorem election_rooted_SIGNED_mset_exponent_state_NATURAL_exact (bound steps : Nat) (content : ElectionRationalCycleTable) :
    electionRootedSignedMsetExponentState (bound:Int) content steps=electionRationalCycleMsetExponentState bound content steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    simp only [electionRootedSignedMsetExponentState,ih,electionRootedSignedAdams,electionRootedSignedAdd,
      electionRootedSignedScale,electionRootedSignedClean,election_rooted_SIGNED_nat_degree_comparison]
    rfl

theorem election_rooted_SIGNED_exp0_and_MSET_NATURAL_exact (bound : Nat) (content : ElectionRationalCycleTable) :
    electionRootedSignedExp0 (bound:Int) content=electionRationalCycleExp0 bound content ∧
    electionRootedSignedMset (bound:Int) content=electionRationalCycleMset bound content := by
  constructor
  · unfold electionRootedSignedExp0
    rw [Int.toNat_natCast,election_rooted_SIGNED_exp0_state_NATURAL_exact]
    rfl
  · unfold electionRootedSignedMset electionRootedSignedExp0
    rw [Int.toNat_natCast,election_rooted_SIGNED_mset_exponent_state_NATURAL_exact,
      election_rooted_SIGNED_exp0_state_NATURAL_exact]
    rfl

theorem election_rooted_SIGNED_NEGATIVE_exp0_and_MSET_return_UNCLEANED_one
    (bound : Int) (negative : bound<0) (content : ElectionRationalCycleTable) :
    electionRootedSignedExp0 bound content=electionRationalCycleOne ∧
    electionRootedSignedMset bound content=electionRationalCycleOne := by
  have zero:bound.toNat=0:=Int.toNat_eq_zero.mpr (by omega)
  simp only [electionRootedSignedExp0,electionRootedSignedMset,zero,electionRootedSignedMsetExponentState,
    electionRootedSignedExp0State,and_self]

def electionRootedSignedComposeEnsurePower (bound : Int) (inner : ElectionRationalCycleTable)
    (period : Nat) (state : ElectionRootedComposeMemoState) : ElectionRootedComposeMemoState :=
  match electionRootedComposeMemoGet period state.powers with
  | some _=>state
  | none=>{state with powers:=electionRootedComposeMemoPut period (electionRootedSignedAdams bound inner period) state.powers}

def electionRootedSignedComposeProductRun (bound : Int) (inner : ElectionRationalCycleTable) :
    List Nat→ElectionRootedComposeMemoState→ElectionRootedComposeMemoProductReply
  | reversePart,state=>
    match electionRootedComposeMemoGet reversePart.reverse state.products with
    | some old=>⟨state,some old⟩
    | none=>match reversePart with
      | []=>⟨state,none⟩
      | period::stem=>
        let prepared:=electionRootedSignedComposeEnsurePower bound inner period state
        let child:=electionRootedSignedComposeProductRun bound inner stem prepared
        match child.value with
        | none=>child
        | some prefixValue=>match electionRootedComposeMemoGet period child.cache.powers with
          | none=>⟨child.cache,none⟩
          | some power=>
            let value:=electionRootedSignedMul bound prefixValue power
            ⟨{child.cache with products:=electionRootedComposeMemoPut (period::stem).reverse value child.cache.products},some value⟩

def electionRootedSignedComposeItemsRun (bound : Int) (inner : ElectionRationalCycleTable) :
    ElectionRationalCycleTable→ElectionRootedComposeMemoState→ElectionRationalCycleTable→ElectionRootedComposeMemoProductReply
  | [],state,out=>⟨state,some out⟩
  | entry::rest,state,out=>
    let child:=electionRootedSignedComposeProductRun bound inner entry.1.reverse state
    match child.value with
    | none=>child
    | some productValue=>electionRootedSignedComposeItemsRun bound inner rest child.cache
        (electionRationalCycleAccumulate (productValue.map (fun item=>(item.1,entry.2*item.2))) out)

def electionRootedSignedComposeRun (bound : Int) (outer inner : ElectionRationalCycleTable) : ElectionRootedComposeMemoProductReply :=
  let reply:=electionRootedSignedComposeItemsRun bound inner outer electionRootedComposeMemoCold []
  {reply with value:=reply.value.map (electionRootedSignedClean bound)}

def electionRootedSignedComposeValue (bound : Int) (outer inner : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  (electionRootedSignedComposeRun bound outer inner).value.getD []

theorem election_rooted_SIGNED_compose_power_NATURAL_exact
    (bound period : Nat) (inner : ElectionRationalCycleTable) (state : ElectionRootedComposeMemoState) :
    electionRootedSignedComposeEnsurePower (bound:Int) inner period state=electionRootedComposeMemoEnsurePower bound inner period state := by
  unfold electionRootedSignedComposeEnsurePower
  rw [(election_rooted_SIGNED_helpers_at_NATURAL_cutoff_ARE_exact_existing_operations bound inner [] [] 0 period).2.2.2.2]
  rfl

theorem election_rooted_SIGNED_compose_PRODUCT_NATURAL_exact
    (bound : Nat) (inner : ElectionRationalCycleTable) (reversePart : List Nat) (state : ElectionRootedComposeMemoState) :
    electionRootedSignedComposeProductRun (bound:Int) inner reversePart state=electionRootedComposeMemoProductRun bound inner reversePart state := by
  induction reversePart generalizing state with
  | nil=>rw [electionRootedSignedComposeProductRun,electionRootedComposeMemoProductRun] <;> rfl
  | cons period stem ih=>
    rw [electionRootedSignedComposeProductRun,electionRootedComposeMemoProductRun]
    cases found:electionRootedComposeMemoGet (period::stem).reverse state.products with
    | some old=>rfl
    | none=>
      simp only [election_rooted_SIGNED_compose_power_NATURAL_exact,ih]
      cases value:(electionRootedComposeMemoProductRun bound inner stem
        (electionRootedComposeMemoEnsurePower bound inner period state)).value with
      | none=>rfl
      | some prefixValue=>
        cases power:electionRootedComposeMemoGet period
          (electionRootedComposeMemoProductRun bound inner stem (electionRootedComposeMemoEnsurePower bound inner period state)).cache.powers with
        | none=>rfl
        | some stored=>
          simp only [(election_rooted_SIGNED_helpers_at_NATURAL_cutoff_ARE_exact_existing_operations bound prefixValue stored [] 0 0).2.2.2.1]

theorem election_rooted_SIGNED_compose_ITEMS_NATURAL_exact
    (bound : Nat) (inner outer : ElectionRationalCycleTable) (state : ElectionRootedComposeMemoState) (initial : ElectionRationalCycleTable) :
    electionRootedSignedComposeItemsRun (bound:Int) inner outer state initial=electionRootedComposeMemoItemsRun bound inner outer state initial := by
  induction outer generalizing state initial with
  | nil=>rfl
  | cons entry rest ih=>
    rw [electionRootedSignedComposeItemsRun,electionRootedComposeMemoItemsRun,
      election_rooted_SIGNED_compose_PRODUCT_NATURAL_exact]
    cases value:(electionRootedComposeMemoProductRun bound inner entry.1.reverse state).value with
    | none=>rfl
    | some productValue=>exact ih _ _

theorem election_rooted_SIGNED_compose_NATURAL_exact (bound : Nat) (outer inner : ElectionRationalCycleTable) :
    electionRootedSignedComposeRun (bound:Int) outer inner=electionRootedComposeMemoRun bound outer inner ∧
    electionRootedSignedComposeValue (bound:Int) outer inner=electionRationalCycleCompose bound outer inner := by
  have same:electionRootedSignedComposeRun (bound:Int) outer inner=electionRootedComposeMemoRun bound outer inner:=by
    unfold electionRootedSignedComposeRun
    rw [election_rooted_SIGNED_compose_ITEMS_NATURAL_exact]
    have clean:electionRootedSignedClean (bound:Int)=electionRationalCycleClean bound:=funext (fun table=>
      (election_rooted_SIGNED_helpers_at_NATURAL_cutoff_ARE_exact_existing_operations bound table [] [] 0 0).1)
    rw [clean]
    rfl
  refine ⟨same,?_⟩
  unfold electionRootedSignedComposeValue
  rw [same]
  exact (election_rooted_compose_MEMO_ENTIRE_literal_LOCAL_DICTIONARIES_and_ITEM_LOOPS_return_exact_WHOLE_composition bound outer inner).2.2

def electionRootedSignedTreeStep (bound : Int) (tree : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  let forest:=electionRootedSignedMset bound tree
  let cone:=electionRootedSignedMul bound electionRationalCycleX (electionRootedSignedAdd bound
    [electionRootedSignedScale bound forest 2,electionRootedSignedScale bound electionRationalCycleOne (-1)])
  let child:=electionRootedSignedAdd bound [electionRootedSignedScale bound forest 2,
    electionRootedSignedScale bound electionRationalCycleOne (-1),electionRootedSignedScale bound tree (-1)]
  electionRootedSignedMul bound cone child

def electionRootedSignedTreeIteration (bound : Int) : Nat→ElectionRationalCycleTable
  | 0=>[]
  | steps+1=>electionRootedSignedTreeStep bound (electionRootedSignedTreeIteration bound steps)

def electionRootedSignedFinalForest (bound : Int) : ElectionRationalCycleTable :=
  electionRootedSignedMset bound (electionRootedSignedTreeIteration bound (bound+1).toNat)

def electionRootedSignedFinalCone (bound : Int) : ElectionRationalCycleTable :=
  electionRootedSignedMul bound electionRationalCycleX (electionRootedSignedAdd bound
    [electionRootedSignedScale bound (electionRootedSignedFinalForest bound) 2,
      electionRootedSignedScale bound electionRationalCycleOne (-1)])

def electionRootedSignedFinalChild (bound : Int) : ElectionRationalCycleTable :=
  electionRootedSignedAdd bound [electionRootedSignedScale bound (electionRootedSignedFinalForest bound) 2,
    electionRootedSignedScale bound electionRationalCycleOne (-1),
    electionRootedSignedScale bound (electionRootedSignedTreeIteration bound (bound+1).toNat) (-1)]

def electionRootedSignedMarkedIteration (bound : Int) : Nat→ElectionRationalCycleTable
  | 0=>[]
  | steps+1=>electionRootedSignedAdd bound [electionRootedSignedFinalCone bound,
      electionRootedSignedScale bound
        (electionRootedSignedMul bound
          (electionRootedSignedMul bound (electionRootedSignedMul bound electionRationalCycleX
            (electionRootedSignedMarkedIteration bound steps)) (electionRootedSignedFinalChild bound))
          (electionRootedSignedFinalForest bound)) 2]

def electionRootedSignedFinalPhi (bound : Int) : ElectionRationalCycleTable :=
  electionRootedSignedAdd bound [electionRootedSignedFinalForest bound,
    electionRootedSignedMul bound
      (electionRootedSignedMul bound (electionRootedSignedMarkedIteration bound (bound+1).toNat)
        (electionRootedSignedFinalChild bound)) (electionRootedSignedFinalForest bound)]

def electionRootedSignedSeseIteration (bound : Int) : Nat→ElectionRationalCycleTable
  | 0=>[]
  | steps+1=>electionRootedSignedMul bound electionRationalCycleX
      (electionRootedSignedComposeValue bound (electionRootedSignedFinalPhi bound) (electionRootedSignedSeseIteration bound steps))

def electionRootedSignedWholeResult (bound : Int) : ElectionRationalCycleTable :=
  electionRootedSignedComposeValue bound (electionRootedSignedFinalForest bound)
    (electionRootedSignedSeseIteration bound (bound+1).toNat)

theorem election_rooted_SIGNED_tree_NATURAL_exact (bound steps : Nat) :
    electionRootedSignedTreeIteration (bound:Int) steps=electionRationalCycleTreeIteration bound steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    simp only [electionRootedSignedTreeIteration,electionRootedSignedTreeStep,ih,
      (election_rooted_SIGNED_exp0_and_MSET_NATURAL_exact bound _).2,
      electionRootedSignedMul,electionRootedSignedAdd,electionRootedSignedScale,electionRootedSignedClean,election_rooted_SIGNED_nat_degree_comparison]
    rfl

theorem election_rooted_SIGNED_final_FOREST_CONE_CHILD_NATURAL_exact (bound : Nat) :
    electionRootedSignedFinalForest (bound:Int)=electionRationalCycleFinalForest bound ∧
    electionRootedSignedFinalCone (bound:Int)=electionRationalCycleFinalCone bound ∧
    electionRootedSignedFinalChild (bound:Int)=electionRationalCycleFinalChild bound := by
  have schedule:((bound:Int)+1).toNat=bound+1:=by omega
  have forest:electionRootedSignedFinalForest (bound:Int)=electionRationalCycleFinalForest bound:=by
    unfold electionRootedSignedFinalForest
    rw [schedule,election_rooted_SIGNED_tree_NATURAL_exact,
      (election_rooted_SIGNED_exp0_and_MSET_NATURAL_exact bound _).2]
    rfl
  refine ⟨forest,?_,?_⟩
  · unfold electionRootedSignedFinalCone
    rw [forest]
    simp only [electionRootedSignedMul,electionRootedSignedAdd,electionRootedSignedScale,electionRootedSignedClean,election_rooted_SIGNED_nat_degree_comparison]
    rfl
  · unfold electionRootedSignedFinalChild
    rw [forest,schedule,election_rooted_SIGNED_tree_NATURAL_exact]
    simp only [electionRootedSignedAdd,electionRootedSignedScale,electionRootedSignedClean,election_rooted_SIGNED_nat_degree_comparison]
    rfl

theorem election_rooted_SIGNED_marked_NATURAL_exact (bound steps : Nat) :
    electionRootedSignedMarkedIteration (bound:Int) steps=electionRationalCycleMarkedIteration bound steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    simp only [electionRootedSignedMarkedIteration,ih,
      (election_rooted_SIGNED_final_FOREST_CONE_CHILD_NATURAL_exact bound).1,
      (election_rooted_SIGNED_final_FOREST_CONE_CHILD_NATURAL_exact bound).2.1,
      (election_rooted_SIGNED_final_FOREST_CONE_CHILD_NATURAL_exact bound).2.2,
      electionRootedSignedMul,electionRootedSignedAdd,electionRootedSignedScale,electionRootedSignedClean,election_rooted_SIGNED_nat_degree_comparison]
    rfl

theorem election_rooted_SIGNED_Phi_NATURAL_exact (bound : Nat) :
    electionRootedSignedFinalPhi (bound:Int)=electionRationalCycleFinalPhi bound := by
  have schedule:((bound:Int)+1).toNat=bound+1:=by omega
  unfold electionRootedSignedFinalPhi
  rw [(election_rooted_SIGNED_final_FOREST_CONE_CHILD_NATURAL_exact bound).1,schedule,
    election_rooted_SIGNED_marked_NATURAL_exact,
    (election_rooted_SIGNED_final_FOREST_CONE_CHILD_NATURAL_exact bound).2.2]
  simp only [electionRootedSignedMul,electionRootedSignedAdd,electionRootedSignedClean,election_rooted_SIGNED_nat_degree_comparison]
  rfl

theorem election_rooted_SIGNED_sese_NATURAL_exact (bound steps : Nat) :
    electionRootedSignedSeseIteration (bound:Int) steps=electionRationalCycleSeseIteration bound steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [electionRootedSignedSeseIteration,election_rooted_SIGNED_Phi_NATURAL_exact,ih,
      (election_rooted_SIGNED_compose_NATURAL_exact bound _ _).2]
    simp only [electionRootedSignedMul,electionRootedSignedClean,election_rooted_SIGNED_nat_degree_comparison]
    rfl

theorem election_rooted_SIGNED_ENTIRE_complete_BODY_NATURAL_returns_exact_existing_WHOLE_result (bound : Nat) :
    electionRootedSignedWholeResult (bound:Int)=electionRationalCycleAllValidRootedResult bound := by
  have schedule:((bound:Int)+1).toNat=bound+1:=by omega
  unfold electionRootedSignedWholeResult
  rw [(election_rooted_SIGNED_final_FOREST_CONE_CHILD_NATURAL_exact bound).1,schedule,
    election_rooted_SIGNED_sese_NATURAL_exact,(election_rooted_SIGNED_compose_NATURAL_exact bound _ _).2]
  rfl

/-- At a negative cutoff, the source still initializes exp0 to one.
Its only ACTUAL compose request is the cached empty product; cleaning
then removes the constant term. Both local dictionaries are exposed. -/
theorem election_rooted_SIGNED_ENTIRE_NEGATIVE_final_COMPOSE_actual_empty_PRODUCT_hit_returns_EMPTY_and_retains_BOTH_local_caches
    (bound : Int) (negative : bound<0) :
    electionRootedSignedComposeRun bound electionRationalCycleOne []=
      ⟨electionRootedComposeMemoCold,some []⟩ := by
  unfold electionRootedSignedComposeRun
  simp only [electionRationalCycleOne,electionRootedSignedComposeItemsRun,electionRootedSignedComposeProductRun,
    electionRootedComposeMemoCold,electionRootedComposeMemoGet,List.reverse_nil,ite_true,Option.map_some]
  rw [election_rooted_SIGNED_clean_NEGATIVE_cutoff_removes_EVERY_tuple bound negative]

theorem election_rooted_SIGNED_ENTIRE_NEGATIVE_complete_LITERAL_BODY_returns_EMPTY_without_NATURAL_substitution
    (bound : Int) (negative : bound<0) : electionRootedSignedWholeResult bound=[] := by
  have schedule:(bound+1).toNat=0:=Int.toNat_eq_zero.mpr (by omega)
  have forest:electionRootedSignedFinalForest bound=electionRationalCycleOne:=by
    unfold electionRootedSignedFinalForest
    rw [schedule,electionRootedSignedTreeIteration]
    exact (election_rooted_SIGNED_NEGATIVE_exp0_and_MSET_return_UNCLEANED_one bound negative []).2
  unfold electionRootedSignedWholeResult
  rw [forest,schedule,electionRootedSignedSeseIteration]
  unfold electionRootedSignedComposeValue
  rw [election_rooted_SIGNED_ENTIRE_NEGATIVE_final_COMPOSE_actual_empty_PRODUCT_hit_returns_EMPTY_and_retains_BOTH_local_caches bound negative]
  rfl

theorem election_rooted_SIGNED_ENTIRE_NEGATIVE_literal_ALL_T_F_G_B_M_Phi_C_intermediate_states
    (bound : Int) (negative : bound<0) :
    electionRootedSignedTreeIteration bound (bound+1).toNat=[] ∧
    electionRootedSignedFinalForest bound=electionRationalCycleOne ∧
    electionRootedSignedFinalCone bound=[] ∧ electionRootedSignedFinalChild bound=[] ∧
    electionRootedSignedMarkedIteration bound (bound+1).toNat=[] ∧
    electionRootedSignedFinalPhi bound=[] ∧ electionRootedSignedSeseIteration bound (bound+1).toNat=[] := by
  have schedule:(bound+1).toNat=0:=Int.toNat_eq_zero.mpr (by omega)
  have forest:electionRootedSignedFinalForest bound=electionRationalCycleOne:=by
    unfold electionRootedSignedFinalForest
    rw [schedule,electionRootedSignedTreeIteration]
    exact (election_rooted_SIGNED_NEGATIVE_exp0_and_MSET_return_UNCLEANED_one bound negative []).2
  refine ⟨by rw [schedule];rfl,forest,?_,?_,by rw [schedule];rfl,?_,by rw [schedule];rfl⟩
  · unfold electionRootedSignedFinalCone electionRootedSignedMul
    exact election_rooted_SIGNED_clean_NEGATIVE_cutoff_removes_EVERY_tuple bound negative _
  · unfold electionRootedSignedFinalChild electionRootedSignedAdd
    exact election_rooted_SIGNED_clean_NEGATIVE_cutoff_removes_EVERY_tuple bound negative _
  · unfold electionRootedSignedFinalPhi electionRootedSignedAdd
    exact election_rooted_SIGNED_clean_NEGATIVE_cutoff_removes_EVERY_tuple bound negative _

def electionRootedSignedDegreeFilter (bound : Int) (table : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  table.filter (fun entry=>decide ((entry.1.sum:Int)≤bound))

theorem election_rooted_SIGNED_degree_ONLY_filter_exact_get
    (bound : Int) (table : ElectionRationalCycleTable) (key : List Nat) :
    electionRationalCycleGet (electionRootedSignedDegreeFilter bound table) key=
      if (key.sum:Int)≤bound then electionRationalCycleGet table key else 0 := by
  induction table with
  | nil=>simp [electionRootedSignedDegreeFilter,electionRationalCycleGet]
  | cons entry rest ih=>
    by_cases bounded:(key.sum:Int)≤bound <;> by_cases same:entry.1=key <;>
      by_cases keep:(entry.1.sum:Int)≤bound <;>
      simp_all [electionRootedSignedDegreeFilter,electionRationalCycleGet] <;> intro impossible <;> omega

theorem election_rooted_SIGNED_degree_ONLY_filter_NEGATIVE_is_EMPTY
    (bound : Int) (negative : bound<0) (table : ElectionRationalCycleTable) :
    electionRootedSignedDegreeFilter bound table=[] := by
  induction table with
  | nil=>rfl
  | cons entry rest ih=>
    have excluded:¬(entry.1.sum:Int)≤bound:=by omega
    simp only [electionRootedSignedDegreeFilter,List.filter_cons,decide_eq_false excluded]
    exact ih

def electionRootedSignedCacheStored (bound : Int) : ElectionRootedCycleCache :=
  ⟨some bound,some (electionRootedSignedWholeResult bound)⟩

def electionRootedSignedCacheMiss (state : ElectionRootedCycleCache) (bound : Int) : ElectionRootedCycleCacheReply :=
  let result:=electionRootedSignedWholeResult bound
  let degreeState:={state with degree:=some bound}
  let seriesState:={degreeState with series:=some result}
  ⟨seriesState,result,[.writeDegree bound,.writeSeries result]⟩

/-- The source has NO negative guard. Series existence short-circuits
the default -1 degree read; the original signed comparison decides hits. -/
def electionRootedSignedCacheQuery (state : ElectionRootedCycleCache) (bound : Int) : ElectionRootedCycleCacheReply :=
  match state.series with
  | none=>
    let reply:=electionRootedSignedCacheMiss state bound
    {reply with effects:=.readSeries none::reply.effects}
  | some cached=>
    let degree:=state.degree.getD (-1)
    if bound≤degree then
      ⟨state,electionRootedSignedDegreeFilter bound cached,[.readSeries (some cached),.readDegree degree]⟩
    else
      let reply:=electionRootedSignedCacheMiss state bound
      {reply with effects:=.readSeries (some cached)::.readDegree degree::reply.effects}

theorem election_rooted_SIGNED_ENTIRE_NATURAL_query_IS_exact_original_shared_query
    (state : ElectionRootedCycleCache) (bound : Nat) :
    electionRootedSignedCacheQuery state (bound:Int)=electionRootedCycleCacheQuery state bound := by
  have miss:electionRootedSignedCacheMiss state (bound:Int)=electionRootedCycleCacheMiss state bound:=by
    unfold electionRootedSignedCacheMiss
    rw [election_rooted_SIGNED_ENTIRE_complete_BODY_NATURAL_returns_exact_existing_WHOLE_result]
    rfl
  have filter:electionRootedSignedDegreeFilter (bound:Int)=electionRationalCycleDegreeFilter bound:=by
    funext table
    simp only [electionRootedSignedDegreeFilter,electionRationalCycleDegreeFilter,election_rooted_SIGNED_nat_degree_comparison]
  cases series:state.series with
  | none=>simp only [electionRootedSignedCacheQuery,electionRootedCycleCacheQuery,series,miss]
  | some cached=>
    simp only [electionRootedSignedCacheQuery,electionRootedCycleCacheQuery,series,filter]
    split <;> simp only [miss]

theorem election_rooted_SIGNED_ENTIRE_COLD_every_INTEGER_retains_signed_degree_and_exact_write_ORDER (bound : Int) :
    electionRootedSignedCacheQuery electionRootedCycleCacheCold bound=
      ⟨electionRootedSignedCacheStored bound,electionRootedSignedWholeResult bound,
        [.readSeries none,.writeDegree bound,.writeSeries (electionRootedSignedWholeResult bound)]⟩ := rfl

theorem election_rooted_SIGNED_ENTIRE_WARM_every_INTEGER_exact_hit_FILTER_or_BODY_and_write_ORDER (stored bound : Int) :
    electionRootedSignedCacheQuery (electionRootedSignedCacheStored stored) bound=
      if bound≤stored then
        ⟨electionRootedSignedCacheStored stored,
          electionRootedSignedDegreeFilter bound (electionRootedSignedWholeResult stored),
          [.readSeries (some (electionRootedSignedWholeResult stored)),.readDegree stored]⟩
      else
        ⟨electionRootedSignedCacheStored bound,electionRootedSignedWholeResult bound,
          [.readSeries (some (electionRootedSignedWholeResult stored)),.readDegree stored,
            .writeDegree bound,.writeSeries (electionRootedSignedWholeResult bound)]⟩ := rfl

def ElectionRootedSignedCacheCanonical (state : ElectionRootedCycleCache) : Prop :=
  state=electionRootedCycleCacheCold ∨ ∃ bound : Int,state=electionRootedSignedCacheStored bound

theorem election_rooted_SIGNED_ENTIRE_query_preserves_source_produced_states (state : ElectionRootedCycleCache)
    (canonical : ElectionRootedSignedCacheCanonical state) (bound : Int) :
    ElectionRootedSignedCacheCanonical (electionRootedSignedCacheQuery state bound).cache := by
  rcases canonical with rfl|⟨stored,rfl⟩
  · rw [election_rooted_SIGNED_ENTIRE_COLD_every_INTEGER_retains_signed_degree_and_exact_write_ORDER]
    exact Or.inr ⟨bound,rfl⟩
  · rw [election_rooted_SIGNED_ENTIRE_WARM_every_INTEGER_exact_hit_FILTER_or_BODY_and_write_ORDER]
    by_cases hit:bound≤stored
    · rw [ite_eq_left hit];exact Or.inr ⟨stored,rfl⟩
    · rw [ite_eq_right hit];exact Or.inr ⟨bound,rfl⟩

theorem election_rooted_SIGNED_ENTIRE_actual_BODY_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO
    (bound : Int) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRootedSignedWholeResult bound) (unrestrictedCycleProfileWord profile)=
      if (numericCycleProfileWeight profile:Int)≤bound then electionOriginalRootedCycleCoefficient profile else 0 := by
  by_cases negative:bound<0
  · rw [election_rooted_SIGNED_ENTIRE_NEGATIVE_complete_LITERAL_BODY_returns_EMPTY_without_NATURAL_substitution bound negative]
    have excluded:¬(numericCycleProfileWeight profile:Int)≤bound:=by omega
    rw [ite_eq_right excluded]
    rfl
  · have natural:(bound.toNat:Int)=bound:=Int.toNat_of_nonneg (by omega)
    rw [←natural,election_rooted_SIGNED_ENTIRE_complete_BODY_NATURAL_returns_exact_existing_WHOLE_result]
    simpa only [election_rooted_SIGNED_nat_degree_comparison] using
      election_original_rooted_ENTIRE_actual_source_result_count bound.toNat profile

theorem election_rooted_SIGNED_ENTIRE_query_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedSignedCacheCanonical state)
    (bound : Int) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRootedSignedCacheQuery state bound).value (unrestrictedCycleProfileWord profile)=
      if (numericCycleProfileWeight profile:Int)≤bound then electionOriginalRootedCycleCoefficient profile else 0 := by
  rcases canonical with rfl|⟨stored,rfl⟩
  · rw [election_rooted_SIGNED_ENTIRE_COLD_every_INTEGER_retains_signed_degree_and_exact_write_ORDER]
    exact election_rooted_SIGNED_ENTIRE_actual_BODY_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO bound profile
  · rw [election_rooted_SIGNED_ENTIRE_WARM_every_INTEGER_exact_hit_FILTER_or_BODY_and_write_ORDER]
    by_cases hit:bound≤stored
    · rw [ite_eq_left hit]
      change electionRationalCycleGet (electionRootedSignedDegreeFilter bound (electionRootedSignedWholeResult stored))
        (unrestrictedCycleProfileWord profile)=_
      rw [election_rooted_SIGNED_degree_ONLY_filter_exact_get,unrestricted_profile_word_weight,
        election_rooted_SIGNED_ENTIRE_actual_BODY_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO]
      by_cases fits:(numericCycleProfileWeight profile:Int)≤bound
      · rw [ite_eq_left fits,ite_eq_left (Int.le_trans fits hit),ite_eq_left fits]
      · rw [ite_eq_right fits,ite_eq_right fits]
    · rw [ite_eq_right hit]
      exact election_rooted_SIGNED_ENTIRE_actual_BODY_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO bound profile

theorem election_rooted_SIGNED_ENTIRE_actual_EFFECTS_replay_to_the_SAME_returned_global_dictionary
    (state : ElectionRootedCycleCache) (bound : Int) :
    (electionRootedSignedCacheQuery state bound).effects.foldl electionRootedCycleCacheApplyEffect state=
      (electionRootedSignedCacheQuery state bound).cache := by
  cases series:state.series with
  | none=>simp [electionRootedSignedCacheQuery,series,electionRootedSignedCacheMiss,electionRootedCycleCacheApplyEffect]
  | some cached=>
    by_cases hit:bound≤state.degree.getD (-1)
    · simp [electionRootedSignedCacheQuery,series,hit,electionRootedCycleCacheApplyEffect]
    · simp [electionRootedSignedCacheQuery,series,hit,electionRootedSignedCacheMiss,electionRootedCycleCacheApplyEffect]

def electionRootedSignedCacheHistory (requests : List Int) : ElectionRootedCycleCache :=
  requests.foldl (fun state bound=>(electionRootedSignedCacheQuery state bound).cache) electionRootedCycleCacheCold

theorem election_rooted_SIGNED_ENTIRE_ALL_mixed_INTEGER_histories_derive_actual_source_state (requests : List Int) :
    ElectionRootedSignedCacheCanonical (electionRootedSignedCacheHistory requests) := by
  have all (rest : List Int) : ∀ state,ElectionRootedSignedCacheCanonical state→
      ElectionRootedSignedCacheCanonical (rest.foldl (fun state bound=>(electionRootedSignedCacheQuery state bound).cache) state) := by
    induction rest with
    | nil=>intro state canonical;exact canonical
    | cons bound rest ih=>
      intro state canonical
      exact ih _ (election_rooted_SIGNED_ENTIRE_query_preserves_source_produced_states state canonical bound)
  exact all requests electionRootedCycleCacheCold (Or.inl rfl)

/-- END-TO-END no sign restriction, cache premise or graph-count premise:
the full literal signed body/local memos and SAME global dictionary after
EVERY arbitrary cold negative/nonnegative request history. -/
theorem election_PROGRAM_ROOTED_SIGNED_ENTIRE_actual_BODY_LOCAL_MEMOS_GLOBAL_CACHE_EVERY_INTEGER_and_ALL_mixed_HISTORIES_original_GRAPH_counts
    (requests : List Int) (bound : Int) (profile : NumericCycleProfile) :
    let state:=electionRootedSignedCacheHistory requests
    let reply:=electionRootedSignedCacheQuery state bound
    electionRationalCycleGet reply.value (unrestrictedCycleProfileWord profile)=
      (if (numericCycleProfileWeight profile:Int)≤bound then electionOriginalRootedCycleCoefficient profile else 0) ∧
    reply.effects.foldl electionRootedCycleCacheApplyEffect state=reply.cache ∧
    ElectionRootedSignedCacheCanonical reply.cache := by
  dsimp only
  have canonical:=election_rooted_SIGNED_ENTIRE_ALL_mixed_INTEGER_histories_derive_actual_source_state requests
  exact ⟨election_rooted_SIGNED_ENTIRE_query_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO _ canonical bound profile,
    election_rooted_SIGNED_ENTIRE_actual_EFFECTS_replay_to_the_SAME_returned_global_dictionary _ _,
    election_rooted_SIGNED_ENTIRE_query_preserves_source_produced_states _ canonical bound⟩

theorem election_rooted_SIGNED_ENTIRE_NEGATIVE_query_ANY_dictionary_exact_EMPTY_and_signed_read_write_BRANCHES
    (state : ElectionRootedCycleCache) (bound : Int) (negative : bound<0) :
    electionRootedSignedCacheQuery state bound=
      match state.series with
      | none=>⟨⟨some bound,some []⟩,[],[.readSeries none,.writeDegree bound,.writeSeries []]⟩
      | some cached=>
        if bound≤state.degree.getD (-1) then
          ⟨state,[],[.readSeries (some cached),.readDegree (state.degree.getD (-1))]⟩
        else
          ⟨⟨some bound,some []⟩,[],[.readSeries (some cached),.readDegree (state.degree.getD (-1)),
            .writeDegree bound,.writeSeries []]⟩ := by
  cases series:state.series with
  | none=>
    simp only [electionRootedSignedCacheQuery,series,electionRootedSignedCacheMiss,
      election_rooted_SIGNED_ENTIRE_NEGATIVE_complete_LITERAL_BODY_returns_EMPTY_without_NATURAL_substitution bound negative]
  | some cached=>
    simp only [electionRootedSignedCacheQuery,series,electionRootedSignedCacheMiss,
      election_rooted_SIGNED_ENTIRE_NEGATIVE_complete_LITERAL_BODY_returns_EMPTY_without_NATURAL_substitution bound negative,
      election_rooted_SIGNED_degree_ONLY_filter_NEGATIVE_is_EMPTY bound negative]

theorem election_rooted_SIGNED_ENTIRE_stored_NATURAL_IS_original_stored_dictionary (bound : Nat) :
    electionRootedSignedCacheStored (bound:Int)=electionRootedCycleCacheStored bound := by
  unfold electionRootedSignedCacheStored
  rw [election_rooted_SIGNED_ENTIRE_complete_BODY_NATURAL_returns_exact_existing_WHOLE_result]
  rfl

/-- A genuine original nonnegative caller on a signed-history dictionary
restores the original source-state model, without resetting or normalizing
the input dictionary and without changing its actual read/write effects. -/
theorem election_rooted_SIGNED_ENTIRE_original_NATIVE_NATURAL_caller_restores_original_cache_model
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedSignedCacheCanonical state) (bound : Nat) :
    ElectionRootedCycleCacheCanonical (electionRootedCycleCacheQuery state bound).cache := by
  rw [←election_rooted_SIGNED_ENTIRE_NATURAL_query_IS_exact_original_shared_query]
  rcases canonical with rfl|⟨stored,rfl⟩
  · rw [election_rooted_SIGNED_ENTIRE_COLD_every_INTEGER_retains_signed_degree_and_exact_write_ORDER,
      election_rooted_SIGNED_ENTIRE_stored_NATURAL_IS_original_stored_dictionary]
    exact Or.inr ⟨bound,rfl⟩
  · rw [election_rooted_SIGNED_ENTIRE_WARM_every_INTEGER_exact_hit_FILTER_or_BODY_and_write_ORDER]
    by_cases hit:(bound:Int)≤stored
    · rw [ite_eq_left hit]
      have positive:0≤stored:=by omega
      have natural:(stored.toNat:Int)=stored:=Int.toNat_of_nonneg positive
      change ElectionRootedCycleCacheCanonical (electionRootedSignedCacheStored stored)
      rw [←natural,election_rooted_SIGNED_ENTIRE_stored_NATURAL_IS_original_stored_dictionary]
      exact Or.inr ⟨stored.toNat,rfl⟩
    · rw [ite_eq_right hit]
      change ElectionRootedCycleCacheCanonical (electionRootedSignedCacheStored (bound:Int))
      rw [election_rooted_SIGNED_ENTIRE_stored_NATURAL_IS_original_stored_dictionary]
      exact Or.inr ⟨bound,rfl⟩

/-- END-TO-END original native natural callers after EVERY mixed signed
history return original graph coefficients, exact original effects and an
original canonical output dictionary. No cache replacement is performed. -/
theorem election_PROGRAM_ROOTED_SIGNED_ENTIRE_original_NATIVE_QUERY_AFTER_EVERY_SIGNED_history_original_GRAPH_counts_EFFECTS_and_original_CACHE_model
    (requests : List Int) (bound : Nat) (profile : NumericCycleProfile) :
    let state:=electionRootedSignedCacheHistory requests
    let reply:=electionRootedCycleCacheQuery state bound
    electionRationalCycleGet reply.value (unrestrictedCycleProfileWord profile)=
      (if numericCycleProfileWeight profile≤bound then electionOriginalRootedCycleCoefficient profile else 0) ∧
    reply.effects.foldl electionRootedCycleCacheApplyEffect state=reply.cache ∧
    ElectionRootedCycleCacheCanonical reply.cache := by
  dsimp only
  have canonical:=election_rooted_SIGNED_ENTIRE_ALL_mixed_INTEGER_histories_derive_actual_source_state requests
  refine ⟨?_,election_rooted_cache_ENTIRE_actual_effects_store _ _,
    election_rooted_SIGNED_ENTIRE_original_NATIVE_NATURAL_caller_restores_original_cache_model _ canonical bound⟩
  rw [←election_rooted_SIGNED_ENTIRE_NATURAL_query_IS_exact_original_shared_query]
  simpa only [election_rooted_SIGNED_nat_degree_comparison] using
    election_rooted_SIGNED_ENTIRE_query_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO _ canonical (bound:Int) profile

theorem election_rooted_SIGNED_ENTIRE_all_NATURAL_history_IS_exact_existing_shared_history (requests : List Nat) :
    electionRootedSignedCacheHistory (requests.map (fun (n:Nat)=>(n:Int)))=electionRootedCycleCacheHistory requests := by
  have all (rest : List Nat) : ∀ state,
      (rest.map (fun (n:Nat)=>(n:Int))).foldl (fun state bound=>(electionRootedSignedCacheQuery state bound).cache) state=
      rest.foldl (fun state bound=>(electionRootedCycleCacheQuery state bound).cache) state := by
    induction rest with
    | nil=>intro state;rfl
    | cons bound rest ih=>
      intro state
      simp only [List.map_cons,List.foldl_cons,election_rooted_SIGNED_ENTIRE_NATURAL_query_IS_exact_original_shared_query]
      exact ih _
  exact all requests electionRootedCycleCacheCold


-- FR1235: actual FOUR helper APIs and original BOTH-mode SCC source dispatcher after ALL mixed signed-rooted histories. Higher aggregate joins OPEN.

/-- Proof comparison only: this value is never installed in the actual
runtime. It lets existing natural-input theorems observe the identical
table returned by an actual natural query after a negative miss. -/
def electionRootedSignedProofReference (state : ElectionRootedCycleCache) : ElectionRootedCycleCache :=
  if state.degree.getD (-1)<0 then electionRootedCycleCacheCold else state

theorem election_rooted_SIGNED_original_cache_model_embeds_in_signed_model
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedCycleCacheCanonical state) :
    ElectionRootedSignedCacheCanonical state := by
  rcases canonical with rfl|⟨bound,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨(bound:Int),(election_rooted_SIGNED_ENTIRE_stored_NATURAL_IS_original_stored_dictionary bound).symm⟩

theorem election_rooted_SIGNED_PROOF_reference_is_original_canonical_AND_every_actual_NATURAL_query_has_identical_returned_TABLE_and_CACHE
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedSignedCacheCanonical state) :
    ElectionRootedCycleCacheCanonical (electionRootedSignedProofReference state) ∧
    ∀ bound : Nat,
      (electionRootedCycleCacheQuery state bound).value=
        (electionRootedCycleCacheQuery (electionRootedSignedProofReference state) bound).value ∧
      (electionRootedCycleCacheQuery state bound).cache=
        (electionRootedCycleCacheQuery (electionRootedSignedProofReference state) bound).cache := by
  rcases canonical with rfl|⟨stored,rfl⟩
  · have reference:electionRootedSignedProofReference electionRootedCycleCacheCold=electionRootedCycleCacheCold:=rfl
    rw [reference]
    exact ⟨Or.inl rfl,fun _=>⟨rfl,rfl⟩⟩
  · by_cases negative:stored<0
    · have reference:electionRootedSignedProofReference (electionRootedSignedCacheStored stored)=electionRootedCycleCacheCold:=by
        simp [electionRootedSignedProofReference,electionRootedSignedCacheStored,negative]
      rw [reference]
      refine ⟨Or.inl rfl,?_⟩
      intro bound
      have miss:¬(bound:Int)≤stored:=by omega
      rw [←election_rooted_SIGNED_ENTIRE_NATURAL_query_IS_exact_original_shared_query,
        election_rooted_SIGNED_ENTIRE_WARM_every_INTEGER_exact_hit_FILTER_or_BODY_and_write_ORDER,ite_eq_right miss,
        election_rooted_cache_ENTIRE_cold_query]
      simp only [election_rooted_SIGNED_ENTIRE_complete_BODY_NATURAL_returns_exact_existing_WHOLE_result,
        election_rooted_SIGNED_ENTIRE_stored_NATURAL_IS_original_stored_dictionary,and_self]
    · have reference:electionRootedSignedProofReference (electionRootedSignedCacheStored stored)=electionRootedSignedCacheStored stored:=by
        simp [electionRootedSignedProofReference,electionRootedSignedCacheStored,negative]
      have natural:(stored.toNat:Int)=stored:=Int.toNat_of_nonneg (by omega)
      rw [reference]
      refine ⟨?_,fun _=>⟨rfl,rfl⟩⟩
      rw [←natural,election_rooted_SIGNED_ENTIRE_stored_NATURAL_IS_original_stored_dictionary]
      exact Or.inr ⟨stored.toNat,rfl⟩

theorem election_rooted_SIGNED_actual_original_NATURAL_query_preserves_signed_source_model
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedSignedCacheCanonical state) (bound : Nat) :
    ElectionRootedSignedCacheCanonical (electionRootedCycleCacheQuery state bound).cache :=
  election_rooted_SIGNED_original_cache_model_embeds_in_signed_model _
    (election_rooted_SIGNED_ENTIRE_original_NATIVE_NATURAL_caller_restores_original_cache_model state canonical bound)

def ElectionAVDerangementSignedCacheModels (state : ElectionAVDerangementMemoCache) : Prop :=
  ElectionRootedSignedCacheCanonical state.rooted ∧
    ∀ input value,state.memo input=some value→ElectionAVDerangementMemoValueModels input value

def ElectionAVSourcesSignedCacheModels (state : ElectionAVSourcesMemoCache) : Prop :=
  ElectionAVDerangementSignedCacheModels state.lower ∧
    ∀ input dictionary,state.memo input=some dictionary→ElectionAVSourcesMemoValueModels input dictionary

def ElectionAVSourceFixedSignedCacheModels (state : ElectionAVSourceFixedMemoCache) : Prop :=
  ElectionAVSourcesSignedCacheModels state.lower ∧
    ∀ word result,state.memo word=some result→word≠[] ∧
      ∀ (_positive : ∀ length,length∈word→0<length) (_ordered : word.Pairwise (·≤·)),
        result=(electionAllValidSourceWordCount word : Int)

theorem election_AV_DERANGEMENT_SIGNED_actual_MISS_preserves_signed_ROOTED_state_and_returns_original_WORD_counts_or_exact_error
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedSignedCacheCanonical state) (input : Int) :
    ElectionRootedSignedCacheCanonical (electionAVDerangementCycleIndexMissCall state input).cache ∧
      if input<1 then (electionAVDerangementCycleIndexMissCall state input).value=some (.error input)
      else ∃ value,(electionAVDerangementCycleIndexMissCall state input).value=some (.ok value) ∧
        ElectionAVDerangementMemoValueModels input value := by
  have reference:=election_rooted_SIGNED_PROOF_reference_is_original_canonical_AND_every_actual_NATURAL_query_has_identical_returned_TABLE_and_CACHE state canonical
  have original:=election_AV_public_ENTIRE_actual_DERANGEMENT_miss_canonical_STATE_preserves_ROOTED_cache_and_RETURNS_original_WORD_counts_or_exact_ValueError
    (electionRootedSignedProofReference state) reference.1 input
  have same:(electionAVDerangementCycleIndexMissCall state input).value=
      (electionAVDerangementCycleIndexMissCall (electionRootedSignedProofReference state) input).value:=by
    unfold electionAVDerangementCycleIndexMissCall
    by_cases invalid:input<1
    · rw [ite_eq_left invalid,ite_eq_left invalid]
    · rw [ite_eq_right invalid,ite_eq_right invalid]
      change (electionAVDerangementCycleIndexBody input.toNat
          (electionAVSymValueInit (electionRootedCycleCacheQuery state (input.toNat-1)).value)).map Except.ok=_
      rw [(reference.2 (input.toNat-1)).1]
  refine ⟨?_,?_⟩
  · unfold electionAVDerangementCycleIndexMissCall
    by_cases invalid:input<1
    · rw [ite_eq_left invalid];exact canonical
    · rw [ite_eq_right invalid]
      exact election_rooted_SIGNED_actual_original_NATURAL_query_preserves_signed_source_model state canonical (input.toNat-1)
  · simpa only [←same] using original.2

theorem election_AV_SOURCE_FIXED_SIGNED_actual_ROOTED_branch_fraction_assertion_and_native_INT_count_original_GRAPH
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedSignedCacheCanonical state)
    (word : List Nat) (positive : ∀ length,length∈word→0<length)
    (ordered : word.Pairwise (·≤·)) (unit : 1∈word) :
    (electionAVSourceFixedRootedFraction (electionRootedCycleCacheQuery state (word.sum-1)).value word).den=1 ∧
    (electionAVSourceFixedRootedFraction (electionRootedCycleCacheQuery state (word.sum-1)).value word).num=(electionAllValidSourceWordCount word : Int) ∧
    electionAVSourceFixedRootedNativeInt (electionRootedCycleCacheQuery state (word.sum-1)).value word=(electionAllValidSourceWordCount word : Int) := by
  have reference:=election_rooted_SIGNED_PROOF_reference_is_original_canonical_AND_every_actual_NATURAL_query_has_identical_returned_TABLE_and_CACHE state canonical
  rw [(reference.2 (word.sum-1)).1]
  exact election_AV_source_fixed_ENTIRE_actual_ROOTED_branch_DENOMINATOR_assertion_numerator_and_native_INT_ARE_original_count
    _ reference.1 word positive ordered unit

theorem election_AV_public_ENTIRE_actual_DERANGEMENT_memo_query_preserves_derived_cache_and_returns_original_WORD_counts_or_exact_error_SIGNED
    (state : ElectionAVDerangementMemoCache) (models : ElectionAVDerangementSignedCacheModels state) (input : Int) :
    ElectionAVDerangementSignedCacheModels (electionAVDerangementMemoQuery state input).cache ∧
      if input<1 then (electionAVDerangementMemoQuery state input).value=some (.error input)
      else ∃ value,(electionAVDerangementMemoQuery state input).value=some (.ok value) ∧ ElectionAVDerangementMemoValueModels input value := by
  cases found : state.memo input with
  | some value=>
    have counted:=models.2 input value found
    have valid : ¬input<1:=by have positive:=counted.1;omega
    rw [election_AV_public_ENTIRE_actual_DERANGEMENT_memo_HIT_returns_SAME_dictionary_NO_body_or_ROOTED_effects state input value found,
      ite_eq_right valid]
    exact ⟨models,value,rfl,counted⟩
  | none=>
    have miss:=election_AV_DERANGEMENT_SIGNED_actual_MISS_preserves_signed_ROOTED_state_and_returns_original_WORD_counts_or_exact_error state.rooted models.1 input
    by_cases invalid : input<1
    · have failed : (electionAVDerangementCycleIndexMissCall state.rooted input).value=some (.error input):=by
        simpa only [ite_eq_left invalid] using miss.2
      rw [election_AV_public_ENTIRE_actual_DERANGEMENT_memo_ERROR_MISS_is_NOT_cached_and_keeps_exact_ROOTED_effects state input input found failed,
        ite_eq_left invalid]
      exact ⟨⟨miss.1,models.2⟩,rfl⟩
    · obtain ⟨value,done,counted⟩:=(by simpa only [ite_eq_right invalid] using miss.2 : ∃ value,
        (electionAVDerangementCycleIndexMissCall state.rooted input).value=some (.ok value) ∧ ElectionAVDerangementMemoValueModels input value)
      rw [election_AV_public_ENTIRE_actual_DERANGEMENT_memo_SUCCESSFUL_MISS_stores_SAME_returned_dictionary_and_exact_ROOTED_effects state input found value done,
        ite_eq_right invalid]
      refine ⟨⟨miss.1,?_⟩,value,rfl,counted⟩
      intro key stored present
      change (if key=input then some value else state.memo key)=some stored at present
      by_cases same : key=input
      · subst key
        rw [ite_eq_left rfl] at present
        cases Option.some.inj present
        exact counted
      · rw [ite_eq_right same] at present
        exact models.2 key stored present

theorem election_AV_sources_ENTIRE_actual_SOURCE_MISS_on_derived_lower_CACHE_executes_COMPLETE_parts_loop_exact_keys_original_counts_and_defaults_SIGNED
    (state : ElectionAVDerangementMemoCache) (models : ElectionAVDerangementSignedCacheModels state)
    (bound : Nat) (positive : 0<bound) :
    ∃ dictionary,electionAVDerangementSourcesMissCall state (bound : Int)=
      ⟨(electionAVDerangementMemoQuery state (bound : Int)).cache,
        (electionAVDerangementMemoQuery state (bound : Int)).rootedEffects,
        (electionAVDerangementMemoQuery state (bound : Int)).cacheHit,some (.ok dictionary)⟩ ∧
      ElectionAVSourceIntegerUnique dictionary ∧
      ∀ key,(key∈dictionary.map Prod.fst ↔ PythonAscendingPartition bound key ∧ 1∉key) ∧
        electionAVSourceIntegerGet dictionary key=
          if PythonAscendingPartition bound key ∧ 1∉key then some (electionAllValidSourceWordCount key : Int) else none := by
  have valid : ¬(bound : Int)<1:=by omega
  obtain ⟨value,query,index⟩:=(by
    simpa only [ite_eq_right valid] using
      (election_AV_public_ENTIRE_actual_DERANGEMENT_memo_query_preserves_derived_cache_and_returns_original_WORD_counts_or_exact_error_SIGNED state models (bound : Int)).2 :
    ∃ value,(electionAVDerangementMemoQuery state (bound : Int)).value=some (.ok value) ∧ ElectionAVDerangementMemoValueModels (bound : Int) value)
  obtain ⟨dictionary,done,unique,getter⟩:=election_AV_sources_ENTIRE_COMPLETE_actual_PARTS_LOOP_output_KEY_membership_IFF_original_no_UNIT_cycle_type bound positive value index
  refine ⟨dictionary,?_,unique,getter⟩
  rw [electionAVDerangementSourcesMissCall,query]
  simp only [Int.toNat_natCast,done,Option.map_some]

theorem election_AV_sources_ENTIRE_actual_lower_index_INVALID_on_derived_cache_keeps_BOTH_lower_caches_and_NO_effects_SIGNED
    (state : ElectionAVDerangementMemoCache) (models : ElectionAVDerangementSignedCacheModels state)
    (input : Int) (invalid : input<1) :
    electionAVDerangementMemoQuery state input=⟨state,[],false,some (.error input)⟩ := by
  have absent : state.memo input=none:=by
    cases found : state.memo input with
    | none=>rfl
    | some value=>have positive:=(models.2 input value found).1;omega
  rw [electionAVDerangementMemoQuery,absent,
    election_AV_public_ENTIRE_actual_DERANGEMENT_miss_n_less_ONE_ValueError_keeps_original_argument_cache_and_NO_helper_effects _ input invalid]

theorem election_AV_sources_ENTIRE_actual_SOURCE_MISS_INVALID_on_derived_lower_cache_keeps_exact_error_and_NO_effects_SIGNED
    (state : ElectionAVDerangementMemoCache) (models : ElectionAVDerangementSignedCacheModels state)
    (input : Int) (invalid : input<1) :
    electionAVDerangementSourcesMissCall state input=⟨state,[],false,some (.error input)⟩ := by
  rw [electionAVDerangementSourcesMissCall,
    election_AV_sources_ENTIRE_actual_lower_index_INVALID_on_derived_cache_keeps_BOTH_lower_caches_and_NO_effects_SIGNED state models input invalid]

theorem election_AV_sources_ENTIRE_actual_SOURCE_MISS_preserves_derived_lower_cache_and_returns_complete_original_dictionary_or_error_SIGNED
    (state : ElectionAVDerangementMemoCache) (models : ElectionAVDerangementSignedCacheModels state) (input : Int) :
    ElectionAVDerangementSignedCacheModels (electionAVDerangementSourcesMissCall state input).cache ∧
      if input<1 then (electionAVDerangementSourcesMissCall state input).value=some (.error input)
      else ∃ dictionary,(electionAVDerangementSourcesMissCall state input).value=some (.ok dictionary) ∧
        ElectionAVSourcesMemoValueModels input dictionary := by
  refine ⟨(election_AV_public_ENTIRE_actual_DERANGEMENT_memo_query_preserves_derived_cache_and_returns_original_WORD_counts_or_exact_error_SIGNED state models input).1,?_⟩
  by_cases invalid : input<1
  · rw [ite_eq_left invalid,
      election_AV_sources_ENTIRE_actual_SOURCE_MISS_INVALID_on_derived_lower_cache_keeps_exact_error_and_NO_effects_SIGNED state models input invalid]
  · have positive : 0<input.toNat:=by omega
    have cast : (input.toNat : Int)=input:=by omega
    obtain ⟨dictionary,done,unique,getter⟩:=election_AV_sources_ENTIRE_actual_SOURCE_MISS_on_derived_lower_CACHE_executes_COMPLETE_parts_loop_exact_keys_original_counts_and_defaults_SIGNED state models input.toNat positive
    rw [cast] at done
    rw [ite_eq_right invalid,done]
    exact ⟨dictionary,rfl,by omega,unique,getter⟩

theorem election_AV_sources_ENTIRE_actual_OWN_MEMO_query_preserves_derived_cache_and_returns_complete_original_dictionary_or_error_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state) (input : Int) :
    ElectionAVSourcesSignedCacheModels (electionAVSourcesMemoQuery state input).cache ∧
      if input<1 then (electionAVSourcesMemoQuery state input).value=some (.error input)
      else ∃ dictionary,(electionAVSourcesMemoQuery state input).value=some (.ok dictionary) ∧
        ElectionAVSourcesMemoValueModels input dictionary := by
  cases found : state.memo input with
  | some dictionary=>
    have counted:=models.2 input dictionary found
    have valid : ¬input<1:=by have positive:=counted.1;omega
    rw [election_AV_sources_ENTIRE_actual_OWN_MEMO_HIT_returns_SAME_integer_dictionary_NO_lower_calls_or_effects state input dictionary found,
      ite_eq_right valid]
    exact ⟨models,dictionary,rfl,counted⟩
  | none=>
    have miss:=election_AV_sources_ENTIRE_actual_SOURCE_MISS_preserves_derived_lower_cache_and_returns_complete_original_dictionary_or_error_SIGNED state.lower models.1 input
    by_cases invalid : input<1
    · have failed : (electionAVDerangementSourcesMissCall state.lower input).value=some (.error input):=by
        simpa only [ite_eq_left invalid] using miss.2
      rw [election_AV_sources_ENTIRE_actual_OWN_MEMO_ERROR_MISS_is_NOT_cached_and_retains_exact_lower_state_effects_flags state input input found failed,
        ite_eq_left invalid]
      exact ⟨⟨miss.1,models.2⟩,rfl⟩
    · obtain ⟨dictionary,done,counted⟩:=(by simpa only [ite_eq_right invalid] using miss.2 : ∃ dictionary,
        (electionAVDerangementSourcesMissCall state.lower input).value=some (.ok dictionary) ∧ ElectionAVSourcesMemoValueModels input dictionary)
      rw [election_AV_sources_ENTIRE_actual_OWN_MEMO_SUCCESS_MISS_stores_SAME_native_dictionary_and_exact_lower_effects_flags state input found dictionary done,
        ite_eq_right invalid]
      refine ⟨⟨miss.1,?_⟩,dictionary,rfl,counted⟩
      intro key stored present
      change (if key=input then some dictionary else state.memo key)=some stored at present
      by_cases same : key=input
      · subst key
        rw [ite_eq_left rfl] at present
        cases Option.some.inj present
        exact counted
      · rw [ite_eq_right same] at present
        exact models.2 key stored present

theorem election_AV_source_fixed_ENTIRE_actual_SOURCES_INVALID_on_derived_cache_keeps_THREE_stores_and_exact_ValueError_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state)
    (input : Int) (invalid : input<1) :
    electionAVSourcesMemoQuery state input=⟨state,[],false,some false,some (.error input)⟩ := by
  have absent : state.memo input=none:=by
    cases found : state.memo input with
    | none=>rfl
    | some dictionary=>have positive:=(models.2 input dictionary found).1;omega
  rw [electionAVSourcesMemoQuery,absent,
    election_AV_sources_ENTIRE_actual_SOURCE_MISS_INVALID_on_derived_lower_cache_keeps_exact_error_and_NO_effects_SIGNED state.lower models.1 input invalid]

theorem election_AV_source_fixed_ENTIRE_actual_MISS_FIXED_VERTEX_branch_executes_exact_ROOTED_request_assertion_native_INT_and_NO_lower_memo_calls_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state)
    (word : List Nat) (positive : ∀ length,length∈word→0<length)
    (ordered : word.Pairwise (·≤·)) (unit : 1∈word) :
    electionAVSourceFixedMissCall state word=
      ⟨{state with lower := {state.lower with rooted := (electionRootedCycleCacheQuery state.lower.rooted (word.sum-1)).cache}},
        (electionRootedCycleCacheQuery state.lower.rooted (word.sum-1)).effects,none,none,
        some (.ok (electionAllValidSourceWordCount word : Int))⟩ := by
  have counted:=election_AV_SOURCE_FIXED_SIGNED_actual_ROOTED_branch_fraction_assertion_and_native_INT_count_original_GRAPH state.lower.rooted models.1.1 word positive ordered unit
  rw [electionAVSourceFixedMissCall,ite_eq_left unit]
  dsimp only
  rw [counted.1,ite_eq_left rfl,counted.2.2]

theorem election_AV_source_fixed_ENTIRE_actual_MISS_PRIVATE_EMPTY_keeps_exact_ValueError_ZERO_and_THREE_stores_NO_rooted_effects_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state) :
    electionAVSourceFixedMissCall state []=⟨state,[],some false,some false,some (.error (.valueError 0))⟩ := by
  rw [electionAVSourceFixedMissCall,ite_eq_right (show ¬1∈([] : List Nat) from List.not_mem_nil)]
  dsimp only [List.sum_nil]
  rw [election_AV_source_fixed_ENTIRE_actual_SOURCES_INVALID_on_derived_cache_keeps_THREE_stores_and_exact_ValueError_SIGNED state models (0 : Nat) (by decide)]
  rfl

theorem election_AV_source_fixed_ENTIRE_actual_MISS_DERANGEMENT_branch_strict_lookup_RETURNS_original_count_and_exact_SOURCE_cache_effects_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state)
    (word : List Nat) (positive : ∀ length,length∈word→0<length)
    (ordered : word.Pairwise (·≤·)) (noUnit : 1∉word) (nonempty : word≠[]) :
    electionAVSourceFixedMissCall state word=
      ⟨(electionAVSourcesMemoQuery state (word.sum : Int)).cache,
        (electionAVSourcesMemoQuery state (word.sum : Int)).rootedEffects,
        some (electionAVSourcesMemoQuery state (word.sum : Int)).cacheHit,
        (electionAVSourcesMemoQuery state (word.sum : Int)).indexCacheHit,
        some (.ok (electionAllValidSourceWordCount word : Int))⟩ := by
  have mass : 0<word.sum:=by
    by_cases zero : word.sum=0
    · exact False.elim (nonempty (election_cycle_word_ENTIRE_positive_zero_mass_empty word positive zero))
    · omega
  have valid : ¬(word.sum : Int)<1:=by omega
  obtain ⟨dictionary,done,counted⟩:=(by
    simpa only [ite_eq_right valid] using
      (election_AV_sources_ENTIRE_actual_OWN_MEMO_query_preserves_derived_cache_and_returns_complete_original_dictionary_or_error_SIGNED state models (word.sum : Int)).2 :
    ∃ dictionary,(electionAVSourcesMemoQuery state (word.sum : Int)).value=some (.ok dictionary) ∧ ElectionAVSourcesMemoValueModels (word.sum : Int) dictionary)
  have domain : PythonAscendingPartition word.sum word ∧ 1∉word:=⟨⟨rfl,positive,ordered⟩,noUnit⟩
  have getter : electionAVSourceIntegerGet dictionary word=some (electionAllValidSourceWordCount word : Int):=by
    have law:=(counted.2.2 word).2
    simpa only [Int.toNat_natCast,ite_eq_left domain] using law
  rw [electionAVSourceFixedMissCall,ite_eq_right noUnit]
  dsimp only
  rw [done]
  dsimp only
  rw [getter]

theorem election_AV_source_fixed_ENTIRE_actual_MISS_preserves_derived_THREE_cache_semantics_and_RETURNS_original_count_or_private_empty_error_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state)
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (·≤·)) :
    ElectionAVSourcesSignedCacheModels (electionAVSourceFixedMissCall state word).cache ∧
      (electionAVSourceFixedMissCall state word).value=
        some (if word=[] then .error (.valueError 0) else .ok (electionAllValidSourceWordCount word : Int)) := by
  by_cases unit : 1∈word
  · have nonempty : word≠[]:=by intro same;subst word;exact List.not_mem_nil unit
    rw [election_AV_source_fixed_ENTIRE_actual_MISS_FIXED_VERTEX_branch_executes_exact_ROOTED_request_assertion_native_INT_and_NO_lower_memo_calls_SIGNED state models word positive ordered unit,
      ite_eq_right nonempty]
    exact ⟨⟨⟨election_rooted_SIGNED_actual_original_NATURAL_query_preserves_signed_source_model state.lower.rooted models.1.1 (word.sum-1),models.1.2⟩,models.2⟩,rfl⟩
  · by_cases empty : word=[]
    · subst word
      rw [election_AV_source_fixed_ENTIRE_actual_MISS_PRIVATE_EMPTY_keeps_exact_ValueError_ZERO_and_THREE_stores_NO_rooted_effects_SIGNED state models,ite_eq_left rfl]
      exact ⟨models,rfl⟩
    · rw [election_AV_source_fixed_ENTIRE_actual_MISS_DERANGEMENT_branch_strict_lookup_RETURNS_original_count_and_exact_SOURCE_cache_effects_SIGNED state models word positive ordered unit empty,
        ite_eq_right empty]
      exact ⟨(election_AV_sources_ENTIRE_actual_OWN_MEMO_query_preserves_derived_cache_and_returns_complete_original_dictionary_or_error_SIGNED state models (word.sum : Int)).1,rfl⟩

theorem election_AV_source_fixed_ENTIRE_actual_MISS_ALL_raw_words_preserve_derived_lower_cache_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state) (word : List Nat) :
    ElectionAVSourcesSignedCacheModels (electionAVSourceFixedMissCall state word).cache := by
  by_cases unit : 1∈word
  · rw [electionAVSourceFixedMissCall,ite_eq_left unit]
    exact ⟨⟨election_rooted_SIGNED_actual_original_NATURAL_query_preserves_signed_source_model state.lower.rooted models.1.1 (word.sum-1),models.1.2⟩,models.2⟩
  · rw [electionAVSourceFixedMissCall,ite_eq_right unit]
    exact (election_AV_sources_ENTIRE_actual_OWN_MEMO_query_preserves_derived_cache_and_returns_complete_original_dictionary_or_error_SIGNED state models (word.sum : Int)).1

theorem election_AV_source_fixed_ENTIRE_actual_MISS_success_has_NONEMPTY_key_and_original_count_on_every_original_word_domain_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state)
    (word : List Nat) (result : Int) (done : (electionAVSourceFixedMissCall state word).value=some (.ok result)) :
    word≠[] ∧ ∀ (_positive : ∀ length,length∈word→0<length) (_ordered : word.Pairwise (·≤·)),
      result=(electionAllValidSourceWordCount word : Int) := by
  have nonempty : word≠[]:=by
    intro empty
    subst word
    rw [election_AV_source_fixed_ENTIRE_actual_MISS_PRIVATE_EMPTY_keeps_exact_ValueError_ZERO_and_THREE_stores_NO_rooted_effects_SIGNED state models] at done
    cases done
  refine ⟨nonempty,?_⟩
  intro positive ordered
  have counted:=(election_AV_source_fixed_ENTIRE_actual_MISS_preserves_derived_THREE_cache_semantics_and_RETURNS_original_count_or_private_empty_error_SIGNED state models word positive ordered).2
  rw [ite_eq_right nonempty,done] at counted
  exact Except.ok.inj (Option.some.inj counted)

theorem election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_ALL_raw_words_preserve_derived_cache_semantics_SIGNED
    (state : ElectionAVSourceFixedMemoCache) (models : ElectionAVSourceFixedSignedCacheModels state) (word : List Nat) :
    ElectionAVSourceFixedSignedCacheModels (electionAVSourceFixedMemoQuery state word).cache := by
  cases found : state.memo word with
  | some result=>rw [electionAVSourceFixedMemoQuery,found];exact models
  | none=>
    have lower:=election_AV_source_fixed_ENTIRE_actual_MISS_ALL_raw_words_preserve_derived_lower_cache_SIGNED state.lower models.1 word
    rw [electionAVSourceFixedMemoQuery,found]
    dsimp only
    cases result : (electionAVSourceFixedMissCall state.lower word).value with
    | none=>exact ⟨lower,models.2⟩
    | some reply=>
      cases reply with
      | error error=>exact ⟨lower,models.2⟩
      | ok value=>
        have counted:=election_AV_source_fixed_ENTIRE_actual_MISS_success_has_NONEMPTY_key_and_original_count_on_every_original_word_domain_SIGNED state.lower models.1 word value result
        refine ⟨lower,?_⟩
        intro key stored present
        change (if key=word then some value else state.memo key)=some stored at present
        by_cases same : key=word
        · subst key
          rw [ite_eq_left rfl] at present
          cases Option.some.inj present
          exact counted
        · rw [ite_eq_right same] at present
          exact models.2 key stored present

theorem election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_original_WORD_domain_returns_ENTIRE_graph_count_or_private_empty_error_SIGNED
    (state : ElectionAVSourceFixedMemoCache) (models : ElectionAVSourceFixedSignedCacheModels state)
    (word : List Nat) (positive : ∀ length,length∈word→0<length) (ordered : word.Pairwise (·≤·)) :
    (electionAVSourceFixedMemoQuery state word).value=
      some (if word=[] then .error (.valueError 0) else .ok (electionAllValidSourceWordCount word : Int)) := by
  cases found : state.memo word with
  | some result=>
    have counted:=models.2 word result found
    rw [election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_HIT_returns_SAME_native_INT_NO_lower_calls state word result found,
      ite_eq_right counted.1,counted.2 positive ordered]
  | none=>
    rw [electionAVSourceFixedMemoQuery,found]
    exact (election_AV_source_fixed_ENTIRE_actual_MISS_preserves_derived_THREE_cache_semantics_and_RETURNS_original_count_or_private_empty_error_SIGNED state.lower models.1 word positive ordered).2

theorem election_AV_SOURCE_FIXED_SIGNED_actual_original_FOUR_API_step_preserves_complete_source_models
    (state : ElectionAVSourceFixedMemoCache) (models : ElectionAVSourceFixedSignedCacheModels state)
    (request : ElectionAVSourceFixedMixedRequest) :
    ElectionAVSourceFixedSignedCacheModels (electionAVSourceFixedMixedStep state request) := by
  cases request with
  | rooted bound=>
    exact ⟨⟨⟨election_rooted_SIGNED_actual_original_NATURAL_query_preserves_signed_source_model _ models.1.1.1 bound,
      models.1.1.2⟩,models.1.2⟩,models.2⟩
  | derangement input=>
    exact ⟨⟨(election_AV_public_ENTIRE_actual_DERANGEMENT_memo_query_preserves_derived_cache_and_returns_original_WORD_counts_or_exact_error_SIGNED
      state.lower.lower models.1.1 input).1,models.1.2⟩,models.2⟩
  | sources input=>
    exact ⟨(election_AV_sources_ENTIRE_actual_OWN_MEMO_query_preserves_derived_cache_and_returns_complete_original_dictionary_or_error_SIGNED
      state.lower models.1 input).1,models.2⟩
  | sourceFixed word=>
    exact election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_ALL_raw_words_preserve_derived_cache_semantics_SIGNED state models word

/-- Actual direct rooted call updates ONLY the existing nested dictionary.
All three independent original lru memo functions are retained verbatim. -/
def electionAVSourceFixedSignedRootCall (bound : Int) (state : ElectionAVSourceFixedMemoCache) : ElectionAVSourceFixedMemoCache :=
  let reply:=electionRootedSignedCacheQuery state.lower.lower.rooted bound
  {state with lower:={state.lower with lower:={state.lower.lower with rooted:=reply.cache}}}

theorem election_AV_SOURCE_FIXED_SIGNED_direct_ROOT_call_preserves_ALL_THREE_independent_LRU_stocks_and_returns_actual_same_ROOT_cache
    (bound : Int) (state : ElectionAVSourceFixedMemoCache) :
    (electionAVSourceFixedSignedRootCall bound state).memo=state.memo ∧
    (electionAVSourceFixedSignedRootCall bound state).lower.memo=state.lower.memo ∧
    (electionAVSourceFixedSignedRootCall bound state).lower.lower.memo=state.lower.lower.memo ∧
    (electionAVSourceFixedSignedRootCall bound state).lower.lower.rooted=
      (electionRootedSignedCacheQuery state.lower.lower.rooted bound).cache := ⟨rfl,rfl,rfl,rfl⟩

theorem election_AV_SOURCE_FIXED_SIGNED_actual_direct_ROOT_call_preserves_complete_models
    (bound : Int) (state : ElectionAVSourceFixedMemoCache) (models : ElectionAVSourceFixedSignedCacheModels state) :
    ElectionAVSourceFixedSignedCacheModels (electionAVSourceFixedSignedRootCall bound state) :=
  ⟨⟨⟨election_rooted_SIGNED_ENTIRE_query_preserves_source_produced_states _ models.1.1.1 bound,
    models.1.1.2⟩,models.1.2⟩,models.2⟩

noncomputable def ElectionSCCSourceSignedRuntimeModels {Other : Type} (state : ElectionSCCSourceRuntimeState Other) : Prop :=
  ElectionT2EqSomeSourceModels state.someSource ∧ ElectionAVSourceFixedSignedCacheModels state.everySource

theorem election_SCC_ENTIRE_actual_BOTH_MODE_native_source_calls_RETURN_original_PHYSICAL_GRAPH_COUNTS_and_preserve_both_coupled_cache_models_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionSCCSourceWord)
    (state : ElectionSCCSourceRuntimeState Other) (models : ElectionSCCSourceSignedRuntimeModels state) :
    (electionSCCSourceRuntimeCall mode word state).value=some (.ok (electionSCCSourceWordCount mode word.val : Int)) ∧
      ElectionSCCSourceSignedRuntimeModels (electionSCCSourceRuntimeCall mode word state).state := by
  cases mode with
  | some=>
    have result:=election_SCC_ENTIRE_actual_nonempty_GAMMA_INITIAL_native_PHI_runtime_RETURNS_original_PHYSICAL_source_GRAPH_COUNT
      word state.someSource models.1
    refine ⟨?_,result.2,models.2⟩
    change (electionT2EqSomeNativePhiQuery (electionSCCSourceInitialSomeWord word) state.someSource).fst.map Except.ok=_
    rw [result.1]
    all_goals rfl
  | every=>
    have result:=election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_original_WORD_domain_returns_ENTIRE_graph_count_or_private_empty_error_SIGNED
      state.everySource models.2 word.val word.property.1 word.property.2.1
    rw [ite_eq_right word.property.2.2] at result
    exact ⟨result,models.1,election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_ALL_raw_words_preserve_derived_cache_semantics_SIGNED
      state.everySource models.2 word.val⟩

theorem election_SCC_ENTIRE_actual_source_AND_nested_SOME_EVERY_mixed_step_preserves_all_coupled_cache_models_SIGNED
    {Other : Type} (state : ElectionSCCSourceRuntimeState Other) (models : ElectionSCCSourceSignedRuntimeModels state)
    (request : ElectionSCCSourceRuntimeRequest) : ElectionSCCSourceSignedRuntimeModels (electionSCCSourceRuntimeStep state request) := by
  cases request with
  | source mode word=>
    exact (election_SCC_ENTIRE_actual_BOTH_MODE_native_source_calls_RETURN_original_PHYSICAL_GRAPH_COUNTS_and_preserve_both_coupled_cache_models_SIGNED
      mode word state models).2
  | some request=>
    change ElectionT2EqSomeSourceModels (electionT2EqSomeNativePhiRequestQuery request state.someSource).snd ∧ _
    rw [election_t2_ENTIRE_native_PHI_WHILE_mixed_request_PRESERVES_exact_return_AND_all_cache_effects]
    exact ⟨(election_t2_actual_ENTIRE_SOME_ASSEMBLY_BLOCK_lower_SOME_TWO_request_RETURNS_original_complete_value_and_preserves_ALL_models
      request state.someSource models.1).2,models.2⟩
  | every request=>
    exact ⟨models.1,election_AV_SOURCE_FIXED_SIGNED_actual_original_FOUR_API_step_preserves_complete_source_models
      state.everySource models.2 request⟩


inductive ElectionSCCSourceSignedRuntimeRequest where
  | original (request : ElectionSCCSourceRuntimeRequest)
  | rooted (bound : Int)

/-- The original request runs the original evaluator unchanged. Direct
signed-root requests touch its SAME EVERY namespace, retaining SOME and
every existing caller cache; no proof reference is executed here. -/
noncomputable def electionSCCSourceSignedRuntimeStep {Other : Type} (state : ElectionSCCSourceRuntimeState Other) :
    ElectionSCCSourceSignedRuntimeRequest→ElectionSCCSourceRuntimeState Other
  | .original request=>electionSCCSourceRuntimeStep state request
  | .rooted bound=>{state with everySource:=electionAVSourceFixedSignedRootCall bound state.everySource}

theorem election_SCC_SOURCE_SIGNED_ENTIRE_original_and_direct_ROOTED_steps_preserve_all_coupled_cache_models
    {Other : Type} (state : ElectionSCCSourceRuntimeState Other) (models : ElectionSCCSourceSignedRuntimeModels state)
    (request : ElectionSCCSourceSignedRuntimeRequest) :
    ElectionSCCSourceSignedRuntimeModels (electionSCCSourceSignedRuntimeStep state request) := by
  cases request with
  | original request=>
    exact election_SCC_ENTIRE_actual_source_AND_nested_SOME_EVERY_mixed_step_preserves_all_coupled_cache_models_SIGNED state models request
  | rooted bound=>
    exact ⟨models.1,election_AV_SOURCE_FIXED_SIGNED_actual_direct_ROOT_call_preserves_complete_models bound state.everySource models.2⟩

noncomputable def electionSCCSourceSignedRuntimeHistory {Other : Type} (requests : List ElectionSCCSourceSignedRuntimeRequest) :
    ElectionSCCSourceRuntimeState Other := requests.foldl electionSCCSourceSignedRuntimeStep electionSCCSourceRuntimeInitial

theorem election_SCC_SOURCE_SIGNED_ENTIRE_ALL_COLD_signed_ROOTED_original_BOTH_modes_and_nested_mixed_histories_DERIVE_all_models
    {Other : Type} (requests : List ElectionSCCSourceSignedRuntimeRequest) :
    ElectionSCCSourceSignedRuntimeModels (electionSCCSourceSignedRuntimeHistory (Other:=Other) requests) := by
  have initial:=election_SCC_ENTIRE_actual_cold_state_DERIVES_both_source_and_all_nested_cache_models (Other:=Other)
  have cold:ElectionSCCSourceSignedRuntimeModels (electionSCCSourceRuntimeInitial (Other:=Other)):=
    ⟨initial.1,⟨⟨⟨election_rooted_SIGNED_original_cache_model_embeds_in_signed_model _ initial.2.1.1.1,
      initial.2.1.1.2⟩,initial.2.1.2⟩,initial.2.2⟩⟩
  have all (rest : List ElectionSCCSourceSignedRuntimeRequest) : ∀ (state : ElectionSCCSourceRuntimeState Other),ElectionSCCSourceSignedRuntimeModels state→
      ElectionSCCSourceSignedRuntimeModels (rest.foldl electionSCCSourceSignedRuntimeStep state) := by
    induction rest with
    | nil=>intro state models;exact models
    | cons request rest ih=>
      intro state models
      exact ih _ (election_SCC_SOURCE_SIGNED_ENTIRE_original_and_direct_ROOTED_steps_preserve_all_coupled_cache_models state models request)
  exact all requests _ cold

/-- END-TO-END original BOTH-mode SCC source dispatcher, its actual
native source-fixed entry, raw private error behavior, signed root cache
and ALL THREE memo stocks after EVERY cold mixed source history. -/
theorem election_PROGRAM_SCC_SOURCE_SIGNED_ENTIRE_original_BOTH_MODE_and_SOURCE_FIXED_GRAPH_counts_ROOTED_effects_and_ALL_caches_AFTER_EVERY_mixed_HISTORY
    {Other : Type} (requests : List ElectionSCCSourceSignedRuntimeRequest) (mode : ElectionSCCSourceMode)
    (word : ElectionSCCSourceWord) (raw : List Nat) (positive : ∀ length,length∈raw→0<length)
    (ordered : raw.Pairwise (·≤·)) (bound : Int) (profile : NumericCycleProfile) :
    let state:=electionSCCSourceSignedRuntimeHistory (Other:=Other) requests
    (electionSCCSourceRuntimeCall mode word state).value=some (.ok (electionSCCSourceWordCount mode word.val : Int)) ∧
    ElectionSCCSourceSignedRuntimeModels (electionSCCSourceRuntimeCall mode word state).state ∧
    (electionSCCSourceRuntimeCall mode word state).rootedEffects.foldl electionRootedCycleCacheApplyEffect
      state.everySource.lower.lower.rooted=(electionSCCSourceRuntimeCall mode word state).state.everySource.lower.lower.rooted ∧
    (electionAVSourceFixedMemoQuery state.everySource raw).value=
      some (if raw=[] then .error (.valueError 0) else .ok (electionAllValidSourceWordCount raw : Int)) ∧
    (electionAVSourceFixedMemoQuery state.everySource raw).rootedEffects.foldl electionRootedCycleCacheApplyEffect
      state.everySource.lower.lower.rooted=(electionAVSourceFixedMemoQuery state.everySource raw).cache.lower.lower.rooted ∧
    electionRationalCycleGet (electionRootedSignedCacheQuery state.everySource.lower.lower.rooted bound).value
      (unrestrictedCycleProfileWord profile)=
      (if (numericCycleProfileWeight profile:Int)≤bound then electionOriginalRootedCycleCoefficient profile else 0) ∧
    (electionRootedSignedCacheQuery state.everySource.lower.lower.rooted bound).effects.foldl electionRootedCycleCacheApplyEffect
      state.everySource.lower.lower.rooted=(electionRootedSignedCacheQuery state.everySource.lower.lower.rooted bound).cache := by
  dsimp only
  have models:=election_SCC_SOURCE_SIGNED_ENTIRE_ALL_COLD_signed_ROOTED_original_BOTH_modes_and_nested_mixed_histories_DERIVE_all_models (Other:=Other) requests
  have source:=election_SCC_ENTIRE_actual_BOTH_MODE_native_source_calls_RETURN_original_PHYSICAL_GRAPH_COUNTS_and_preserve_both_coupled_cache_models_SIGNED
    mode word _ models
  exact ⟨source.1,source.2,election_SCC_ENTIRE_BOTH_MODE_source_rooted_EFFECTS_execute_to_exact_actual_returned_rooted_store _ _ _,
    election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_original_WORD_domain_returns_ENTIRE_graph_count_or_private_empty_error_SIGNED _ models.2 raw positive ordered,
    election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_ROOTED_effects_execute_to_exact_returned_store _ _,
    election_rooted_SIGNED_ENTIRE_query_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO _ models.2.1.1.1 bound profile,
    election_rooted_SIGNED_ENTIRE_actual_EFFECTS_replay_to_the_SAME_returned_global_dictionary _ _⟩

/-- Both lower dictionaries retain complete original support/defaults
and every signed error, after the SAME mixed dispatcher histories. -/
theorem election_PROGRAM_SCC_SOURCE_SIGNED_ENTIRE_actual_DERANGEMENT_and_SOURCES_all_INTEGER_returns_ERRORS_complete_original_WORD_keys_AND_models_after_EVERY_mixed_HISTORY
    {Other : Type} (requests : List ElectionSCCSourceSignedRuntimeRequest) (input : Int) :
    let state:=(electionSCCSourceSignedRuntimeHistory (Other:=Other) requests).everySource
    (if input<1 then (electionAVDerangementMemoQuery state.lower.lower input).value=some (.error input)
      else ∃ value,(electionAVDerangementMemoQuery state.lower.lower input).value=some (.ok value) ∧ ElectionAVDerangementMemoValueModels input value) ∧
    (if input<1 then (electionAVSourcesMemoQuery state.lower input).value=some (.error input)
      else ∃ dictionary,(electionAVSourcesMemoQuery state.lower input).value=some (.ok dictionary) ∧ ElectionAVSourcesMemoValueModels input dictionary) ∧
    ElectionAVDerangementSignedCacheModels (electionAVDerangementMemoQuery state.lower.lower input).cache ∧
    ElectionAVSourcesSignedCacheModels (electionAVSourcesMemoQuery state.lower input).cache := by
  dsimp only
  have models:=(election_SCC_SOURCE_SIGNED_ENTIRE_ALL_COLD_signed_ROOTED_original_BOTH_modes_and_nested_mixed_histories_DERIVE_all_models (Other:=Other) requests).2
  have index:=election_AV_public_ENTIRE_actual_DERANGEMENT_memo_query_preserves_derived_cache_and_returns_original_WORD_counts_or_exact_error_SIGNED _ models.1.1 input
  have sources:=election_AV_sources_ENTIRE_actual_OWN_MEMO_query_preserves_derived_cache_and_returns_complete_original_dictionary_or_error_SIGNED _ models.1 input
  exact ⟨index.2,sources.2,index.1,sources.1⟩


-- FR1236: entire actual SCC/PARTS/native/SIX-family shared runtime after ALL mixed signed-root and original public/lower histories. Aggregate source-body/release gates OPEN.

noncomputable def ElectionSCCBlocksSignedRuntimeModels {Other : Type} (state : ElectionSCCBlocksRuntimeState Other) : Prop :=
  ElectionSCCSourceSignedRuntimeModels state.source ∧
    ∀ word argument table,state.memo word argument=some table→
      table=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word

noncomputable def ElectionSCCAssemblySignedRuntimeModels {Other : Type} (state : ElectionSCCAssemblyRuntimeState Other) : Prop :=
  ElectionSCCBlocksSignedRuntimeModels state.lower ∧
    ∀ word argument table,state.memo word argument=some table→
      table=electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word

noncomputable def ElectionSCCFixedSignedRuntimeModels {Other : Type} (state : ElectionSCCFixedRuntimeState Other) : Prop :=
  ElectionSCCAssemblySignedRuntimeModels state.lower ∧
    ∀ word argument value,state.memo word argument=some value→
      value=electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word

theorem election_AV_public_ENTIRE_actual_DERANGEMENT_memo_cold_state_has_no_assumed_CONTENTS_SIGNED :
    ElectionAVDerangementSignedCacheModels electionAVDerangementMemoCold := by
  refine ⟨Or.inl rfl,?_⟩
  intro input value impossible
  cases impossible

theorem election_AV_sources_ENTIRE_actual_OWN_MEMO_cold_state_HAS_no_assumed_dictionary_contents_SIGNED :
    ElectionAVSourcesSignedCacheModels electionAVSourcesMemoCold := by
  refine ⟨election_AV_public_ENTIRE_actual_DERANGEMENT_memo_cold_state_has_no_assumed_CONTENTS_SIGNED,?_⟩
  intro input dictionary impossible
  cases impossible

theorem election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_cold_HAS_no_assumed_native_values_SIGNED :
    ElectionAVSourceFixedSignedCacheModels electionAVSourceFixedMemoCold := by
  refine ⟨election_AV_sources_ENTIRE_actual_OWN_MEMO_cold_state_HAS_no_assumed_dictionary_contents_SIGNED,?_⟩
  intro word result impossible
  cases impossible

theorem election_SCC_ENTIRE_actual_cold_state_DERIVES_both_source_and_all_nested_cache_models_SIGNED
    {Other : Type} : ElectionSCCSourceSignedRuntimeModels (electionSCCSourceRuntimeInitial (Other:=Other)) :=
  ⟨election_t2_actual_ENTIRE_SOME_cold_source_state_DERIVES_ALL_own_nested_and_shared_models,
    election_AV_source_fixed_ENTIRE_actual_OWN_MEMO_cold_HAS_no_assumed_native_values_SIGNED⟩

theorem election_SCC_ENTIRE_BOTH_MODE_native_ordered_loop_RETURNS_all_subtractive_dictionary_writes_and_preserves_ALL_models_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : List Nat) (positive : ∀ length∈word,0<length) (nonempty : word≠[])
    (childCall : List Nat→ElectionSCCBlocksRuntimeState Other→ElectionSCCBlocksRuntimeReply Other)
    (children : ∀ selected state,ElectionSCCBlocksSignedRuntimeModels state→
      ElectionSCCBlocksSignedRuntimeModels (childCall selected state).state ∧
        (childCall selected state).value=some (.ok (electionSCCBlocksSourceDictionary mode
          (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected))))
    (items : List (ElectionSCCBlocksItem word)) (state : ElectionSCCBlocksRuntimeState Other)
    (models : ElectionSCCBlocksSignedRuntimeModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionSCCBlocksSignedRuntimeModels (electionSCCBlocksNativeLoop mode word positive nonempty childCall items state out).state ∧
      (electionSCCBlocksNativeLoop mode word positive nonempty childCall items state out).value=
        some (.ok ((electionSCCBlocksItemsTerms mode (electionSCCBlocksSourceDictionary mode) word items).foldl electionAVSignedBlockSubtract out)) := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons item items ih=>
    have sourceLaw:=election_SCC_ENTIRE_actual_BOTH_MODE_native_source_calls_RETURN_original_PHYSICAL_GRAPH_COUNTS_and_preserve_both_coupled_cache_models_SIGNED
      mode (electionSCCSourceItemWord word positive nonempty item) state.source models.1
    let source:=electionSCCSourceItemCall mode word positive nonempty item state.source
    let afterSource:ElectionSCCBlocksRuntimeState Other:={state with source:=source.state}
    have afterModels:ElectionSCCBlocksSignedRuntimeModels afterSource:=⟨sourceLaw.2,models.2⟩
    let gamma:=standaloneUnlabeledGamma item.val.fst (word.getLast?.getD 0) item.val.snd
    have sourceValue:(electionSCCSourceItemCall mode word positive nonempty item state.source).value=
        some (.ok (electionSCCSourceWordCount mode gamma : Int)):=sourceLaw.1
    let ordinary:=electionOrdinarySourceWordContent item.val.fst gamma
    let marked:=(item.val.fst^(gamma.length-1) : Nat)*(electionSCCSourceWordCount mode gamma : Int)-ordinary
    let terms:=(electionSCCBlocksSourceDictionary mode
      (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) item.val.snd)).flatMap
        (electionMixedSourceItemTerms ordinary marked
          (standaloneUnlabeledMsChoice (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) item.val.snd) item.val.fst)
    have originalTerms:electionSCCBlocksItemsTerms mode (electionSCCBlocksSourceDictionary mode) word (item::items)=
        (if ordinary=0 ∧ marked=0 then [] else terms)++electionSCCBlocksItemsTerms mode (electionSCCBlocksSourceDictionary mode) word items:=rfl
    rw [electionSCCBlocksNativeLoop]
    dsimp only
    rw [sourceValue]
    dsimp only
    by_cases skip:ordinary=0 ∧ marked=0
    · rw [ite_eq_left skip]
      have done:=ih afterSource afterModels out
      refine ⟨done.1,?_⟩
      change (electionSCCBlocksNativeLoop mode word positive nonempty childCall items afterSource out).value=_
      rw [done.2,originalTerms,ite_eq_left skip,List.nil_append]
    · rw [ite_eq_right skip]
      have child:=children item.val.snd afterSource afterModels
      rw [child.2]
      dsimp only
      have done:=ih (childCall item.val.snd afterSource).state child.1 (terms.foldl electionAVSignedBlockSubtract out)
      refine ⟨done.1,?_⟩
      change (electionSCCBlocksNativeLoop mode word positive nonempty childCall items
        (childCall item.val.snd afterSource).state (terms.foldl electionAVSignedBlockSubtract out)).value=_
      rw [done.2,originalTerms,ite_eq_right skip,List.foldl_append]

theorem election_SCC_ENTIRE_success_only_raw_argument_FINISH_preserves_all_recursive_and_source_cache_models_SIGNED
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionSCCBlocksRuntimeReply Other)
    (models : ElectionSCCBlocksSignedRuntimeModels reply.state)
    (done : reply.value=some (.ok (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word))) :
    ElectionSCCBlocksSignedRuntimeModels (electionSCCBlocksMemoFinish word argument reply).state ∧
      (electionSCCBlocksMemoFinish word argument reply).value=
        some (.ok (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word)) := by
  rw [electionSCCBlocksMemoFinish,done]
  refine ⟨⟨models.1,?_⟩,rfl⟩
  intro key keyArgument table present
  change (if (key=word ∧ keyArgument=argument) then
      some (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word) else reply.state.memo key keyArgument)=some table at present
  by_cases same:key=word ∧ keyArgument=argument
  · obtain ⟨rfl,rfl⟩:=same
    rw [ite_eq_left ⟨rfl,rfl⟩] at present
    exact (Option.some.inj present).symm
  · rw [ite_eq_right same] at present
    exact models.2 key keyArgument table present

theorem election_SCC_ENTIRE_BOTH_MODE_complete_native_row_RETURNS_literal_original_source_dictionary_and_preserves_ALL_models_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : List Nat) (positive : ∀ length∈word,0<length) (nonempty : word≠[])
    (childCall : List Nat→ElectionSCCBlocksRuntimeState Other→ElectionSCCBlocksRuntimeReply Other)
    (children : ∀ selected state,ElectionSCCBlocksSignedRuntimeModels state→
      ElectionSCCBlocksSignedRuntimeModels (childCall selected state).state ∧
        (childCall selected state).value=some (.ok (electionSCCBlocksSourceDictionary mode
          (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected))))
    (state : ElectionSCCBlocksRuntimeState Other) (models : ElectionSCCBlocksSignedRuntimeModels state) :
    ElectionSCCBlocksSignedRuntimeModels (electionSCCBlocksNativeRow mode word positive nonempty childCall state).state ∧
      (electionSCCBlocksNativeRow mode word positive nonempty childCall state).value=
        some (.ok (electionSCCBlocksSourceDictionary mode word)) := by
  have loop:=election_SCC_ENTIRE_BOTH_MODE_native_ordered_loop_RETURNS_all_subtractive_dictionary_writes_and_preserves_ALL_models_SIGNED
    mode word positive nonempty childCall children (electionAVSignedBlockItems word).attach state models []
  refine ⟨loop.1,?_⟩
  rw [electionSCCBlocksNativeRow]
  dsimp only
  rw [loop.2]
  have original:weightedTableRemoveZeros
      ((electionSCCBlocksItemsTerms mode (electionSCCBlocksSourceDictionary mode) word (electionAVSignedBlockItems word).attach).foldl
        electionAVSignedBlockSubtract [])=electionSCCBlocksSourceDictionary mode word:=by
    rw [election_SCC_ENTIRE_independent_source_dictionary_at_BOTH_MODES_HAS_complete_literal_UNGUARDED_body mode word positive,
      electionMixedSourceDictionaryRow,ite_eq_right nonempty,
      election_SCC_ENTIRE_literal_ordered_ITEM_terms_in_BOTH_MODES_ARE_exact_nested_SOURCE_dictionary_terms mode word nonempty]
    all_goals rfl
  change some (Except.ok (weightedTableRemoveZeros _) : Except ElectionAVSourceFixedError (FiniteWeightedTable (List Nat)))=_
  exact congrArg (fun table=>some (Except.ok table : Except ElectionAVSourceFixedError (FiniteWeightedTable (List Nat)))) original

theorem election_SCC_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_memo_RUNTIME_RETURNS_complete_source_dictionary_and_preserves_ALL_source_nested_models_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : List Nat) (positive : ∀ length∈word,0<length)
    (state : ElectionSCCBlocksRuntimeState Other) (models : ElectionSCCBlocksSignedRuntimeModels state) :
    ElectionSCCBlocksSignedRuntimeModels (electionSCCBlocksMemoQuery argument word positive state).state ∧
      (electionSCCBlocksMemoQuery argument word positive state).value=
        some (.ok (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word)) := by
  rw [electionSCCBlocksMemoQuery]
  cases found:state.memo word argument with
  | some table=>
    dsimp only
    exact ⟨models,congrArg (fun value=>some (Except.ok value)) (models.2 word argument table found)⟩
  | none=>
    dsimp only
    by_cases empty:word=[]
    · rw [dite_eq_left empty]
      have original:electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word=[([],-1)]:=by
        subst word
        rw [electionSCCBlocksSourceDictionary,electionMixedSourceDictionaryRow,ite_eq_left rfl]
      apply election_SCC_ENTIRE_success_only_raw_argument_FINISH_preserves_all_recursive_and_source_cache_models_SIGNED word argument _ models
      exact congrArg (fun table=>some (Except.ok table)) original.symm
    · rw [dite_eq_right empty]
      let mode:=electionSCCBlocksResolvedMode argument
      have children:∀ (selected : List Nat) (childState : ElectionSCCBlocksRuntimeState Other),ElectionSCCBlocksSignedRuntimeModels childState→
          ElectionSCCBlocksSignedRuntimeModels (electionSCCBlocksMemoQuery (.explicit mode)
            (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected)
            (standalone_unlabeled_ms_sub_positive _ selected (standalone_unlabeled_ms_sub_positive word _ positive)) childState).state ∧
          (electionSCCBlocksMemoQuery (.explicit mode)
            (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected)
            (standalone_unlabeled_ms_sub_positive _ selected (standalone_unlabeled_ms_sub_positive word _ positive)) childState).value=
              some (.ok (electionSCCBlocksSourceDictionary mode (standaloneUnlabeledMsSub (standaloneUnlabeledMsSub word [word.getLast?.getD 0]) selected))):=by
        intro selected childState childModels
        exact election_SCC_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_memo_RUNTIME_RETURNS_complete_source_dictionary_and_preserves_ALL_source_nested_models_SIGNED
          (.explicit mode) _ _ childState childModels
      have completed:=election_SCC_ENTIRE_BOTH_MODE_complete_native_row_RETURNS_literal_original_source_dictionary_and_preserves_ALL_models_SIGNED
        mode word positive empty _ children state models
      exact election_SCC_ENTIRE_success_only_raw_argument_FINISH_preserves_all_recursive_and_source_cache_models_SIGNED word argument _ completed.1 completed.2
termination_by word.sum
decreasing_by exact election_source_ENTIRE_literal_remaining_strict word selected positive empty

theorem election_SCC_ENTIRE_actual_cold_mode_key_state_DERIVES_ALL_own_source_and_nested_cache_models_SIGNED
    {Other : Type} : ElectionSCCBlocksSignedRuntimeModels (electionSCCBlocksRuntimeInitial (Other:=Other)) :=
  ⟨election_SCC_ENTIRE_actual_cold_state_DERIVES_both_source_and_all_nested_cache_models_SIGNED,fun _ _ _ impossible=>by cases impossible⟩

theorem election_SCC_ENTIRE_actual_BOTH_raw_argument_mode_key_and_lower_mixed_step_preserves_ALL_cache_models_SIGNED
    {Other : Type} (state : ElectionSCCBlocksRuntimeState Other) (models : ElectionSCCBlocksSignedRuntimeModels state)
    (request : ElectionSCCBlocksRuntimeRequest) : ElectionSCCBlocksSignedRuntimeModels (electionSCCBlocksRuntimeStep state request) := by
  cases request with
  | blocks argument word=>
    exact (election_SCC_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_memo_RUNTIME_RETURNS_complete_source_dictionary_and_preserves_ALL_source_nested_models_SIGNED
      argument word.val word.property state models).1
  | lower request=>
    exact ⟨election_SCC_ENTIRE_actual_source_AND_nested_SOME_EVERY_mixed_step_preserves_all_coupled_cache_models_SIGNED state.source models.1 request,models.2⟩

theorem election_SCC_assembly_BOTH_MODE_ENTIRE_actual_NATIVE_left_loop_repeats_child_queries_and_executes_ALL_original_native_right_writes_SIGNED {Other : Type} (mode : ElectionSCCSourceMode)
    {word : List Nat}
    (childCall : (selected : ElectionAVAssemblySelection word)→selected.val≠[]→ElectionSCCAssemblyRuntimeState Other→ElectionSCCAssemblyRuntimeReply Other)
    (children : ∀ selected nonempty state,ElectionSCCAssemblySignedRuntimeModels state→
      ElectionSCCAssemblySignedRuntimeModels (childCall selected nonempty state).cache ∧
        (childCall selected nonempty state).value=some (.ok (electionSCCAssemblyDictionary mode (standaloneUnlabeledMsSub word selected.val))))
    (selected : ElectionAVAssemblySelection word) (nonempty : selected.val≠[])
    (items : FiniteWeightedTable (List Nat)) (state : ElectionSCCAssemblyRuntimeState Other)
    (models : ElectionSCCAssemblySignedRuntimeModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionSCCAssemblySignedRuntimeModels (electionSCCAssemblyNativeLeftLoop childCall selected nonempty items state out).cache ∧
      (electionSCCAssemblyNativeLeftLoop childCall selected nonempty items state out).value=
        some (.ok ((items.flatMap (fun left=>(electionSCCAssemblyDictionary mode (standaloneUnlabeledMsSub word selected.val)).map
          (electionAVAssemblyItem selected.val (standaloneUnlabeledMsChoice word selected.val) left))).foldl electionAVAssemblyAdd out)) := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons left rest ih=>
    have child:=children selected nonempty state models
    let terms:=(electionSCCAssemblyDictionary mode (standaloneUnlabeledMsSub word selected.val)).map
      (electionAVAssemblyItem selected.val (standaloneUnlabeledMsChoice word selected.val) left)
    rw [electionSCCAssemblyNativeLeftLoop]
    dsimp only
    rw [child.2]
    dsimp only
    have done:=ih (childCall selected nonempty state).cache child.1 (terms.foldl electionAVAssemblyAdd out)
    refine ⟨done.1,?_⟩
    change (electionSCCAssemblyNativeLeftLoop childCall selected nonempty rest (childCall selected nonempty state).cache
      (terms.foldl electionAVAssemblyAdd out)).value=_
    rw [done.2,List.flatMap_cons,List.foldl_append]

theorem election_SCC_assembly_BOTH_MODE_ENTIRE_actual_COMPLETE_NATIVE_subset_loop_preserves_cache_and_executes_original_dictionary_writes_SIGNED {Other : Type} (mode : ElectionSCCSourceMode)
    (word : List Nat) (positive : ∀ length,length∈word→0<length)
    (childCall : (selected : ElectionAVAssemblySelection word)→selected.val≠[]→ElectionSCCAssemblyRuntimeState Other→ElectionSCCAssemblyRuntimeReply Other)
    (children : ∀ selected nonempty state,ElectionSCCAssemblySignedRuntimeModels state→
      ElectionSCCAssemblySignedRuntimeModels (childCall selected nonempty state).cache ∧
        (childCall selected nonempty state).value=some (.ok (electionSCCAssemblyDictionary mode (standaloneUnlabeledMsSub word selected.val))))
    (items : List (ElectionAVAssemblySelection word)) (state : ElectionSCCAssemblyRuntimeState Other)
    (models : ElectionSCCAssemblySignedRuntimeModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionSCCAssemblySignedRuntimeModels (electionSCCAssemblyNativeLoop mode word positive childCall items state out).cache ∧
      (electionSCCAssemblyNativeLoop mode word positive childCall items state out).value=
        some (.ok ((electionSCCAssemblySelectionTerms mode items).foldl electionAVAssemblyAdd out)) := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons selected rest ih=>
    let terms:=(electionSCCBlocksSourceDictionary mode selected.val).flatMap (fun left=>
      (electionSCCAssemblyDictionary mode (standaloneUnlabeledMsSub word selected.val)).map
        (electionAVAssemblyItem selected.val (standaloneUnlabeledMsChoice word selected.val) left))
    have pureCons : electionSCCAssemblySelectionTerms mode (selected::rest)=
        (if selected.val=[] then [] else terms)++electionSCCAssemblySelectionTerms mode rest:=rfl
    rw [electionSCCAssemblyNativeLoop]
    by_cases empty : selected.val=[]
    · rw [dite_eq_left empty]
      have done:=ih state models out
      refine ⟨done.1,?_⟩
      rw [done.2,pureCons,ite_eq_left empty,List.nil_append]
    · rw [dite_eq_right empty]
      let selectedPositive:=(election_assembly_ENTIRE_actual_subset_alphabet word selected.val positive selected.property).1
      let blocks:=electionSCCBlocksMemoQuery (.explicit mode) selected.val selectedPositive state.lower
      let afterBlocks : ElectionSCCAssemblyRuntimeState Other:={state with lower := blocks.state}
      have blockLaw:=election_SCC_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_memo_RUNTIME_RETURNS_complete_source_dictionary_and_preserves_ALL_source_nested_models_SIGNED (.explicit mode) selected.val selectedPositive state.lower models.1
      have afterModels : ElectionSCCAssemblySignedRuntimeModels afterBlocks:=⟨blockLaw.1,models.2⟩
      dsimp only
      rw [blockLaw.2]
      dsimp only [electionSCCBlocksResolvedMode]
      have inner:=election_SCC_assembly_BOTH_MODE_ENTIRE_actual_NATIVE_left_loop_repeats_child_queries_and_executes_ALL_original_native_right_writes_SIGNED mode
        childCall children selected empty (electionSCCBlocksSourceDictionary mode selected.val) afterBlocks afterModels out
      rw [inner.2]
      dsimp only
      have done:=ih (electionSCCAssemblyNativeLeftLoop childCall selected empty (electionSCCBlocksSourceDictionary mode selected.val) afterBlocks out).cache
        inner.1 (terms.foldl electionAVAssemblyAdd out)
      refine ⟨done.1,?_⟩
      change (electionSCCAssemblyNativeLoop mode word positive childCall rest
        (electionSCCAssemblyNativeLeftLoop childCall selected empty (electionSCCBlocksSourceDictionary mode selected.val) afterBlocks out).cache
          (terms.foldl electionAVAssemblyAdd out)).value=_
      rw [done.2,pureCons,ite_eq_right empty,List.foldl_append]

theorem election_SCC_assembly_ENTIRE_success_only_raw_mode_FINISH_preserves_ALL_models_and_complete_dictionary_SIGNED
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument)
    (reply : ElectionSCCAssemblyRuntimeReply Other) (models : ElectionSCCAssemblySignedRuntimeModels reply.cache)
    (done : reply.value=some (.ok (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word))) :
    ElectionSCCAssemblySignedRuntimeModels (electionSCCAssemblyMemoFinish word argument reply).cache ∧
      (electionSCCAssemblyMemoFinish word argument reply).value=
        some (.ok (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word)) := by
  rw [electionSCCAssemblyMemoFinish,done]
  refine ⟨⟨models.1,?_⟩,rfl⟩
  intro key keyArgument table present
  change (if (key=word ∧ keyArgument=argument) then some
    (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word) else reply.cache.memo key keyArgument)=some table at present
  by_cases same:key=word ∧ keyArgument=argument
  · rw [ite_eq_left same] at present
    rcases same with ⟨rfl,rfl⟩
    exact (Option.some.inj present).symm
  · rw [ite_eq_right same] at present
    exact models.2 key keyArgument table present

theorem election_SCC_assembly_ENTIRE_BOTH_MODE_complete_native_row_RETURNS_original_dictionary_and_ALL_cache_models_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : List Nat) (positive : ∀ length∈word,0<length)
    (ordered : word.Pairwise (·≤·)) (nonempty : word≠[])
    (childCall : (selected : ElectionAVAssemblySelection word)→selected.val≠[]→
      ElectionSCCAssemblyRuntimeState Other→ElectionSCCAssemblyRuntimeReply Other)
    (children : ∀ selected nonempty state,ElectionSCCAssemblySignedRuntimeModels state→
      ElectionSCCAssemblySignedRuntimeModels (childCall selected nonempty state).cache ∧
        (childCall selected nonempty state).value=some (.ok (electionSCCAssemblyDictionary mode (standaloneUnlabeledMsSub word selected.val))))
    (state : ElectionSCCAssemblyRuntimeState Other) (models : ElectionSCCAssemblySignedRuntimeModels state) :
    ElectionSCCAssemblySignedRuntimeModels (electionSCCAssemblyNativeRow mode word positive childCall state).cache ∧
      (electionSCCAssemblyNativeRow mode word positive childCall state).value=some (.ok (electionSCCAssemblyDictionary mode word)) := by
  have loop:=election_SCC_assembly_BOTH_MODE_ENTIRE_actual_COMPLETE_NATIVE_subset_loop_preserves_cache_and_executes_original_dictionary_writes_SIGNED
    mode word positive childCall children (standaloneUnlabeledMsSubs word).attach state models []
  refine ⟨loop.1,?_⟩
  rw [electionSCCAssemblyNativeRow]
  dsimp only
  rw [loop.2]
  have original:weightedTableRemoveZeros
      ((electionSCCAssemblySelectionTerms mode (standaloneUnlabeledMsSubs word).attach).foldl electionAVAssemblyAdd [])=
        electionSCCAssemblyDictionary mode word:=by
    rw [election_SCC_assembly_ENTIRE_mathematical_dictionary_HAS_actual_BOTH_MODE_unguarded_literal_body mode word positive ordered,
      electionAssemblyDictionaryRow,ite_eq_right nonempty,
      election_SCC_assembly_BOTH_MODE_ENTIRE_actual_attached_subset_terms_ARE_same_literal_complete_nested_SOURCE_terms mode]
    rfl
  simpa only [Option.map_some,Except.map] using congrArg
    (fun table=>some (Except.ok table : Except ElectionAVSourceFixedError (FiniteWeightedTable (List Nat)))) original

theorem election_SCC_assembly_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_runtime_DERIVES_complete_dictionary_and_ALL_nested_cache_models_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : List Nat) (positive : ∀ length∈word,0<length)
    (ordered : word.Pairwise (·≤·)) (state : ElectionSCCAssemblyRuntimeState Other)
    (models : ElectionSCCAssemblySignedRuntimeModels state) :
    ElectionSCCAssemblySignedRuntimeModels (electionSCCAssemblyMemoQuery argument word positive ordered state).cache ∧
      (electionSCCAssemblyMemoQuery argument word positive ordered state).value=
        some (.ok (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word)) := by
  rw [electionSCCAssemblyMemoQuery]
  cases found:state.memo word argument with
  | some table=>
    dsimp only
    exact ⟨models,congrArg (fun value=>some (Except.ok value)) (models.2 word argument table found)⟩
  | none=>
    dsimp only
    by_cases empty:word=[]
    · rw [dite_eq_left empty]
      have original:electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word=[([],1)]:=by
        subst word
        rw [electionSCCAssemblyDictionary,electionModeAssemblyDictionaryEvaluate,electionAssemblyDictionaryRow,ite_eq_left rfl]
      apply election_SCC_assembly_ENTIRE_success_only_raw_mode_FINISH_preserves_ALL_models_and_complete_dictionary_SIGNED word argument _ models
      exact congrArg (fun value=>some (Except.ok value)) original.symm
    · rw [dite_eq_right empty]
      let mode:=electionSCCBlocksResolvedMode argument
      have children:∀ (selected : ElectionAVAssemblySelection word) (nonempty : selected.val≠[]) (childState : ElectionSCCAssemblyRuntimeState Other),
          ElectionSCCAssemblySignedRuntimeModels childState→
          ElectionSCCAssemblySignedRuntimeModels (electionSCCAssemblyMemoQuery (.explicit mode) (standaloneUnlabeledMsSub word selected.val)
            (standalone_unlabeled_ms_sub_positive word selected.val positive) (sorted_mass_list_ordered _) childState).cache ∧
          (electionSCCAssemblyMemoQuery (.explicit mode) (standaloneUnlabeledMsSub word selected.val)
            (standalone_unlabeled_ms_sub_positive word selected.val positive) (sorted_mass_list_ordered _) childState).value=
              some (.ok (electionSCCAssemblyDictionary mode (standaloneUnlabeledMsSub word selected.val))):=by
        intro selected nonempty childState childModels
        exact election_SCC_assembly_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_runtime_DERIVES_complete_dictionary_and_ALL_nested_cache_models_SIGNED
          (.explicit mode) _ _ _ childState childModels
      have completed:=election_SCC_assembly_ENTIRE_BOTH_MODE_complete_native_row_RETURNS_original_dictionary_and_ALL_cache_models_SIGNED
        mode word positive ordered empty _ children state models
      exact election_SCC_assembly_ENTIRE_success_only_raw_mode_FINISH_preserves_ALL_models_and_complete_dictionary_SIGNED
        word argument _ completed.1 completed.2
termination_by word.sum
decreasing_by exact election_assembly_ENTIRE_actual_remaining_strict word selected.val positive ordered selected.property nonempty

theorem election_SCC_fixed_ENTIRE_success_only_raw_mode_FINISH_preserves_ALL_nested_models_and_original_sum_SIGNED
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument)
    (reply : ElectionSCCFixedRuntimeReply Other) (models : ElectionSCCFixedSignedRuntimeModels reply.cache)
    (done : reply.value=some (.ok (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word))) :
    ElectionSCCFixedSignedRuntimeModels (electionSCCFixedMemoFinish word argument reply).cache ∧
      (electionSCCFixedMemoFinish word argument reply).value=
        some (.ok (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word)) := by
  rw [electionSCCFixedMemoFinish,done]
  refine ⟨⟨models.1,?_⟩,rfl⟩
  intro key keyArgument value present
  change (if (key=word ∧ keyArgument=argument) then some
    (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word) else reply.cache.memo key keyArgument)=some value at present
  by_cases same:key=word ∧ keyArgument=argument
  · rw [ite_eq_left same] at present
    rcases same with ⟨rfl,rfl⟩
    exact (Option.some.inj present).symm
  · rw [ite_eq_right same] at present
    exact models.2 key keyArgument value present

theorem election_SCC_fixed_ENTIRE_actual_BOTH_MODE_native_sum_caller_RETURNS_original_fixed_evaluator_and_preserves_ALL_nested_caches_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : List Nat) (positive : ∀ length∈word,0<length)
    (ordered : word.Pairwise (·≤·)) (state : ElectionSCCFixedRuntimeState Other) (models : ElectionSCCFixedSignedRuntimeModels state) :
    ElectionSCCFixedSignedRuntimeModels (electionSCCFixedMemoQuery argument word positive ordered state).cache ∧
      (electionSCCFixedMemoQuery argument word positive ordered state).value=
        some (.ok (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word)) := by
  rw [electionSCCFixedMemoQuery]
  cases found:state.memo word argument with
  | some value=>
    dsimp only
    exact ⟨models,congrArg (fun value=>some (Except.ok value)) (models.2 word argument value found)⟩
  | none=>
    dsimp only
    have assembly:=election_SCC_assembly_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_runtime_DERIVES_complete_dictionary_and_ALL_nested_cache_models_SIGNED
      (.explicit (electionSCCBlocksResolvedMode argument)) word positive ordered state.lower models.1
    apply election_SCC_fixed_ENTIRE_success_only_raw_mode_FINISH_preserves_ALL_nested_models_and_original_sum_SIGNED
      word argument _ ⟨assembly.1,models.2⟩
    dsimp only
    rw [assembly.2]
    rfl

theorem election_SCC_assembly_ENTIRE_COLD_state_DERIVES_ALL_own_block_source_and_nested_cache_models_SIGNED
    {Other : Type} : ElectionSCCAssemblySignedRuntimeModels (electionSCCAssemblyRuntimeInitial (Other:=Other)) :=
  ⟨election_SCC_ENTIRE_actual_cold_mode_key_state_DERIVES_ALL_own_source_and_nested_cache_models_SIGNED,
    fun _ _ _ impossible=>by cases impossible⟩

theorem election_SCC_fixed_ENTIRE_COLD_state_DERIVES_ALL_own_assembly_block_source_and_nested_cache_models_SIGNED
    {Other : Type} : ElectionSCCFixedSignedRuntimeModels (electionSCCFixedRuntimeInitial (Other:=Other)) :=
  ⟨election_SCC_assembly_ENTIRE_COLD_state_DERIVES_ALL_own_block_source_and_nested_cache_models_SIGNED,
    fun _ _ _ impossible=>by cases impossible⟩

theorem election_SCC_ENTIRE_actual_mixed_FIXED_ASSEMBLY_BOTH_raw_modes_source_and_nested_step_preserves_ALL_cache_models_SIGNED
    {Other : Type} (state : ElectionSCCFixedRuntimeState Other) (models : ElectionSCCFixedSignedRuntimeModels state)
    (request : ElectionSCCFixedRuntimeRequest) : ElectionSCCFixedSignedRuntimeModels (electionSCCFixedRuntimeStep state request) := by
  cases request with
  | fixed argument word=>
    exact (election_SCC_fixed_ENTIRE_actual_BOTH_MODE_native_sum_caller_RETURNS_original_fixed_evaluator_and_preserves_ALL_nested_caches_SIGNED
      argument word.val word.property.1 word.property.2 state models).1
  | assembly argument word=>
    exact ⟨(election_SCC_assembly_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_runtime_DERIVES_complete_dictionary_and_ALL_nested_cache_models_SIGNED
      argument word.val word.property.1 word.property.2 state.lower models.1).1,models.2⟩
  | lower request=>
    exact ⟨⟨election_SCC_ENTIRE_actual_BOTH_raw_argument_mode_key_and_lower_mixed_step_preserves_ALL_cache_models_SIGNED
      state.lower.lower models.1.1 request,models.1.2⟩,models.2⟩

noncomputable def ElectionCFGJoinedSourceSignedModels {Other : Type} (state : ElectionCFGJoinedSourceState Other) : Prop :=
  ElectionCFGKernelCacheModels state.ordinary ∧ ElectionSCCSourceSignedRuntimeModels state.source

noncomputable def ElectionCFGJoinedBlocksSignedModels {Other : Type} (state : ElectionCFGJoinedBlocksState Other) : Prop :=
  ElectionCFGKernelCacheModels state.ordinary ∧ ElectionSCCBlocksSignedRuntimeModels state.blocks

noncomputable def ElectionCFGJoinedAssemblySignedModels {Other : Type} (state : ElectionCFGJoinedAssemblyState Other) : Prop :=
  ElectionCFGKernelCacheModels state.ordinary ∧ ElectionSCCAssemblySignedRuntimeModels state.assembly

noncomputable def ElectionCFGJoinedFixedSignedModels {Other : Type} (state : ElectionCFGJoinedFixedState Other) : Prop :=
  ElectionCFGKernelCacheModels state.ordinary ∧ ElectionSCCFixedSignedRuntimeModels state.fixed

noncomputable def ElectionCFGJoinedPublicASignedModels {Other : Type} (state : ElectionCFGJoinedFixedState Other) : Prop :=
  ElectionCFGAReachCacheModels state.ordinary ∧ ElectionSCCFixedSignedRuntimeModels state.fixed

noncomputable def ElectionCFGG2JoinedSignedModels {Other : Type} (state : ElectionCFGG2State (ElectionSCCFixedRuntimeState Other)) : Prop :=
  ElectionCFGG2CacheModels state ∧ ElectionSCCFixedSignedRuntimeModels state.other

noncomputable def ElectionCFGG3JoinedSignedModels {Other : Type} (state : ElectionCFGG3State (ElectionSCCFixedRuntimeState Other)) : Prop :=
  ElectionCFGG3CacheModels state ∧ ElectionSCCFixedSignedRuntimeModels state.base.other

noncomputable def ElectionCFGGlobalSignedModels {Other : Type} (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)) : Prop :=
  ElectionCFGG3JoinedSignedModels state.native ∧ ElectionCFGPartsModels state

def ElectionAVPublicScalarJoinedSignedModels {Other : Type} (state : ElectionAVPublicScalarJoinedState Other) : Prop :=
  ElectionAVPublicScalarCacheModels state ∧ ElectionCFGGlobalSignedModels state.other

def ElectionUEEPublicJoinedSignedModels {Other : Type} (state : ElectionUEEPublicJoinedState Other) : Prop:=
  ElectionUEEPublicCacheModels state ∧ ElectionAVPublicScalarJoinedSignedModels state.other

theorem election_SCC_public_ENTIRE_actual_sorted_PART_call_RETURNS_original_full_fixed_count_and_preserves_ALL_covered_caches_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) {bound : Nat} (part : PythonSourcePartWord bound)
    (state : ElectionSCCFixedRuntimeState Other) (models : ElectionSCCFixedSignedRuntimeModels state) :
    ElectionSCCFixedSignedRuntimeModels (electionSCCPublicPartFixedCall mode part state).cache ∧
      (electionSCCPublicPartFixedCall mode part state).value=
        some (.ok (electionModeFixedDictionaryEvaluate (electionSCCSourcePhysicalMode mode) (sortedMassList part.val))) := by
  have result:=election_SCC_fixed_ENTIRE_actual_BOTH_MODE_native_sum_caller_RETURNS_original_fixed_evaluator_and_preserves_ALL_nested_caches_SIGNED
    (electionSCCPublicFixedArgument mode) (sortedMassList part.val)
    (fun length member=>(python_parts_source_support_iff bound part.val).mp part.property |>.2.1 length
      ((sorted_mass_list_permutation part.val).mem_iff.mp member)) (sorted_mass_list_ordered _) state models
  rw [election_SCC_public_ENTIRE_actual_fixed_argument_RESOLVES_to_same_original_mode] at result
  exact result

theorem election_SCC_public_ENTIRE_actual_BOTH_MODE_PARTS_loop_BOTH_flags_executes_complete_original_class_sum_and_preserves_ALL_covered_caches_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) {bound : Nat} (loops : Bool) (items : List (PythonSourcePartWord bound))
    (state : ElectionSCCFixedRuntimeState Other) (models : ElectionSCCFixedSignedRuntimeModels state) (total : Int) :
    ElectionSCCFixedSignedRuntimeModels (electionSCCPublicBurnsideLoop mode loops items state total).cache ∧
      (electionSCCPublicBurnsideLoop mode loops items state total).value=
        some (.ok (total+(items.map (fun part=>electionModePublicBurnsideWordCell (electionSCCSourcePhysicalMode mode) loops part.val)).sum)) := by
  induction items generalizing state total with
  | nil=>exact ⟨models,by change some (Except.ok total : Except ElectionAVSourceFixedError Int)=some (Except.ok (total+0));rw [Int.add_zero]⟩
  | cons part rest ih=>
    have fixed:=election_SCC_public_ENTIRE_actual_sorted_PART_call_RETURNS_original_full_fixed_count_and_preserves_ALL_covered_caches_SIGNED mode part state models
    have normalized:electionAVPublicNativeClassCell loops (sortedMassList part.val)
        (electionModeFixedDictionaryEvaluate (electionSCCSourcePhysicalMode mode) (sortedMassList part.val))=
          electionModePublicBurnsideWordCell (electionSCCSourcePhysicalMode mode) loops part.val:=by
      change electionModePublicBurnsideWordCell (electionSCCSourcePhysicalMode mode) loops (sortedMassList part.val)=_
      rw [election_AV_sources_ENTIRE_actual_PARTS_entry_sorted_IS_same_original_word bound part.val part.property]
    rw [electionSCCPublicBurnsideLoop]
    dsimp only
    rw [fixed.2]
    dsimp only
    have done:=ih (electionSCCPublicPartFixedCall mode part state).cache fixed.1
      (total+electionAVPublicNativeClassCell loops (sortedMassList part.val)
        (electionModeFixedDictionaryEvaluate (electionSCCSourcePhysicalMode mode) (sortedMassList part.val)))
    refine ⟨done.1,?_⟩
    change (electionSCCPublicBurnsideLoop mode loops rest (electionSCCPublicPartFixedCall mode part state).cache _).value=_
    rw [done.2,normalized,List.map_cons,List.sum_cons,Int.add_assoc]

theorem election_SCC_public_ENTIRE_actual_COMPLETE_BOTH_MODE_PARTS_loop_BOTH_flags_RETURNS_full_original_Burnside_numerator_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionSCCFixedRuntimeState Other) (models : ElectionSCCFixedSignedRuntimeModels state) :
    ElectionSCCFixedSignedRuntimeModels (electionSCCPublicBurnsideLoop mode loops (pythonPartsSource bound).attach state 0).cache ∧
      (electionSCCPublicBurnsideLoop mode loops (pythonPartsSource bound).attach state 0).value=
        some (.ok (electionModePublicBurnsideNumerator (electionSCCSourcePhysicalMode mode) bound loops)) := by
  have done:=election_SCC_public_ENTIRE_actual_BOTH_MODE_PARTS_loop_BOTH_flags_executes_complete_original_class_sum_and_preserves_ALL_covered_caches_SIGNED
    mode loops (pythonPartsSource bound).attach state models 0
  refine ⟨done.1,?_⟩
  rw [done.2,List.attach_map_val,Int.zero_add]
  rfl

theorem election_SCC_public_ENTIRE_actual_positive_BOTH_MODE_BOTH_loop_flags_executes_original_TOTAL_DIVMOD_ASSERTION_and_RETURNS_original_UNLABELED_GRAPH_count_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (nonzero : bound≠0) (loops : Bool)
    (state : ElectionSCCFixedRuntimeState Other) (models : ElectionSCCFixedSignedRuntimeModels state) :
    let loop:=electionSCCPublicBurnsideLoop mode loops (pythonPartsSource bound).attach state 0
    let count:=(electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)
    electionSCCPublicBurnsideQuery mode bound loops state=
      ⟨loop.cache,loop.rootedEffects,
        some (electionModePublicBurnsideNumerator (electionSCCSourcePhysicalMode mode) bound loops),
        some count,some 0,some (.ok count)⟩ := by
  have loop:=election_SCC_public_ENTIRE_actual_COMPLETE_BOTH_MODE_PARTS_loop_BOTH_flags_RETURNS_full_original_Burnside_numerator_SIGNED
    mode bound loops state models
  have divided:=election_BOTH_MODE_public_ENTIRE_native_divmod_QUOTIENT_IS_original_GRAPH_ORBIT_count_AND_REMAINDER_ZERO_at_ALL_orders_BOTH_loop_flags
    (electionSCCSourcePhysicalMode mode) bound loops
  rw [electionSCCPublicBurnsideQuery,ite_eq_right nonzero,electionSCCPublicBurnsideFinish,loop.2]
  dsimp only
  rw [divided.1,divided.2]
  rfl

theorem election_SCC_public_ENTIRE_actual_BOTH_MODE_BOTH_loop_flags_query_preserves_ALL_covered_cache_models_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionSCCFixedRuntimeState Other) (models : ElectionSCCFixedSignedRuntimeModels state) :
    ElectionSCCFixedSignedRuntimeModels (electionSCCPublicBurnsideQuery mode bound loops state).cache := by
  by_cases zero:bound=0
  · subst bound
    rw [election_SCC_public_ENTIRE_actual_ZERO_guard_returns_ONE_before_ALL_parts_helpers_factorial_division_assertions_and_cache_effects]
    exact models
  · rw [election_SCC_public_ENTIRE_actual_positive_BOTH_MODE_BOTH_loop_flags_executes_original_TOTAL_DIVMOD_ASSERTION_and_RETURNS_original_UNLABELED_GRAPH_count_SIGNED
      mode bound zero loops state models]
    exact (election_SCC_public_ENTIRE_actual_COMPLETE_BOTH_MODE_PARTS_loop_BOTH_flags_RETURNS_full_original_Burnside_numerator_SIGNED
      mode bound loops state models).1

theorem election_SCC_public_ENTIRE_actual_BOTH_MODE_BOTH_loop_flags_equivariant_entrypoint_RETURNS_ENTIRE_original_UNLABELED_GRAPH_count_ALL_orders_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionSCCFixedRuntimeState Other) (models : ElectionSCCFixedSignedRuntimeModels state) :
    (electionSCCPublicBurnsideQuery mode bound loops state).value=
      some (.ok (electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)) := by
  by_cases zero:bound=0
  · subst bound
    rw [election_SCC_public_ENTIRE_actual_ZERO_guard_returns_ONE_before_ALL_parts_helpers_factorial_division_assertions_and_cache_effects,
      election_BOTH_MODE_public_ENTIRE_ZERO_original_plain_GRAPH_ORBIT_count_IS_ONE_at_BOTH_loop_flags]
    rfl
  · rw [election_SCC_public_ENTIRE_actual_positive_BOTH_MODE_BOTH_loop_flags_executes_original_TOTAL_DIVMOD_ASSERTION_and_RETURNS_original_UNLABELED_GRAPH_count_SIGNED
      mode bound zero loops state models]

theorem election_CFG_joined_ENTIRE_actual_ITEM_RETURNS_full_native_ordinary_RECURRENCE_and_original_SOURCE_graph_count_with_ALL_cache_updates_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (item : {item : Nat×List Nat // item∈electionAVSignedBlockItems word.val})
    (state : ElectionCFGJoinedSourceState Other) (models : ElectionCFGJoinedSourceSignedModels state) :
    let gamma:=electionCFGKernelGamma word nonempty item
    let ordinary:=electionCFGKernelValue (.content item.val.fst gamma)
    let source:=electionSCCSourceItemCall mode word.val word.property.1 nonempty item state.source
    (electionCFGJoinedSourceItemCall mode word nonempty item state).value=
      some (.ok (ordinary,(item.val.fst^(gamma.val.length-1) : Nat)*
        (electionSCCSourceWordCount mode gamma.val : Int)-ordinary)) ∧
      ElectionCFGJoinedSourceSignedModels (electionCFGJoinedSourceItemCall mode word nonempty item state).state ∧
      (electionCFGJoinedSourceItemCall mode word nonempty item state).state.ordinary.get (.content item.val.fst gamma)=some ordinary ∧
      (electionCFGJoinedSourceItemCall mode word nonempty item state).state.source=source.state ∧
      (electionCFGJoinedSourceItemCall mode word nonempty item state).rootedEffects=source.rootedEffects := by
  let request:ElectionCFGKernelRequest:=.content item.val.fst (electionCFGKernelGamma word nonempty item)
  have ordinary:=election_CFG_kernel_ENTIRE_UNFUELLED_native_QUERY_returns_complete_literal_RECURRENCE_and_preserves_ALL_shared_caches
    request state.ordinary models.1
  have source:=election_SCC_ENTIRE_actual_BOTH_MODE_native_source_calls_RETURN_original_PHYSICAL_GRAPH_COUNTS_and_preserve_both_coupled_cache_models_SIGNED
    mode (electionSCCSourceItemWord word.val word.property.1 nonempty item) state.source models.2
  have sourceValue:(electionSCCSourceItemCall mode word.val word.property.1 nonempty item state.source).value=
      some (.ok (electionSCCSourceWordCount mode (electionCFGKernelGamma word nonempty item).val : Int)):=source.1
  have stored:=(election_CFG_kernel_ENTIRE_actual_success_STORES_SAME_value_at_exact_original_namespace_raw_key state.ordinary request).trans (congrArg some ordinary.1)
  refine ⟨?_,⟨ordinary.2,source.2⟩,stored,rfl,rfl⟩
  change ((electionSCCSourceItemCall mode word.val word.property.1 nonempty item state.source).value.map
    (Except.map (fun count=>((electionCFGKernelQuery request state.ordinary).fst,
      ((item.val.fst^((electionCFGKernelGamma word nonempty item).val.length-1) : Nat) : Int)*count-
        (electionCFGKernelQuery request state.ordinary).fst))))=_
  rw [sourceValue,ordinary.1]
  rfl

theorem election_CFG_joined_ENTIRE_actual_mixed_STEP_preserves_ALL_imported_and_native_SOURCE_cache_models_SIGNED
    {Other : Type} (state : ElectionCFGJoinedSourceState Other) (models : ElectionCFGJoinedSourceSignedModels state)
    (request : ElectionCFGJoinedSourceRequest) : ElectionCFGJoinedSourceSignedModels (electionCFGJoinedSourceStep state request) := by
  cases request with
  | ordinary request=>
    exact ⟨(election_CFG_kernel_ENTIRE_UNFUELLED_native_QUERY_returns_complete_literal_RECURRENCE_and_preserves_ALL_shared_caches request state.ordinary models.1).2,models.2⟩
  | source request=>
    exact ⟨models.1,election_SCC_ENTIRE_actual_source_AND_nested_SOME_EVERY_mixed_step_preserves_all_coupled_cache_models_SIGNED state.source models.2 request⟩
  | item mode word nonempty item=>
    exact (election_CFG_joined_ENTIRE_actual_ITEM_RETURNS_full_native_ordinary_RECURRENCE_and_original_SOURCE_graph_count_with_ALL_cache_updates_SIGNED mode word nonempty item state models).2.1

theorem election_CFG_joined_BLOCKS_ENTIRE_UNFUELLED_QUERY_returns_complete_original_source_dictionary_AND_preserves_ALL_models_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionCFGJoinedBlocksState Other) (models : ElectionCFGJoinedBlocksSignedModels state) :
    ElectionCFGJoinedBlocksSignedModels (electionCFGJoinedBlocksMemoQuery argument word state).state ∧
      (electionCFGJoinedBlocksMemoQuery argument word state).value=
        some (.ok (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val)) := by
  have joined:=election_CFG_joined_BLOCKS_ENTIRE_UNFUELLED_QUERY_preserves_imported_models_AND_projects_complete_actual_runtime
    argument word state models.1
  have original:=election_SCC_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_memo_RUNTIME_RETURNS_complete_source_dictionary_and_preserves_ALL_source_nested_models_SIGNED
    argument word.val word.property.1 state.blocks models.2
  have stateEqual:=congrArg ElectionSCCBlocksRuntimeReply.state joined.2
  change (electionCFGJoinedBlocksMemoQuery argument word state).state.blocks=
    (electionSCCBlocksMemoQuery argument word.val word.property.1 state.blocks).state at stateEqual
  have sourceModels:ElectionSCCBlocksSignedRuntimeModels (electionCFGJoinedBlocksMemoQuery argument word state).state.blocks:=by
    rw [stateEqual]
    exact original.1
  exact ⟨⟨joined.1,sourceModels⟩,(congrArg ElectionSCCBlocksRuntimeReply.value joined.2).trans original.2⟩

theorem election_CFG_joined_BLOCKS_ENTIRE_mixed_BOTH_mode_and_ALL_lower_STEP_preserves_coupled_models_SIGNED
    {Other : Type} (state : ElectionCFGJoinedBlocksState Other) (models : ElectionCFGJoinedBlocksSignedModels state)
    (request : ElectionCFGJoinedBlocksRequest) : ElectionCFGJoinedBlocksSignedModels (electionCFGJoinedBlocksStep state request) := by
  cases request with
  | blocks argument word=>
    exact (election_CFG_joined_BLOCKS_ENTIRE_UNFUELLED_QUERY_returns_complete_original_source_dictionary_AND_preserves_ALL_models_SIGNED argument word state models).1
  | lower request=>
    have lower:=election_CFG_joined_ENTIRE_actual_mixed_STEP_preserves_ALL_imported_and_native_SOURCE_cache_models_SIGNED
      (⟨state.ordinary,state.blocks.source⟩ : ElectionCFGJoinedSourceState Other) ⟨models.1,models.2.1⟩ request
    exact ⟨lower.1,lower.2,models.2.2⟩

theorem election_CFG_joined_ASSEMBLY_ENTIRE_UNFUELLED_QUERY_returns_complete_original_dictionary_AND_preserves_ALL_models_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionCFGJoinedAssemblyState Other) (models : ElectionCFGJoinedAssemblySignedModels state) :
    ElectionCFGJoinedAssemblySignedModels (electionCFGJoinedAssemblyMemoQuery argument word state).cache ∧
      (electionCFGJoinedAssemblyMemoQuery argument word state).value=
        some (.ok (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val)) := by
  have joined:=election_CFG_joined_ASSEMBLY_ENTIRE_UNFUELLED_QUERY_preserves_imported_models_AND_projects_complete_actual_runtime
    argument word state models.1
  have original:=election_SCC_assembly_ENTIRE_UNFUELLED_BOTH_MODE_raw_argument_runtime_DERIVES_complete_dictionary_and_ALL_nested_cache_models_SIGNED
    argument word.val word.property.1 word.property.2 state.assembly models.2
  have cacheEqual:=congrArg ElectionSCCAssemblyRuntimeReply.cache joined.2
  change (electionCFGJoinedAssemblyMemoQuery argument word state).cache.assembly=
    (electionSCCAssemblyMemoQuery argument word.val word.property.1 word.property.2 state.assembly).cache at cacheEqual
  have assemblyModels:ElectionSCCAssemblySignedRuntimeModels (electionCFGJoinedAssemblyMemoQuery argument word state).cache.assembly:=by
    rw [cacheEqual]
    exact original.1
  exact ⟨⟨joined.1,assemblyModels⟩,(congrArg ElectionSCCAssemblyRuntimeReply.value joined.2).trans original.2⟩

theorem election_CFG_joined_ASSEMBLY_ENTIRE_mixed_BOTH_mode_and_ALL_lower_STEP_preserves_coupled_models_SIGNED
    {Other : Type} (state : ElectionCFGJoinedAssemblyState Other) (models : ElectionCFGJoinedAssemblySignedModels state)
    (request : ElectionCFGJoinedAssemblyRequest) : ElectionCFGJoinedAssemblySignedModels (electionCFGJoinedAssemblyStep state request) := by
  cases request with
  | assembly argument word=>
    exact (election_CFG_joined_ASSEMBLY_ENTIRE_UNFUELLED_QUERY_returns_complete_original_dictionary_AND_preserves_ALL_models_SIGNED argument word state models).1
  | lower request=>
    have lower:=election_CFG_joined_BLOCKS_ENTIRE_mixed_BOTH_mode_and_ALL_lower_STEP_preserves_coupled_models_SIGNED
      (⟨state.ordinary,state.assembly.lower⟩ : ElectionCFGJoinedBlocksState Other) ⟨models.1,models.2.1⟩ request
    exact ⟨lower.1,lower.2,models.2.2⟩

theorem election_CFG_joined_FIXED_ENTIRE_QUERY_RETURNS_original_full_dictionary_SUM_AND_preserves_ALL_coupled_models_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionCFGJoinedFixedState Other) (models : ElectionCFGJoinedFixedSignedModels state) :
    ElectionCFGJoinedFixedSignedModels (electionCFGJoinedFixedMemoQuery argument word state).cache ∧
      (electionCFGJoinedFixedMemoQuery argument word state).value=
        some (.ok (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val)) := by
  have joined:=election_CFG_joined_FIXED_ENTIRE_QUERY_preserves_imported_models_AND_projects_complete_actual_runtime_including_FAILURES
    argument word state models.1
  have original:=election_SCC_fixed_ENTIRE_actual_BOTH_MODE_native_sum_caller_RETURNS_original_fixed_evaluator_and_preserves_ALL_nested_caches_SIGNED
    argument word.val word.property.1 word.property.2 state.fixed models.2
  have cacheEqual:=congrArg ElectionSCCFixedRuntimeReply.cache joined.2
  change (electionCFGJoinedFixedMemoQuery argument word state).cache.fixed=
    (electionSCCFixedMemoQuery argument word.val word.property.1 word.property.2 state.fixed).cache at cacheEqual
  refine ⟨⟨joined.1,?_⟩,(congrArg ElectionSCCFixedRuntimeReply.value joined.2).trans original.2⟩
  rw [cacheEqual]
  exact original.1

theorem election_CFG_joined_PUBLIC_ENTIRE_QUERY_COUNTS_original_PLAIN_unlabeled_graphs_AND_preserves_ALL_coupled_models_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionCFGJoinedFixedState Other) (models : ElectionCFGJoinedFixedSignedModels state) :
    ElectionCFGJoinedFixedSignedModels (electionCFGJoinedPublicBurnsideQuery mode bound loops state).cache ∧
      (electionCFGJoinedPublicBurnsideQuery mode bound loops state).value=
        some (.ok (electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)) := by
  have joined:=election_CFG_joined_PUBLIC_ENTIRE_QUERY_preserves_imported_models_AND_projects_actual_PUBLIC_both_modes_flags_and_zero_guard
    mode bound loops state models.1
  have oldModels:=election_SCC_public_ENTIRE_actual_BOTH_MODE_BOTH_loop_flags_query_preserves_ALL_covered_cache_models_SIGNED mode bound loops state.fixed models.2
  have oldCount:=election_SCC_public_ENTIRE_actual_BOTH_MODE_BOTH_loop_flags_equivariant_entrypoint_RETURNS_ENTIRE_original_UNLABELED_GRAPH_count_ALL_orders_SIGNED
    mode bound loops state.fixed models.2
  have cacheEqual:=congrArg ElectionSCCPublicBurnsideReply.cache joined.2
  change (electionCFGJoinedPublicBurnsideQuery mode bound loops state).cache.fixed=
    (electionSCCPublicBurnsideQuery mode bound loops state.fixed).cache at cacheEqual
  refine ⟨⟨joined.1,?_⟩,(congrArg ElectionSCCPublicBurnsideReply.value joined.2).trans oldCount⟩
  rw [cacheEqual]
  exact oldModels

theorem election_CFG_joined_PUBLIC_ENTIRE_POSITIVE_native_TOTAL_DIVMOD_ASSERTION_is_original_GRAPH_ORBIT_count_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (nonzero : bound≠0) (loops : Bool)
    (state : ElectionCFGJoinedFixedState Other) (models : ElectionCFGJoinedFixedSignedModels state) :
    let result:=electionCFGJoinedPublicBurnsideQuery mode bound loops state
    let count:=(electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)
    result.total=some (electionModePublicBurnsideNumerator (electionSCCSourcePhysicalMode mode) bound loops) ∧
      result.quotient=some count ∧ result.remainder=some 0 ∧ result.value=some (.ok count) := by
  have joined:=(election_CFG_joined_PUBLIC_ENTIRE_QUERY_preserves_imported_models_AND_projects_actual_PUBLIC_both_modes_flags_and_zero_guard
    mode bound loops state models.1).2
  have old:=election_SCC_public_ENTIRE_actual_positive_BOTH_MODE_BOTH_loop_flags_executes_original_TOTAL_DIVMOD_ASSERTION_and_RETURNS_original_UNLABELED_GRAPH_count_SIGNED
    mode bound nonzero loops state.fixed models.2
  have same:=joined.trans old
  exact ⟨congrArg ElectionSCCPublicBurnsideReply.total same,congrArg ElectionSCCPublicBurnsideReply.quotient same,
    congrArg ElectionSCCPublicBurnsideReply.remainder same,congrArg ElectionSCCPublicBurnsideReply.value same⟩

theorem election_CFG_joined_PUBLIC_ENTIRE_BOTH_mode_flag_public_fixed_and_ALL_lower_STEP_preserves_ALL_models_SIGNED
    {Other : Type} (state : ElectionCFGJoinedFixedState Other) (models : ElectionCFGJoinedFixedSignedModels state)
    (request : ElectionCFGJoinedPublicRequest) : ElectionCFGJoinedFixedSignedModels (electionCFGJoinedPublicStep state request) := by
  cases request with
  | query mode bound loops=>
    exact (election_CFG_joined_PUBLIC_ENTIRE_QUERY_COUNTS_original_PLAIN_unlabeled_graphs_AND_preserves_ALL_coupled_models_SIGNED mode bound loops state models).1
  | fixed argument word=>
    exact (election_CFG_joined_FIXED_ENTIRE_QUERY_RETURNS_original_full_dictionary_SUM_AND_preserves_ALL_coupled_models_SIGNED argument word state models).1
  | lower request=>
    have lower:=election_CFG_joined_ASSEMBLY_ENTIRE_mixed_BOTH_mode_and_ALL_lower_STEP_preserves_coupled_models_SIGNED
      (⟨state.ordinary,state.fixed.lower⟩ : ElectionCFGJoinedAssemblyState Other) ⟨models.1,models.2.1⟩ request
    exact ⟨lower.1,lower.2,models.2.2⟩

theorem election_CFG_A_ENTIRE_actual_joined_PUBLIC_and_ALL_lower_STEP_preserves_ALL_seven_and_election_models_SIGNED
    {Other : Type} (state : ElectionCFGJoinedFixedState Other) (models : ElectionCFGJoinedPublicASignedModels state)
    (request : ElectionCFGJoinedPublicRequest) : ElectionCFGJoinedPublicASignedModels (electionCFGJoinedPublicStep state request) := by
  have old:=election_CFG_joined_PUBLIC_ENTIRE_BOTH_mode_flag_public_fixed_and_ALL_lower_STEP_preserves_ALL_models_SIGNED
    state ⟨models.1.1,models.2⟩ request
  refine ⟨⟨old.1,?_⟩,old.2⟩
  rw [election_CFG_A_ENTIRE_joined_PUBLIC_and_ALL_lower_STEP_preserves_ENTIRE_reach_dictionary]
  exact models.1.2

theorem election_CFG_A_ENTIRE_mixed_actual_PUBLIC_fixed_assembly_block_source_ROOTED_and_SEVEN_function_STEP_preserves_ALL_models_SIGNED
    {Other : Type} (state : ElectionCFGJoinedFixedState Other) (models : ElectionCFGJoinedPublicASignedModels state)
    (request : ElectionCFGJoinedPublicARequest) : ElectionCFGJoinedPublicASignedModels (electionCFGJoinedPublicAStep state request) := by
  cases request with
  | joined request=>exact election_CFG_A_ENTIRE_actual_joined_PUBLIC_and_ALL_lower_STEP_preserves_ALL_seven_and_election_models_SIGNED state models request
  | reach word pools=>exact ⟨(election_CFG_A_ENTIRE_UNFUELLED_QUERY_returns_literal_A_and_preserves_ALL_seven_cache_models word pools state.ordinary models.1).2,models.2⟩

theorem election_CFG_SR_ENTIRE_actual_SOURCE_ROOTED_PUBLIC_and_ALL_nested_STEP_preserves_ALL_shared_models_SIGNED
    {Other : Type} (state : ElectionCFGJoinedFixedState Other) (models : ElectionCFGJoinedPublicASignedModels state)
    (request : ElectionCFGJoinedSRRequest) : ElectionCFGJoinedPublicASignedModels (electionCFGJoinedSRStep state request) := by
  cases request with
  | joined request=>exact election_CFG_A_ENTIRE_mixed_actual_PUBLIC_fixed_assembly_block_source_ROOTED_and_SEVEN_function_STEP_preserves_ALL_models_SIGNED state models request
  | source word=>exact ⟨(election_CFG_SR_ENTIRE_actual_S_QUERY_returns_FULL_A_dictionary_SUM_AND_preserves_ALL_seven_models word state.ordinary models.1).2,models.2⟩
  | rooted word=>exact ⟨(election_CFG_SR_ENTIRE_actual_R_QUERY_returns_complete_source_recurrence_AND_preserves_ALL_seven_models word state.ordinary models.1).2,models.2⟩

theorem election_CFG_G2_ENTIRE_actual_G2_S2_SR_PUBLIC_and_ALL_nested_STEP_preserves_ALL_shared_models_SIGNED
    {Other : Type} (state : ElectionCFGG2State (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGG2JoinedSignedModels state)
    (request : ElectionCFGG2JoinedRequest) : ElectionCFGG2JoinedSignedModels (electionCFGG2JoinedStep state request) := by
  cases request with
  | lower request=>
    have next:=election_CFG_SR_ENTIRE_actual_SOURCE_ROOTED_PUBLIC_and_ALL_nested_STEP_preserves_ALL_shared_models_SIGNED
      (⟨state.ordinary,state.other⟩ : ElectionCFGJoinedFixedState Other) ⟨models.1.1,models.2⟩ request
    exact ⟨⟨next.1,models.1.2⟩,next.2⟩
  | sink word=>
    have next:=election_CFG_G2_ENTIRE_UNFUELLED_QUERY_returns_complete_literal_table_AND_ALL_shared_models_and_other_state word state models.1
    refine ⟨next.2.1,?_⟩
    change ElectionSCCFixedSignedRuntimeModels (electionCFGG2Query word state).snd.other
    rw [next.2.2]
    exact models.2
  | sourceSink word=>
    have next:=election_CFG_G2_S2_ENTIRE_actual_QUERY_returns_original_count_AND_preserves_ALL_models_and_other_state word state models.1
    refine ⟨next.2.1,?_⟩
    change ElectionSCCFixedSignedRuntimeModels (electionCFGG2S2Query word state).snd.other
    rw [next.2.2]
    exact models.2

theorem election_CFG_G2_ENTIRE_ANY_COLD_G2_S2_SR_PUBLIC_and_ALL_nested_history_DERIVES_ALL_shared_models_SIGNED
    {Other : Type} (requests : List ElectionCFGG2JoinedRequest) : ElectionCFGG2JoinedSignedModels (electionCFGG2JoinedHistory (Other:=Other) requests) := by
  have loop:∀ (items : List ElectionCFGG2JoinedRequest) (state : ElectionCFGG2State (ElectionSCCFixedRuntimeState Other)),
      ElectionCFGG2JoinedSignedModels state→ElectionCFGG2JoinedSignedModels (items.foldl electionCFGG2JoinedStep state):=by
    intro items
    induction items with
    | nil=>intro state models;exact models
    | cons item rest ih=>
      intro state models
      exact ih _ (election_CFG_G2_ENTIRE_actual_G2_S2_SR_PUBLIC_and_ALL_nested_STEP_preserves_ALL_shared_models_SIGNED state models item)
  exact loop requests _ ⟨⟨election_CFG_A_ENTIRE_ANY_COLD_mixed_SEVEN_namespace_history_DERIVES_coupled_models_WITHOUT_preloaded_counts [],
    fun _ _ impossible=>by cases impossible⟩,election_SCC_fixed_ENTIRE_COLD_state_DERIVES_ALL_own_assembly_block_source_and_nested_cache_models_SIGNED⟩

theorem election_CFG_G3_ENTIRE_actual_G3_G2_S2_SR_PUBLIC_and_ALL_nested_STEP_preserves_ALL_shared_models_SIGNED
    {Other : Type} (state : ElectionCFGG3State (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGG3JoinedSignedModels state)
    (request : ElectionCFGG3JoinedRequest) : ElectionCFGG3JoinedSignedModels (electionCFGG3JoinedStep state request) := by
  cases request with
  | lower request=>
    have next:=election_CFG_G2_ENTIRE_actual_G2_S2_SR_PUBLIC_and_ALL_nested_STEP_preserves_ALL_shared_models_SIGNED state.base ⟨models.1.1,models.2⟩ request
    exact ⟨⟨next.1,models.1.2⟩,next.2⟩
  | pointed word pools=>
    have next:=election_CFG_G3_ENTIRE_UNFUELLED_QUERY_returns_complete_literal_table_AND_ALL_shared_models_and_G2_other_frame word pools state models.1
    refine ⟨next.2.1,?_⟩
    change ElectionSCCFixedSignedRuntimeModels (electionCFGG3Query word pools state).snd.base.other
    have other:(electionCFGG3Query word pools state).snd.base.other=state.base.other:=congrArg Prod.snd next.2.2
    rw [other]
    exact models.2

theorem election_CFG_G3_ENTIRE_ANY_COLD_G3_G2_S2_SR_PUBLIC_and_ALL_nested_history_DERIVES_ALL_shared_models_SIGNED
    {Other : Type} (requests : List ElectionCFGG3JoinedRequest) : ElectionCFGG3JoinedSignedModels (electionCFGG3JoinedHistory (Other:=Other) requests) := by
  have loop:∀ (items : List ElectionCFGG3JoinedRequest) (state : ElectionCFGG3State (ElectionSCCFixedRuntimeState Other)),
      ElectionCFGG3JoinedSignedModels state→ElectionCFGG3JoinedSignedModels (items.foldl electionCFGG3JoinedStep state):=by
    intro items
    induction items with
    | nil=>intro state models;exact models
    | cons item rest ih=>
      intro state models
      exact ih _ (election_CFG_G3_ENTIRE_actual_G3_G2_S2_SR_PUBLIC_and_ALL_nested_STEP_preserves_ALL_shared_models_SIGNED state models item)
  have base:=election_CFG_G2_ENTIRE_ANY_COLD_G2_S2_SR_PUBLIC_and_ALL_nested_history_DERIVES_ALL_shared_models_SIGNED (Other:=Other) []
  exact loop requests _ ⟨⟨base.1,fun _ _ _ impossible=>by cases impossible⟩,base.2⟩

theorem election_CFG_GLOBAL_ENTIRE_actual_PUBLIC_COUNTS_all_original_GRAPH_ORBITS_AND_preserves_ALL_native_PARTS_and_election_ROOTED_models_SIGNED
    {Other : Type} (kind : ElectionCFGPublicKind) (size : Nat) (loops : Bool) (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other))
    (models : ElectionCFGGlobalSignedModels state) :
    (electionCFGGlobalPublicQuery kind size loops state).value=.ok (electionCFGPublicOriginalGraphCount kind loops size : Int) ∧
      ElectionCFGGlobalSignedModels (electionCFGGlobalPublicQuery kind size loops state).cache ∧
      (electionCFGGlobalPublicQuery kind size loops state).cache.native.base.other=state.native.base.other := by
  have projected:=election_CFG_GLOBAL_ENTIRE_actual_PUBLIC_uses_returned_PARTS_lru_tuple_AND_projects_to_complete_original_native_reply kind size loops state models.2
  have cache:=congrArg ElectionCFGPublicReply.cache projected
  have value:=congrArg ElectionCFGPublicReply.value projected
  change (electionCFGGlobalPublicQuery kind size loops state).cache.native=(electionCFGPublicNativeQuery kind size loops state.native).cache at cache
  change (electionCFGGlobalPublicQuery kind size loops state).value=(electionCFGPublicNativeQuery kind size loops state.native).value at value
  have native:=election_CFG_PUBLIC_ENTIRE_actual_QUERY_retains_ALL_updated_shared_caches_AND_original_election_ROOTED_state kind size loops state.native models.1.1
  refine ⟨value.trans (election_CFG_PUBLIC_ENTIRE_actual_ALL_FIVE_QUERY_COUNTS_original_GRAPH_ORBITS_at_ALL_sizes_and_BOTH_loop_flags kind size loops state.native models.1.1),
    ⟨?_,(election_CFG_GLOBAL_ENTIRE_actual_PUBLIC_retains_entire_PARTS_namespace_AND_its_full_model kind size loops state models.2).1⟩,?_⟩
  · rw [cache]
    refine ⟨native.1,?_⟩
    rw [native.2]
    exact models.1.2
  · rw [cache,native.2]

theorem election_CFG_API_ENTIRE_actual_ALL_wrappers_COUNT_original_GRAPH_ORBITS_AND_preserve_ALL_global_PARTS_native_and_ROOTED_models_SIGNED
    {Other : Type} (wrapper : ElectionCFGWrapper) (size : Nat) (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other))
    (models : ElectionCFGGlobalSignedModels state) :
    (electionCFGWrapperQuery wrapper (size : Int) state).value=
        .ok (electionCFGPublicOriginalGraphCount (electionCFGWrapperKind wrapper) (electionCFGWrapperLoops wrapper) size : Int) ∧
      ElectionCFGGlobalSignedModels (electionCFGWrapperQuery wrapper (size : Int) state).cache ∧
      (electionCFGWrapperQuery wrapper (size : Int) state).cache.native.base.other=state.native.base.other := by
  have result:=election_CFG_GLOBAL_ENTIRE_actual_PUBLIC_COUNTS_all_original_GRAPH_ORBITS_AND_preserves_ALL_native_PARTS_and_election_ROOTED_models_SIGNED
    (electionCFGWrapperKind wrapper) size (electionCFGWrapperLoops wrapper) state models
  rw [election_CFG_API_ENTIRE_ALL_three_actual_wrapper_modes_and_sink_loop_flags_SELECT_exact_global_PUBLIC_call_at_EVERY_natural_size]
  refine ⟨?_,result.2⟩
  change ((electionCFGGlobalPublicQuery (electionCFGWrapperKind wrapper) size (electionCFGWrapperLoops wrapper) state).value.mapError ElectionCFGAPIError.assertion)=_
  rw [result.1]
  rfl

theorem election_CFG_SEQUENCE_ENTIRE_actual_ordered_LOOP_COUNTS_original_graphs_at_EVERY_input_size_AND_retains_ALL_returned_global_caches_SIGNED
    {Other : Type} (wrapper : ElectionCFGWrapper) (items : List Nat) (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other))
    (models : ElectionCFGGlobalSignedModels state) :
    (electionCFGSequenceLoop wrapper items state).value=
        .ok (items.map (fun size=>(electionCFGPublicOriginalGraphCount (electionCFGWrapperKind wrapper) (electionCFGWrapperLoops wrapper) size : Int))) ∧
      ElectionCFGGlobalSignedModels (electionCFGSequenceLoop wrapper items state).cache ∧
      (electionCFGSequenceLoop wrapper items state).cache.native.base.other=state.native.base.other := by
  induction items generalizing state with
  | nil=>exact ⟨rfl,models,rfl⟩
  | cons size rest ih=>
    have first:=election_CFG_API_ENTIRE_actual_ALL_wrappers_COUNT_original_GRAPH_ORBITS_AND_preserve_ALL_global_PARTS_native_and_ROOTED_models_SIGNED wrapper size state models
    have next:=ih (electionCFGWrapperQuery wrapper (size : Int) state).cache first.2.1
    rw [electionCFGSequenceLoop]
    dsimp only
    rw [first.1]
    dsimp only
    refine ⟨?_,next.2.1,next.2.2.trans first.2.2⟩
    rw [next.1]
    rfl

theorem election_CFG_SEQUENCE_ENTIRE_EVERY_named_FULL_prefix_COUNTS_original_GRAPH_ORBITS_at_ALL_sizes_and_retains_ALL_global_PARTS_native_ROOTED_models_SIGNED
    {Other : Type} (name : String) (wrapper : ElectionCFGWrapper) (found : electionCFGSequenceLookup name=some wrapper)
    (bound : Int) (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGGlobalSignedModels state) :
    (electionCFGSequenceQuery name bound state).value=
        .ok ((List.range bound.toNat).map (fun i=>(electionCFGPublicOriginalGraphCount (electionCFGWrapperKind wrapper) (electionCFGWrapperLoops wrapper) (i+1) : Int))) ∧
      ElectionCFGGlobalSignedModels (electionCFGSequenceQuery name bound state).cache ∧
      (electionCFGSequenceQuery name bound state).cache.native.base.other=state.native.base.other := by
  by_cases small:bound<1
  · have zero:bound.toNat=0:=by omega
    rw [election_CFG_SEQUENCE_ENTIRE_signed_EMPTY_prefix_guard_precedes_EVEN_unknown_name_lookup_and_preserves_ALL_global_caches name bound small,zero]
    exact ⟨rfl,models,rfl⟩
  · rw [electionCFGSequenceQuery,ite_eq_right small,found]
    dsimp only
    have loop:=election_CFG_SEQUENCE_ENTIRE_actual_ordered_LOOP_COUNTS_original_graphs_at_EVERY_input_size_AND_retains_ALL_returned_global_caches_SIGNED
      wrapper ((List.range bound.toNat).map (fun i=>i+1)) state models
    rw [List.map_map] at loop
    exact loop

theorem election_CFG_API_ENTIRE_raw_signed_requests_preserve_ALL_models_and_ROOTED_state_including_both_error_and_small_size_branches_SIGNED
    {Other : Type} (size : Int) (name : String) (loops : Bool) (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other))
    (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionCFGRawPublicQuery size name loops state).cache ∧
      (electionCFGRawPublicQuery size name loops state).cache.native.base.other=state.native.base.other := by
  rw [electionCFGRawPublicQuery]
  split
  · exact ⟨models,rfl⟩
  · cases found:electionCFGPublicKindLookup name with
    | none=>exact ⟨models,rfl⟩
    | some kind=>
      dsimp only
      split
      · exact ⟨models,rfl⟩
      · exact (election_CFG_GLOBAL_ENTIRE_actual_PUBLIC_COUNTS_all_original_GRAPH_ORBITS_AND_preserves_ALL_native_PARTS_and_election_ROOTED_models_SIGNED kind size.toNat loops state models).2

theorem election_CFG_WRAPPERS_ENTIRE_signed_requests_preserve_ALL_models_and_ROOTED_state_SIGNED
    {Other : Type} (wrapper : ElectionCFGWrapper) (size : Int) (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other))
    (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionCFGWrapperQuery wrapper size state).cache ∧
      (electionCFGWrapperQuery wrapper size state).cache.native.base.other=state.native.base.other := by
  rw [electionCFGWrapperQuery.eq_def]
  split
  · exact ⟨models,rfl⟩
  · cases wrapper with
    | cfg sink loops=>exact election_CFG_API_ENTIRE_raw_signed_requests_preserve_ALL_models_and_ROOTED_state_including_both_error_and_small_size_branches_SIGNED size _ loops state models
    | source sink loops=>exact election_CFG_API_ENTIRE_raw_signed_requests_preserve_ALL_models_and_ROOTED_state_including_both_error_and_small_size_branches_SIGNED size _ loops state models
    | strong loops=>exact election_CFG_API_ENTIRE_raw_signed_requests_preserve_ALL_models_and_ROOTED_state_including_both_error_and_small_size_branches_SIGNED size _ loops state models

theorem election_CFG_SEQUENCE_ENTIRE_ALL_signed_bounds_and_names_preserve_ALL_global_models_and_ROOTED_state_including_unknown_name_errors_SIGNED
    {Other : Type} (name : String) (bound : Int) (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other))
    (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionCFGSequenceQuery name bound state).cache ∧
      (electionCFGSequenceQuery name bound state).cache.native.base.other=state.native.base.other := by
  by_cases small:bound<1
  · rw [election_CFG_SEQUENCE_ENTIRE_signed_EMPTY_prefix_guard_precedes_EVEN_unknown_name_lookup_and_preserves_ALL_global_caches name bound small]
    exact ⟨models,rfl⟩
  · cases found:electionCFGSequenceLookup name with
    | none=>
      rw [election_CFG_SEQUENCE_ENTIRE_unknown_name_after_positive_guard_raises_exact_ValueError_without_ANY_helper_or_cache_effects name bound (by omega) found]
      exact ⟨models,rfl⟩
    | some wrapper=>exact (election_CFG_SEQUENCE_ENTIRE_EVERY_named_FULL_prefix_COUNTS_original_GRAPH_ORBITS_at_ALL_sizes_and_retains_ALL_global_PARTS_native_ROOTED_models_SIGNED name wrapper found bound state models).2

theorem election_CFG_GLOBAL_ENTIRE_actual_CFG_API_private_function_PARTS_hit_miss_clear_STEP_preserves_ALL_shared_models_SIGNED
    {Other : Type} (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGGlobalSignedModels state)
    (request : ElectionCFGGlobalRequest) : ElectionCFGGlobalSignedModels (electionCFGGlobalStep state request) := by
  cases request with
  | kernel request=>
    have next:=election_CFG_R2_ENTIRE_actual_SIX_query_preserves_ALL_ordinary_G2_G3_models_and_frame request state.native models.1.1
    refine ⟨⟨next.2.1,?_⟩,models.2⟩
    change ElectionSCCFixedSignedRuntimeModels (electionCFGR2KernelCall request state.native).snd.base.other
    rw [show (electionCFGR2KernelCall request state.native).snd.base.other=state.native.base.other from congrArg Prod.snd next.2.2]
    exact models.1.2
  | reachable word pools=>
    have next:=election_CFG_A_ENTIRE_UNFUELLED_QUERY_returns_literal_A_and_preserves_ALL_seven_cache_models word pools state.native.base.ordinary models.1.1.1.1
    exact ⟨⟨⟨⟨next.2,models.1.1.1.2⟩,models.1.1.2⟩,models.1.2⟩,models.2⟩
  | sinkTable word=>
    have next:=election_CFG_G2_ENTIRE_UNFUELLED_QUERY_returns_complete_literal_table_AND_ALL_shared_models_and_other_state word state.native.base models.1.1.1
    refine ⟨⟨⟨next.2.1,models.1.1.2⟩,?_⟩,models.2⟩
    change ElectionSCCFixedSignedRuntimeModels (electionCFGG2Query word state.native.base).snd.other
    rw [next.2.2]
    exact models.1.2
  | pointedTable word pools=>
    have next:=election_CFG_G3_ENTIRE_UNFUELLED_QUERY_returns_complete_literal_table_AND_ALL_shared_models_and_G2_other_frame word pools state.native models.1.1
    refine ⟨⟨next.2.1,?_⟩,models.2⟩
    change ElectionSCCFixedSignedRuntimeModels (electionCFGG3Query word pools state.native).snd.base.other
    rw [show (electionCFGG3Query word pools state.native).snd.base.other=state.native.base.other from congrArg Prod.snd next.2.2]
    exact models.1.2
  | fixed kind word=>
    have next:=election_CFG_PUBLIC_ENTIRE_ALL_FIVE_actual_fixed_CALLS_return_complete_native_values_AND_preserve_ALL_shared_models_and_SCC_frame kind word state.native models.1.1
    refine ⟨⟨next.2.1,?_⟩,models.2⟩
    change ElectionSCCFixedSignedRuntimeModels (electionCFGPublicFixedQuery kind word state.native).snd.base.other
    rw [next.2.2]
    exact models.1.2
  | publicCall kind size loops=>exact (election_CFG_GLOBAL_ENTIRE_actual_PUBLIC_COUNTS_all_original_GRAPH_ORBITS_AND_preserves_ALL_native_PARTS_and_election_ROOTED_models_SIGNED kind size loops state models).2.1
  | raw size name loops=>exact (election_CFG_API_ENTIRE_raw_signed_requests_preserve_ALL_models_and_ROOTED_state_including_both_error_and_small_size_branches_SIGNED size name loops state models).1
  | wrapper wrapper size=>exact (election_CFG_WRAPPERS_ENTIRE_signed_requests_preserve_ALL_models_and_ROOTED_state_SIGNED wrapper size state models).1
  | sequenceCall name bound=>exact (election_CFG_SEQUENCE_ENTIRE_ALL_signed_bounds_and_names_preserve_ALL_global_models_and_ROOTED_state_including_unknown_name_errors_SIGNED name bound state models).1
  | parts key=>
    have next:=election_CFG_PARTS_ENTIRE_actual_QUERY_returns_complete_source_tuple_STORES_raw_key_and_preserves_native_state_ALL_models_and_immediate_hit key state models.2
    refine ⟨?_,next.2.1⟩
    change ElectionCFGG3JoinedSignedModels (electionCFGPartsQuery key state).snd.native
    rw [next.2.2.1]
    exact models.1
  | clearParts=>exact ⟨models.1,(election_CFG_PARTS_ENTIRE_lru_CLEAR_removes_ALL_signed_keys_preserves_entire_native_stack_and_derives_model state).2.2⟩

theorem election_CFG_GLOBAL_ENTIRE_ANY_COLD_actual_CFG_API_private_and_PARTS_clear_history_DERIVES_ALL_models_SIGNED
    {Other : Type} (requests : List ElectionCFGGlobalRequest) : ElectionCFGGlobalSignedModels (electionCFGGlobalHistory (Other:=Other) requests) := by
  have loop:∀ (items : List ElectionCFGGlobalRequest) (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)),
      ElectionCFGGlobalSignedModels state→ElectionCFGGlobalSignedModels (items.foldl electionCFGGlobalStep state):=by
    intro items
    induction items with
    | nil=>intro state models;exact models
    | cons item rest ih=>
      intro state models
      exact ih _ (election_CFG_GLOBAL_ENTIRE_actual_CFG_API_private_function_PARTS_hit_miss_clear_STEP_preserves_ALL_shared_models_SIGNED state models item)
  exact loop requests _ ⟨election_CFG_G3_ENTIRE_ANY_COLD_G3_G2_S2_SR_PUBLIC_and_ALL_nested_history_DERIVES_ALL_shared_models_SIGNED (Other:=Other) [],fun _ _ impossible=>by cases impossible⟩

theorem election_PARTS_AV_SOURCE_ENTIRE_actual_MISS_calls_index_FIRST_then_shared_PARTS_ONLY_on_index_success_AND_projects_exact_native_source_reply_SIGNED
    (state : ElectionAVDerangementMemoCache) (models : ElectionAVDerangementSignedCacheModels state)
    (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) (input : Int) :
    (electionPartsAVSourcesMissCall state parts input).fst=electionAVDerangementSourcesMissCall state input ∧
      ElectionPartsMemoModels (electionPartsAVSourcesMissCall state parts input).snd := by
  have index:=election_AV_public_ENTIRE_actual_DERANGEMENT_memo_query_preserves_derived_cache_and_returns_original_WORD_counts_or_exact_error_SIGNED state models input
  rw [electionPartsAVSourcesMissCall,electionAVDerangementSourcesMissCall]
  dsimp only
  cases returned:(electionAVDerangementMemoQuery state input).value with
  | none=>exact ⟨rfl,partModels⟩
  | some reply=>
    cases reply with
    | error error=>exact ⟨rfl,partModels⟩
    | ok value=>
      have positive:¬input<1:=by
        intro invalid
        rw [ite_eq_left invalid,returned] at index
        cases index.2
      have tuple:=election_PARTS_ENTIRE_memo_QUERY_returns_complete_tuple_preserves_model_and_STORES_exact_raw_key input parts partModels
      refine ⟨?_,tuple.2.1⟩
      have raw:(electionPartsMemoQuery input parts).fst.map Subtype.val=pythonPartsSource input.toNat:=by
        rw [tuple.1,election_CFG_PARTS_ENTIRE_signed_source_tuple_VALUE_IS_literal_complete_PARTS_enumeration,ite_eq_right (by omega)]
      rw [raw]

theorem election_PARTS_AV_SOURCES_ENTIRE_actual_OWN_QUERY_projects_complete_native_reply_AND_preserves_shared_PARTS_model_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state)
    (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) (input : Int) :
    (electionPartsAVSourcesMemoQuery state parts input).fst=electionAVSourcesMemoQuery state input ∧
      ElectionPartsMemoModels (electionPartsAVSourcesMemoQuery state parts input).snd := by
  cases found:state.memo input with
  | some dictionary=>rw [electionPartsAVSourcesMemoQuery,electionAVSourcesMemoQuery,found];exact ⟨rfl,partModels⟩
  | none=>
    have miss:=election_PARTS_AV_SOURCE_ENTIRE_actual_MISS_calls_index_FIRST_then_shared_PARTS_ONLY_on_index_success_AND_projects_exact_native_source_reply_SIGNED state.lower models.1 parts partModels input
    rw [electionPartsAVSourcesMemoQuery,electionAVSourcesMemoQuery,found]
    dsimp only
    refine ⟨?_,miss.2⟩
    rw [miss.1]
    all_goals rfl

theorem election_PARTS_AV_SOURCE_FIXED_ENTIRE_actual_MISS_projects_native_UNIT_or_strict_derangement_branch_AND_preserves_PARTS_model_SIGNED
    (state : ElectionAVSourcesMemoCache) (models : ElectionAVSourcesSignedCacheModels state)
    (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) (word : List Nat) :
    (electionPartsAVSourceFixedMissCall state parts word).fst=electionAVSourceFixedMissCall state word ∧
      ElectionPartsMemoModels (electionPartsAVSourceFixedMissCall state parts word).snd := by
  by_cases unit:1∈word
  · rw [electionPartsAVSourceFixedMissCall,ite_eq_left unit]
    exact ⟨rfl,partModels⟩
  · have source:=election_PARTS_AV_SOURCES_ENTIRE_actual_OWN_QUERY_projects_complete_native_reply_AND_preserves_shared_PARTS_model_SIGNED state models parts partModels (word.sum : Int)
    rw [electionPartsAVSourceFixedMissCall,ite_eq_right unit,electionAVSourceFixedMissCall,ite_eq_right unit]
    dsimp only
    refine ⟨?_,source.2⟩
    rw [source.1]
    all_goals rfl

theorem election_PARTS_AV_SOURCE_FIXED_ENTIRE_actual_OWN_QUERY_projects_complete_native_reply_ALL_raw_tuple_branches_AND_preserves_PARTS_model_SIGNED
    (state : ElectionAVSourceFixedMemoCache) (models : ElectionAVSourceFixedSignedCacheModels state)
    (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) (word : List Nat) :
    (electionPartsAVSourceFixedMemoQuery state parts word).fst=electionAVSourceFixedMemoQuery state word ∧
      ElectionPartsMemoModels (electionPartsAVSourceFixedMemoQuery state parts word).snd := by
  cases found:state.memo word with
  | some value=>rw [electionPartsAVSourceFixedMemoQuery,electionAVSourceFixedMemoQuery,found];exact ⟨rfl,partModels⟩
  | none=>
    have miss:=election_PARTS_AV_SOURCE_FIXED_ENTIRE_actual_MISS_projects_native_UNIT_or_strict_derangement_branch_AND_preserves_PARTS_model_SIGNED state.lower models.1 parts partModels word
    rw [electionPartsAVSourceFixedMemoQuery,electionAVSourceFixedMemoQuery,found]
    dsimp only
    refine ⟨?_,miss.2⟩
    rw [miss.1]
    all_goals rfl

theorem election_PARTS_SCC_SOURCE_ENTIRE_actual_BOTH_mode_dispatch_projects_original_whole_source_runtime_AND_retains_shared_PARTS_model_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionSCCSourceWord)
    (state : ElectionSCCSourceRuntimeState Other) (models : ElectionSCCSourceSignedRuntimeModels state)
    (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) :
    (electionPartsSCCSourceRuntimeCall mode word state parts).fst=electionSCCSourceRuntimeCall mode word state ∧
      ElectionPartsMemoModels (electionPartsSCCSourceRuntimeCall mode word state parts).snd := by
  cases mode with
  | some=>exact ⟨rfl,partModels⟩
  | every=>
    have reply:=election_PARTS_AV_SOURCE_FIXED_ENTIRE_actual_OWN_QUERY_projects_complete_native_reply_ALL_raw_tuple_branches_AND_preserves_PARTS_model_SIGNED state.everySource models.2 parts partModels word.val
    rw [electionPartsSCCSourceRuntimeCall,electionSCCSourceRuntimeCall]
    dsimp only
    refine ⟨?_,reply.2⟩
    rw [reply.1]

theorem election_PARTS_CFG_SOURCE_ENTIRE_actual_divisor_subset_ITEM_executes_ordinary_FIRST_then_complete_source_and_projects_ALL_original_fields_and_ROOTED_effects_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (item : {item : Nat×List Nat // item∈electionAVSignedBlockItems word.val})
    (state : ElectionCFGJoinedSourceState Other) (sourceModels : ElectionSCCSourceSignedRuntimeModels state.source)
    (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) :
    (electionPartsCFGSourceItemCall mode word nonempty item state parts).fst=electionCFGJoinedSourceItemCall mode word nonempty item state ∧
      ElectionPartsMemoModels (electionPartsCFGSourceItemCall mode word nonempty item state parts).snd := by
  have source:=election_PARTS_SCC_SOURCE_ENTIRE_actual_BOTH_mode_dispatch_projects_original_whole_source_runtime_AND_retains_shared_PARTS_model_SIGNED
    mode (electionSCCSourceItemWord word.val word.property.1 nonempty item) state.source sourceModels parts partModels
  rw [electionPartsCFGSourceItemCall,electionCFGJoinedSourceItemCall]
  dsimp only
  refine ⟨?_,source.2⟩
  rw [source.1]
  rfl

theorem election_PARTS_CFG_SOURCE_ENTIRE_actual_divisor_subset_ITEM_COUNTS_original_ordinary_and_marked_GRAPH_populations_AND_preserves_ALL_source_and_PARTS_models_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (item : {item : Nat×List Nat // item∈electionAVSignedBlockItems word.val})
    (state : ElectionCFGJoinedSourceState Other) (models : ElectionCFGJoinedSourceSignedModels state)
    (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) :
    let gamma:=electionCFGKernelGamma word nonempty item
    let ordinary:=electionOrdinarySourceWordContent item.val.fst gamma.val
    let reply:=electionPartsCFGSourceItemCall mode word nonempty item state parts
    reply.fst.value=some (.ok (ordinary,(item.val.fst^(gamma.val.length-1) : Nat)*
      (electionSCCSourceWordCount mode gamma.val : Int)-ordinary)) ∧
      ElectionCFGJoinedSourceSignedModels reply.fst.state ∧ ElectionPartsMemoModels reply.snd ∧
      reply.fst.state.ordinary.get (.content item.val.fst gamma)=some ordinary ∧
      reply.fst.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.source.everySource.lower.lower.rooted=
        reply.fst.state.source.everySource.lower.lower.rooted := by
  have projected:=election_PARTS_CFG_SOURCE_ENTIRE_actual_divisor_subset_ITEM_executes_ordinary_FIRST_then_complete_source_and_projects_ALL_original_fields_and_ROOTED_effects_SIGNED
    mode word nonempty item state models.2 parts partModels
  have counted:=election_CFG_joined_ENTIRE_actual_ITEM_RETURNS_full_native_ordinary_RECURRENCE_and_original_SOURCE_graph_count_with_ALL_cache_updates_SIGNED
    mode word nonempty item state models
  have ordinary:=election_CFG_original_ENTIRE_UNFUELLED_ALL_SIX_native_functions_COUNT_complete_original_PHYSICAL_populations
    (.content item.val.fst (electionCFGKernelGamma word nonempty item))
  change electionCFGKernelValue (.content item.val.fst (electionCFGKernelGamma word nonempty item))=
    electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val at ordinary
  dsimp only
  rw [projected.1]
  dsimp only at counted
  rw [ordinary] at counted
  exact ⟨counted.1,counted.2.1,projected.2,counted.2.2.1,
    election_CFG_joined_ENTIRE_actual_ITEM_rooted_EFFECTS_execute_to_SAME_shared_ROOTED_store mode word nonempty item state⟩

theorem election_PARTS_AV_SOURCE_ENTIRE_actual_FOUR_private_APIs_project_native_state_AND_preserve_same_PARTS_model_SIGNED
    (state : ElectionAVSourceFixedMemoCache) (models : ElectionAVSourceFixedSignedCacheModels state)
    (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) (request : ElectionAVSourceFixedMixedRequest) :
    (electionPartsAVSourcePrivateStep state parts request).fst=electionAVSourceFixedMixedStep state request ∧
      ElectionPartsMemoModels (electionPartsAVSourcePrivateStep state parts request).snd := by
  cases request with
  | rooted bound=>exact ⟨rfl,partModels⟩
  | derangement input=>exact ⟨rfl,partModels⟩
  | sources input=>
    have reply:=election_PARTS_AV_SOURCES_ENTIRE_actual_OWN_QUERY_projects_complete_native_reply_AND_preserves_shared_PARTS_model_SIGNED state.lower models.1 parts partModels input
    refine ⟨?_,reply.2⟩
    change {state with lower:=(electionPartsAVSourcesMemoQuery state.lower parts input).fst.cache}=_
    rw [reply.1]
    rfl
  | sourceFixed word=>
    have reply:=election_PARTS_AV_SOURCE_FIXED_ENTIRE_actual_OWN_QUERY_projects_complete_native_reply_ALL_raw_tuple_branches_AND_preserves_PARTS_model_SIGNED state models parts partModels word
    exact ⟨congrArg ElectionAVSourceFixedMemoReply.cache reply.1,reply.2⟩

theorem election_PARTS_GLOBAL_SOURCE_ENTIRE_put_preserves_ALL_higher_shared_models_when_actual_source_and_ordinary_models_hold_SIGNED
    {Other : Type} (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGGlobalSignedModels state)
    (view : ElectionCFGJoinedSourceState Other) (ordinaryModels : ElectionCFGAReachCacheModels view.ordinary)
    (sourceModels : ElectionSCCSourceSignedRuntimeModels view.source) (parts : ElectionCFGPartsMemo) (partModels : ElectionPartsMemoModels parts) :
    ElectionCFGGlobalSignedModels (electionCFGGlobalSourcePut state view parts) := by
  exact ⟨⟨⟨⟨ordinaryModels,models.1.1.1.2⟩,models.1.1.2⟩,
    ⟨⟨⟨sourceModels,models.1.2.1.1.2⟩,models.1.2.1.2⟩,models.1.2.2⟩⟩,partModels⟩

theorem election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_ITEM_COUNTS_original_ordinary_marked_GRAPH_populations_AND_preserves_ALL_shared_namespaces_and_PARTS_model_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (item : {item : Nat×List Nat // item∈electionAVSignedBlockItems word.val})
    (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGGlobalSignedModels state) :
    let gamma:=electionCFGKernelGamma word nonempty item
    let ordinary:=electionOrdinarySourceWordContent item.val.fst gamma.val
    let reply:=electionCFGGlobalSourceItemQuery mode word nonempty item state
    reply.value=some (.ok (ordinary,(item.val.fst^(gamma.val.length-1) : Nat)*
        (electionSCCSourceWordCount mode gamma.val : Int)-ordinary)) ∧
      ElectionCFGGlobalSignedModels reply.cache ∧ reply.cache.native.base.memo=state.native.base.memo ∧
      reply.cache.native.memo=state.native.memo ∧
      reply.cache.parts=(electionPartsCFGSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state) state.parts).snd ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted := by
  have sourceModels:ElectionCFGJoinedSourceSignedModels (electionCFGGlobalSourceView state):=⟨models.1.1.1.1.1,models.1.2.1.1.1⟩
  have reply:=election_PARTS_CFG_SOURCE_ENTIRE_actual_divisor_subset_ITEM_COUNTS_original_ordinary_and_marked_GRAPH_populations_AND_preserves_ALL_source_and_PARTS_models_SIGNED
    mode word nonempty item (electionCFGGlobalSourceView state) sourceModels state.parts models.2
  have ordinary:=election_CFG_A_ENTIRE_actual_SIX_query_preserves_coupled_A_and_ordinary_models
    (.content item.val.fst (electionCFGKernelGamma word nonempty item)) state.native.base.ordinary models.1.1.1.1
  dsimp only at reply ⊢
  refine ⟨reply.1,?_,rfl,rfl,rfl,reply.2.2.2.2⟩
  exact election_PARTS_GLOBAL_SOURCE_ENTIRE_put_preserves_ALL_higher_shared_models_when_actual_source_and_ordinary_models_hold_SIGNED
    state models _ ordinary.2 reply.2.1.2 _ reply.2.2.1

theorem election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_SCC_dispatch_preserves_ALL_global_models_and_returned_PARTS_namespace_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionSCCSourceWord)
    (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionCFGGlobalSCCSourceQuery mode word state) := by
  have projected:=election_PARTS_SCC_SOURCE_ENTIRE_actual_BOTH_mode_dispatch_projects_original_whole_source_runtime_AND_retains_shared_PARTS_model_SIGNED
    mode word state.native.base.other.lower.lower.source models.1.2.1.1.1 state.parts models.2
  have native:=election_SCC_ENTIRE_actual_BOTH_MODE_native_source_calls_RETURN_original_PHYSICAL_GRAPH_COUNTS_and_preserve_both_coupled_cache_models_SIGNED
    mode word state.native.base.other.lower.lower.source models.1.2.1.1.1
  apply election_PARTS_GLOBAL_SOURCE_ENTIRE_put_preserves_ALL_higher_shared_models_when_actual_source_and_ordinary_models_hold_SIGNED state models _ models.1.1.1.1 _ _ projected.2
  change ElectionSCCSourceSignedRuntimeModels (electionPartsSCCSourceRuntimeCall mode word state.native.base.other.lower.lower.source state.parts).fst.state
  rw [projected.1]
  exact native.2

theorem election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_FOUR_private_source_APIs_preserve_ALL_shared_models_and_PARTS_namespace_SIGNED
    {Other : Type} (request : ElectionAVSourceFixedMixedRequest)
    (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionCFGGlobalSourcePrivateStep request state) := by
  have projected:=election_PARTS_AV_SOURCE_ENTIRE_actual_FOUR_private_APIs_project_native_state_AND_preserve_same_PARTS_model_SIGNED
    state.native.base.other.lower.lower.source.everySource models.1.2.1.1.1.2 state.parts models.2 request
  apply election_PARTS_GLOBAL_SOURCE_ENTIRE_put_preserves_ALL_higher_shared_models_when_actual_source_and_ordinary_models_hold_SIGNED state models _ models.1.1.1.1 _ _ projected.2
  refine ⟨models.1.2.1.1.1.1,?_⟩
  change ElectionAVSourceFixedSignedCacheModels (electionPartsAVSourcePrivateStep state.native.base.other.lower.lower.source.everySource state.parts request).fst
  rw [projected.1]
  exact election_AV_SOURCE_FIXED_SIGNED_actual_original_FOUR_API_step_preserves_complete_source_models _ models.1.2.1.1.1.2 request

theorem election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_CFG_FOUR_helper_SCC_and_divisor_ITEM_STEP_preserves_ALL_shared_models_SIGNED
    {Other : Type} (state : ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)) (models : ElectionCFGGlobalSignedModels state)
    (request : ElectionCFGPartsSourceRequest) : ElectionCFGGlobalSignedModels (electionCFGPartsSourceStep state request) := by
  cases request with
  | cfg request=>exact election_CFG_GLOBAL_ENTIRE_actual_CFG_API_private_function_PARTS_hit_miss_clear_STEP_preserves_ALL_shared_models_SIGNED state models request
  | privateSource request=>exact election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_FOUR_private_source_APIs_preserve_ALL_shared_models_and_PARTS_namespace_SIGNED request state models
  | source mode word=>exact election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_SCC_dispatch_preserves_ALL_global_models_and_returned_PARTS_namespace_SIGNED mode word state models
  | item mode word nonempty item=>exact (election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_ITEM_COUNTS_original_ordinary_marked_GRAPH_populations_AND_preserves_ALL_shared_namespaces_and_PARTS_model_SIGNED mode word nonempty item state models).2.1

theorem election_PARTS_BLOCKS_ENTIRE_actual_SOURCE_ITEM_projects_EVERY_native_field_and_returned_block_source_state_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (item : ElectionSCCBlocksItem word.val) (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    let source:=electionCFGGlobalSourceItemQuery mode word nonempty item state
    let native:=electionCFGJoinedSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state)
    source.value=native.value ∧ source.rootedEffects=native.rootedEffects ∧
      electionPartsGlobalBlocksView source.cache=
        ⟨native.state.ordinary,{(electionPartsGlobalBlocksView state).blocks with source:=native.state.source}⟩ := by
  have projected:=election_PARTS_CFG_SOURCE_ENTIRE_actual_divisor_subset_ITEM_executes_ordinary_FIRST_then_complete_source_and_projects_ALL_original_fields_and_ROOTED_effects_SIGNED
    mode word nonempty item (electionCFGGlobalSourceView state) models.1.2.1.1.1 state.parts models.2
  dsimp only
  refine ⟨congrArg ElectionCFGJoinedSourceReply.value projected.1,congrArg ElectionCFGJoinedSourceReply.rootedEffects projected.1,?_⟩
  change (⟨(electionPartsCFGSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state) state.parts).fst.state.ordinary,
    {state.native.base.other.lower.lower with source:=(electionPartsCFGSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state) state.parts).fst.state.source}⟩ : ElectionCFGJoinedBlocksState Other)=_
  rw [projected.1]
  rfl

theorem election_PARTS_BLOCKS_ENTIRE_actual_LOOP_preserves_ALL_shared_models_AND_projects_complete_native_source_child_and_later_schedule_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (childCall : List Nat→ElectionPartsRuntimeState Other→ElectionPartsGlobalBlocksReply Other)
    (nativeChild : List Nat→ElectionCFGJoinedBlocksState Other→ElectionCFGJoinedBlocksReply Other)
    (children : ∀ selected state,ElectionCFGGlobalSignedModels state→
      ElectionCFGGlobalSignedModels (childCall selected state).cache ∧
        electionPartsGlobalBlocksProjection (childCall selected state)=nativeChild selected (electionPartsGlobalBlocksView state))
    (items : List (ElectionSCCBlocksItem word.val)) (state : ElectionPartsRuntimeState Other)
    (models : ElectionCFGGlobalSignedModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalBlocksLoop mode word nonempty childCall items state out).cache ∧
      electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksLoop mode word nonempty childCall items state out)=
        electionCFGJoinedBlocksNativeLoop mode word nonempty nativeChild items (electionPartsGlobalBlocksView state) out := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons item items ih=>
    let source:=electionCFGGlobalSourceItemQuery mode word nonempty item state
    have sourceModels:=election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_ITEM_COUNTS_original_ordinary_marked_GRAPH_populations_AND_preserves_ALL_shared_namespaces_and_PARTS_model_SIGNED
      mode word nonempty item state models
    have projected:=election_PARTS_BLOCKS_ENTIRE_actual_SOURCE_ITEM_projects_EVERY_native_field_and_returned_block_source_state_SIGNED
      mode word nonempty item state models
    dsimp only at sourceModels projected
    have nativeValue: (electionCFGJoinedSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state)).value=
        source.value:=projected.1.symm
    have sourceView:(⟨(electionPartsGlobalBlocksView state).ordinary,(electionPartsGlobalBlocksView state).blocks.source⟩ : ElectionCFGJoinedSourceState Other)=electionCFGGlobalSourceView state:=rfl
    rw [electionPartsGlobalBlocksLoop,electionCFGJoinedBlocksNativeLoop]
    dsimp only
    rw [sourceView,nativeValue,sourceModels.1]
    dsimp only
    by_cases zero:electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val=0 ∧
      (item.val.fst^((electionCFGKernelGamma word nonempty item).val.length-1) : Nat)*
        (electionSCCSourceWordCount mode (electionCFGKernelGamma word nonempty item).val : Int)-
          electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val=0
    · rw [ite_eq_left zero,ite_eq_left zero]
      have later:=ih source.cache sourceModels.2.1 out
      have laterEffects:=congrArg ElectionCFGJoinedBlocksReply.rootedEffects later.2
      dsimp only [electionPartsGlobalBlocksProjection] at laterEffects
      refine ⟨later.1,?_⟩
      rw [election_PARTS_BLOCKS_ENTIRE_effect_update_projects_exact_concatenated_ROOTED_trace,later.2,laterEffects,projected.2.1,projected.2.2]
      all_goals rfl
    · rw [ite_eq_right zero,ite_eq_right zero]
      rw [←projected.2.2]
      have child:=children item.val.snd source.cache sourceModels.2.1
      have childState:=congrArg ElectionCFGJoinedBlocksReply.state child.2
      have childEffects:=congrArg ElectionCFGJoinedBlocksReply.rootedEffects child.2
      have childValue:=congrArg ElectionCFGJoinedBlocksReply.value child.2
      change electionPartsGlobalBlocksView (childCall item.val.snd source.cache).cache=
        (nativeChild item.val.snd (electionPartsGlobalBlocksView source.cache)).state at childState
      change (childCall item.val.snd source.cache).rootedEffects=
        (nativeChild item.val.snd (electionPartsGlobalBlocksView source.cache)).rootedEffects at childEffects
      change (childCall item.val.snd source.cache).value=
        (nativeChild item.val.snd (electionPartsGlobalBlocksView source.cache)).value at childValue
      rw [←childValue]
      cases returned:(childCall item.val.snd source.cache).value with
      | none=>
        refine ⟨child.1,?_⟩
        change (⟨electionPartsGlobalBlocksView (childCall item.val.snd source.cache).cache,_,false,none⟩ : ElectionCFGJoinedBlocksReply Other)=_
        rw [childState,projected.2.1,childEffects]
      | some result=>
        cases result with
        | error error=>
          refine ⟨child.1,?_⟩
          change (⟨electionPartsGlobalBlocksView (childCall item.val.snd source.cache).cache,_,false,some (.error error)⟩ : ElectionCFGJoinedBlocksReply Other)=_
          rw [childState,projected.2.1,childEffects]
        | ok table=>
          dsimp only
          have later:=ih (childCall item.val.snd source.cache).cache child.1
            ((table.flatMap (electionMixedSourceItemTerms
              (electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val)
              ((item.val.fst^((electionCFGKernelGamma word nonempty item).val.length-1) : Nat)*
                (electionSCCSourceWordCount mode (electionCFGKernelGamma word nonempty item).val : Int)-
                  electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val)
              (standaloneUnlabeledMsChoice (standaloneUnlabeledMsSub word.val [word.val.getLast?.getD 0]) item.val.snd) item.val.fst)).foldl electionAVSignedBlockSubtract out)
          have laterEffects:=congrArg ElectionCFGJoinedBlocksReply.rootedEffects later.2
          dsimp only [electionPartsGlobalBlocksProjection] at laterEffects
          refine ⟨later.1,?_⟩
          rw [election_PARTS_BLOCKS_ENTIRE_effect_update_projects_exact_concatenated_ROOTED_trace,later.2,laterEffects,projected.2.1,childEffects,childState]
          all_goals rfl

theorem election_PARTS_BLOCKS_ENTIRE_actual_ROW_preserves_ALL_models_AND_projects_complete_filtered_native_dictionary_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (childCall : List Nat→ElectionPartsRuntimeState Other→ElectionPartsGlobalBlocksReply Other)
    (nativeChild : List Nat→ElectionCFGJoinedBlocksState Other→ElectionCFGJoinedBlocksReply Other)
    (children : ∀ selected state,ElectionCFGGlobalSignedModels state→
      ElectionCFGGlobalSignedModels (childCall selected state).cache ∧
        electionPartsGlobalBlocksProjection (childCall selected state)=nativeChild selected (electionPartsGlobalBlocksView state))
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalBlocksRow mode word nonempty childCall state).cache ∧
      electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksRow mode word nonempty childCall state)=
        electionCFGJoinedBlocksNativeRow mode word nonempty nativeChild (electionPartsGlobalBlocksView state) := by
  have loop:=election_PARTS_BLOCKS_ENTIRE_actual_LOOP_preserves_ALL_shared_models_AND_projects_complete_native_source_child_and_later_schedule_SIGNED
    mode word nonempty childCall nativeChild children (electionAVSignedBlockItems word.val).attach state models []
  have value:=congrArg ElectionCFGJoinedBlocksReply.value loop.2
  dsimp only [electionPartsGlobalBlocksProjection] at value
  rw [electionPartsGlobalBlocksRow,electionCFGJoinedBlocksNativeRow]
  dsimp only
  refine ⟨loop.1,?_⟩
  change {electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksLoop mode word nonempty childCall (electionAVSignedBlockItems word.val).attach state []) with
    value:=(electionPartsGlobalBlocksLoop mode word nonempty childCall (electionAVSignedBlockItems word.val).attach state []).value.map (Except.map weightedTableRemoveZeros)}=_
  rw [loop.2,value]
  all_goals rfl

theorem election_PARTS_BLOCKS_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary_SIGNED
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalBlocksReply Other)
    (models : ElectionCFGGlobalSignedModels reply.cache)
    (correct : ∀ table,reply.value=some (.ok table)→table=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalBlocksFinish word argument reply).cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalBlocksFinish,returned];exact models
  | some result=>
    cases result with
    | error error=>rw [electionPartsGlobalBlocksFinish,returned];exact models
    | ok table=>
      rw [electionPartsGlobalBlocksFinish,returned]
      dsimp only
      refine ⟨⟨models.1.1,⟨⟨⟨models.1.2.1.1.1,?_⟩,models.1.2.1.2⟩,models.1.2.2⟩⟩,models.2⟩
      intro key keyArgument stored present
      change (if key=word ∧ keyArgument=argument then some table else reply.cache.native.base.other.lower.lower.memo key keyArgument)=some stored at present
      by_cases same:key=word ∧ keyArgument=argument
      · rcases same with ⟨rfl,rfl⟩
        rw [ite_eq_left ⟨rfl,rfl⟩] at present
        cases Option.some.inj present
        exact correct table returned
      · rw [ite_eq_right same] at present
        exact models.1.2.1.1.2 key keyArgument stored present

theorem election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalBlocksQuery argument word state).cache ∧
      electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksQuery argument word state)=
        electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state) := by
  have native:=election_CFG_joined_BLOCKS_ENTIRE_UNFUELLED_QUERY_returns_complete_original_source_dictionary_AND_preserves_ALL_models_SIGNED
    argument word (electionPartsGlobalBlocksView state) ⟨models.1.1.1.1.1,models.1.2.1.1⟩
  cases found:state.native.base.other.lower.lower.memo word.val argument with
  | some table=>
    have hit:(electionPartsGlobalBlocksView state).blocks.memo word.val argument=some table:=found
    rw [electionPartsGlobalBlocksQuery,found,electionCFGJoinedBlocksMemoQuery,hit]
    exact ⟨models,rfl⟩
  | none=>
    have absent:(electionPartsGlobalBlocksView state).blocks.memo word.val argument=none:=found
    by_cases empty:word.val=[]
    · let body:ElectionPartsGlobalBlocksReply Other:=⟨state,[],false,some (.ok [([],-1)])⟩
      have finished:=election_PARTS_BLOCKS_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
      have projected:electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksFinish word.val argument body)=
          electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state):=by
        rw [electionCFGJoinedBlocksMemoQuery,absent,dite_eq_left empty]
        exact finished.1
      have value:(electionPartsGlobalBlocksFinish word.val argument body).value=
          some (.ok (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
        (congrArg ElectionCFGJoinedBlocksReply.value projected).trans native.2
      have correct:∀ table,body.value=some (.ok table)→table=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
        intro table entered
        exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
      rw [electionPartsGlobalBlocksQuery,found,dite_eq_left empty]
      exact ⟨election_PARTS_BLOCKS_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary_SIGNED word.val argument body models correct,projected⟩
    · let mode:=electionSCCBlocksResolvedMode argument
      let childCall:=fun (selected : List Nat) (childState : ElectionPartsRuntimeState Other)=>electionPartsGlobalBlocksQuery (.explicit mode)
        (electionCFGKernelSub (electionCFGKernelSub word [word.val.getLast?.getD 0]) selected) childState
      let nativeChild:=fun (selected : List Nat) (childState : ElectionCFGJoinedBlocksState Other)=>electionCFGJoinedBlocksMemoQuery (.explicit mode)
        (electionCFGKernelSub (electionCFGKernelSub word [word.val.getLast?.getD 0]) selected) childState
      have children:∀ selected childState,ElectionCFGGlobalSignedModels childState→
          ElectionCFGGlobalSignedModels (childCall selected childState).cache ∧
            electionPartsGlobalBlocksProjection (childCall selected childState)=nativeChild selected (electionPartsGlobalBlocksView childState):=by
        intro selected childState childModels
        exact election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED
          (.explicit mode) (electionCFGKernelSub (electionCFGKernelSub word [word.val.getLast?.getD 0]) selected) childState childModels
      have row:=election_PARTS_BLOCKS_ENTIRE_actual_ROW_preserves_ALL_models_AND_projects_complete_filtered_native_dictionary_SIGNED
        mode word empty childCall nativeChild children state models
      let body:=electionPartsGlobalBlocksRow mode word empty childCall state
      have finished:=election_PARTS_BLOCKS_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
      have projected:electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksFinish word.val argument body)=
          electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state):=by
        rw [finished.1,row.2,electionCFGJoinedBlocksMemoQuery,absent,dite_eq_right empty]
      have value:(electionPartsGlobalBlocksFinish word.val argument body).value=
          some (.ok (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
        (congrArg ElectionCFGJoinedBlocksReply.value projected).trans native.2
      have correct:∀ table,body.value=some (.ok table)→table=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
        intro table entered
        exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
      rw [electionPartsGlobalBlocksQuery,found,dite_eq_right empty]
      exact ⟨election_PARTS_BLOCKS_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary_SIGNED word.val argument body row.1 correct,projected⟩
termination_by word.val.sum
decreasing_by exact election_source_ENTIRE_literal_remaining_strict word.val selected word.property.1 empty

theorem election_PARTS_BLOCKS_ENTIRE_actual_CFG_source_helpers_clear_and_recursive_BLOCK_STEP_preserves_ALL_shared_models_SIGNED
    {Other : Type} (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state)
    (request : ElectionPartsBlocksRequest) : ElectionCFGGlobalSignedModels (electionPartsBlocksStep state request) := by
  cases request with
  | lower request=>exact election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_CFG_FOUR_helper_SCC_and_divisor_ITEM_STEP_preserves_ALL_shared_models_SIGNED state models request
  | blocks argument word=>exact (election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED argument word state models).1

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_BLOCK_CALL_projects_ENTIRE_returned_source_state_and_parent_memo_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    let reply:=electionPartsGlobalBlocksQuery argument word state
    let native:=electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state)
    reply.value=native.value ∧ reply.rootedEffects=native.rootedEffects ∧
      electionPartsGlobalAssemblyView reply.cache=
        ⟨native.state.ordinary,{(electionPartsGlobalAssemblyView state).assembly with lower:=native.state.blocks}⟩ := by
  have projected:=election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED argument word state models
  have stateEqual:=congrArg ElectionCFGJoinedBlocksReply.state projected.2
  have ordinary:=congrArg ElectionCFGJoinedBlocksState.ordinary stateEqual
  have blocks:=congrArg ElectionCFGJoinedBlocksState.blocks stateEqual
  dsimp only [electionPartsGlobalBlocksProjection] at ordinary blocks
  have memo:=congrArg (fun frame=>frame.2.2.2)
    (election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_retains_ENTIRE_G2_G3_and_parent_namespaces_even_on_FAILURES argument word state)
  dsimp only
  refine ⟨congrArg ElectionCFGJoinedBlocksReply.value projected.2,congrArg ElectionCFGJoinedBlocksReply.rootedEffects projected.2,?_⟩
  change (⟨(electionPartsGlobalBlocksView (electionPartsGlobalBlocksQuery argument word state).cache).ordinary,
    ⟨(electionPartsGlobalBlocksView (electionPartsGlobalBlocksQuery argument word state).cache).blocks,
      (electionPartsGlobalBlocksQuery argument word state).cache.native.base.other.lower.memo⟩⟩ : ElectionCFGJoinedAssemblyState Other)=_
  change (electionPartsGlobalBlocksQuery argument word state).cache.native.base.other.lower.memo=state.native.base.other.lower.memo at memo
  rw [ordinary,blocks,memo]
  all_goals rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_LEFT_LOOP_preserves_ALL_shared_models_AND_projects_EVERY_actual_recursive_child_and_failure_SIGNED
    {Other : Type} (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (nativeChild : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionCFGJoinedAssemblyState Other→ElectionCFGJoinedAssemblyReply Other)
    (children : ∀ selected nonempty state,ElectionCFGGlobalSignedModels state→
      ElectionCFGGlobalSignedModels (childCall selected nonempty state).cache ∧
        electionPartsGlobalAssemblyProjection (childCall selected nonempty state)=nativeChild selected nonempty (electionPartsGlobalAssemblyView state))
    (selected : ElectionAVAssemblySelection word.val) (nonempty : selected.val≠[])
    (items : FiniteWeightedTable (List Nat)) (state : ElectionPartsRuntimeState Other)
    (models : ElectionCFGGlobalSignedModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalAssemblyLeftLoop childCall selected nonempty items state out).cache ∧
      electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyLeftLoop childCall selected nonempty items state out)=
        electionCFGJoinedAssemblyNativeLeftLoop nativeChild selected nonempty items (electionPartsGlobalAssemblyView state) out := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons left rest ih=>
    have child:=children selected nonempty state models
    have childValue:=congrArg ElectionCFGJoinedAssemblyReply.value child.2
    have childCache:=congrArg ElectionCFGJoinedAssemblyReply.cache child.2
    have childEffects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects child.2
    change (childCall selected nonempty state).value=(nativeChild selected nonempty (electionPartsGlobalAssemblyView state)).value at childValue
    change electionPartsGlobalAssemblyView (childCall selected nonempty state).cache=(nativeChild selected nonempty (electionPartsGlobalAssemblyView state)).cache at childCache
    change (childCall selected nonempty state).rootedEffects=(nativeChild selected nonempty (electionPartsGlobalAssemblyView state)).rootedEffects at childEffects
    rw [electionPartsGlobalAssemblyLeftLoop,electionCFGJoinedAssemblyNativeLeftLoop,←childValue]
    cases answer:(childCall selected nonempty state).value with
    | none=>
      refine ⟨child.1,?_⟩
      change (⟨electionPartsGlobalAssemblyView (childCall selected nonempty state).cache,_,false,none⟩ : ElectionCFGJoinedAssemblyReply Other)=_
      rw [childCache,childEffects]
    | some result=>
      cases result with
      | error error=>
        refine ⟨child.1,?_⟩
        change (⟨electionPartsGlobalAssemblyView (childCall selected nonempty state).cache,_,false,some (.error error)⟩ : ElectionCFGJoinedAssemblyReply Other)=_
        rw [childCache,childEffects]
      | ok table=>
        dsimp only
        let terms:=table.map (electionAVAssemblyItem selected.val (standaloneUnlabeledMsChoice word.val selected.val) left)
        have later:=ih (childCall selected nonempty state).cache child.1 (terms.foldl electionAVAssemblyAdd out)
        have laterEffects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects later.2
        dsimp only [electionPartsGlobalAssemblyProjection] at laterEffects
        dsimp only [terms] at later
        refine ⟨later.1,?_⟩
        rw [election_PARTS_ASSEMBLY_ENTIRE_effect_update_projects_ENTIRE_ROOTED_prefixes,later.2,laterEffects,childCache,childEffects]
        all_goals rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_SOURCE_SUBSET_LOOP_preserves_ALL_global_models_AND_projects_complete_nested_native_schedule_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (nativeChild : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionCFGJoinedAssemblyState Other→ElectionCFGJoinedAssemblyReply Other)
    (children : ∀ selected nonempty state,ElectionCFGGlobalSignedModels state→
      ElectionCFGGlobalSignedModels (childCall selected nonempty state).cache ∧
        electionPartsGlobalAssemblyProjection (childCall selected nonempty state)=nativeChild selected nonempty (electionPartsGlobalAssemblyView state))
    (items : List (ElectionAVAssemblySelection word.val)) (state : ElectionPartsRuntimeState Other)
    (models : ElectionCFGGlobalSignedModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalAssemblyLoop mode word childCall items state out).cache ∧
      electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyLoop mode word childCall items state out)=
        electionCFGJoinedAssemblyNativeLoop mode word nativeChild items (electionPartsGlobalAssemblyView state) out := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons selected rest ih=>
    rw [electionPartsGlobalAssemblyLoop,electionCFGJoinedAssemblyNativeLoop]
    by_cases empty:selected.val=[]
    · rw [dite_eq_left empty,dite_eq_left empty]
      exact ih state models out
    · rw [dite_eq_right empty,dite_eq_right empty]
      dsimp only
      let selectedWord:=electionCFGKernelSelection word selected
      let blocks:=electionPartsGlobalBlocksQuery (.explicit mode) selectedWord state
      let native:=electionCFGJoinedBlocksMemoQuery (.explicit mode) selectedWord (electionPartsGlobalBlocksView state)
      have block:=election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED (.explicit mode) selectedWord state models
      have fields:=election_PARTS_ASSEMBLY_ENTIRE_actual_BLOCK_CALL_projects_ENTIRE_returned_source_state_and_parent_memo_SIGNED (.explicit mode) selectedWord state models
      dsimp only at fields
      have blockView:(⟨(electionPartsGlobalAssemblyView state).ordinary,(electionPartsGlobalAssemblyView state).assembly.lower⟩ : ElectionCFGJoinedBlocksState Other)=electionPartsGlobalBlocksView state:=rfl
      rw [blockView,←fields.1]
      cases answer:blocks.value with
      | none=>
        refine ⟨block.1,?_⟩
        change (⟨electionPartsGlobalAssemblyView blocks.cache,_,false,none⟩ : ElectionCFGJoinedAssemblyReply Other)=_
        rw [fields.2.2,fields.2.1]
      | some result=>
        cases result with
        | error error=>
          refine ⟨block.1,?_⟩
          change (⟨electionPartsGlobalAssemblyView blocks.cache,_,false,some (.error error)⟩ : ElectionCFGJoinedAssemblyReply Other)=_
          rw [fields.2.2,fields.2.1]
        | ok table=>
          dsimp only
          have inner:=election_PARTS_ASSEMBLY_ENTIRE_actual_LEFT_LOOP_preserves_ALL_shared_models_AND_projects_EVERY_actual_recursive_child_and_failure_SIGNED
            word childCall nativeChild children selected empty table blocks.cache block.1 out
          have innerValue:=congrArg ElectionCFGJoinedAssemblyReply.value inner.2
          have innerCache:=congrArg ElectionCFGJoinedAssemblyReply.cache inner.2
          have innerEffects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects inner.2
          change (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).value=
            (electionCFGJoinedAssemblyNativeLeftLoop nativeChild selected empty table (electionPartsGlobalAssemblyView blocks.cache) out).value at innerValue
          change electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache=
            (electionCFGJoinedAssemblyNativeLeftLoop nativeChild selected empty table (electionPartsGlobalAssemblyView blocks.cache) out).cache at innerCache
          change (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).rootedEffects=
            (electionCFGJoinedAssemblyNativeLeftLoop nativeChild selected empty table (electionPartsGlobalAssemblyView blocks.cache) out).rootedEffects at innerEffects
          rw [←fields.2.2,←innerValue]
          cases finished:(electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).value with
          | none=>
            refine ⟨inner.1,?_⟩
            change (⟨electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache,_,false,none⟩ : ElectionCFGJoinedAssemblyReply Other)=_
            rw [innerCache,fields.2.1,innerEffects]
          | some result=>
            cases result with
            | error error=>
              refine ⟨inner.1,?_⟩
              change (⟨electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache,_,false,some (.error error)⟩ : ElectionCFGJoinedAssemblyReply Other)=_
              rw [innerCache,fields.2.1,innerEffects]
            | ok nextOut=>
              dsimp only
              have later:=ih (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache inner.1 nextOut
              have laterEffects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects later.2
              dsimp only [electionPartsGlobalAssemblyProjection] at laterEffects
              refine ⟨later.1,?_⟩
              rw [election_PARTS_ASSEMBLY_ENTIRE_effect_update_projects_ENTIRE_ROOTED_prefixes,later.2,laterEffects,fields.2.1,innerEffects,innerCache]
              all_goals rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_ROW_preserves_ALL_global_models_AND_projects_complete_filtered_native_dictionary_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (nativeChild : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionCFGJoinedAssemblyState Other→ElectionCFGJoinedAssemblyReply Other)
    (children : ∀ selected nonempty state,ElectionCFGGlobalSignedModels state→
      ElectionCFGGlobalSignedModels (childCall selected nonempty state).cache ∧
        electionPartsGlobalAssemblyProjection (childCall selected nonempty state)=nativeChild selected nonempty (electionPartsGlobalAssemblyView state))
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalAssemblyRow mode word childCall state).cache ∧
      electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyRow mode word childCall state)=
        electionCFGJoinedAssemblyNativeRow mode word nativeChild (electionPartsGlobalAssemblyView state) := by
  have loop:=election_PARTS_ASSEMBLY_ENTIRE_actual_SOURCE_SUBSET_LOOP_preserves_ALL_global_models_AND_projects_complete_nested_native_schedule_SIGNED
    mode word childCall nativeChild children (standaloneUnlabeledMsSubs word.val).attach state models []
  have value:=congrArg ElectionCFGJoinedAssemblyReply.value loop.2
  dsimp only [electionPartsGlobalAssemblyProjection] at value
  rw [electionPartsGlobalAssemblyRow,electionCFGJoinedAssemblyNativeRow]
  dsimp only
  refine ⟨loop.1,?_⟩
  change {electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyLoop mode word childCall (standaloneUnlabeledMsSubs word.val).attach state []) with
    value:=(electionPartsGlobalAssemblyLoop mode word childCall (standaloneUnlabeledMsSubs word.val).attach state []).value.map (Except.map weightedTableRemoveZeros)}=_
  rw [loop.2,value]
  all_goals rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary_SIGNED
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalAssemblyReply Other)
    (models : ElectionCFGGlobalSignedModels reply.cache)
    (correct : ∀ table,reply.value=some (.ok table)→table=electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalAssemblyFinish word argument reply).cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalAssemblyFinish,returned];exact models
  | some result=>
    cases result with
    | error error=>rw [electionPartsGlobalAssemblyFinish,returned];exact models
    | ok table=>
      rw [electionPartsGlobalAssemblyFinish,returned]
      dsimp only
      refine ⟨⟨models.1.1,⟨⟨models.1.2.1.1,?_⟩,models.1.2.2⟩⟩,models.2⟩
      intro key keyArgument stored present
      change (if key=word ∧ keyArgument=argument then some table else reply.cache.native.base.other.lower.memo key keyArgument)=some stored at present
      by_cases same:key=word ∧ keyArgument=argument
      · rcases same with ⟨rfl,rfl⟩
        rw [ite_eq_left ⟨rfl,rfl⟩] at present
        cases Option.some.inj present
        exact correct table returned
      · rw [ite_eq_right same] at present
        exact models.1.2.1.2 key keyArgument stored present

theorem election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalAssemblyQuery argument word state).cache ∧
      electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyQuery argument word state)=
        electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state) := by
  have native:=election_CFG_joined_ASSEMBLY_ENTIRE_UNFUELLED_QUERY_returns_complete_original_dictionary_AND_preserves_ALL_models_SIGNED
    argument word (electionPartsGlobalAssemblyView state) ⟨models.1.1.1.1.1,models.1.2.1⟩
  cases found:state.native.base.other.lower.memo word.val argument with
  | some table=>
    have hit:(electionPartsGlobalAssemblyView state).assembly.memo word.val argument=some table:=found
    rw [electionPartsGlobalAssemblyQuery,found,electionCFGJoinedAssemblyMemoQuery,hit]
    exact ⟨models,rfl⟩
  | none=>
    have absent:(electionPartsGlobalAssemblyView state).assembly.memo word.val argument=none:=found
    by_cases empty:word.val=[]
    · let body:ElectionPartsGlobalAssemblyReply Other:=⟨state,[],false,some (.ok [([],1)])⟩
      have finished:=election_PARTS_ASSEMBLY_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
      have projected:electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyFinish word.val argument body)=
          electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state):=by
        rw [electionCFGJoinedAssemblyMemoQuery,absent,dite_eq_left empty]
        exact finished.1
      have value:(electionPartsGlobalAssemblyFinish word.val argument body).value=
          some (.ok (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
        (congrArg ElectionCFGJoinedAssemblyReply.value projected).trans native.2
      have correct:∀ table,body.value=some (.ok table)→table=electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
        intro table entered
        exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
      rw [electionPartsGlobalAssemblyQuery,found,dite_eq_left empty]
      exact ⟨election_PARTS_ASSEMBLY_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary_SIGNED word.val argument body models correct,projected⟩
    · let mode:=electionSCCBlocksResolvedMode argument
      let childCall:=fun (selected : ElectionAVAssemblySelection word.val) (_nonempty : selected.val≠[]) (childState : ElectionPartsRuntimeState Other)=>electionPartsGlobalAssemblyQuery (.explicit mode)
        (electionCFGKernelSub word selected.val) childState
      let nativeChild:=fun (selected : ElectionAVAssemblySelection word.val) (_nonempty : selected.val≠[]) (childState : ElectionCFGJoinedAssemblyState Other)=>electionCFGJoinedAssemblyMemoQuery (.explicit mode)
        (electionCFGKernelSub word selected.val) childState
      have children:∀ selected nonempty childState,ElectionCFGGlobalSignedModels childState→
          ElectionCFGGlobalSignedModels (childCall selected nonempty childState).cache ∧
            electionPartsGlobalAssemblyProjection (childCall selected nonempty childState)=nativeChild selected nonempty (electionPartsGlobalAssemblyView childState):=by
        intro selected nonempty childState childModels
        exact election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED
          (.explicit mode) (electionCFGKernelSub word selected.val) childState childModels
      have row:=election_PARTS_ASSEMBLY_ENTIRE_actual_ROW_preserves_ALL_global_models_AND_projects_complete_filtered_native_dictionary_SIGNED
        mode word childCall nativeChild children state models
      let body:=electionPartsGlobalAssemblyRow mode word childCall state
      have finished:=election_PARTS_ASSEMBLY_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
      have projected:electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyFinish word.val argument body)=
          electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state):=by
        rw [finished.1,row.2,electionCFGJoinedAssemblyMemoQuery,absent,dite_eq_right empty]
      have value:(electionPartsGlobalAssemblyFinish word.val argument body).value=
          some (.ok (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
        (congrArg ElectionCFGJoinedAssemblyReply.value projected).trans native.2
      have correct:∀ table,body.value=some (.ok table)→table=electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
        intro table entered
        exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
      rw [electionPartsGlobalAssemblyQuery,found,dite_eq_right empty]
      exact ⟨election_PARTS_ASSEMBLY_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary_SIGNED word.val argument body row.1 correct,projected⟩
termination_by word.val.sum
decreasing_by exact election_assembly_ENTIRE_actual_remaining_strict word.val selected.val word.property.1 word.property.2 selected.property nonempty

theorem election_PARTS_FIXED_ENTIRE_actual_ASSEMBLY_CALL_projects_ENTIRE_returned_state_and_parent_fixed_memo_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    let reply:=electionPartsGlobalAssemblyQuery argument word state
    let native:=electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state)
    reply.value=native.value ∧ reply.rootedEffects=native.rootedEffects ∧
      electionPartsGlobalFixedView reply.cache=
        ⟨native.cache.ordinary,{(electionPartsGlobalFixedView state).fixed with lower:=native.cache.assembly}⟩ := by
  have projected:=election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED argument word state models
  have stateEqual:=congrArg ElectionCFGJoinedAssemblyReply.cache projected.2
  have ordinary:=congrArg ElectionCFGJoinedAssemblyState.ordinary stateEqual
  have assembly:=congrArg ElectionCFGJoinedAssemblyState.assembly stateEqual
  dsimp only [electionPartsGlobalAssemblyProjection] at ordinary assembly
  have memo:=congrArg (fun frame=>frame.2.2)
    (election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_G2_G3_and_fixed_namespaces_without_model_or_success_premise argument word state)
  dsimp only
  refine ⟨congrArg ElectionCFGJoinedAssemblyReply.value projected.2,congrArg ElectionCFGJoinedAssemblyReply.rootedEffects projected.2,?_⟩
  change (⟨(electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyQuery argument word state).cache).ordinary,
    ⟨(electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyQuery argument word state).cache).assembly,
      (electionPartsGlobalAssemblyQuery argument word state).cache.native.base.other.memo⟩⟩ : ElectionCFGJoinedFixedState Other)=_
  change (electionPartsGlobalAssemblyQuery argument word state).cache.native.base.other.memo=state.native.base.other.memo at memo
  rw [ordinary,assembly,memo]
  all_goals rfl

theorem election_PARTS_FIXED_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_count_SIGNED
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalFixedReply Other)
    (models : ElectionCFGGlobalSignedModels reply.cache)
    (correct : ∀ count,reply.value=some (.ok count)→count=electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalFixedFinish word argument reply).cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalFixedFinish,returned];exact models
  | some result=>
    cases result with
    | error error=>rw [electionPartsGlobalFixedFinish,returned];exact models
    | ok count=>
      rw [electionPartsGlobalFixedFinish,returned]
      dsimp only
      refine ⟨⟨models.1.1,⟨models.1.2.1,?_⟩⟩,models.2⟩
      intro key keyArgument stored present
      change (if key=word ∧ keyArgument=argument then some count else reply.cache.native.base.other.memo key keyArgument)=some stored at present
      by_cases same:key=word ∧ keyArgument=argument
      · rcases same with ⟨rfl,rfl⟩
        rw [ite_eq_left ⟨rfl,rfl⟩] at present
        cases Option.some.inj present
        exact correct count returned
      · rw [ite_eq_right same] at present
        exact models.1.2.2 key keyArgument stored present

theorem election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_native_SUM_caller_including_FAILURES_SIGNED
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalFixedQuery argument word state).cache ∧
      electionPartsGlobalFixedProjection (electionPartsGlobalFixedQuery argument word state)=
        electionCFGJoinedFixedMemoQuery argument word (electionPartsGlobalFixedView state) := by
  have native:=election_CFG_joined_FIXED_ENTIRE_QUERY_RETURNS_original_full_dictionary_SUM_AND_preserves_ALL_coupled_models_SIGNED
    argument word (electionPartsGlobalFixedView state) ⟨models.1.1.1.1.1,models.1.2⟩
  cases found:state.native.base.other.memo word.val argument with
  | some count=>
    have hit:(electionPartsGlobalFixedView state).fixed.memo word.val argument=some count:=found
    rw [electionPartsGlobalFixedQuery,found,electionCFGJoinedFixedMemoQuery,hit]
    exact ⟨models,rfl⟩
  | none=>
    have absent:(electionPartsGlobalFixedView state).fixed.memo word.val argument=none:=found
    let source:=electionPartsGlobalAssemblyQuery (.explicit (electionSCCBlocksResolvedMode argument)) word state
    have assembly:=election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED
      (.explicit (electionSCCBlocksResolvedMode argument)) word state models
    have fields:=election_PARTS_FIXED_ENTIRE_actual_ASSEMBLY_CALL_projects_ENTIRE_returned_state_and_parent_fixed_memo_SIGNED
      (.explicit (electionSCCBlocksResolvedMode argument)) word state models
    dsimp only at fields
    let body:ElectionPartsGlobalFixedReply Other:=⟨source.cache,source.rootedEffects,false,
      source.value.map (Except.map (fun table=>(table.map Prod.snd).sum))⟩
    have finished:=election_PARTS_FIXED_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
    have projected:electionPartsGlobalFixedProjection (electionPartsGlobalFixedFinish word.val argument body)=
        electionCFGJoinedFixedMemoQuery argument word (electionPartsGlobalFixedView state):=by
      rw [finished.1,electionCFGJoinedFixedMemoQuery,absent]
      dsimp only
      change electionCFGJoinedFixedMemoFinish word.val argument
        (⟨electionPartsGlobalFixedView source.cache,source.rootedEffects,false,
          source.value.map (Except.map (fun table=>(table.map Prod.snd).sum))⟩ : ElectionCFGJoinedFixedReply Other)=_
      rw [fields.2.2,fields.2.1,fields.1]
      all_goals rfl
    have value:(electionPartsGlobalFixedFinish word.val argument body).value=
        some (.ok (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
      (congrArg ElectionCFGJoinedFixedReply.value projected).trans native.2
    have correct:∀ count,body.value=some (.ok count)→count=electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
      intro count entered
      exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
    rw [electionPartsGlobalFixedQuery,found]
    exact ⟨election_PARTS_FIXED_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_count_SIGNED word.val argument body assembly.1 correct,projected⟩

theorem election_PARTS_ASSEMBLY_FIXED_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_STEP_preserves_ALL_shared_models_SIGNED
    {Other : Type} (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state)
    (request : ElectionPartsAssemblyFixedRequest) : ElectionCFGGlobalSignedModels (electionPartsAssemblyFixedStep state request) := by
  cases request with
  | lower request=>exact election_PARTS_BLOCKS_ENTIRE_actual_CFG_source_helpers_clear_and_recursive_BLOCK_STEP_preserves_ALL_shared_models_SIGNED state models request
  | assembly argument word=>exact (election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime_SIGNED argument word state models).1
  | fixed argument word=>exact (election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_native_SUM_caller_including_FAILURES_SIGNED argument word state models).1

theorem election_PARTS_PUBLIC_ENTIRE_actual_PARTS_LOOP_preserves_ALL_global_models_AND_projects_EVERY_fixed_call_returned_cache_and_FAILURE_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) {bound : Nat} (loops : Bool) (items : List (PythonSourcePartWord bound))
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) (total : Int) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalPublicLoop mode loops items state total).cache ∧
      electionPartsGlobalPublicLoopProjection (electionPartsGlobalPublicLoop mode loops items state total)=
        electionCFGJoinedPublicBurnsideLoop mode loops items (electionPartsGlobalFixedView state) total := by
  induction items generalizing state total with
  | nil=>exact ⟨models,rfl⟩
  | cons part rest ih=>
    let child:=electionPartsGlobalFixedQuery (electionSCCPublicFixedArgument mode) (electionCFGJoinedPublicPartWord part) state
    have projected:=election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_native_SUM_caller_including_FAILURES_SIGNED
      (electionSCCPublicFixedArgument mode) (electionCFGJoinedPublicPartWord part) state models
    have childValue:=congrArg ElectionCFGJoinedFixedReply.value projected.2
    have childCache:=congrArg ElectionCFGJoinedFixedReply.cache projected.2
    have childEffects:=congrArg ElectionCFGJoinedFixedReply.rootedEffects projected.2
    change child.value=(electionCFGJoinedPublicPartFixedCall mode part (electionPartsGlobalFixedView state)).value at childValue
    change electionPartsGlobalFixedView child.cache=(electionCFGJoinedPublicPartFixedCall mode part (electionPartsGlobalFixedView state)).cache at childCache
    change child.rootedEffects=(electionCFGJoinedPublicPartFixedCall mode part (electionPartsGlobalFixedView state)).rootedEffects at childEffects
    rw [electionPartsGlobalPublicLoop,electionCFGJoinedPublicBurnsideLoop]
    dsimp only
    rw [←childValue]
    cases returned:child.value with
    | none=>
      refine ⟨projected.1,?_⟩
      change (⟨electionPartsGlobalFixedView child.cache,child.rootedEffects,none⟩ : ElectionCFGJoinedPublicLoopReply Other)=_
      rw [childCache,childEffects]
    | some result=>
      cases result with
      | error error=>
        refine ⟨projected.1,?_⟩
        change (⟨electionPartsGlobalFixedView child.cache,child.rootedEffects,some (.error error)⟩ : ElectionCFGJoinedPublicLoopReply Other)=_
        rw [childCache,childEffects]
      | ok fixed=>
        dsimp only
        have later:=ih child.cache projected.1 (total+electionAVPublicNativeClassCell loops (sortedMassList part.val) fixed)
        have laterCache:=congrArg ElectionCFGJoinedPublicLoopReply.cache later.2
        have laterEffects:=congrArg ElectionCFGJoinedPublicLoopReply.rootedEffects later.2
        have laterValue:=congrArg ElectionCFGJoinedPublicLoopReply.value later.2
        dsimp only [electionPartsGlobalPublicLoopProjection] at laterCache laterEffects laterValue ⊢
        rw [childCache] at laterCache laterEffects laterValue
        exact ⟨later.1,by rw [laterCache,laterEffects,laterValue,childEffects]⟩

theorem election_PARTS_PUBLIC_ENTIRE_actual_shared_PARTS_QUERY_returns_ENTIRE_source_tuple_AND_preserves_ALL_global_models_and_native_state_SIGNED
    {Other : Type} (bound : Nat) (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    let parts:=electionCFGPartsQuery (bound : Int) state
    parts.fst=(pythonPartsSource bound).attach ∧ ElectionCFGGlobalSignedModels parts.snd ∧
      parts.snd.native=state.native ∧ parts.snd.parts (bound : Int)=some parts.fst ∧
      electionCFGPartsQuery (bound : Int) parts.snd=(parts.fst,parts.snd) := by
  have parts:=election_CFG_PARTS_ENTIRE_actual_QUERY_returns_complete_source_tuple_STORES_raw_key_and_preserves_native_state_ALL_models_and_immediate_hit
    (bound : Int) state models.2
  have items:(electionCFGPartsQuery (bound : Int) state).fst=(pythonPartsSource bound).attach:=by
    rw [parts.1,electionCFGPartsCanonical,ite_eq_right (by omega)]
    rfl
  refine ⟨items,⟨?_,parts.2.1⟩,parts.2.2⟩
  rw [parts.2.2.1]
  exact models.1

theorem election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_BOTH_entrypoints_with_shared_PARTS_before_fixed_calls_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    ElectionCFGGlobalSignedModels (electionPartsGlobalPublicQuery mode bound loops state).cache ∧
      electionPartsGlobalPublicProjection (electionPartsGlobalPublicQuery mode bound loops state)=
        electionCFGJoinedPublicBurnsideQuery mode bound loops (electionPartsGlobalFixedView state) := by
  rw [electionPartsGlobalPublicQuery]
  by_cases zero:bound=0
  · rw [ite_eq_left zero,electionCFGJoinedPublicBurnsideQuery,ite_eq_left zero]
    exact ⟨models,rfl⟩
  · rw [ite_eq_right zero]
    let parts:=electionCFGPartsQuery (bound : Int) state
    have source:=election_PARTS_PUBLIC_ENTIRE_actual_shared_PARTS_QUERY_returns_ENTIRE_source_tuple_AND_preserves_ALL_global_models_and_native_state_SIGNED bound state models
    dsimp only at source
    have loop:=election_PARTS_PUBLIC_ENTIRE_actual_PARTS_LOOP_preserves_ALL_global_models_AND_projects_EVERY_fixed_call_returned_cache_and_FAILURE_SIGNED mode loops parts.fst parts.snd source.2.1 0
    have finished:=election_PARTS_PUBLIC_ENTIRE_actual_FINISH_projects_ALL_native_factorial_DIVMOD_ASSERTION_and_error_branches
      bound loops (electionPartsGlobalPublicLoop mode loops parts.fst parts.snd 0)
    have sameView:electionPartsGlobalFixedView parts.snd=electionPartsGlobalFixedView state:=by
      change (⟨parts.snd.native.base.ordinary,parts.snd.native.base.other⟩ : ElectionCFGJoinedFixedState Other)=_
      rw [source.2.2.1]
      rfl
    refine ⟨?_,?_⟩
    · rw [finished.2.1]
      exact loop.1
    · rw [finished.1,loop.2,source.1,sameView,electionCFGJoinedPublicBurnsideQuery,ite_eq_right zero]

theorem election_PARTS_PUBLIC_ENTIRE_actual_BOTH_entrypoints_ALL_natural_orders_BOTH_loop_flags_COUNT_original_UNLABELED_GRAPH_ORBITS_AND_return_ALL_shared_models_ROOTED_replay_and_exact_DIVMOD_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state) :
    let reply:=electionPartsGlobalPublicQuery mode bound loops state
    let count:=(electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)
    reply.value=some (.ok count) ∧ ElectionCFGGlobalSignedModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalFixedFrame reply.cache=electionPartsGlobalFixedFrame state ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted ∧
      (bound=0→reply=⟨state,[],none,none,none,some (.ok 1)⟩) ∧
      (bound≠0→reply.total=some (electionModePublicBurnsideNumerator (electionSCCSourcePhysicalMode mode) bound loops) ∧
        reply.quotient=some count ∧ reply.remainder=some 0) := by
  have projected:=election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_BOTH_entrypoints_with_shared_PARTS_before_fixed_calls_SIGNED
    mode bound loops state models
  have native:=election_CFG_joined_PUBLIC_ENTIRE_QUERY_COUNTS_original_PLAIN_unlabeled_graphs_AND_preserves_ALL_coupled_models_SIGNED
    mode bound loops (electionPartsGlobalFixedView state) ⟨models.1.1.1.1.1,models.1.2⟩
  have cache:=congrArg ElectionCFGJoinedPublicReply.cache projected.2
  change electionPartsGlobalFixedView (electionPartsGlobalPublicQuery mode bound loops state).cache=
    (electionCFGJoinedPublicBurnsideQuery mode bound loops (electionPartsGlobalFixedView state)).cache at cache
  refine ⟨(congrArg ElectionCFGJoinedPublicReply.value projected.2).trans native.2,projected.1,
    election_CFG_G3_ENTIRE_coupled_literal_models_DERIVE_ALL_stored_original_PHYSICAL_cache_models _ projected.1.1.1,
    election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_BOTH_G2_G3_namespaces_without_model_or_success_premise mode bound loops state,?_,?_,?_⟩
  · have effects:=congrArg ElectionCFGJoinedPublicReply.rootedEffects projected.2
    change (electionPartsGlobalPublicQuery mode bound loops state).rootedEffects=
      (electionCFGJoinedPublicBurnsideQuery mode bound loops (electionPartsGlobalFixedView state)).rootedEffects at effects
    rw [effects]
    change _=electionCFGJoinedFixedRooted (electionPartsGlobalFixedView (electionPartsGlobalPublicQuery mode bound loops state).cache)
    rw [cache]
    exact election_CFG_joined_PUBLIC_ENTIRE_QUERY_ROOTED_effects_execute_to_actual_returned_store_including_FAILURES
      mode bound loops (electionPartsGlobalFixedView state) models.1.1.1.1.1
  · intro zero
    subst bound
    exact election_PARTS_PUBLIC_ENTIRE_actual_ZERO_returns_ONE_before_shared_PARTS_or_ANY_native_call_with_identical_ALL_global_stores mode loops state
  · intro positive
    have full:=election_CFG_joined_PUBLIC_ENTIRE_POSITIVE_native_TOTAL_DIVMOD_ASSERTION_is_original_GRAPH_ORBIT_count_SIGNED
      mode bound positive loops (electionPartsGlobalFixedView state) ⟨models.1.1.1.1.1,models.1.2⟩
    exact ⟨(congrArg ElectionCFGJoinedPublicReply.total projected.2).trans full.1,
      (congrArg ElectionCFGJoinedPublicReply.quotient projected.2).trans full.2.1,
      (congrArg ElectionCFGJoinedPublicReply.remainder projected.2).trans full.2.2.1⟩

theorem election_PARTS_PUBLIC_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_STEP_preserves_ALL_shared_models_SIGNED
    {Other : Type} (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalSignedModels state)
    (request : ElectionPartsPublicRequest) : ElectionCFGGlobalSignedModels (electionPartsPublicStep state request) := by
  cases request with
  | lower request=>exact election_PARTS_ASSEMBLY_FIXED_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_STEP_preserves_ALL_shared_models_SIGNED state models request
  | query mode bound loops=>exact (election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_BOTH_entrypoints_with_shared_PARTS_before_fixed_calls_SIGNED mode bound loops state models).1

theorem election_PARTS_PUBLIC_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_HISTORY_DERIVES_ALL_shared_models_SIGNED
    {Other : Type} (requests : List ElectionPartsPublicRequest) : ElectionCFGGlobalSignedModels (electionPartsPublicHistory (Other:=Other) requests) := by
  have loop:∀ (items : List ElectionPartsPublicRequest) (state : ElectionPartsRuntimeState Other),
      ElectionCFGGlobalSignedModels state→ElectionCFGGlobalSignedModels (items.foldl electionPartsPublicStep state):=by
    intro items
    induction items with
    | nil=>intro state models;exact models
    | cons item rest ih=>
      intro state models
      exact ih _ (election_PARTS_PUBLIC_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_STEP_preserves_ALL_shared_models_SIGNED state models item)
  exact loop requests _ (election_CFG_GLOBAL_ENTIRE_ANY_COLD_actual_CFG_API_private_and_PARTS_clear_history_DERIVES_ALL_models_SIGNED (Other:=Other) [])

theorem election_AV_public_terms_ENTIRE_actual_closed_SEQUENCE_COUNT_and_ALL_shared_PARTS_native_requests_preserve_BOTH_independent_source_caches_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionAVPublicScalarJoinedState Other)
    (models : ElectionAVPublicScalarJoinedSignedModels state) (request : ElectionAVPublicScalarJoinedRequest) :
    ElectionAVPublicScalarJoinedSignedModels (electionAVPublicScalarJoinedStep state request) := by
  cases request with
  | lower request=>
    exact ⟨models.1,election_PARTS_PUBLIC_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_STEP_preserves_ALL_shared_models_SIGNED state.other models.2 request⟩
  | sequence request=>
    have next:=election_AV_public_terms_ENTIRE_actual_EVERY_request_preserves_derived_cache_safety_and_ALL_other_global_fields env request state models.1
    refine ⟨next.1,?_⟩
    change ElectionCFGGlobalSignedModels (electionAVPublicScalarQuery request state).cache.other
    rw [next.2];exact models.2
  | count request=>
    have next:=election_AV_public_terms_ENTIRE_actual_EVERY_request_preserves_derived_cache_safety_and_ALL_other_global_fields env request state models.1
    refine ⟨next.1,?_⟩
    change ElectionCFGGlobalSignedModels (electionAVPublicScalarQuery request state).cache.other
    rw [next.2];exact models.2

theorem election_AV_public_terms_ENTIRE_EVERY_cold_mixed_closed_scalar_and_actual_shared_PARTS_native_HISTORY_DERIVES_BOTH_cache_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionAVPublicScalarJoinedRequest) :
    ElectionAVPublicScalarJoinedSignedModels (electionAVPublicScalarJoinedHistory (Other:=Other) requests) := by
  have loop:∀ (requests : List ElectionAVPublicScalarJoinedRequest) (state : ElectionAVPublicScalarJoinedState Other),ElectionAVPublicScalarJoinedSignedModels state→
      ElectionAVPublicScalarJoinedSignedModels (requests.foldl electionAVPublicScalarJoinedStep state):=by
    intro requests
    induction requests with
    | nil=>intro state models;exact models
    | cons request rest ih=>
      intro state models
      exact ih _ (election_AV_public_terms_ENTIRE_actual_closed_SEQUENCE_COUNT_and_ALL_shared_PARTS_native_requests_preserve_BOTH_independent_source_caches_SIGNED env state models request)
  exact loop requests electionAVPublicScalarJoinedCold
    ⟨election_AV_public_terms_ENTIRE_cold_cache_has_NO_assumed_stored_terms _,
      election_PARTS_PUBLIC_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_HISTORY_DERIVES_ALL_shared_models_SIGNED []⟩

theorem election_UEE_ENTIRE_actual_UEE_SEQUENCE_COUNT_and_ALL_existing_scalar_PARTS_native_requests_preserve_SAME_shared_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionUEEPublicJoinedState Other)
    (models : ElectionUEEPublicJoinedSignedModels state) (request : ElectionUEEPublicJoinedRequest) :
    ElectionUEEPublicJoinedSignedModels (electionUEEPublicJoinedStep state request) := by
  cases request with
  | lower request=>
    exact ⟨models.1,election_AV_public_terms_ENTIRE_actual_closed_SEQUENCE_COUNT_and_ALL_shared_PARTS_native_requests_preserve_BOTH_independent_source_caches_SIGNED env state.other models.2 request⟩
  | sequence request=>
    have next:=election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals request state models.1
    refine ⟨next.2.1,?_⟩
    change ElectionAVPublicScalarJoinedSignedModels (electionUEEPublicQuery request state).cache.other
    rw [next.2.2];exact models.2
  | count request=>
    have next:=election_UEE_ENTIRE_public_actual_EVERY_INTEGER_request_preserves_DERIVED_cache_and_frames_ALL_other_globals request state models.1
    refine ⟨next.2.1,?_⟩
    change ElectionAVPublicScalarJoinedSignedModels (electionUEEPublicQuery request state).cache.other
    rw [next.2.2];exact models.2

theorem election_UEE_ENTIRE_EVERY_actual_COLD_MIXED_UEE_scalar_PARTS_native_HISTORY_DERIVES_ALL_independent_cache_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUEEPublicJoinedRequest) :
    ElectionUEEPublicJoinedSignedModels (electionUEEPublicJoinedHistory (Other:=Other) requests) := by
  have loop:∀ (requests : List ElectionUEEPublicJoinedRequest) (state : ElectionUEEPublicJoinedState Other),
      ElectionUEEPublicJoinedSignedModels state→ElectionUEEPublicJoinedSignedModels (requests.foldl electionUEEPublicJoinedStep state):=by
    intro requests
    induction requests with
    | nil=>intro state models;exact models
    | cons request rest ih=>
      intro state models
      exact ih _ (election_UEE_ENTIRE_actual_UEE_SEQUENCE_COUNT_and_ALL_existing_scalar_PARTS_native_requests_preserve_SAME_shared_models_SIGNED env state models request)
  exact loop requests electionUEEPublicJoinedCold
    ⟨election_UEE_ENTIRE_public_COLD_empty_terms_dictionary_has_NO_assumed_count_contents _,
      election_AV_public_terms_ENTIRE_EVERY_cold_mixed_closed_scalar_and_actual_shared_PARTS_native_HISTORY_DERIVES_BOTH_cache_models_SIGNED env []⟩

theorem election_PROGRAM_ENTIRE_actual_SHARED_equivariant_QUERY_counts_original_graphs_and_preserves_BOTH_strong_terms_dictionaries_SIGNED
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    (electionUnlabeledPublicEquivariantQuery mode bound loops state).value=
      some (.ok (electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)) ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicEquivariantQuery mode bound loops state).cache ∧
    (electionUnlabeledPublicEquivariantQuery mode bound loops state).cache.terms=state.terms ∧
    (electionUnlabeledPublicEquivariantQuery mode bound loops state).cache.other.terms=state.other.terms := by
  have actual:=election_PARTS_PUBLIC_ENTIRE_actual_BOTH_entrypoints_ALL_natural_orders_BOTH_loop_flags_COUNT_original_UNLABELED_GRAPH_ORBITS_AND_return_ALL_shared_models_ROOTED_replay_and_exact_DIVMOD_SIGNED
    mode bound loops state.other.other models.2.2
  refine ⟨?_,⟨models.1,models.2.1,actual.2.1⟩,rfl,rfl⟩
  change Option.map _ _=_
  rw [actual.1]
  rfl

theorem election_PROGRAM_ENTIRE_actual_NEGATIVE_equivariant_PARTS_cache_effect_and_factorial_ERROR_preserve_ALL_models_SIGNED
    {Other : Type} (request : Int) (negative : request<0) (state : ElectionUEEPublicJoinedState Other)
    (models : ElectionUEEPublicJoinedSignedModels state) :
    (electionUnlabeledPublicNegativeEquivariant request state).value=
      some (.error (.valueError "factorial() not defined for negative values")) ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicNegativeEquivariant request state).cache ∧
    (electionUnlabeledPublicNegativeEquivariant request state).cache.other.other.native=state.other.other.native ∧
    (electionUnlabeledPublicNegativeEquivariant request state).cache.other.other.parts request=some [] := by
  have parts:=election_CFG_PARTS_ENTIRE_actual_QUERY_returns_complete_source_tuple_STORES_raw_key_and_preserves_native_state_ALL_models_and_immediate_hit
    request state.other.other models.2.2.2
  have empty:electionCFGPartsCanonical request=[]:=by rw [electionCFGPartsCanonical,ite_eq_left negative]
  have lower:ElectionCFGGlobalSignedModels (electionCFGPartsQuery request state.other.other).snd:=by
    refine ⟨?_,parts.2.1⟩
    rw [parts.2.2.1]
    exact models.2.2.1
  refine ⟨rfl,⟨models.1,models.2.1,lower⟩,parts.2.2.1,?_⟩
  exact parts.2.2.2.1.trans (congrArg some (parts.1.trans empty))

theorem election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (bound : Nat) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    (electionUnlabeledPublicSelectedQuery family (bound:Int) state).value=
      some (.ok (electionUnlabeledPublicOriginalCount family bound : Int)) ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicSelectedQuery family (bound:Int) state).cache := by
  by_cases zero:bound=0
  · subst bound
    rw [electionUnlabeledPublicSelectedQuery.eq_def,electionUnlabeledPublicOriginalCount.eq_def]
    simp only [Int.natCast_zero,ite_true]
    exact ⟨rfl,models⟩
  · have nonzero:(bound:Int)≠0:=by omega
    rw [electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_right nonzero,electionUnlabeledPublicOriginalCount.eq_def,ite_eq_right zero]
    cases family with
    | election mode loops=>
      dsimp only
      rw [ite_eq_right (by omega : ¬(bound:Int)<0),Int.toNat_natCast]
      have actual:=election_PROGRAM_ENTIRE_actual_SHARED_equivariant_QUERY_counts_original_graphs_and_preserves_BOTH_strong_terms_dictionaries_SIGNED mode bound loops state models
      exact ⟨actual.1,actual.2.1⟩
    | allValid=>
      have sequence:=election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals
        env bound (by omega) state.other models.2.1
      have count:=election_AV_public_terms_ENTIRE_actual_count_WRAPPER_positive_index_RETURNS_original_GRAPH_orbit_count env bound (by omega) state.other models.2.1
      refine ⟨?_,⟨models.1,sequence.2.1,?_⟩⟩
      · change some (electionUnlabeledPublicScalarResult _)=_
        rw [count]
        change some (Except.ok (electionAVOriginalUnmarkedStrongGraphOrbitCount (finListing bound) : Int) : Except ElectionUnlabeledPublicError Int)=
          some (.ok (electionAVPublicScalarTermCount bound : Int))
        rw [electionAVPublicScalarTermCount,ite_eq_right zero]
      · change ElectionCFGGlobalSignedModels (electionAVPublicScalarQuery (bound:Int) state.other).cache.other
        rw [sequence.2.2];exact models.2.2
    | uee=>
      have sequence:=election_UEE_ENTIRE_public_actual_EVERY_nonnegative_QUERY_returns_ENTIRE_original_terms_and_preserves_DERIVED_cache_and_ALL_other_globals bound state models.1
      have count:=election_UEE_ENTIRE_public_actual_COUNT_wrapper_EVERY_nonnegative_index_returns_original_GRAPH_CLASS_count bound state models.1
      refine ⟨?_,⟨sequence.2.1,?_⟩⟩
      · change some (electionUnlabeledPublicScalarResult _)=_
        rw [count]
        rfl
      · change ElectionAVPublicScalarJoinedSignedModels (electionUEEPublicQuery (bound:Int) state).cache.other
        rw [sequence.2.2];exact models.2

theorem election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_INTEGER_request_preserves_SHARED_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (request : Int) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicSelectedQuery family request state).cache := by
  by_cases negative:request<0
  · rw [electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_right (by omega : request≠0)]
    cases family with
    | election mode loops=>
      dsimp only
      rw [ite_eq_left negative]
      exact (election_PROGRAM_ENTIRE_actual_NEGATIVE_equivariant_PARTS_cache_effect_and_factorial_ERROR_preserve_ALL_models_SIGNED request negative state models).2.1
    | allValid=>
      rw [election_AV_public_terms_ENTIRE_actual_count_WRAPPER_negative_index_on_EMPTY_raises_exact_IndexError_without_cache_change request negative state.other]
      exact models
    | uee=>
      rw [election_UEE_ENTIRE_public_actual_COUNT_wrapper_NEGATIVE_index_raises_exact_IndexError_without_state_change request negative state]
      exact models
  · have natural:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
    rw [←natural]
    exact (election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models_SIGNED env family request.toNat state models).2

theorem election_PROGRAM_ENTIRE_actual_SEQUENTIAL_dispatcher_TUPLE_LOOP_counts_EVERY_requested_degree_in_order_and_preserves_ALL_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (degrees : List Nat) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    (electionUnlabeledPublicSequenceLoop family degrees state).value=
      some (.ok (degrees.map (fun degree=>(electionUnlabeledPublicOriginalCount family degree : Int)))) ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicSequenceLoop family degrees state).cache := by
  induction degrees generalizing state with
  | nil=>exact ⟨rfl,models⟩
  | cons degree rest ih=>
    have child:=election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models_SIGNED env family degree state models
    rw [←election_PROGRAM_ENTIRE_actual_BURNSIDE_known_LITERAL_family_IS_exact_selected_SOURCE_query family (degree:Int) state] at child
    have later:=ih _ child.2
    rw [electionUnlabeledPublicSequenceLoop,child.1]
    exact ⟨congrArg (fun value=>value.map (Except.map (fun values=>(electionUnlabeledPublicOriginalCount family degree : Int)::values))) later.1,later.2⟩

theorem election_PROGRAM_ENTIRE_actual_ALL_VALID_one_CLOSED_SEQUENCE_call_SLICE_counts_ALL_positive_orders_and_preserves_SHARED_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (bound : Nat) (positive : 0<bound)
    (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    (electionUnlabeledPublicAllValidSequence (bound:Int) state).value=
      some (.ok (electionUnlabeledPublicOriginalPositiveTerms .allValid bound)) ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicAllValidSequence (bound:Int) state).cache := by
  have actual:=election_AV_public_terms_ENTIRE_actual_positive_query_FROM_DERIVED_safe_cache_returns_complete_original_terms_and_preserves_ALL_other_globals
    env bound positive state.other models.2.1
  refine ⟨?_,⟨models.1,actual.2.1,?_⟩⟩
  · change some (electionUnlabeledPublicScalarResult (Except.map _ _))=_
    rw [actual.1]
    change some (Except.ok ((electionAVPublicScalarOriginalTerms bound).drop 1) : Except ElectionUnlabeledPublicError (List Int))=_
    rw [election_PROGRAM_ENTIRE_actual_ALL_VALID_positive_SLICE_IS_complete_original_positive_count_tuple]
  · change ElectionCFGGlobalSignedModels (electionAVPublicScalarQuery (bound:Int) state.other).cache.other
    rw [actual.2.2];exact models.2.2

theorem election_PROGRAM_ENTIRE_actual_all_SIX_SEQUENCE_frontends_EVERY_INTEGER_cutoff_return_original_positive_prefix_and_preserve_SHARED_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (request : Int) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) request state).value=
      some (.ok (if request<1 then [] else electionUnlabeledPublicOriginalPositiveTerms family request.toNat)) ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) request state).cache := by
  by_cases empty:request<1
  · rw [election_PROGRAM_ENTIRE_actual_SEQUENCE_known_name_NONPOSITIVE_cutoff_returns_EMPTY_tuple_without_ANY_cache_effect family request empty state,ite_eq_left empty]
    exact ⟨rfl,models⟩
  · rw [ite_eq_right empty,electionUnlabeledPublicSequenceQuery,
      election_PROGRAM_ENTIRE_six_SEQUENCE_names_resolve_exact_original_MODE_dictionary]
    dsimp only
    rw [ite_eq_right empty]
    cases family with
    | election mode loops=>
      exact election_PROGRAM_ENTIRE_actual_SEQUENTIAL_dispatcher_TUPLE_LOOP_counts_EVERY_requested_degree_in_order_and_preserves_ALL_models_SIGNED env (.election mode loops) (List.range' 1 request.toNat) state models
    | uee=>
      exact election_PROGRAM_ENTIRE_actual_SEQUENTIAL_dispatcher_TUPLE_LOOP_counts_EVERY_requested_degree_in_order_and_preserves_ALL_models_SIGNED env .uee (List.range' 1 request.toNat) state models
    | allValid=>
      have natural:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
      rw [←natural]
      simpa only [Int.toNat_natCast] using election_PROGRAM_ENTIRE_actual_ALL_VALID_one_CLOSED_SEQUENCE_call_SLICE_counts_ALL_positive_orders_and_preserves_SHARED_models_SIGNED env request.toNat (by omega) state models

theorem election_PROGRAM_ENTIRE_actual_BURNSIDE_EVERY_family_STRING_and_INTEGER_request_preserves_SHARED_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : String) (request : Int)
    (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicBurnsideQuery request family state).cache := by
  rw [electionUnlabeledPublicBurnsideQuery]
  by_cases zero:request=0
  · rw [ite_eq_left zero];exact models
  · rw [ite_eq_right zero]
    cases electionUnlabeledPublicFamilyParse family with
    | none=>exact models
    | some selected=>exact election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_INTEGER_request_preserves_SHARED_models_SIGNED env selected request state models

theorem election_PROGRAM_ENTIRE_actual_SEQUENCE_EVERY_name_STRING_and_INTEGER_cutoff_preserves_SHARED_models_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (name : String) (request : Int)
    (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicSequenceQuery name request state).cache := by
  cases found:electionUnlabeledPublicSequenceParse name with
  | none=>rw [electionUnlabeledPublicSequenceQuery,found];exact models
  | some family=>
    have canonical:=election_PROGRAM_ENTIRE_actual_all_SIX_SEQUENCE_frontends_EVERY_INTEGER_cutoff_return_original_positive_prefix_and_preserve_SHARED_models_SIGNED env family request state models
    rw [electionUnlabeledPublicSequenceQuery,election_PROGRAM_ENTIRE_six_SEQUENCE_names_resolve_exact_original_MODE_dictionary] at canonical
    rw [electionUnlabeledPublicSequenceQuery,found]
    exact canonical.2

theorem election_PROGRAM_ENTIRE_actual_PUBLIC_dispatcher_SEQUENCE_and_ALL_existing_lower_requests_preserve_ONE_complete_SHARED_runtime_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionUEEPublicJoinedState Other)
    (models : ElectionUEEPublicJoinedSignedModels state) (request : ElectionUnlabeledPublicRequest) :
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicStep state request) := by
  cases request with
  | lower request=>exact election_UEE_ENTIRE_actual_UEE_SEQUENCE_COUNT_and_ALL_existing_scalar_PARTS_native_requests_preserve_SAME_shared_models_SIGNED env state models request
  | burnside request family=>exact election_PROGRAM_ENTIRE_actual_BURNSIDE_EVERY_family_STRING_and_INTEGER_request_preserves_SHARED_models_SIGNED env family request state models
  | sequence name request=>exact election_PROGRAM_ENTIRE_actual_SEQUENCE_EVERY_name_STRING_and_INTEGER_cutoff_preserves_SHARED_models_SIGNED env name request state models

theorem election_PROGRAM_ENTIRE_actual_selected_BURNSIDE_EVERY_INTEGER_has_exact_original_count_or_source_EXCEPTION_SIGNED
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (family : ElectionUnlabeledPublicFamily)
    (request : Int) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    (electionUnlabeledPublicSelectedQuery family request state).value=
      some (electionUnlabeledPublicExpectedSignedResult family request) := by
  by_cases zero:request=0
  · rw [electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_left zero,
      electionUnlabeledPublicExpectedSignedResult.eq_def,ite_eq_left zero]
  · by_cases negative:request<0
    · rw [electionUnlabeledPublicSelectedQuery.eq_def,ite_eq_right zero,
        electionUnlabeledPublicExpectedSignedResult.eq_def,ite_eq_right zero,ite_eq_left negative]
      cases family with
      | election mode loops=>
        dsimp only
        rw [ite_eq_left negative]
        rfl
      | allValid=>
        rw [election_AV_public_terms_ENTIRE_actual_count_WRAPPER_negative_index_on_EMPTY_raises_exact_IndexError_without_cache_change request negative state.other]
        rfl
      | uee=>
        rw [election_UEE_ENTIRE_public_actual_COUNT_wrapper_NEGATIVE_index_raises_exact_IndexError_without_state_change request negative state]
        rfl
    · rw [electionUnlabeledPublicExpectedSignedResult.eq_def,ite_eq_right zero,ite_eq_right negative]
      have natural:(request.toNat:Int)=request:=Int.toNat_of_nonneg (by omega)
      rw [←natural]
      simpa only [Int.toNat_natCast] using
        (election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_natural_order_RETURNS_original_count_and_complete_SHARED_models_SIGNED env family request.toNat state models).1

def electionUnlabeledPublicRootedView {Other : Type} (state : ElectionUEEPublicJoinedState Other) : ElectionRootedCycleCache :=
  state.other.other.native.base.other.lower.lower.source.everySource.lower.lower.rooted

structure ElectionUnlabeledSignedRootReply (Other : Type) where
  cache : ElectionUEEPublicJoinedState Other
  value : ElectionRationalCycleTable
  effects : List ElectionRootedCycleCacheEffect

/-- ONE actual signed rooted call on the existing source dictionary.
The existing source put retains all other actual runtime stocks. -/
def electionUnlabeledPublicSignedRootQuery {Other : Type} (request : Int) (state : ElectionUEEPublicJoinedState Other) :
    ElectionUnlabeledSignedRootReply Other :=
  let reply:=electionRootedSignedCacheQuery (electionUnlabeledPublicRootedView state) request
  let view:=electionCFGGlobalSourceView state.other.other
  let every:=view.source.everySource
  let nextEvery:={every with lower:={every.lower with lower:={every.lower.lower with rooted:=reply.cache}}}
  let nextView:={view with source:={view.source with everySource:=nextEvery}}
  let parts:=electionCFGGlobalSourcePut state.other.other nextView state.other.other.parts
  ⟨{state with other:={state.other with other:=parts}},reply.value,reply.effects⟩

theorem election_PROGRAM_SIGNED_ROOTED_actual_DIRECT_QUERY_preserves_BOTH_strong_terms_PARTS_ALL_native_and_recursive_memos_and_SOME
    {Other : Type} (request : Int) (state : ElectionUEEPublicJoinedState Other) :
    let next:=(electionUnlabeledPublicSignedRootQuery request state).cache
    next.terms=state.terms ∧ next.other.terms=state.other.terms ∧ next.other.other.parts=state.other.other.parts ∧
    next.other.other.native.memo=state.other.other.native.memo ∧
    next.other.other.native.base.memo=state.other.other.native.base.memo ∧
    next.other.other.native.base.ordinary=state.other.other.native.base.ordinary ∧
    next.other.other.native.base.other.memo=state.other.other.native.base.other.memo ∧
    next.other.other.native.base.other.lower.memo=state.other.other.native.base.other.lower.memo ∧
    next.other.other.native.base.other.lower.lower.memo=state.other.other.native.base.other.lower.lower.memo ∧
    next.other.other.native.base.other.lower.lower.source.someSource=state.other.other.native.base.other.lower.lower.source.someSource ∧
    next.other.other.native.base.other.lower.lower.source.everySource.memo=state.other.other.native.base.other.lower.lower.source.everySource.memo ∧
    next.other.other.native.base.other.lower.lower.source.everySource.lower.memo=state.other.other.native.base.other.lower.lower.source.everySource.lower.memo ∧
    next.other.other.native.base.other.lower.lower.source.everySource.lower.lower.memo=state.other.other.native.base.other.lower.lower.source.everySource.lower.lower.memo ∧
    electionUnlabeledPublicRootedView next=(electionRootedSignedCacheQuery (electionUnlabeledPublicRootedView state) request).cache :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem election_PROGRAM_SIGNED_ROOTED_actual_DIRECT_QUERY_preserves_COMPLETE_actual_SHARED_runtime_models
    {Other : Type} (request : Int) (state : ElectionUEEPublicJoinedState Other) (models : ElectionUEEPublicJoinedSignedModels state) :
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicSignedRootQuery request state).cache := by
  let view:=electionCFGGlobalSourceView state.other.other
  let every:=view.source.everySource
  have parts:ElectionCFGGlobalSignedModels state.other.other:=models.2.2
  have source:ElectionSCCSourceSignedRuntimeModels view.source:=parts.1.2.1.1.1
  have updated:=election_AV_SOURCE_FIXED_SIGNED_actual_direct_ROOT_call_preserves_complete_models request every source.2
  have next:=election_PARTS_GLOBAL_SOURCE_ENTIRE_put_preserves_ALL_higher_shared_models_when_actual_source_and_ordinary_models_hold_SIGNED
    state.other.other parts
    {view with source:={view.source with everySource:=electionAVSourceFixedSignedRootCall request every}}
    parts.1.1.1.1 ⟨source.1,updated⟩ state.other.other.parts parts.2
  exact ⟨models.1,models.2.1,next⟩

theorem election_PROGRAM_SIGNED_ROOTED_actual_DIRECT_QUERY_replays_its_OWN_source_effects_to_SAME_returned_global_ROOT_dictionary
    {Other : Type} (request : Int) (state : ElectionUEEPublicJoinedState Other) :
    (electionUnlabeledPublicSignedRootQuery request state).effects.foldl electionRootedCycleCacheApplyEffect
      (electionUnlabeledPublicRootedView state)=
      electionUnlabeledPublicRootedView (electionUnlabeledPublicSignedRootQuery request state).cache :=
  election_rooted_SIGNED_ENTIRE_actual_EFFECTS_replay_to_the_SAME_returned_global_dictionary _ _

inductive ElectionUnlabeledSignedPublicRequest where
  | original (request : ElectionUnlabeledPublicRequest)
  | rooted (request : Int)

/-- Every old public/lower request runs its SAME original evaluator.
Signed rooted requests use the same source dictionary, once per request. -/
noncomputable def electionUnlabeledSignedPublicStep {Other : Type} (state : ElectionUEEPublicJoinedState Other) :
    ElectionUnlabeledSignedPublicRequest→ElectionUEEPublicJoinedState Other
  | .original request=>electionUnlabeledPublicStep state request
  | .rooted request=>(electionUnlabeledPublicSignedRootQuery request state).cache

theorem election_PROGRAM_SIGNED_ROOTED_actual_ALL_public_and_LOWER_mixed_steps_preserve_ONE_complete_SHARED_runtime
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (state : ElectionUEEPublicJoinedState Other)
    (models : ElectionUEEPublicJoinedSignedModels state) (request : ElectionUnlabeledSignedPublicRequest) :
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledSignedPublicStep state request) := by
  cases request with
  | original request=>exact election_PROGRAM_ENTIRE_actual_PUBLIC_dispatcher_SEQUENCE_and_ALL_existing_lower_requests_preserve_ONE_complete_SHARED_runtime_SIGNED env state models request
  | rooted request=>exact election_PROGRAM_SIGNED_ROOTED_actual_DIRECT_QUERY_preserves_COMPLETE_actual_SHARED_runtime_models request state models

noncomputable def electionUnlabeledSignedPublicHistory {Other : Type} (requests : List ElectionUnlabeledSignedPublicRequest) :
    ElectionUEEPublicJoinedState Other := requests.foldl electionUnlabeledSignedPublicStep electionUEEPublicJoinedCold

theorem election_PROGRAM_SIGNED_ROOTED_ENTIRE_EVERY_COLD_PUBLIC_frontend_and_ALL_LOWER_DIRECT_ROOT_mixed_HISTORY_DERIVES_COMPLETE_shared_models
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUnlabeledSignedPublicRequest) :
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledSignedPublicHistory (Other:=Other) requests) := by
  have cold:=election_UEE_ENTIRE_EVERY_actual_COLD_MIXED_UEE_scalar_PARTS_native_HISTORY_DERIVES_ALL_independent_cache_models_SIGNED env (Other:=Other) []
  have all (rest : List ElectionUnlabeledSignedPublicRequest) : ∀ (state : ElectionUEEPublicJoinedState Other),
      ElectionUEEPublicJoinedSignedModels state→ElectionUEEPublicJoinedSignedModels (rest.foldl electionUnlabeledSignedPublicStep state) := by
    induction rest with
    | nil=>intro state models;exact models
    | cons request rest ih=>
      intro state models
      exact ih _ (election_PROGRAM_SIGNED_ROOTED_actual_ALL_public_and_LOWER_mixed_steps_preserve_ONE_complete_SHARED_runtime env state models request)
  exact all requests electionUEEPublicJoinedCold cold

/-- END-TO-END the original six-family dispatcher, exact signed errors,
complete sequence prefixes and direct rooted coefficients/effects after
EVERY cold mixed history of ALL actual public and lower APIs. No desired
count, cache content, producer grammar or successful-query premise. -/
theorem election_PROGRAM_SIGNED_ROOTED_ENTIRE_ALL_SIX_original_GRAPH_counts_SIGNED_errors_SEQUENCE_prefixes_and_same_ROOTED_dictionary_AFTER_EVERY_actual_mixed_HISTORY
    (env : ElectionAVLiteralGlobalEnvironment) {Other : Type} (requests : List ElectionUnlabeledSignedPublicRequest)
    (family : ElectionUnlabeledPublicFamily) (request cutoff rootedCutoff : Int) (profile : NumericCycleProfile) :
    let state:=electionUnlabeledSignedPublicHistory (Other:=Other) requests
    (electionUnlabeledPublicBurnsideQuery request (electionUnlabeledPublicFamilyLiteral family) state).value=
      some (electionUnlabeledPublicExpectedSignedResult family request) ∧
    (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) cutoff state).value=
      some (.ok (if cutoff<1 then [] else electionUnlabeledPublicOriginalPositiveTerms family cutoff.toNat)) ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicBurnsideQuery request (electionUnlabeledPublicFamilyLiteral family) state).cache ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicSequenceQuery (electionUnlabeledPublicSequenceName family) cutoff state).cache ∧
    electionRationalCycleGet (electionUnlabeledPublicSignedRootQuery rootedCutoff state).value (unrestrictedCycleProfileWord profile)=
      (if (numericCycleProfileWeight profile:Int)≤rootedCutoff then electionOriginalRootedCycleCoefficient profile else 0) ∧
    (electionUnlabeledPublicSignedRootQuery rootedCutoff state).effects.foldl electionRootedCycleCacheApplyEffect
      (electionUnlabeledPublicRootedView state)=
      electionUnlabeledPublicRootedView (electionUnlabeledPublicSignedRootQuery rootedCutoff state).cache ∧
    ElectionUEEPublicJoinedSignedModels (electionUnlabeledPublicSignedRootQuery rootedCutoff state).cache := by
  dsimp only
  let state:=electionUnlabeledSignedPublicHistory (Other:=Other) requests
  have models:=election_PROGRAM_SIGNED_ROOTED_ENTIRE_EVERY_COLD_PUBLIC_frontend_and_ALL_LOWER_DIRECT_ROOT_mixed_HISTORY_DERIVES_COMPLETE_shared_models env (Other:=Other) requests
  have sequence:=election_PROGRAM_ENTIRE_actual_all_SIX_SEQUENCE_frontends_EVERY_INTEGER_cutoff_return_original_positive_prefix_and_preserve_SHARED_models_SIGNED env family cutoff state models
  have count:=election_PROGRAM_ENTIRE_actual_selected_BURNSIDE_EVERY_INTEGER_has_exact_original_count_or_source_EXCEPTION_SIGNED env family request state models
  rw [election_PROGRAM_ENTIRE_actual_BURNSIDE_known_LITERAL_family_IS_exact_selected_SOURCE_query]
  exact ⟨count,sequence.1,
    election_PROGRAM_ENTIRE_actual_SELECTED_all_SIX_families_EVERY_INTEGER_request_preserves_SHARED_models_SIGNED env family request state models,
    sequence.2,election_rooted_SIGNED_ENTIRE_query_EVERY_INTEGER_original_GRAPH_coefficient_or_ZERO _ models.2.2.1.2.1.1.1.2.1.1.1 rootedCutoff profile,
    election_PROGRAM_SIGNED_ROOTED_actual_DIRECT_QUERY_replays_its_OWN_source_effects_to_SAME_returned_global_ROOT_dictionary _ _,
    election_PROGRAM_SIGNED_ROOTED_actual_DIRECT_QUERY_preserves_COMPLETE_actual_SHARED_runtime_models _ _ models⟩


-- FR1238: literal ALL-integer zero-vector and phi helpers; array/mixed/dual source bindings reuse verified full-word proofs. Aggregate PROGRAM/release OPEN.

/-- Literal [Fraction(0)]*(N+1), including Python's nonpositive length. -/
def electionAVProgramSignedZeroArray (bound : Int) : RationalPolynomial :=
  List.replicate (bound+1).toNat 0

theorem election_AV_PROGRAM_signed_ZERO_exact_length_ALL_INTEGER (bound : Int) :
    (electionAVProgramSignedZeroArray bound).length=(bound+1).toNat := List.length_replicate

theorem election_AV_PROGRAM_signed_ZERO_negative_is_EMPTY (bound : Int) (negative : bound<0) :
    electionAVProgramSignedZeroArray bound=[] := by
  have empty:(bound+1).toNat=0:=Int.toNat_eq_zero.mpr (by omega)
  rw [electionAVProgramSignedZeroArray,empty]
  rfl

theorem election_AV_PROGRAM_signed_ZERO_NATURAL_is_exact_original_zero_vector (bound : Nat) :
    electionAVProgramSignedZeroArray (bound:Int)=rationalPolynomialZero bound := by
  have length:((bound:Int)+1).toNat=bound+1:=by omega
  rw [electionAVProgramSignedZeroArray,length]
  rfl

/-- Literal gcd sum over range(1,n+1); nonpositive n visits no term. -/
def electionAVProgramSignedPhi (period : Int) : Nat := electionAVBlockPhi period.toNat

theorem election_AV_PROGRAM_signed_PHI_nonpositive_is_ZERO (period : Int) (nonpositive : period≤0) :
    electionAVProgramSignedPhi period=0 := by
  rw [electionAVProgramSignedPhi,Int.toNat_eq_zero.mpr nonpositive]
  rfl

theorem election_AV_PROGRAM_signed_PHI_NATURAL_is_exact_original_complete_GCD_loop (period : Nat) :
    electionAVProgramSignedPhi (period:Int)=electionAVBlockPhi period := by
  rw [electionAVProgramSignedPhi,Int.toNat_natCast]

end ReducibleFlow.Formal

