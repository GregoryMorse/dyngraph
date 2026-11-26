module
public import StandaloneValidHeaderSelfcoreWarmCache
public import StandaloneValidHeaderSelfcoreMidSchedule

@[expose] public section

/-! Actual mid-level ordered callbacks thread the shared context/code caches;
mutable degree append/pop is retained. Histogram queries use the proved memo. -/
namespace ReducibleFlow.Formal

public def terminalItems : FiniteWeightedTable Nat → StandaloneValidHeaderSelfcoreMidHistory → List Nat → Nat →
    StandaloneValidHeaderSelfcoreContextState → Int × StandaloneValidHeaderSelfcoreContextState
  | [],_history,_degrees,_base,state => (0,state)
  | entry::rest,history,degrees,base,state =>
    let child := standaloneValidHeaderSelfcoreFsumMemoQuery (history++[[entry.1]]) degrees (some base) state
    let later := terminalItems rest history degrees base child.2
    (entry.2*child.1+later.1,later.2)

public def terminalRows (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat) :=
  if entryMark then (List.range (size+2)).map (fun q => (q,flatStrong*(Binomial (size+1) q : Int))) else inner

def standaloneValidHeaderSelfcoreMidMemoMItems : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
    StandaloneValidHeaderSelfcoreMidHistory → List Nat →
    (StandaloneValidHeaderSelfcoreMidHistory → List Nat → StandaloneValidHeaderSelfcoreContextState →
      Int × (List Nat × StandaloneValidHeaderSelfcoreContextState)) →
    StandaloneValidHeaderSelfcoreContextState → Int × (List Nat × StandaloneValidHeaderSelfcoreContextState)
  | [],_history,degrees,_next,state => (0,degrees,state)
  | entry::rest,history,degrees,next,state =>
    let child := next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state
    let later := standaloneValidHeaderSelfcoreMidMemoMItems rest history child.2.1.dropLast next child.2.2
    (entry.2*child.1+later.1,later.2)

def standaloneValidHeaderSelfcoreMidMemoRec (k : Nat)
    (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) : Int × (List Nat × StandaloneValidHeaderSelfcoreContextState) :=
  if terminal : j.val=k then
    let result := terminalItems (terminalRows entryMark size flatStrong inner) history degrees base state
    (result.1,degrees,result.2)
  else standaloneValidHeaderSelfcoreMidMemoMItems (middle j.val) history degrees
    (fun nextHistory nextDegrees nextState => standaloneValidHeaderSelfcoreMidMemoRec k middle entryMark size flatStrong inner base
      ⟨j.val+1,by omega⟩ nextHistory nextDegrees nextState) state
termination_by k-j.val

public theorem terminalModels (table : FiniteWeightedTable Nat) (history : StandaloneValidHeaderSelfcoreMidHistory)
    (degrees : List Nat) (base : Nat) (state : StandaloneValidHeaderSelfcoreContextState)
    (owned : StandaloneValidHeaderSelfcoreContextOwned state) (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) :
    (terminalItems table history degrees base state).1=weightedTableObservation table
      (fun q => standaloneValidHeaderSelfcoreFsumPacked base (history++[[q]]) degrees) ∧
    StandaloneValidHeaderSelfcoreContextOwned (terminalItems table history degrees base state).2 ∧
    StandaloneValidHeaderSelfcoreContextUniqueIds (terminalItems table history degrees base state).2 ∧
    StandaloneValidHeaderSelfcoreCidCacheModels (terminalItems table history degrees base state).2 := by
  induction table generalizing state with
  | nil => exact ⟨rfl,owned,unique,valid⟩
  | cons entry rest ih =>
    have child := standalone_valid_header_selfcore_actual_fsum_query_WHOLE_warm_models (history++[[entry.1]]) degrees
      (some base) state owned unique valid
    have later := ih (standaloneValidHeaderSelfcoreFsumMemoQuery (history++[[entry.1]]) degrees (some base) state).2
      child.2.1 child.2.2.1 child.2.2.2
    refine ⟨?_,later.2⟩
    change entry.2*(standaloneValidHeaderSelfcoreFsumMemoQuery (history++[[entry.1]]) degrees (some base) state).1+
      (terminalItems rest history degrees base (standaloneValidHeaderSelfcoreFsumMemoQuery (history++[[entry.1]]) degrees (some base) state).2).1=_
    rw [child.1,later.1]
    rfl

public theorem terminalObservation (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) (base : Nat) :
    weightedTableObservation (terminalRows entryMark size flatStrong inner)
      (fun q => standaloneValidHeaderSelfcoreFsumPacked base (history++[[q]]) degrees)=
      standaloneValidHeaderSelfcoreMidTerminal entryMark size flatStrong inner history degrees
        (standaloneValidHeaderSelfcoreFsumPacked base) := by
  cases entryMark <;> simp [terminalRows,standaloneValidHeaderSelfcoreMidTerminal,
    weightedTableObservation,List.map_map,Function.comp_def]

public theorem middleModels (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (next : StandaloneValidHeaderSelfcoreMidHistory → List Nat → StandaloneValidHeaderSelfcoreContextState →
      Int × (List Nat × StandaloneValidHeaderSelfcoreContextState))
    (pure : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (correct : ∀ h d s, StandaloneValidHeaderSelfcoreContextOwned s → StandaloneValidHeaderSelfcoreContextUniqueIds s →
      StandaloneValidHeaderSelfcoreCidCacheModels s →
      (next h d s).1=pure h d ∧ (next h d s).2.1=d ∧ StandaloneValidHeaderSelfcoreContextOwned (next h d s).2.2 ∧
      StandaloneValidHeaderSelfcoreContextUniqueIds (next h d s).2.2 ∧ StandaloneValidHeaderSelfcoreCidCacheModels (next h d s).2.2)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) :
    (standaloneValidHeaderSelfcoreMidMemoMItems table history degrees next state).1=
      weightedTableObservation table (fun key => pure (history++[[key.1,key.2.1]]) (degrees++[key.2.2])) ∧
    (standaloneValidHeaderSelfcoreMidMemoMItems table history degrees next state).2.1=degrees ∧
    StandaloneValidHeaderSelfcoreContextOwned (standaloneValidHeaderSelfcoreMidMemoMItems table history degrees next state).2.2 ∧
    StandaloneValidHeaderSelfcoreContextUniqueIds (standaloneValidHeaderSelfcoreMidMemoMItems table history degrees next state).2.2 ∧
    StandaloneValidHeaderSelfcoreCidCacheModels (standaloneValidHeaderSelfcoreMidMemoMItems table history degrees next state).2.2 := by
  induction table generalizing state with
  | nil => exact ⟨rfl,rfl,owned,unique,valid⟩
  | cons entry rest ih =>
    have child := correct (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state owned unique valid
    have later := ih (next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state).2.2
      child.2.2.1 child.2.2.2.1 child.2.2.2.2
    simp only [standaloneValidHeaderSelfcoreMidMemoMItems,child.2.1,List.dropLast_concat]
    refine ⟨?_,later.2⟩
    rw [child.1,later.1]
    rfl

theorem standalone_valid_header_selfcore_mid_actual_memo_WHOLE_schedule_models
    (k : Nat) (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) :
    let result := standaloneValidHeaderSelfcoreMidMemoRec k middle entryMark size flatStrong inner base j history degrees state
    result.1=standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner
      (standaloneValidHeaderSelfcoreFsumPacked base) j history degrees ∧ result.2.1=degrees ∧
      StandaloneValidHeaderSelfcoreContextOwned result.2.2 ∧ StandaloneValidHeaderSelfcoreContextUniqueIds result.2.2 ∧
      StandaloneValidHeaderSelfcoreCidCacheModels result.2.2 := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance →
      ∀ history degrees state, StandaloneValidHeaderSelfcoreContextOwned state →
      StandaloneValidHeaderSelfcoreContextUniqueIds state → StandaloneValidHeaderSelfcoreCidCacheModels state →
      let result := standaloneValidHeaderSelfcoreMidMemoRec k middle entryMark size flatStrong inner base index history degrees state
      result.1=standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner
        (standaloneValidHeaderSelfcoreFsumPacked base) index history degrees ∧ result.2.1=degrees ∧
        StandaloneValidHeaderSelfcoreContextOwned result.2.2 ∧ StandaloneValidHeaderSelfcoreContextUniqueIds result.2.2 ∧
        StandaloneValidHeaderSelfcoreCidCacheModels result.2.2 := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
      intro index measured history degrees state owned unique valid
      by_cases terminal : index.val=k
      · have counted := terminalModels (terminalRows entryMark size flatStrong inner) history degrees base state owned unique valid
        rw [standaloneValidHeaderSelfcoreMidMemoRec.eq_def,standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
        simp only [dite_eq_left terminal]
        exact ⟨counted.1.trans (terminalObservation entryMark size flatStrong inner history degrees base),True.intro,counted.2⟩
      · have bounded : index.val+1<k+1 := by omega
        have less : k-(index.val+1)<distance := by omega
        let nextIndex : Fin (k+1) := ⟨index.val+1,bounded⟩
        have child := fun h d s o u v => ih _ less nextIndex rfl h d s o u v
        rw [standaloneValidHeaderSelfcoreMidMemoRec.eq_def,standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
        simp only [dite_eq_right terminal]
        exact middleModels (middle index.val) history degrees _ _ child state owned unique valid
  exact all (k-j.val) j rfl history degrees state owned unique valid

def standaloneValidHeaderSelfcoreMidMemoSchedule (n k : Nat) (positive : 0<k)
    (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat)
    (initialDegree : Nat) (state : StandaloneValidHeaderSelfcoreContextState) :
    Int × (List Nat × StandaloneValidHeaderSelfcoreContextState) :=
  standaloneValidHeaderSelfcoreMidMemoRec k middle entryMark size flatStrong inner (n+1)
    ⟨1,by omega⟩ [] [initialDegree] state

theorem standalone_valid_header_selfcore_mid_actual_memo_start_one_base_n_plus_one
    (n k : Nat) (positive : 0<k) (middle : Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entryMark : Bool) (size : Nat) (flatStrong : Int) (inner : FiniteWeightedTable Nat) (initialDegree : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) :
    let result := standaloneValidHeaderSelfcoreMidMemoSchedule n k positive middle entryMark size flatStrong inner initialDegree state
    result.1=standaloneValidHeaderSelfcoreMidDecorationSum k middle entryMark size flatStrong inner
      (standaloneValidHeaderSelfcoreFsumPacked (n+1)) ⟨1,by omega⟩ [] [initialDegree] ∧
      result.2.1=[initialDegree] ∧ StandaloneValidHeaderSelfcoreContextOwned result.2.2 ∧
      StandaloneValidHeaderSelfcoreContextUniqueIds result.2.2 ∧ StandaloneValidHeaderSelfcoreCidCacheModels result.2.2 :=
  standalone_valid_header_selfcore_mid_actual_memo_WHOLE_schedule_models k middle entryMark size flatStrong inner
    (n+1) _ [] [initialDegree] state owned unique valid

end ReducibleFlow.Formal

