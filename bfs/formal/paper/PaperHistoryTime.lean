module
public import PaperHistoryAccounting
public import PaperPrimitiveTime
public import PaperCacheJoinMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 / LEX:thm:complexity, complexity:probability, extra:registration,
lem:noop and extra:mixed_sequences. Interpret the SAME accepted mathematical
execution under an explicit operation-level dictionary law. Counts, next
states, invariants and terminating runs are derived, not contracts. This is
an unconditioned finite-uniform mean, not a conditional latency guarantee. -/
namespace DynamicLexBFS.PaperHistoryTime
open History Completion PaperVerifierMeter PaperAffineHash PaperPrimitiveTime
open PaperGrowingStored PaperGraphSupport

theorem step_correct_mean {width : Nat} (price : Price width) (C : Nat)
    (positive : 1≤C) (law : Law price C) (offset : Nat)
    (action : Action Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (state : State Nat) (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) :
    let out := step action E r V order state hm hr hn hs
    (∃ selected,Model (nextGraph E action) r (nextUniverse V action) selected out.value ∧
      r∈nextUniverse V action ∧ (nextUniverse V action).Nodup ∧ Support (nextGraph E action) (nextUniverse V action)) ∧
    mean (fun seed => charge price offset out.words out.requests seed)≤
      C*4611686018427387904*stepBudget action E V order state*samples width := by
  have counted := step_correct_bound action E r V order state hm hr hn hs
  refine ⟨counted.1,?_⟩
  have priced := charge_mean price C positive law offset
    (step action E r V order state hm hr hn hs).words (step action E r V order state hm hr hn hs).requests
  exact Nat.le_trans priced (by
    have scaled := Nat.mul_le_mul_right (samples width) (Nat.mul_le_mul_left C counted.2)
    simpa only [units,Nat.mul_assoc] using scaled)

theorem inert_arc_mean {width : Nat} (price : Price width) (C : Nat)
    (positive : 1≤C) (law : Law price C) (offset : Nat)
    (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (state : State Nat) (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (idle : (PaperFrontend.probe ins (E x y)
      (PaperEndpointRegistration.prepare ins state.bfs x y).1.base.base.base.core.globalOrder.position x y).idle=true) :
    let out := arc ins E r x y V order state hm hr hn hs
    mean (fun seed => charge price offset out.words out.requests seed)≤
      C*4611686018427387904*samples width := by
  have counted := (arc_correct_bound ins E r x y V order state hm hr hn hs).2
  have budget : arcBudget ins E x y V order state=2 := by
    simp only [arcBudget,PaperAllEntry.arcBudget,PaperEntryProgram.budget,idle,ite_true]
  rw [budget] at counted
  have priced := charge_mean price C positive law offset
    (arc ins E r x y V order state hm hr hn hs).words (arc ins E r x y V order state hm hr hn hs).requests
  have count : units (arc ins E r x y V order state hm hr hn hs)≤4611686018427387904 := by omega
  exact Nat.le_trans priced (by
    have scaled := Nat.mul_le_mul_right (samples width) (Nat.mul_le_mul_left C count)
    simpa only [units,Nat.mul_assoc] using scaled)

theorem run_mean {width : Nat} (price : Price width) (C : Nat)
    (positive : 1≤C) (law : Law price C) (offset : Nat)
    (r : Nat) (E : Nat → Nat → Bool) (V : List Nat) (state : State Nat)
    (actions : List (Action Nat)) (final : State Nat) (cost work : Nat)
    (execution : PaperStoredHistory.Run r E V state actions final cost work) :
    ∃ words requests,PaperHistoryAccounting.Trace r E V state actions final words requests work ∧
      words+requests=cost ∧
      (∃ selected,Model (PaperStoredHistory.finalGraph E actions) r
        (PaperStoredHistory.finalUniverse V actions) selected final) ∧
      mean (fun seed => charge price offset words requests seed)≤
        C*4611686018427387904*work*samples width := by
  obtain ⟨words,requests,traced,equal⟩ := PaperHistoryAccounting.from_run r E V state actions final cost work execution
  have counted := PaperStoredHistory.run_sound_cost r E V state actions final cost work execution
  refine ⟨words,requests,traced,equal,counted.1,?_⟩
  have priced := charge_mean price C positive law offset words requests
  rw [equal] at priced
  exact Nat.le_trans priced (by
    have scaled := Nat.mul_le_mul_right (samples width) (Nat.mul_le_mul_left C counted.2)
    simpa only [Nat.mul_assoc] using scaled)

theorem registration_block {width : Nat} (price : Price width) (C : Nat)
    (positive : 1≤C) (law : Law price C) (offset : Nat)
    (r : Nat) (E : Nat → Nat → Bool) (V order : List Nat) (state : State Nat)
    (hm : Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) (vertices : List Nat) :
    ∃ final words requests,PaperHistoryAccounting.Trace r E V state (vertices.map Action.register) final
        words requests vertices.length ∧
      (∃ selected,Model E r (PaperStoredHistory.finalUniverse V (vertices.map Action.register)) selected final) ∧
      mean (fun seed => charge price offset words requests seed)≤
        C*4611686018427387904*vertices.length*samples width := by
  obtain ⟨final,cost,work,execution⟩ := PaperStoredHistory.run_exists r E V order state hm hr hn hs (vertices.map Action.register)
  obtain ⟨words,requests,traced,equal,model,bound⟩ :=
    run_mean price C positive law offset r E V state (vertices.map Action.register) final cost work execution
  have workEq := PaperHistoryAccounting.registration_work r E V state vertices final words requests work traced
  have graphEq := PaperHistoryAccounting.registration_graph E vertices
  rw [workEq] at traced bound
  rw [graphEq] at model
  exact ⟨final,words,requests,traced,model,bound⟩

theorem initialized_mean {width : Nat} (price : Price width) (C : Nat)
    (positive : 1≤C) (law : Law price C) (offset : Nat)
    (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool) (r : Nat) (V : List Nat)
    (hg : PaperGraphIndex.Model E graph) (hs : Support E V) (hr : r∈V) (hn : V.Nodup) (actions : List (Action Nat)) :
    let init := PaperStoredHistory.«initialize» graph r V
    ∃ final words requests work,PaperHistoryAccounting.Trace r E V init.value.2 actions final words requests work ∧
      (∃ selected,Model (PaperStoredHistory.finalGraph E actions) r
        (PaperStoredHistory.finalUniverse V actions) selected final) ∧
      mean (fun seed => charge price offset (init.words+words) (init.requests+requests) seed)≤
        C*18446744073709551616*
          (PaperLexCore.initialWork (PaperFirstHitPass.neighbors graph.outgoing)
            (PaperFirstHitPass.neighbors graph.incoming) V+work+1)*samples width := by
  let init := PaperStoredHistory.«initialize» graph r V
  obtain ⟨final,cost,work,execution,model,counted⟩ := PaperStoredHistory.initialized_run graph E r V hg hs hr hn actions
  obtain ⟨words,requests,traced,equal⟩ := PaperHistoryAccounting.from_run r E V init.value.2 actions final cost work execution
  refine ⟨final,words,requests,work,traced,model,?_⟩
  have priced := charge_mean price C positive law offset (init.words+words) (init.requests+requests)
  have totalCount : init.words+words+(init.requests+requests)=units init+cost := by rw [←equal];simp only [units];omega
  rw [totalCount] at priced
  exact Nat.le_trans priced (by
    have scaled := Nat.mul_le_mul_right (samples width) (Nat.mul_le_mul_left C counted)
    simpa only [Nat.mul_assoc] using scaled)

end DynamicLexBFS.PaperHistoryTime
