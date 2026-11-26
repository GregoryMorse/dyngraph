module
public import PaperRawHistoryTrace

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 deliverable 3: actual initialized finite histories and every call's
unconditioned retained-seed mean. Safe is explicit finite-word legality,
not a future invariant or operation-cost contract. D4 remains required. -/
namespace DynamicLexBFS.PaperRawHistoryMean
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram
open PaperRawHistoryModel

attribute [local irreducible] PaperRawEntryProgram.step PaperRawHistoryProgram.run PaperInitializerMean.execute

theorem run_correct_mean {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool)
    (V order : List Nat) (source : State Nat) (actions : List (Action Nat))
    (hm : Model E r V order source) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (data : Witness) (foot : Footprint) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (represented : ∀ seed,Represented bits seed data (old seed) source bounds)
    (invariant : Invariant bits V source data bounds) (below : Below data foot)
    (safe : Safe width bits foot r E V source actions) :
    ∃ final cost work, ∃ execution : PaperStoredHistory.Run r E V source actions final cost work, ∃ lastData : Witness,
      (∃ selected,Model (PaperStoredHistory.finalGraph E actions) r (PaperStoredHistory.finalUniverse V actions) selected final) ∧
      Invariant bits (PaperStoredHistory.finalUniverse V actions) final lastData bounds ∧
      (∀ seed,Represented bits seed lastData (PaperRawHistoryProgram.run bits r seed actions (old seed)).value final bounds) ∧
      Calls bits r bounds old execution ∧
      PaperAffineHash.mean (fun seed => units (PaperRawHistoryProgram.run bits r seed actions (old seed)))≤
        4611686018427387904*(work+1)*PaperAffineHash.samples width := by
  obtain ⟨final,cost,work,execution⟩ := PaperStoredHistory.run_exists r E V order source hm hr hn hs actions
  obtain ⟨schedule,_⟩ := PaperRawHistorySchedule.of_run r E V source actions final cost work execution
  have legal : Fits width bits foot schedule := by
    have h:=safe actions.length
    have allActions : actions.take actions.length=actions := _root_.List.take_length
    rw [allActions] at h
    exact h final cost work schedule
  obtain ⟨lastData,post,actual,calls,mean⟩ := PaperRawHistoryTrace.correct_mean bits r E V source actions final cost work schedule
    data foot bounds old represented invariant below legal
  exact ⟨final,cost,work,execution,lastData,(PaperStoredHistory.run_sound_cost r E V source actions final cost work execution).1,
    post,actual,⟨schedule,calls⟩,mean⟩

theorem initialized_correct_mean {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V : List Nat) (graph : PaperGraphIndex.State Nat) (actions : List (Action Nat))
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r∈V) (unique : V.Nodup)
    (records : Records) (cursors : Cursors) (fresh : PaperHashChain.Table)
    (old : PaperAffineHash.Seed width → Stores)
    (initialRows : ∀ seed bank,bank=.outgoing ∨ bank=.incoming →
      PaperLinearDictionary.Model seed (old seed bank) (records bank) ∧ (old seed bank).cursor=cursors bank)
    (outRep : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (inRep : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (hb : 3≤bits)
    (labels : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (64*PaperInitialSearchFacts.volume graph V+256))
    (dictionaryRoom : Room width (PaperInitialSearchSeed.records records) (1048576*PaperInitialSearchFacts.volume graph V))
    (safe : Safe width bits (initialFootprint graph V records) r E V
      ⟨graph,(PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
        (PaperFirstHitPass.neighbors graph.incoming) r V).state⟩ actions) :
    let source := PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V
    let first := fun seed => PaperInitializerMean.execute bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
    let call := fun seed => PaperRawHistoryProgram.initialized bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed) actions
    (⟨graph,source.state⟩ : State Nat)=(PaperStoredHistory.«initialize» graph r V).value.2 ∧
    ∃ final cost work, ∃ execution : PaperStoredHistory.Run r E V ⟨graph,source.state⟩ actions final cost work, ∃ lastData : Witness,
      (∃ selected,Model (PaperStoredHistory.finalGraph E actions) r (PaperStoredHistory.finalUniverse V actions) selected final) ∧
      Invariant bits (PaperStoredHistory.finalUniverse V actions) final lastData (fun _ => none) ∧
      (∀ seed,Represented bits seed lastData (call seed).value final (fun _ => none)) ∧
      Calls bits r (fun _ => none) (fun seed => PaperRawEntryProgram.fromInitializer (first seed).value) execution ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        9223372036854775808*(PaperInitialSearchFacts.volume graph V+work+1)*PaperAffineHash.samples width := by
  let source := PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
    (PaperFirstHitPass.neighbors graph.incoming) r V
  let first := fun seed => PaperInitializerMean.execute bits r V (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) fresh seed (old seed)
  let start := fun seed => PaperRawEntryProgram.fromInitializer (first seed).value
  have built := PaperInitializerMean.correct_mean bits E r V graph hg support root unique records cursors fresh old initialRows
    outRep outClosed inRep inClosed hw hb labels wordRoom dictionaryRoom
  obtain ⟨tr,tc,pr,pc,br,bc,model,machine,memo,position,tree,children,roots,scalar,positions,banks,actual,mean⟩ := built
  let data : Witness := ⟨tr,tc,pr,pc,br,bc⟩
  have invariant : Invariant bits V ⟨graph,source.state⟩ data (fun _ => none) :=
    ⟨machine,memo,position,tree,outClosed,inClosed,labels⟩
  have represented : ∀ seed,Represented bits seed data (start seed) ⟨graph,source.state⟩ (fun _ => none) := by
    intro seed
    have h:=actual seed
    exact ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩
  have below : Below data (initialFootprint graph V records) := ⟨banks,children,roots,scalar,positions⟩
  obtain ⟨final,cost,work,execution,lastData,finalModel,post,returned,calls,historyMean⟩ :=
    run_correct_mean bits r E V source.suffix ⟨graph,source.state⟩ actions ⟨hg,model⟩ root unique support data
      (initialFootprint graph V records) (fun _ => none) start represented invariant below safe
  refine ⟨?_,final,cost,work,execution,lastData,finalModel,post,returned,calls,?_⟩
  · have same := (PaperInitialization.create_refines (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V).1
    change (⟨graph,source.state⟩ : State Nat)=⟨graph,(PaperInitialization.create _ _ r V).value.2⟩
    rw [same]
  · let rest := fun seed => PaperRawHistoryProgram.run bits r seed actions (start seed)
    have total : (fun seed => units (PaperRawHistoryProgram.initialized bits r V (PaperRowWordModel.native graph.outgoing)
        (PaperRowWordModel.native graph.incoming) fresh seed (old seed) actions))=
        (fun seed => units (first seed)+units (rest seed)+128) := by
      funext seed;exact Nat.add_zero _
    rw [total,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have firstMean : PaperAffineHash.mean (fun seed => units (first seed))≤
        281474976710656*PaperInitialSearchFacts.volume graph V*PaperAffineHash.samples width := mean
    have restMean : PaperAffineHash.mean (fun seed => units (rest seed))≤
        4611686018427387904*(work+1)*PaperAffineHash.samples width := historyMean
    have positive := PaperInitialSearchFacts.positive graph V
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add firstMean restMean) (Nat.le_refl _))
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end DynamicLexBFS.PaperRawHistoryMean
