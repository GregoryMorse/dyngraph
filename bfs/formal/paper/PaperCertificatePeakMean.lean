module
public import PaperCertificatePeakHistory

@[expose] public section

/-! D4 exact node-heap peak through the SAME source cut/correct/resume,
plus initialized actual-history ownership. Full member/map/scratch/primitive
word-space and whole-paper verification remain separate. -/
namespace DynamicLexBFS.PaperCertificatePeakMean
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram
open PaperRawHistoryModel

theorem stored_update_peak (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported state) (input : List Nat) (ins : Bool) (pivot y r : Nat)
    (position : Nat → Option Nat) (succ pred : Nat → List Nat) (fuel : Nat) :
    let final:=StoredExecutable.update state done T supported input ins pivot y r position succ pred fuel
    ∀ point,point∈PaperCertificatePeakProgram.update state done T supported input ins pivot y r position succ pred fuel →
      PaperCertificatePeakProgram.bounded point ∧ PaperCertificatePeakProgram.nodes point≤
        (CertificateFootprint.allocated state.certificate).length+
          (CertificateFootprint.allocated final.state.base.certificate).length+2 := by
  exact PaperCertificatePeakSource.update_bound state done T supported input ins pivot y r position succ pred fuel

theorem order_update_peak (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre post : List Nat) (state : OrderCore.State Nat) (supported : StoredExecutable.Supported state.machine.base)
    (succ pred : Nat → List Nat) (model : OrderCore.Model E r V (pre++pivot::post) state)
    (root : r∈V) (unique : V.Nodup) (target : y∈V) (keep : y∉pre++[pivot]) (changed : E pivot y= !ins)
    (outgoing : ∀ v w,w∈succ v ↔ Dynamic.update ins E pivot y v w=true) (rows : ∀ v,(succ v).Nodup)
    (incoming : ∀ v p,p∈pred v ↔ Dynamic.update ins E pivot y p v=true)
    (closed : Closed (Dynamic.update ins E pivot y) V) :
    ∀ point,point∈PaperCertificatePeakProgram.order state supported ins pivot y r succ pred →
      PaperCertificatePeakProgram.bounded point ∧ PaperCertificatePeakProgram.nodes point≤
        2*PaperTimeClausesModel.graphSize E V+2*PaperTimeClausesModel.graphSize (Dynamic.update ins E pivot y) V+8 := by
  exact PaperCertificatePeakBound.order_bound ins E r pivot y V pre post state supported succ pred model root unique target keep changed outgoing rows incoming closed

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
    (addedLabels : ∀ action,action∈actions → ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v)
    (inputRoom : PaperGlobalDomainModel.need (PaperInitializedDomainModel.envelope graph V records)
      V.length actions.length<2^bits) :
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
        9223372036854775808*(PaperInitialSearchFacts.volume graph V+work+1)*PaperAffineHash.samples width ∧
      ∃ schedule : Schedule r E V ⟨graph,source.state⟩ actions final cost work,
        PaperTimeClausesModel.CallTree bits r
          (fun seed => PaperRawEntryProgram.fromInitializer (first seed).value) schedule ∧
        work≤3*PaperTimeClausesModel.total schedule ∧
        PaperAffineHash.mean (fun seed => units (call seed))≤
          27670116110564327424*(PaperTimeClausesModel.graphSize E V+PaperTimeClausesModel.total schedule+1)*PaperAffineHash.samples width ∧
        PaperCertificatePeakModel.BoundaryTree schedule ∧
        (∀ point,point∈PaperCertificatePeakProgram.initial (PaperFirstHitPass.neighbors graph.outgoing)
          (PaperFirstHitPass.neighbors graph.incoming) r V →
          PaperCertificatePeakProgram.bounded point ∧ PaperCertificatePeakProgram.nodes point≤2*PaperTimeClausesModel.graphSize E V+3) := by
  have checked:=PaperTimeClausesMean.initialized_correct_mean bits E r V graph actions hg support root unique records cursors fresh old initialRows
    outRep outClosed inRep inClosed hw hb labels addedLabels inputRoom
  obtain ⟨same,final,cost,work,execution,lastData,model,invariant,actual,calls,mean,schedule,perCall,workBound,totalBound⟩:=checked
  have boundary:=PaperCertificatePeakHistory.boundaries schedule root unique support
  have initial:=PaperCertificatePeakBound.initial_bound E r V graph hg support root unique
  exact ⟨same,final,cost,work,execution,lastData,model,invariant,actual,calls,mean,schedule,perCall,workBound,totalBound,boundary,initial⟩

end DynamicLexBFS.PaperCertificatePeakMean
