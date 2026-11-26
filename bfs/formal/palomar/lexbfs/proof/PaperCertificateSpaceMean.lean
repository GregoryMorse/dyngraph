module
public import PaperCertificateSpaceHistory

@[expose] public section

/-! D4: actual resident certificate ownership, members and finite map support,
plus standard dictionary resident/migration storage. All previous initialized
correctness/time/node-peak conclusions remain. Whole update scratch space is
not discharged by a resident-state theorem. -/
namespace DynamicLexBFS.PaperCertificateSpaceMean
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram PaperRawHistoryModel

theorem stored_words (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (state : OrderCore.State Nat)
    (model : OrderCore.Model E r V order state) (root : r∈V) (unique : V.Nodup) (closed : Closed E V) :
    PaperCertificateSpaceModel.Resident E V state.machine := by
  exact PaperCertificateSpaceResident.bound E r V order state model root unique closed

theorem dictionary_words {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List PaperHashBuckets.Entry) (model : PaperLinearDictionary.Model seed state records)
    (room : state.cursor.bits+1≤width) :
    PaperCertificateSpaceModel.dictionaryWords state≤5*records.length+5 ∧
      ∀ b,2*PaperLinearCursor.capacity state.cursor≤b → state.table b=[] := by
  exact PaperCertificateSpaceDictionary.bound seed state records model room

theorem split_peak {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List PaperHashBuckets.Entry) (model : PaperLinearDictionary.Model seed state records)
    (room : state.cursor.bits+1≤width) :
    ∀ point,point∈PaperCertificateSpaceModel.splitPoints state seed → point≤16*records.length+32 := by
  exact PaperCertificateSpaceDictionary.split_bound seed state records model room

theorem merge_peak {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List PaperHashBuckets.Entry) (model : PaperLinearDictionary.Model seed state records)
    (room : state.cursor.bits+1≤width) (shrinks : 1<PaperLinearCursor.capacity state.cursor) :
    ∀ point,point∈PaperCertificateSpaceModel.mergePoints state → point≤16*records.length+32 := by
  exact PaperCertificateSpaceDictionary.merge_bound seed state records model room shrinks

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
          PaperCertificatePeakProgram.bounded point ∧ PaperCertificatePeakProgram.nodes point≤2*PaperTimeClausesModel.graphSize E V+3) ∧
        PaperCertificateSpaceModel.ResidentTree schedule := by
  have checked:=PaperCertificatePeakMean.initialized_correct_mean bits E r V graph actions hg support root unique records cursors fresh old initialRows
    outRep outClosed inRep inClosed hw hb labels addedLabels inputRoom
  obtain ⟨same,final,cost,work,execution,lastData,model,invariant,actual,calls,mean,schedule,perCall,workBound,totalBound,boundary,initial⟩:=checked
  have resident:=PaperCertificateSpaceHistory.boundaries schedule root unique support
  exact ⟨same,final,cost,work,execution,lastData,model,invariant,actual,calls,mean,schedule,perCall,workBound,totalBound,boundary,initial,resident⟩

end DynamicLexBFS.PaperCertificateSpaceMean
