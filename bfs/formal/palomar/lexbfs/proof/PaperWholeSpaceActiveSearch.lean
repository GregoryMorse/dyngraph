module
public import PaperWholeSpaceBoundaryEntry
public import PaperWholeSpaceReplayEnding
public import PaperWholeSpaceResumeFrame

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-! LEX:thm:correct, LEX:thm:complexity and S04.space. In the active
branch, the search continues on the actual banks and registers returned
by correction. Graph edits and subsequent order maintenance are separate
steps of the caller. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion CertificateHeap PaperBankProgram PaperVerifierMeter
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish

private theorem correction_room (entries search correction limit : Nat)
    (h : entries+65536*(search+correction)<limit) : entries+8192*correction<limit := by omega

private theorem done_room (entries search correction limit : Nat)
    (positive : 1≤correction) (h : entries+65536*(search+correction)<limit) : entries+32<limit := by omega

private theorem continuation_room (before after search correction limit : Nat)
    (growth : after≤before+4096*correction) (h : before+65536*(search+correction)<limit) :
    after+1152*search<limit := by omega

theorem active_search_with_agreement {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      PaperHeapFrame.Before T state.certificate.heap next.state.base.certificate.heap ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      (outRecords .certificate).length+9*(remaining V kept).length+5<2^(width-2) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (outRecords .certificate) ∧
      (∀ (reference : LeafMachine.State Nat) (supported : StoredExecutable.Supported reference.base),
        PaperWholeSpaceStoredFinish.Common ⟨state,reference.visited,done⟩ reference →
        let oldRun := StoredExecutable.update reference.base reference.done T supported input ins pivot y r position
          (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) V.length
        next.suffix=oldRun.suffix ∧ PaperWholeSpaceStoredFinish.Common next.state oldRun.state) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' (PaperCacheWalk.last shape') := by
  let T := pre.length+1
  let kept := pre++[pivot]
  let E' := Dynamic.update ins E pivot y
  let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
  let ce := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  let se := PaperStoredSearchMean.envelope graph V kept
  have cePos : 1≤ce := by dsimp only [ce];omega
  change T+1+se<2^bits at ht
  change state.certificate.next+2*se+6<2^bits at hnext
  change PaperMemberWordModel.Cell bits (state.nextSlot+input.length+se+4) at hslot
  have capacity : Room width records (65536*(se+ce)) := room
  let banks := fun seed => (⟨old seed .certificate,old seed .done⟩ : PaperLeafFringeMean.Banks)
  have oldModels : ∀ seed,PaperLeafFringeMean.Models seed (records .certificate) (records .done)
      (cursors .certificate) (cursors .done) (banks seed) := by
    intro seed
    exact ⟨(hold seed .certificate).1,(hold seed .certificate).2,(hold seed .done).1,(hold seed .done).2⟩
  have certRoom := correction_room (records .certificate).length se ce (2^(width-2)) (capacity .certificate)
  have doneRoom := done_room (records .done).length se ce (2^(width-2)) cePos (capacity .done)
  obtain ⟨cr,dr,cc,dc,cs,sh,live,out,actual,modeled,historyEq,equiv,rows,_,nodes,slots,growth,shrinks,correctedScratch,correctionFrame,mean,correctionDomain,cutAgrees⟩ :=
    correct_with_agreement bits ins E r pivot y V pre suffix input state done cells order shape hm hd hr hn hy hkeep ha ho he hi
      (records .certificate) (records .done) (cursors .certificate) (cursors .done) banks oldModels
      hrep hc hdone doneClosed hmem heads owned legal canonical only hw size (by omega) hpivot hx hinput (by omega)
      (PaperMachineWordLoop.cell_mono bits _ _ (by omega) hslot) certRoom doneRoom
  let start := StoredUpdate.start out position T
  let readyRecords := PaperStoredResumeMean.install records cr dr
  let readyCursors := PaperStoredResumeMean.install cursors cc dc
  obtain ⟨ready,logical,rep,registered,inventory,onlyDone⟩ :=
    corrected_entry bits ins E r pivot y V pre suffix position history hr hn ho hp out cs live sh cr dr modeled
      historyEq equiv rows records graph hout hin
  have enough : (remaining V kept).length≤V.length := by
    exact List.length_filter_le _ _
  have nr : start.base.certificate.next+2*se+4<2^bits := by
    change out.state.certificate.next+2*se+4<2^bits
    omega
  have sr : PaperMemberWordModel.Cell bits (start.base.nextSlot+se+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by change out.state.nextSlot+se+1≤_;omega) hslot
  have rr : Room width readyRecords (1152*se) := by
    intro bank
    cases bank with
    | certificate =>
      exact continuation_room (records .certificate).length cr.length se ce _ growth (capacity .certificate)
    | done =>
      exact continuation_room (records .done).length dr.length se ce _
        (Nat.le_trans shrinks (Nat.le_add_right _ _)) (capacity .done)
    | outgoing =>
      exact continuation_room (records .outgoing).length (records .outgoing).length se ce _
        (Nat.le_add_right _ _) (capacity .outgoing)
    | incoming =>
      exact continuation_room (records .incoming).length (records .incoming).length se ce _
        (Nat.le_add_right _ _) (capacity .incoming)
  have returns : ∀ seed,
      let corrected := correct bits T state.certificate.next state.nextSlot input ins pivot y seed (banks seed)
      let stores := PaperStoredResumeMean.install (old seed) corrected.value.banks.certificate corrected.value.banks.done
      Models seed stores readyRecords readyCursors ∧
        corrected.value.nextNode=start.base.certificate.next ∧ corrected.value.nextSlot=start.base.nextSlot := by
    intro seed
    have h := actual seed
    exact ⟨PaperStoredResumeMean.install_models seed (old seed) records cursors (hold seed) _ cr dr cc dc h.1,h.2⟩
  let next := source (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r
    V.length (T+1) start
  let p := finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    V.length (T+1) start.base.certificate.next start.base.nextSlot
  let view := meaning p readyRecords readyCursors
  have checked := resume_from_returns_with_domains bits T state.certificate.next state.nextSlot r pivot y V.length ins input E'
    V kept live history start graph readyRecords readyCursors old (17592186044416*ce)
    ready logical hg closed enough rep registered inventory onlyDone outClosed inClosed hw size labels ht nr sr rr returns mean
  have readyScratch : PaperWholeSpaceScratch.Empty bits (readyRecords .certificate) := by
    change PaperWholeSpaceScratch.Empty bits cr
    exact correctedScratch
  obtain ⟨valid,terminal,covers,model,repOut,inventoryOut,doneCount,actual,meanOut,tailScratch,returnedGrowth,returnedSlots,returnedSuffix,returnedOnly,doneGrowth,outGrowth,rows,searchDomain⟩ := checked
  have distinct : pivot∉pre := by
    intro occurs
    exact (List.nodup_append.mp ho.2.1).2.2 pivot occurs pivot List.mem_cons_self rfl
  have validOld : Execution.Valid E r [] 1 (kept++suffix) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using ho.2.2.2
  have oldPrefix := ((Completion.valid_append E r [] kept suffix 1 (Size.initial r V)).mp validOld).1
  have prefixValid : Execution.Valid E' r [] 1 kept (Size.initial r V) :=
    Execution.valid_through_tail ins E r pivot y pre [] 1 (Size.initial r V) distinct (by simp) oldPrefix
  have prefixReplay : Equiv history (History.run E' 1 kept (Size.initial r V)) := by
    change Equiv (Dynamic.amend ins pivot y (pre.length+1)
      (History.cut (pre.length+1) (interpret cells shape)))
      (History.run (Dynamic.update ins E pivot y) 1 (pre++[pivot]) (Size.initial r V))
    rw [←historyEq]
    exact equiv
  have time : 1+kept.length=T+1 := by simp only [kept,T,List.length_append,List.length_singleton]; omega
  have suffixValid : Execution.Valid E' r kept (1+kept.length) next.suffix history := by rw [time]; exact valid
  have suffixModel : LeafMachine.Model next.state (kept++next.suffix)
      (History.run E' (1+kept.length) next.suffix history) := by rw [time]; exact model
  obtain ⟨rooted,replay,ending⟩ := replay_ending E' r V kept next.suffix history next.state hr hn closed
    (by simp [kept]) prefixValid prefixReplay suffixValid covers suffixModel
  rw [time] at replay ending
  have inputs := PaperGraphRead.row_inputs graph E' hg
  have suffixFrame := source_before T E' (PaperFirstHitPass.neighbors graph.outgoing)
    (PaperFirstHitPass.neighbors graph.incoming) r V.length (T+1) start kept history inputs.1 inputs.2.1 logical
  have wholeFrame : PaperHeapFrame.Before T state.certificate.heap next.state.base.certificate.heap :=
    PaperHeapFrame.before_trans T _ _ _ correctionFrame suffixFrame
  have tailSlots : next.state.base.nextSlot+1≤state.nextSlot+input.length+se+3 := by
    change next.state.base.nextSlot≤out.state.nextSlot+se at returnedSlots
    omega
  have tailRoom := cache_reply_room width bits state.nextSlot input.length (records .certificate).length
    cr.length (view.records .certificate).length ce se next.suffix.length hslot (capacity .certificate)
    cePos growth returnedGrowth returnedSuffix
  have endSlot := PaperMachineWordLoop.cell_mono bits _ _ tailSlots tailRoom.1
  have remainingFits : (remaining V kept).length≤se := by
    dsimp only [se,PaperStoredSearchMean.envelope]
    omega
  have residueRoom : (view.records .certificate).length+9*(remaining V kept).length+5<2^(width-2) := by
    have mid : cr.length≤(records .certificate).length+4096*ce := growth
    have tail : (view.records .certificate).length≤cr.length+1152*se := returnedGrowth
    have started : (records .certificate).length+65536*(se+ce)<2^(width-2) := capacity .certificate
    omega
  have enoughDone : (view.records .done).length+1<2^(width-2) := by
    have tail : (view.records .done).length≤dr.length+1152*se := doneGrowth
    have started : (records .done).length+65536*(se+ce)<2^(width-2) := capacity .done
    omega
  have enoughOutgoing : (view.records .outgoing).length+2<2^(width-2) := by
    have tail : (view.records .outgoing).length≤(records .outgoing).length+1152*se := outGrowth
    have started : (records .outgoing).length+65536*(se+ce)<2^(width-2) := capacity .outgoing
    omega
  have certificateFrame : PaperWholeSpaceEntry.CertificateFrame bits
      (records .certificate) (view.records .certificate) :=
    PaperIndexedWordFrame.keeps_trans _ (records .certificate) (readyRecords .certificate)
      (view.records .certificate) correctionDomain searchDomain
  have searchAgrees (reference : LeafMachine.State Nat) (supported : StoredExecutable.Supported reference.base)
      (related : PaperWholeSpaceStoredFinish.Common ⟨state,reference.visited,done⟩ reference) :
      let oldRun := StoredExecutable.update reference.base reference.done T supported input ins pivot y r position
        (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) V.length
      next.suffix=oldRun.suffix ∧ PaperWholeSpaceStoredFinish.Common next.state oldRun.state := by
    let referenceStart := StoredUpdate.start (StoredExecutable.correct reference.base reference.done T supported
      input ins pivot y) position T
    have repaired : PaperWholeSpaceStoredFinish.Common start referenceStart :=
      cutAgrees reference position supported related
    have coordinated := PaperWholeSpaceStoredFinish.source_agrees E'
      (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming)
      r V.length (T+1) start referenceStart repaired inputs.1 inputs.2.1
    exact ⟨coordinated.1,coordinated.2.1⟩
  exact ⟨next,view.records,view.cursors,valid,terminal,covers,model,repOut,inventoryOut,doneCount,
    actual,meanOut,tailScratch readyScratch,rooted,replay,wholeFrame,endSlot,tailRoom.2,residueRoom,
    returnedOnly,enoughDone,enoughOutgoing,⟨rows.1,rows.2⟩,certificateFrame,searchAgrees,ending⟩

theorem active_search_with_certificate_frame {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      PaperHeapFrame.Before T state.certificate.heap next.state.base.certificate.heap ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      (outRecords .certificate).length+9*(remaining V kept).length+5<2^(width-2) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (outRecords .certificate) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' (PaperCacheWalk.last shape') := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,endSlot,cacheRoom,residueRoom,returnedOnly,doneRoom,otherRoom,rows,certificateFrame,_,ending⟩ :=
    active_search_with_agreement (width:=width) bits ins E r pivot y V pre suffix input state done cells order
      shape position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,endSlot,cacheRoom,residueRoom,returnedOnly,doneRoom,otherRoom,rows,certificateFrame,ending⟩

theorem active_search_with_entry_support {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      PaperHeapFrame.Before T state.certificate.heap next.state.base.certificate.heap ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      (outRecords .certificate).length+9*(remaining V kept).length+5<2^(width-2) ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (outRecords .done) ∧
      (outRecords .done).length+1<2^(width-2) ∧
      (outRecords .outgoing).length+2<2^(width-2) ∧
      PaperWholeSpaceRowFrame.Agree outRecords records ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' (PaperCacheWalk.last shape') := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,endSlot,cacheRoom,residueRoom,returnedOnly,doneRoom,otherRoom,rows,_,ending⟩ :=
    active_search_with_certificate_frame (width:=width) bits ins E r pivot y V pre suffix input state done cells order
      shape position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,endSlot,cacheRoom,residueRoom,returnedOnly,doneRoom,otherRoom,rows,ending⟩

theorem active_search_with_residue_room {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      PaperHeapFrame.Before T state.certificate.heap next.state.base.certificate.heap ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      (outRecords .certificate).length+9*(remaining V kept).length+5<2^(width-2) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' (PaperCacheWalk.last shape') := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,endSlot,cacheRoom,residueRoom,_,_,_,_,ending⟩ :=
    active_search_with_entry_support (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,endSlot,cacheRoom,residueRoom,ending⟩

theorem active_search_with_cache_room {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      PaperHeapFrame.Before T state.certificate.heap next.state.base.certificate.heap ∧
      PaperMemberWordModel.Cell bits (next.state.base.nextSlot+1) ∧
      (outRecords .certificate).length+7*(next.suffix.length+2)+16<2^(width-2) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' (PaperCacheWalk.last shape') := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,endSlot,cacheRoom,_,ending⟩ :=
    active_search_with_residue_room (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,endSlot,cacheRoom,ending⟩

theorem active_search_with_heap_frame {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      PaperHeapFrame.Before T state.certificate.heap next.state.base.certificate.heap ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' (PaperCacheWalk.last shape') := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,_,_,ending⟩ :=
    active_search_with_cache_room (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,
    rooted,replay,frame,ending⟩

theorem active_search_with_ending {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) ∧
      RootedOrder E' r V (kept++next.suffix) ∧
      Equiv (History.run E' (T+1) next.suffix history)
        (History.run E' 1 (kept++next.suffix) (Size.initial r V)) ∧
      ∃ cells' live' shape', CertificateMachine.Model next.state.base cells' live' shape' ∧
        Equiv (interpret cells' shape') (History.run E' (T+1) next.suffix history) ∧
        CertificateLeafMap.Rep next.state.done shape' ∧
        PaperCacheWalk.Ending shape' (PaperCacheWalk.last shape') := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,rooted,replay,_,ending⟩ :=
    active_search_with_heap_frame (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,rooted,replay,ending⟩

theorem active_search_with_scratch {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width ∧
      PaperWholeSpaceScratch.Empty bits (outRecords .certificate) := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch,_,_,_⟩ :=
    active_search_with_ending (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,scratch⟩

theorem active_search {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (position : PositionStore.Store Nat)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (ho : RootedOrder E r V (pre++pivot::suffix))
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (hp : PrefixVisited.Positions position (pre++pivot::suffix))
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) state) (hc : PaperMachineWord.Closed bits state)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::order) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) done) (doneClosed : PaperFringeMean.Closed bits done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : state.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    let T := pre.length+1
    let kept := pre++[pivot]
    let E' := Dynamic.update ins E pivot y
    let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
    let correctionEnvelope := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    let searchEnvelope := PaperStoredSearchMean.envelope graph V kept
    let run := fun seed => resume bits T state.certificate.next state.nextSlot r pivot y V.length ins input
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) seed (old seed)
    ∃ (next : SourceResult) (outRecords : Records) (outCursors : Cursors),
      Execution.Valid E' r kept (T+1) next.suffix history ∧
      Terminal E' r (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∀ v,Reachable E' r v ↔ v∈kept++next.suffix) ∧
      LeafMachine.Model next.state (kept++next.suffix) (History.run E' (T+1) next.suffix history) ∧
      (∃ live,StoredRep bits outRecords next.state graph live) ∧
      CertificateInventory bits V outRecords next.state ∧ (outRecords .done).length≤V.length ∧
      (∀ seed,Models seed (run seed).value.2 outRecords outCursors ∧
        (run seed).value.1=(next.suffix,next.state.base.certificate.next,next.state.base.nextSlot)) ∧
      PaperAffineHash.mean (fun seed => units (run seed))≤
        (17592186044416*correctionEnvelope+4294967296*searchEnvelope+128)*PaperAffineHash.samples width := by
  obtain ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean,_⟩ :=
    active_search_with_scratch (width:=width) bits ins E r pivot y V pre suffix input state done cells order shape
      position hm hd hr hn hy hkeep ha ho he hi hp graph hg closed records cursors old hold hrep hc hmem heads
      owned legal canonical only hdone doneClosed hout hin outClosed inClosed hw size hpivot labels hx hinput ht
      hnext hslot room
  exact ⟨next,outRecords,outCursors,valid,terminal,covers,model,rep,inventory,done,actual,mean⟩

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
