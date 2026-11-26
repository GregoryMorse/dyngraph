module
public import PaperWholeSpacePositionedPoints
public import PaperWholeSpaceCorrectionPeak
public import PaperWholeSpaceCorrectionVolume
public import PaperWholeSpaceActualResumePeak

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

/-! LEX:complexity:certificate_space. Correction releases its temporary
keys and hands the returned certificate and done stores to the suffix
search. Use the corrected prefix invariant to bound the next phase's
occupied banks. Registration and the head provide the input models. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundaryProgram
open History Completion CertificateHeap PaperBankProgram PaperVerifierMeter
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish
open PaperWholeSpaceGraphInventory (OnlyRows)
open PaperWholeSpaceCorrectionPoints (Within within_append correction_banks_peak correction_volume correction_cap_at_edit_size)
open PaperWholeSpaceCacheMaintenance (certificateBanks model_certificate_banks)
open PaperTimeClausesModel (graphSize)

private theorem cut_room (size replay correct limit : Nat)
    (fits : size+65536*(replay+correct)<limit) : size+8192*correct<limit := by omega

private theorem done_cut_room (size replay correct limit : Nat) (positive : 1≤correct)
    (fits : size+65536*(replay+correct)<limit) : size+32<limit := by omega

private theorem suffix_room (old new replay correct limit : Nat)
    (growth : new≤old+4096*correct) (fits : old+65536*(replay+correct)<limit) :
    new+1152*replay<limit := by omega

theorem resume_bank_peak {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre suffix input : List Nat) (source : OrderCore.State Nat)
    (core : OrderCore.Model E r V (pre++pivot::suffix) source)
    (cells : Nat → List Nat) (live : List Nat) (shape : Shape Nat)
    (hm : CertificateMachine.Model source.machine.base cells live shape)
    (hd : CertificateLeafMap.Rep source.machine.done shape)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y = !ins)
    (he : Equiv (interpret cells shape) (History.run E 1 (pre++pivot::suffix) (Size.initial r V)))
    (hi : input=suffix++(fringe (interpret cells shape)).flatten)
    (graph : PaperGraphIndex.State Nat) (hg : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (oldSupport : PaperGraphSupport.Support E V) (support : PaperGraphSupport.Support (Dynamic.update ins E pivot y) V)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed,Models seed (old seed) records cursors)
    (hrep : PaperMachineWord.Rep bits (records .certificate) source.machine.base)
    (hc : PaperMachineWord.Closed bits source.machine.base)
    (hmem : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (heads : PaperWholeSpaceGroupingTrace.NoHeads bits (records .certificate))
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0::live) (records .certificate))
    (legal : PaperWholeSpaceFieldSupport.NoUnused bits (records .certificate))
    (canonical : PaperWholeSpaceMemberInventory.Canonical bits V (records .certificate))
    (certKeys : PaperWholeSpaceEntry.OnlyCertificate bits (records .certificate))
    (only : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (hdone : PaperPositionWordModel.Rep bits (records .done) source.machine.done)
    (doneClosed : PaperFringeMean.Closed bits source.machine.done)
    (hout : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hin : PaperRowWordModel.Rep bits (records .incoming) graph.incoming)
    (outKeys : OnlyRows bits V (records .outgoing)) (inKeys : OnlyRows bits V (records .incoming))
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing) (inClosed : PaperRowWordModel.Closed bits graph.incoming)
    (occupiedCert : (records .certificate).length≤27*graphSize E V+38)
    (occupiedDone : (records .done).length≤27*graphSize E V+38)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hpivot : pivot<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hx : ∀ v,v∈input → PaperMemberWordModel.Vertex bits v) (hinput : input.length<2^bits)
    (ht : pre.length+2+PaperStoredSearchMean.envelope graph V (pre++[pivot])<2^bits)
    (hnext : source.machine.base.certificate.next+2*PaperStoredSearchMean.envelope graph V (pre++[pivot])+6<2^bits)
    (hslot : PaperMemberWordModel.Cell bits
      (source.machine.base.nextSlot+input.length+PaperStoredSearchMean.envelope graph V (pre++[pivot])+4))
    (room : Room width records (65536*(PaperStoredSearchMean.envelope graph V (pre++[pivot])+
      (input.length+EventCharge.laterEvents (pre.length+1) (interpret cells shape)+1)))) :
    ∀ seed, Within (345000*(graphSize (Dynamic.update ins E pivot y) V+1))
      (resumePoints bits (pre.length+1) source.machine.base.certificate.next source.machine.base.nextSlot
        r pivot y V.length ins input (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
        seed (old seed)) := by
  let T := pre.length+1
  let kept := pre++[pivot]
  let E' := Dynamic.update ins E pivot y
  let state := source.machine.base
  let done := source.machine.done
  let position := source.globalOrder.position
  let history := Dynamic.amend ins pivot y T (History.cut T (interpret cells shape))
  let ce := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  let se := PaperStoredSearchMean.envelope graph V kept
  have cePos : 1≤ce := by dsimp only [ce]; omega
  change T+1+se<2^bits at ht
  change state.certificate.next+2*se+6<2^bits at hnext
  change PaperMemberWordModel.Cell bits (state.nextSlot+input.length+se+4) at hslot
  have capacity : Room width records (65536*(se+ce)) := room
  let banks := fun seed => certificateBanks (old seed)
  have models := fun seed => model_certificate_banks seed (old seed) records cursors (hold seed)
  have certRoom := cut_room (records .certificate).length se ce _ (capacity .certificate)
  have doneRoom := done_cut_room (records .done).length se ce _ cePos (capacity .done)
  have timeRoom : T<2^bits := by omega
  have nodeRoom : state.certificate.next+2<2^bits := by omega
  have slotRoom := PaperMachineWordLoop.cell_mono bits _ _ (by omega : state.nextSlot+input.length+4≤_) hslot
  have correction := correction_banks_peak bits ins E r pivot y V pre suffix input state done cells live shape hm hd
    hr hn hy hkeep ha core.rooted he hi (records .certificate) (records .done) (cursors .certificate) (cursors .done)
    banks models hrep hc hdone doneClosed hmem heads owned legal canonical hw size timeRoom hpivot hx hinput
    nodeRoom slotRoom certRoom doneRoom
  have volume : ce≤3*graphSize E' V+7 := correction_volume ins E r pivot y V pre suffix input source core cells live shape
    hm hr hn (PaperGraphSupport.support_closed E V oldSupport) he hi
  obtain ⟨cr,dr,cc,dc,cs,sh,ls,out,actual,modeled,historyEq,equiv,rows,_,nodes,slots,growth,shrinks,empty,_,_,domain,_⟩ :=
    correct_with_agreement bits ins E r pivot y V pre suffix input state done cells live shape hm hd hr hn hy hkeep ha
      core.rooted he hi (records .certificate) (records .done) (cursors .certificate) (cursors .done) banks models
      hrep hc hdone doneClosed hmem heads owned legal canonical only hw size timeRoom hpivot hx hinput nodeRoom
      slotRoom certRoom doneRoom
  let start := StoredUpdate.start out position T
  let readyRecords := PaperStoredResumeMean.install records cr dr
  let readyCursors := PaperStoredResumeMean.install cursors cc dc
  obtain ⟨ready,logical,rep,_,inventory,onlyDone⟩ :=
    corrected_entry bits ins E r pivot y V pre suffix position history hr hn core.rooted core.globalOrder.2.1
      out cs ls sh cr dr modeled historyEq equiv rows records graph hout hin
  have replay : Equiv history (History.run E' 1 kept (Size.initial r V)) := by
    change Equiv (Dynamic.amend ins pivot y (pre.length+1)
      (History.cut (pre.length+1) (interpret cells shape))) _
    rw [←historyEq]
    exact equiv
  have enough : (remaining V kept).length≤V.length := List.length_filter_le _ _
  have nr : start.base.certificate.next+2*se+4<2^bits := by
    change out.state.certificate.next+2*se+4<2^bits
    omega
  have sr : PaperMemberWordModel.Cell bits (start.base.nextSlot+se+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by change out.state.nextSlot+se+1≤_; omega) hslot
  have rr : Room width readyRecords (1152*se) := by
    intro bank
    cases bank with
    | certificate => exact suffix_room (records .certificate).length cr.length se ce _ growth (capacity .certificate)
    | done =>
      exact suffix_room (records .done).length dr.length se ce _
        (Nat.le_trans shrinks (Nat.le_add_right _ _)) (capacity .done)
    | outgoing =>
      exact suffix_room (records .outgoing).length (records .outgoing).length se ce _
        (Nat.le_add_right _ _) (capacity .outgoing)
    | incoming =>
      exact suffix_room (records .incoming).length (records .incoming).length se ce _
        (Nat.le_add_right _ _) (capacity .incoming)
  have readyKeys : PaperWholeSpaceEntry.OnlyCertificate bits (readyRecords .certificate) :=
    PaperWholeSpaceEntry.keeps_certificate_domain bits (records .certificate) cr certKeys domain
  let corrected := fun seed => correct bits T state.certificate.next state.nextSlot input ins pivot y seed (banks seed)
  let stores := fun seed => PaperStoredResumeMean.install (old seed)
    (corrected seed).value.banks.certificate (corrected seed).value.banks.done
  have returned (seed) : Models seed (stores seed) readyRecords readyCursors :=
    PaperStoredResumeMean.install_models seed (old seed) records cursors (hold seed) _ cr dr cc dc (actual seed).1
  have search := PaperWholeSpaceResumeOccupancy.actual_resume_banks bits r V.length (T+1) E' V kept ls history start graph hg
    ready logical replay hr hn support enough readyRecords readyCursors stores returned rep inventory readyKeys empty
    onlyDone outKeys inKeys outClosed inClosed hw size labels ht nr sr rr
  intro seed
  apply within_append
  · intro point member
    have bound := correction_cap_at_edit_size ins E pivot y V hn _ _ ce point occupiedCert occupiedDone volume
      (correction seed point member)
    exact Nat.le_trans bound (Nat.mul_le_mul_right _ (by decide : 280000≤345000))
  · change Within _ (PaperWholeSpaceBank.points seed
      (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
        V.length (T+1) (corrected seed).value.nextNode (corrected seed).value.nextSlot) (stores seed))
    rw [(actual seed).2.1,(actual seed).2.2]
    exact search seed

end DynamicLexBFS.PaperWholeSpaceBoundaryProgram
