module
public import PaperInitializerMemoRefine
public import PaperStoredSearchAdvance

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Memo scratch through the actual cross-bank pop/advance. Read-only
certificate probes and writes to the separate done/graph banks do not
alter memo records. The refinement entry model is derived from the pop. -/
namespace DynamicLexBFS.PaperInitializerMemoAdvance
open PaperBankProgram PaperStoredSearchRead PaperHashBuckets PaperLinearCursor
open PaperIndexedWordFrame

theorem pop {width : Nat} (bits source v time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (hm : Post bits records state graph)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : v<2^bits) (ht : time<2^bits) (hn : state.base.certificate.next+2<2^bits) :
    PaperInitializerMemoCells.Frame bits (records .certificate)
      ((meaning (PaperStoredSearchPop.pop width bits state.base.certificate.next state.base.nextSlot source v time)
        records cursors).records .certificate) := by
  let a := meaning (lift .certificate (PaperCellMapWord.read width bits source)) records cursors
  have unchanged : a.records=records := by
    simp only [a,meaning_lift,PaperCellMapWord.read,PaperRequestProgram.meaning,PaperHashChain.after,put_same]
  let b := meaning (lift .certificate
    (PaperMachineWord.pop width bits state.base.certificate.next state.base.nextSlot source v time)) a.records a.cursors
  have mid : PaperInitializerMemoCells.Frame bits (a.records .certificate) (b.records .certificate) := by
    change PaperInitializerMemoCells.Frame bits (a.records .certificate)
      (PaperRequestProgram.meaning (PaperMachineWord.pop width bits state.base.certificate.next state.base.nextSlot source v time)
        (a.cursors .certificate) (a.records .certificate)).records
    rw [unchanged]
    exact PaperInitializerMemoMachine.pop bits source v time (records .certificate) state.base
      (a.cursors .certificate) hm.certificate hm.closed (by omega) hsize hs hv ht hn
  have emptyRecords (rs : List Entry) (cc : Cursor) :
      (PaperRequestProgram.meaning (PaperMemberWordEmpty.program width bits source) cc rs).records=rs := by rfl
  have normal : ((meaning (PaperStoredSearchPop.pop width bits state.base.certificate.next state.base.nextSlot source v time)
        records cursors).records .certificate)=b.records .certificate := by
    simp only [PaperStoredSearchPop.pop,meaning_charge,meaning_bind,meaning_lift,meaning]
    simp [put,emptyRecords,b,a,meaning_lift]
  rw [normal,←unchanged]
  exact mid

theorem advance {width : Nat} (bits source v time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (rows : Nat → List Nat)
    (hm : Post bits records state graph) (hc : PaperRowWordModel.Closed bits graph.outgoing)
    (hg : CircularIndex.Model graph.outgoing rows) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (ht : time<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (hn : state.base.certificate.next+2*(PaperFirstHitPass.neighbors graph.outgoing v).length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+(PaperFirstHitPass.neighbors graph.outgoing v).length+1)) :
    PaperInitializerMemoCells.Frame bits (records .certificate)
      ((meaning (PaperStoredSearchAdvance.advance width bits state.base.certificate.next state.base.nextSlot source v time
        (PaperRowWordModel.native graph.outgoing)) records cursors).records .certificate) := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  change state.base.certificate.next+2*(succ v).length+4<2^bits at hn
  let p := PaperStoredSearchPop.popped state source v time
  let a := meaning (PaperStoredSearchPop.pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors
  have ra := PaperStoredSearchPop.pop_correct (width:=width) bits source v time records cursors state graph hm hw hsize hs hv ht (by omega)
  have first := pop (width:=width) bits source v time records cursors state graph hm hw hsize hs hv ht (by omega)
  let b := meaning (PaperStoredSearchRead.read width bits v .outgoing (PaperRowWordModel.native graph.outgoing)) a.records a.cursors
  have rb := read_correct (width:=width) bits v .outgoing a.records a.cursors graph.outgoing rows ra.1.outgoing hc hg (by omega) hv
  have pb : Post bits b.records p graph := by rw [rb.2.1];exact ra.1
  have counts := PaperRefineWord.pop_counters state.base source v time
  have nodeRoom : p.base.certificate.next+2*(succ v).length+2<2^bits := by
    change p.base.certificate.next≤state.base.certificate.next+2 ∧ _ at counts
    omega
  have slotRoom : PaperMemberWordModel.Cell bits (p.base.nextSlot+(succ v).length+1) := by
    change _ ∧ p.base.nextSlot=state.base.nextSlot at counts
    rw [counts.2];exact hslot
  have tail := PaperInitializerMemoRefine.refine (width:=width) bits (succ v) v time (b.records .certificate) p.base
    (b.cursors .certificate) pb.certificate pb.closed hw hsize (labels v) hv ht nodeRoom slotRoom
  simp only [PaperStoredSearchAdvance.advance,meaning_charge,meaning_bind]
  rw [ra.2.1,rb.1]
  change PaperInitializerMemoCells.Frame bits (records .certificate)
    (PaperRequestProgram.meaning (PaperRefineWord.refine width bits p.base.certificate.next p.base.nextSlot (succ v) v time)
      (b.cursors .certificate) (b.records .certificate)).records
  apply keeps_trans _ (records .certificate) (a.records .certificate) _ first
  have same : b.records .certificate=a.records .certificate := congrArg (fun rs => rs .certificate) rb.2.1
  rw [←same]
  exact tail

end DynamicLexBFS.PaperInitializerMemoAdvance
