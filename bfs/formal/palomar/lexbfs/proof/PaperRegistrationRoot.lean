module
public import PaperRegistrationPart

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3: synthesize the root split when the cached end is a done leaf.
Existing partition/fork/cell-map/done-map operations consume returned banks.
The actual next-node reply supplies the returned counter. -/
namespace DynamicLexBFS.PaperRegistrationRoot
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperVerifierMeter

attribute [local irreducible] PaperRegistrationPart.program PaperCertificateWord.fork

abbrev Regs := Nat × Nat × Nat

def registers (state : LeafMachine.State Nat) (tip : Nat) : Regs :=
  (state.base.certificate.next,state.base.nextSlot,tip)

def doneWrite (width bits v node : Nat) : PaperRequestProgram.Program width Unit :=
  .ask (PaperPositionWordModel.action width bits v (some node)) 64 (fun _ => .halt () 0)

def program (width bits next slot tip w time v : Nat) : PaperBankProgram.Program width Regs :=
  PaperBankProgram.bind (PaperBankProgram.lift .certificate (PaperRegistrationPart.program width bits slot v)) (fun _ =>
    PaperBankProgram.bind (PaperBankProgram.lift .certificate
      (PaperCertificateWord.fork width bits next tip .root 0 (.done w time) (.cell slot))) (fun fresh =>
      PaperBankProgram.bind (PaperBankProgram.lift .certificate (PaperCellMapWord.write width bits slot (some (next+1)))) (fun _ =>
        PaperBankProgram.bind (PaperBankProgram.lift .done (doneWrite width bits w next)) (fun _ =>
          .halt (fresh,slot+1,next+1) 64))))

structure Post (bits : Nat) (before : PaperBankProgram.Records) (view : PaperBankProgram.View Regs)
    (state : LeafMachine.State Nat) (tip wordBudget callBudget : Nat) : Prop where
  represented : PaperMachineWord.Rep bits (view.records .certificate) state.base
  closed : PaperMachineWord.Closed bits state.base
  done : PaperPositionWordModel.Rep bits (view.records .done) state.done
  done_closed : PaperFringeMean.Closed bits state.done
  memo : PaperRegistrationPart.MemoFrame bits (before .certificate) (view.records .certificate)
  other : ∀ bank,bank≠.certificate → bank≠.done → view.records bank=before bank
  answer : view.answer=registers state tip
  words : view.words≤wordBudget
  calls : view.calls≤callBudget

theorem correct {width : Nat} (bits tip w time v : Nat) (state : LeafMachine.State Nat)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hd : PaperPositionWordModel.Rep bits (records .done) state.done)
    (hdc : PaperFringeMean.Closed bits state.done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (htip : tip<2^bits)
    (hv : PaperMemberWordModel.Vertex bits v) (hwv : w<2^bits) (htime : time<2^bits)
    (hnext : state.base.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) :
    let source := PaperRegistrationProgram.atRoot state tip w time v
    Post bits records (PaperBankProgram.meaning
      (program width bits state.base.certificate.next state.base.nextSlot tip w time v) records cursors)
      source.value.1 source.value.2 8192 96 := by
  let part := PaperRegistrationProgram.partition state.base.partition state.base.nextSlot v
  let a := PaperRequestProgram.meaning (PaperRegistrationPart.program width bits state.base.nextSlot v)
    (cursors .certificate) (records .certificate)
  have pa := PaperRegistrationPart.correct (width:=width) bits state.base.nextSlot v (records .certificate) state.base.partition
    (cursors .certificate) hm.partition hc.partition hc.cells (by omega) hsize hc.slot hv
  let mid := PaperMachineWord.withPart state.base part.value
  have pm := PaperMachineWord.part_model bits (records .certificate) state.base a part.value hm hc hsize
    pa.represented pa.closed pa.cells pa.frame
  let made := PaperRecordingStep.fork state.base.certificate tip .root 0 (.done w time) (.cell state.base.nextSlot)
  let b := PaperRequestProgram.meaning
    (PaperCertificateWord.fork width bits state.base.certificate.next tip .root 0 (.done w time) (.cell state.base.nextSlot))
    a.cursor a.records
  have pb := PaperCertificateWord.fork_correct (width:=width) bits tip .root 0 (.done w time) (.cell state.base.nextSlot)
    a.records state.base.certificate a.cursor pm.1.certificate pm.2.certificate (by omega) (by omega)
    htip hnext (Nat.two_pow_pos bits) True.intro ⟨hwv,htime⟩
    (PaperMemberWordModel.cell_bound bits state.base.nextSlot hc.slot)
  have bm := PaperMachineWord.certificate_model bits a.records mid b made pm.1 pm.2 hsize pb
  let certState := PaperMachineWord.withCertificate mid made.value
  let d := PaperRequestProgram.meaning (PaperCellMapWord.write width bits state.base.nextSlot
    (some (state.base.certificate.next+1))) b.cursor b.records
  have value : ∀ n,some (state.base.certificate.next+1)=some n → n<2^bits := by intro n he;cases he;omega
  have cell := PaperMemberWordModel.cell_bound bits state.base.nextSlot hc.slot
  have mapRep := PaperCellMapWord.write_rep (width:=width) bits state.base.nextSlot (some (state.base.certificate.next+1))
    b.records state.base.cellNode bm.1.map (by omega) hsize cell value
  have nodeRep := PaperCellMapWord.write_node_frame (width:=width) bits state.base.nextSlot (some (state.base.certificate.next+1))
    b.records made.value.heap bm.1.certificate (by omega) hsize cell value
  have partRep := PaperCellMapWord.write_partition_frame (width:=width) bits state.base.nextSlot (some (state.base.certificate.next+1))
    b.records part.value bm.1.partition (by omega) hsize cell value
  have mapClosed := PaperCellMapWord.write_closed bits state.base.nextSlot (some (state.base.certificate.next+1))
    state.base.cellNode hc.map value
  let e := PaperRequestProgram.meaning (doneWrite width bits w state.base.certificate.next) (cursors .done) (records .done)
  have doneValue : ∀ n,some state.base.certificate.next=some n → n<2^width := by
    intro n he;cases he
    exact Nat.lt_of_lt_of_le (by omega : state.base.certificate.next<2^bits)
      (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width))
  have doneRep := PaperPositionWordModel.edit_rep (width:=width) bits (records .done) state.done w (some state.base.certificate.next)
    hd (by omega) hwv doneValue
  have doneClosed : PaperFringeMean.Closed bits (CertificateLeafMap.put state.done w state.base.certificate.next) := by
    intro q node hq found
    by_cases equal : q=w
    · subst q
      simp only [CertificateLeafMap.put,ite_true] at found
      have eq : state.base.certificate.next=node := Option.some.inj found
      omega
    · exact hdc q node hq (by simpa only [CertificateLeafMap.put,ite_eq_right equal] using found)
  have memoB := PaperRegistrationPart.node_memo bits a.records b.records pb.frame
  have memoD := PaperRegistrationPart.map_memo (width:=width) bits state.base.nextSlot (some (state.base.certificate.next+1)) b.records b.cursor
    (by omega) hsize cell value
  have memo := PaperIndexedWordFrame.keeps_trans _ (records .certificate) a.records d.records pa.memo
    (PaperIndexedWordFrame.keeps_trans _ a.records b.records d.records memoB memoD)
  have overwrite {α : Type} (stores : PaperBankProgram.Bank → α) (bank : PaperBankProgram.Bank) (left right : α) :
      PaperBankProgram.put (PaperBankProgram.put stores bank left) bank right=PaperBankProgram.put stores bank right := by
    funext key
    by_cases equal : key=bank
    · simp only [PaperBankProgram.put,ite_eq_left equal]
    · simp only [PaperBankProgram.put,ite_eq_right equal]
  have normalized : PaperBankProgram.meaning
      (program width bits state.base.certificate.next state.base.nextSlot tip w time v) records cursors=
      ⟨(b.answer,state.base.nextSlot+1,state.base.certificate.next+1),
        PaperBankProgram.put (PaperBankProgram.put records .certificate d.records) .done e.records,
        PaperBankProgram.put (PaperBankProgram.put cursors .certificate d.cursor) .done e.cursor,
        a.words+(b.words+(d.words+(e.words+64)))+512,a.calls+(b.calls+(d.calls+e.calls))+4⟩ := by
    simp only [program,PaperBankProgram.meaning_bind,PaperBankProgram.meaning_lift,overwrite]
    change (⟨(b.answer,state.base.nextSlot+1,state.base.certificate.next+1),
      PaperBankProgram.put (PaperBankProgram.put records .certificate d.records) .done e.records,
      PaperBankProgram.put (PaperBankProgram.put cursors .certificate d.cursor) .done e.cursor,
      (a.words+128)+((b.words+128)+((d.words+128)+((e.words+128)+64))),
      (a.calls+1)+((b.calls+1)+((d.calls+1)+((e.calls+1)+0)))⟩ : PaperBankProgram.View Regs)=_
    have wordsEq : (a.words+128)+((b.words+128)+((d.words+128)+((e.words+128)+64)))=
        a.words+(b.words+(d.words+(e.words+64)))+512 := by omega
    have callsEq : (a.calls+1)+((b.calls+1)+((d.calls+1)+((e.calls+1)+0)))=
        a.calls+(b.calls+(d.calls+e.calls))+4 := by omega
    rw [wordsEq,callsEq]
  rw [normalized]
  refine ⟨⟨partRep,nodeRep,mapRep⟩,
    ⟨bm.2.partition,bm.2.cells,bm.2.certificate,mapClosed,bm.2.counter,hslot⟩,
    doneRep,doneClosed,memo,?_,?_,?_,?_⟩
  · intro bank cert done
    simp only [PaperBankProgram.put,ite_eq_right done,ite_eq_right cert]
  · change (b.answer,state.base.nextSlot+1,state.base.certificate.next+1)=
      (made.value.next,state.base.nextSlot+1,state.base.certificate.next+1)
    rw [pb.answer]
  · have aw : a.words≤1024 := pa.words
    have bound := PaperCertificateWord.source_bounds state.base.certificate tip .root 0 (.done w time)
      (.cell state.base.nextSlot) (.cell 0) 0 0 false
    have bw : b.words≤2048 := by
      have eq : b.words=made.words+448*made.requests := pb.words
      change made.words≤256 ∧ made.requests≤4 ∧ _ at bound
      omega
    change a.words+(b.words+(64+(64+64)))+512≤8192
    omega
  · have ac : a.calls≤32 := pa.calls
    have bound := PaperCertificateWord.source_bounds state.base.certificate tip .root 0 (.done w time)
      (.cell state.base.nextSlot) (.cell 0) 0 0 false
    have bc : b.calls≤28 := by
      have eq : b.calls=7*made.requests := pb.calls
      change made.words≤256 ∧ made.requests≤4 ∧ _ at bound
      omega
    change a.calls+(b.calls+(1+1))+4≤96
    omega

end DynamicLexBFS.PaperRegistrationRoot
