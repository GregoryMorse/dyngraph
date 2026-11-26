module
public import PaperRegistrationDomain

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 actual cached-end registration. Branches consume real owner/cell/done
and certificate replies. All subsequent representations, scratch frames,
counters and operation multiplicities are derived from the old state. -/
namespace DynamicLexBFS.PaperRegistrationEntry
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperBankProgram

def payload (state : PaperStoredRegistration.State Nat) : PaperRegistrationRoot.Regs × Nat :=
  (PaperRegistrationRoot.registers state.base.base.base.core.machine state.tip,state.base.base.base.core.registered)

def probe (width bits v : Nat) : Program width Bool :=
  .call .certificate (PaperMemberWordModel.readOwner width bits v) 64 (fun owner =>
    match owner with
    | some cell => .call .certificate (PaperCellMapWord.read width bits cell) 64 (fun found => .halt found.isSome 64)
    | none => .call .done (PaperPrefixScanWord.read width bits v) 64 (fun found => .halt found.isSome 64))

theorem probe_correct {width : Nat} (bits v : Nat) (state : LeafMachine.State Nat)
    (records : Records) (cursors : Cursors)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hd : PaperPositionWordModel.Rep bits (records .done) state.done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v) :
    let view := meaning (probe width bits v) records cursors
    view.records=records ∧ view.answer=PaperEndpointRegistration.tracked state v ∧ view.words≤512 ∧ view.calls≤4 := by
  have owner := PaperMemberWordModel.read_meaning (width:=width) bits v (records .certificate) state.base.partition.members
    (cursors .certificate) hm.partition.members (by omega) hv
  let nextCursor := PaperLinearPolicy.choose (cursors .certificate) (records .certificate).length
  cases found : state.base.partition.members.owner v with
  | none =>
    have read := PaperPrefixScanWord.read_correct (width:=width) bits v (records .done) state.done (cursors .done) hd
      (by omega) (PaperMemberWordModel.vertex_bound bits v hv)
    have same : meaning (probe width bits v) records cursors=
        ⟨(state.done v).isSome,records,
          put (put cursors .certificate nextCursor) .done (PaperLinearPolicy.choose (cursors .done) (records .done).length),512,4⟩ := by
      simp only [probe,meaning,owner,found,put_same]
      simp only [put,reduceCtorEq,ite_false]
      rw [read]
      simp only [put_same]
      rfl
    rw [same]
    refine ⟨rfl,?_,by change 512≤512;omega,by change 4≤4;omega⟩
    simp only [PaperEndpointRegistration.tracked,CertificateLeafMap.locate,found]
  | some cell =>
    have cellBound := PaperMemberWordModel.cell_bound bits cell
      (hc.partition.members.owners v cell (PaperMemberWordModel.vertex_bound bits v hv) found)
    have read := PaperCellMapWord.read_meaning (width:=width) bits cell (records .certificate) state.base.cellNode nextCursor
      hm.map (by omega) hsize cellBound
    have same : meaning (probe width bits v) records cursors=
        ⟨(state.base.cellNode cell).isSome,records,
          put (put cursors .certificate nextCursor) .certificate
            (PaperLinearPolicy.choose nextCursor (records .certificate).length),512,4⟩ := by
      simp only [probe,meaning,owner,found,put_same]
      simp only [put,ite_true]
      rw [read]
      simp only [put_same]
      rfl
    rw [same]
    refine ⟨rfl,?_,by change 512≤512;omega,by change 4≤4;omega⟩
    simp only [PaperEndpointRegistration.tracked,CertificateLeafMap.locate,found]

def branch (width bits next slot tip v : Nat) (found : Option (Node Nat)) : Program width PaperRegistrationRoot.Regs :=
  match found with
  | some ⟨_,_,.cell cell⟩ => bind (lift .certificate (PaperRegistrationPart.program width bits cell v))
      (fun _ => .halt (next,slot,tip) 64)
  | some ⟨_,_,.done w time⟩ => PaperRegistrationRoot.program width bits next slot tip w time v
  | _ => .halt (next,slot,tip) 64

theorem branch_correct {width : Nat} (bits tip v : Nat) (state : LeafMachine.State Nat) (found : Option (Node Nat))
    (records : Records) (cursors : Cursors)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hd : PaperPositionWordModel.Rep bits (records .done) state.done) (hdc : PaperFringeMean.Closed bits state.done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v) (htip : tip<2^bits)
    (hread : state.base.certificate.heap tip=found)
    (slotDomain : ∀ parent born cell,state.base.certificate.heap tip=some ⟨parent,born,.cell cell⟩ → PaperMemberWordModel.Cell bits cell)
    (hnext : state.base.certificate.next+2<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) :
    let source := PaperStoredRegistration.register state tip v
    PaperRegistrationRoot.Post bits records
      (meaning (branch width bits state.base.certificate.next state.base.nextSlot tip v found) records cursors)
      source.state source.tip 8192 96 := by
  cases found with
  | none =>
    simp only [branch,meaning,PaperStoredRegistration.register,hread]
    exact ⟨hm,hc,hd,hdc,PaperIndexedWordFrame.keeps_refl _ _,fun _ _ _ => rfl,rfl,by change 64≤8192;omega,by change 0≤96;omega⟩
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | branch kind time left right =>
      simp only [branch,meaning,PaperStoredRegistration.register,hread]
      exact ⟨hm,hc,hd,hdc,PaperIndexedWordFrame.keeps_refl _ _,fun _ _ _ => rfl,rfl,by change 64≤8192;omega,by change 0≤96;omega⟩
    | done w time =>
      have bound := hc.certificate tip _ htip hread
      have wBound : w<2^bits := bound.2.2.2.1
      have timeBound : time<2^bits := bound.2.2.2.2.1
      have root : PaperRegistrationRoot.Post bits records
          (meaning (PaperRegistrationRoot.program width bits state.base.certificate.next state.base.nextSlot tip w time v) records cursors)
          (PaperRegistrationProgram.atRoot state tip w time v).value.1
          (PaperRegistrationProgram.atRoot state tip w time v).value.2 8192 96 :=
        PaperRegistrationRoot.correct (width:=width) bits tip w time v state records cursors hm hc hd hdc hw hsize htip hv wBound timeBound hnext hslot
      rw [(PaperRegistrationProgram.root_refines state tip w time v).1] at root
      simpa only [branch,PaperStoredRegistration.register,hread] using root
    | cell cell =>
      have domain := slotDomain parent born cell hread
      let part := PaperRegistrationProgram.partition state.base.partition cell v
      let a := PaperRequestProgram.meaning (PaperRegistrationPart.program width bits cell v) (cursors .certificate) (records .certificate)
      have pa := PaperRegistrationPart.correct (width:=width) bits cell v (records .certificate) state.base.partition (cursors .certificate)
        hm.partition hc.partition hc.cells (by omega) hsize domain hv
      have base := PaperMachineWord.part_model bits (records .certificate) state.base a part.value hm hc hsize
        pa.represented pa.closed pa.cells pa.frame
      have sameSource : (PaperStoredRegistration.register state tip v).state=
          (⟨PaperMachineWord.withPart state.base part.value,state.visited,state.done⟩ : LeafMachine.State Nat) := by
        simp only [PaperStoredRegistration.register,hread,PaperStoredRegistration.atCell]
        rw [←(PaperRegistrationProgram.partition_refines state.base.partition cell v).1]
        rfl
      have sameTip : (PaperStoredRegistration.register state tip v).tip=tip := by
        simp only [PaperStoredRegistration.register,hread,PaperStoredRegistration.atCell]
      have normalized : meaning (branch width bits state.base.certificate.next state.base.nextSlot tip v
          (some ⟨parent,born,.cell cell⟩)) records cursors=
          ⟨(state.base.certificate.next,state.base.nextSlot,tip),put records .certificate a.records,
            put cursors .certificate a.cursor,a.words+192,a.calls+1⟩ := by
        simp only [branch,meaning_bind,meaning_lift,meaning]
        congr 1 <;> omega
      dsimp only
      rw [normalized,sameSource,sameTip]
      refine ⟨base.1,base.2,hd,hdc,pa.memo,?_,rfl,?_,?_⟩
      · intro bank cert done
        simp only [put,ite_eq_right cert]
      · have words : a.words≤1024 := pa.words
        change a.words+192≤8192;omega
      · have calls : a.calls≤32 := pa.calls
        change a.calls+1≤96;omega

def fresh (width bits next slot tip v : Nat) : Program width PaperRegistrationRoot.Regs :=
  .call .certificate (PaperCertificateWord.read width bits tip) 64 (branch width bits next slot tip v)

theorem fresh_correct {width : Nat} (bits tip v : Nat) (state : LeafMachine.State Nat)
    (records : Records) (cursors : Cursors)
    (hm : PaperMachineWord.Rep bits (records .certificate) state.base)
    (hc : PaperMachineWord.Closed bits state.base)
    (hd : PaperPositionWordModel.Rep bits (records .done) state.done) (hdc : PaperFringeMean.Closed bits state.done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v) (htip : tip<2^bits)
    (slotDomain : ∀ parent born cell,state.base.certificate.heap tip=some ⟨parent,born,.cell cell⟩ → PaperMemberWordModel.Cell bits cell)
    (hnext : state.base.certificate.next+2<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) :
    let source := PaperStoredRegistration.register state tip v
    PaperRegistrationRoot.Post bits records
      (meaning (fresh width bits state.base.certificate.next state.base.nextSlot tip v) records cursors)
      source.state source.tip 16384 112 := by
  have read := PaperCertificateWord.read_meaning (width:=width) bits tip (records .certificate) state.base.certificate.heap
    (cursors .certificate) hm.certificate (by omega) (by omega) htip
  let nc := put cursors .certificate (PaperCertificateWord.advance 7 (cursors .certificate) (records .certificate).length)
  let tail := meaning (branch width bits state.base.certificate.next state.base.nextSlot tip v (state.base.certificate.heap tip)) records nc
  have post := branch_correct (width:=width) bits tip v state (state.base.certificate.heap tip) records nc hm hc hd hdc hw hsize hv htip rfl
    slotDomain hnext hslot
  have normalized : meaning (fresh width bits state.base.certificate.next state.base.nextSlot tip v) records cursors=
      ⟨tail.answer,tail.records,tail.cursors,448+tail.words+192,7+tail.calls+1⟩ := by
    simp only [fresh,meaning,read,put_same]
    rfl
  rw [normalized]
  refine ⟨post.represented,post.closed,post.done,post.done_closed,post.memo,post.other,post.answer,?_,?_⟩
  · have words : tail.words≤8192 := post.words
    change 448+tail.words+192≤16384;omega
  · have calls : tail.calls≤96 := post.calls
    change 7+tail.calls+1≤112;omega

def program (width bits next slot tip registered v : Nat) : Program width (PaperRegistrationRoot.Regs × Nat) :=
  bind (probe width bits v) (fun tracked =>
    if tracked then .halt ((next,slot,tip),registered) 128 else
      bind (fresh width bits next slot tip v) (fun regs => .halt (regs,registered+1) 64))

structure Post (bits : Nat) (before : Records) (view : View (PaperRegistrationRoot.Regs × Nat))
    (state : PaperStoredRegistration.State Nat) : Prop where
  represented : PaperMachineWord.Rep bits (view.records .certificate) state.base.base.base.core.machine.base
  closed : PaperMachineWord.Closed bits state.base.base.base.core.machine.base
  done : PaperPositionWordModel.Rep bits (view.records .done) state.base.base.base.core.machine.done
  done_closed : PaperFringeMean.Closed bits state.base.base.base.core.machine.done
  memo : PaperPositionWordModel.Rep bits (view.records .certificate) (fun _ => none)
  other : ∀ bank,bank≠.certificate → bank≠.done → view.records bank=before bank
  answer : view.answer=payload state
  registered : view.answer.2<2^bits
  words : view.words≤32768
  calls : view.calls≤128

theorem program_correct {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r v : Nat) (V order : List Nat)
    (state : PaperStoredRegistration.State Nat) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r∈V) (hn : V.Nodup) (hs : PaperGraphSupport.Support E V)
    (records : Records) (cursors : Cursors)
    (represented : PaperMachineWord.Rep bits (records .certificate) state.base.base.base.core.machine.base)
    (closed : PaperMachineWord.Closed bits state.base.base.base.core.machine.base)
    (done : PaperPositionWordModel.Rep bits (records .done) state.base.base.base.core.machine.done)
    (doneClosed : PaperFringeMean.Closed bits state.base.base.base.core.machine.done)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v)
    (nodeRoom : state.base.base.base.core.machine.base.certificate.next+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.base.base.base.core.machine.base.nextSlot+1))
    (registeredRoom : state.base.base.base.core.registered+1<2^bits) :
    let out := (PaperEndpointRegistration.ensure state v).1
    Post bits records (meaning (program width bits state.base.base.base.core.machine.base.certificate.next
      state.base.base.base.core.machine.base.nextSlot state.tip state.base.base.base.core.registered v) records cursors) out := by
  have _sourceModel := (PaperEndpointRegistration.ensure_correct E r V order state v hm hr hn hs).1
  let old := state.base.base.base.core.machine
  let out := (PaperEndpointRegistration.ensure state v).1
  let first := meaning (probe width bits v) records cursors
  have checked := probe_correct (width:=width) bits v old records cursors represented closed done hw hsize hv
  have recordsEq : first.records=records := checked.1
  have answerEq : first.answer=PaperEndpointRegistration.tracked old v := checked.2.1
  dsimp only [first,old] at recordsEq answerEq
  have domains := PaperRegistrationDomain.cache_domains bits E r V order state hm closed
  have firstWords : first.words≤512 := checked.2.2.1
  have firstCalls : first.calls≤4 := checked.2.2.2
  dsimp only
  change Post bits records (meaning (program width bits old.base.certificate.next old.base.nextSlot state.tip
    state.base.base.base.core.registered v) records cursors) out
  by_cases tracked : PaperEndpointRegistration.tracked state.base.base.base.core.machine v=true
  · have stateEq : out=state := by
      unfold out PaperEndpointRegistration.ensure
      rw [tracked]
      rfl
    have normalized : meaning (program width bits old.base.certificate.next old.base.nextSlot state.tip
        state.base.base.base.core.registered v) records cursors=
        ⟨payload state,records,first.cursors,first.words+128,first.calls⟩ := by
      unfold program
      rw [meaning_bind]
      dsimp only
      rw [answerEq,tracked]
      simp only [ite_true,meaning]
      rw [recordsEq]
      rfl
    rw [normalized,stateEq]
    exact ⟨represented,closed,done,doneClosed,memo,fun _ _ _ => rfl,rfl,by change state.base.base.base.core.registered<2^bits;omega,
      by change first.words+128≤32768;omega,by change first.calls≤128;omega⟩
  · have falseTracked : PaperEndpointRegistration.tracked state.base.base.base.core.machine v=false := by
      cases h : PaperEndpointRegistration.tracked state.base.base.base.core.machine v with
      | false => rfl
      | true => exact False.elim (tracked h)
    let source := PaperStoredRegistration.register old state.tip v
    let tail := meaning (fresh width bits old.base.certificate.next old.base.nextSlot state.tip v) records first.cursors
    have post := fresh_correct (width:=width) bits state.tip v old records first.cursors represented closed done doneClosed hw hsize hv domains.1
      domains.2 nodeRoom slotRoom
    have outMachine : out.base.base.base.core.machine=source.state := by
      unfold out PaperEndpointRegistration.ensure
      rw [falseTracked]
      rfl
    have outTip : out.tip=source.tip := by
      unfold out PaperEndpointRegistration.ensure
      rw [falseTracked]
      rfl
    have outCount : out.base.base.base.core.registered=state.base.base.base.core.registered+1 := by
      unfold out PaperEndpointRegistration.ensure
      rw [falseTracked]
      rfl
    have normalized : meaning (program width bits old.base.certificate.next old.base.nextSlot state.tip
        state.base.base.base.core.registered v) records cursors=
        ⟨(tail.answer,state.base.base.base.core.registered+1),tail.records,tail.cursors,first.words+(tail.words+64),first.calls+tail.calls⟩ := by
      unfold program
      rw [meaning_bind]
      dsimp only
      rw [answerEq,falseTracked]
      simp only [Bool.false_eq_true,ite_false]
      rw [recordsEq,meaning_bind]
      rfl
    rw [normalized]
    refine ⟨?_,?_,?_,?_,PaperRegistrationPart.memo_transport bits _ _ _ memo post.memo,post.other,?_,registeredRoom,?_,?_⟩
    · rw [outMachine];exact post.represented
    · rw [outMachine];exact post.closed
    · rw [outMachine];exact post.done
    · rw [outMachine];exact post.done_closed
    · change (tail.answer,state.base.base.base.core.registered+1)=payload out
      rw [post.answer]
      simp only [payload,outMachine,outTip,outCount]
      rfl
    · have words : tail.words≤16384 := post.words
      change first.words+(tail.words+64)≤32768;omega
    · have calls : tail.calls≤112 := post.calls
      change first.calls+tail.calls≤128;omega

end DynamicLexBFS.PaperRegistrationEntry
