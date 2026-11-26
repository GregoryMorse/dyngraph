module
public import PaperRecordingWordStep

@[expose] public section

namespace DynamicLexBFS.PaperRecordingWordReplay
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperMachineWord
open PaperRecordingWordStep

def replay (width bits : Nat) (graph : PaperRecordingWordGraph.Graph) : Nat → List Nat → Nat → Nat → Program width (Option (Nat × Nat))
  | _,[],next,slot => .halt (some (next,slot)) 64
  | time,v::vs,next,slot => charge 64 (bind (advance width bits graph next slot v time) (fun out =>
      match out with | none => .halt none 64 | some regs => replay width bits graph (time+1) vs regs.1 regs.2))

theorem replay_correct {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph) (succ : Nat → List Nat)
    (time : Nat) (order : List Nat) (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : ∀ v,v∈order → PaperMemberWordModel.Vertex bits v)
    (htime : time+order.length<2^bits)
    (hnext : state.certificate.next+2*(order.length+NamedReplay.rowWork succ order)+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+NamedReplay.rowWork succ order+1)) :
    let view := meaning (replay width bits graph time order state.certificate.next state.nextSlot) c records
    Model bits view (PaperRecordingWordSource.replayBase succ time order state) ∧
    view.words≤1048576*(order.length+NamedReplay.rowWork succ order+1) ∧
    view.calls≤2048*(order.length+NamedReplay.rowWork succ order+1) := by
  induction order generalizing time records state c with
  | nil =>
    refine ⟨⟨hm,hc,rfl⟩,?_,?_⟩
    · change 64≤1048576;decide
    · change 0≤2048;decide
  | cons v vs ih =>
    have hrows : NamedReplay.rowWork succ (v::vs)=(succ v).length+NamedReplay.rowWork succ vs := rfl
    have ht : time<2^bits := by simp only [List.length_cons] at htime;omega
    have hn : state.certificate.next+2*(succ v).length+4<2^bits := by rw [hrows] at hnext;simp only [List.length_cons] at hnext;omega
    have hs : PaperMemberWordModel.Cell bits (state.nextSlot+(succ v).length+1) :=
      PaperMachineWordLoop.cell_mono bits _ _ (by rw [hrows];omega) hslot
    let first := meaning (advance width bits graph state.certificate.next state.nextSlot v time) c records
    have ha := advance_correct bits graph succ v time records state c hg hm hc hw hsize (hv v List.mem_cons_self) ht hn hs
    cases he : PaperRecordingWordSource.advanceBase succ state v time with
    | none =>
      have hanswer : first.answer=none := by simpa only [he,Model] using ha.1
      simp only [replay,meaning_charge,meaning_bind]
      rw [hanswer,PaperRecordingWordSource.replay_equation,he]
      simp only [meaning,Model]
      refine ⟨True.intro,?_,?_⟩
      · change first.words+64+64≤1048576*((v::vs).length+NamedReplay.rowWork succ (v::vs)+1)
        have hb : first.words≤262144*((succ v).length+1) := ha.2.1
        rw [hrows];simp only [List.length_cons];omega
      · change first.calls+0≤2048*((v::vs).length+NamedReplay.rowWork succ (v::vs)+1)
        have hb : first.calls≤1024*((succ v).length+1) := ha.2.2
        rw [hrows];simp only [List.length_cons];omega
    | some next =>
      have hmodel : Rep bits first.records next ∧ Closed bits next ∧ first.answer=some (next.certificate.next,next.nextSlot) :=
        by simpa only [he,Model] using ha.1
      have hcount := advance_counters succ state next v time he
      have hnt : time+1+vs.length<2^bits := by simp only [List.length_cons] at htime;omega
      have hnn : next.certificate.next+2*(vs.length+NamedReplay.rowWork succ vs)+4<2^bits := by
        rw [hrows] at hnext;simp only [List.length_cons] at hnext;omega
      have hns : PaperMemberWordModel.Cell bits (next.nextSlot+NamedReplay.rowWork succ vs+1) :=
        PaperMachineWordLoop.cell_mono bits _ _ (by rw [hrows];omega) hslot
      have htail := ih (time+1) first.records next first.cursor hmodel.1 hmodel.2.1
        (fun u hu => hv u (List.mem_cons_of_mem _ hu)) hnt hnn hns
      simp only [replay,meaning_charge,meaning_bind]
      rw [hmodel.2.2,PaperRecordingWordSource.replay_equation,he]
      refine ⟨htail.1,?_,?_⟩
      · change first.words+(meaning (replay width bits graph (time+1) vs next.certificate.next next.nextSlot) first.cursor first.records).words+64≤
          1048576*((v::vs).length+NamedReplay.rowWork succ (v::vs)+1)
        have hb : first.words≤262144*((succ v).length+1) := ha.2.1
        have htb := htail.2.1
        rw [hrows];simp only [List.length_cons];omega
      · change first.calls+(meaning (replay width bits graph (time+1) vs next.certificate.next next.nextSlot) first.cursor first.records).calls≤
          2048*((v::vs).length+NamedReplay.rowWork succ (v::vs)+1)
        have hb : first.calls≤1024*((succ v).length+1) := ha.2.2
        have htb := htail.2.2
        rw [hrows];simp only [List.length_cons];omega

theorem replay_mean {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph) (succ : Nat → List Nat)
    (time : Nat) (order : List Nat) (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : ∀ v,v∈order → PaperMemberWordModel.Vertex bits v)
    (htime : time+order.length<2^bits)
    (hnext : state.certificate.next+2*(order.length+NamedReplay.rowWork succ order)+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+NamedReplay.rowWork succ order+1))
    (hroom : records.length+2048*(order.length+NamedReplay.rowWork succ order+1)<2^(width-2)) :
    let p := replay width bits graph time order state.certificate.next state.nextSlot
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧ (run seed p (old seed)).value.1=spec.answer) ∧
    Model bits spec (PaperRecordingWordSource.replayBase succ time order state) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
      1073741824*(order.length+NamedReplay.rowWork succ order+1)*PaperAffineHash.samples width := by
  have hp := replay_correct bits graph succ time order records state c hg hm hc hw hsize hv htime hnext hslot
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (replay width bits graph time order state.certificate.next state.nextSlot) old c records hdict hcursor (by have hb := hp.2.2;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1⟩,hp.1,?_⟩
  have hb : (meaning (replay width bits graph time order state.certificate.next state.nextSlot) c records).words+
      262144*((meaning (replay width bits graph time order state.certificate.next state.nextSlot) c records).calls+1)≤
      1073741824*(order.length+NamedReplay.rowWork succ order+1) := by
    have hw' := hp.2.1;have hc' := hp.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem replay_source_result (succ : Nat → List Nat) (time : Nat) (order : List Nat) (state : StoredMachine.State Nat) :
    PaperRecordingWordSource.replayBase succ time order state.base=
      (PaperRecordingRun.replay succ time order state).value.map StoredMachine.State.base :=
  (PaperRecordingWordSource.replay_base succ time order state).symm

end DynamicLexBFS.PaperRecordingWordReplay
