module
public import PaperRecordingWordSeed

@[expose] public section

namespace DynamicLexBFS.PaperRecordingWordSearch
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperMachineWord
open PaperRecordingWordStep

def search (width bits : Nat) (graph : PaperRecordingWordGraph.Graph) (r : Nat) (V order : List Nat) : Program width (Option (Nat × Nat)) :=
  charge 64 (bind (PaperRecordingWordSeed.create width bits r V) (fun regs =>
    PaperRecordingWordReplay.replay width bits graph 1 order regs.1 regs.2))

theorem source_search (succ : Nat → List Nat) (r : Nat) (V order : List Nat) :
    (PaperRecordingRun.search succ r V order).value.map StoredMachine.State.base=
      PaperRecordingWordSource.replayBase succ 1 order (PaperRecordingSeed.create r V).value.1 := by
  exact PaperRecordingWordSource.replay_base succ 1 order ⟨(PaperRecordingSeed.create r V).value.1,fun _ => false⟩

theorem search_correct {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph) (succ : Nat → List Nat)
    (r : Nat) (V order : List Nat) (c : Cursor) (hg : PaperRecordingWordGraph.Rep bits graph succ)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hr : PaperMemberWordModel.Vertex bits r)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) (ho : ∀ v,v∈order → PaperMemberWordModel.Vertex bits v)
    (htime : 1+order.length<2^bits) (hnext : 2*(order.length+NamedReplay.rowWork succ order)+8<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (NamedReplay.rowWork succ order+4)) :
    let view := meaning (search width bits graph r V order) c []
    Model bits view ((PaperRecordingRun.search succ r V order).value.map StoredMachine.State.base) ∧
    view.words≤2097152*(V.length+order.length+NamedReplay.rowWork succ order+1) ∧
    view.calls≤16384*(V.length+order.length+NamedReplay.rowWork succ order+1) := by
  let firstSource := (PaperRecordingSeed.create r V).value.1
  let first := meaning (PaperRecordingWordSeed.create width bits r V) c []
  have hf := PaperRecordingWordSeed.create_correct bits r V c hw hsize hr hv
  have hcount := PaperRecordingWordSeed.create_counters r V
  have hn : firstSource.certificate.next+2*(order.length+NamedReplay.rowWork succ order)+4<2^bits := by
    change firstSource.certificate.next≤4 ∧ firstSource.nextSlot≤3 at hcount;omega
  have hs : PaperMemberWordModel.Cell bits (firstSource.nextSlot+NamedReplay.rowWork succ order+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by change firstSource.certificate.next≤4 ∧ firstSource.nextSlot≤3 at hcount;omega) hslot
  have ht := PaperRecordingWordReplay.replay_correct bits graph succ 1 order first.records firstSource first.cursor hg hf.1.represented hf.1.closed hw hsize ho htime hn hs
  simp only [search,meaning_charge,meaning_bind]
  rw [hf.1.answer,source_search]
  refine ⟨ht.1,?_,?_⟩
  · change first.words+(meaning (PaperRecordingWordReplay.replay width bits graph 1 order firstSource.certificate.next firstSource.nextSlot) first.cursor first.records).words+64≤
      2097152*(V.length+order.length+NamedReplay.rowWork succ order+1)
    have hfw : first.words≤65536*(V.length+1) := hf.2.1
    have htw := ht.2.1
    omega
  · change first.calls+(meaning (PaperRecordingWordReplay.replay width bits graph 1 order firstSource.certificate.next firstSource.nextSlot) first.cursor first.records).calls≤
      16384*(V.length+order.length+NamedReplay.rowWork succ order+1)
    have hfc : first.calls≤8192*(V.length+1) := hf.2.2
    have htc := ht.2.2
    omega

theorem search_mean {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph) (succ : Nat → List Nat)
    (r : Nat) (V order : List Nat) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) []) (hcursor : ∀ seed,(old seed).cursor=c)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hr : PaperMemberWordModel.Vertex bits r) (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (ho : ∀ v,v∈order → PaperMemberWordModel.Vertex bits v) (htime : 1+order.length<2^bits)
    (hnext : 2*(order.length+NamedReplay.rowWork succ order)+8<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (NamedReplay.rowWork succ order+4))
    (hroom : 16384*(V.length+order.length+NamedReplay.rowWork succ order+1)<2^(width-2)) :
    let p := search width bits graph r V order
    let spec := meaning p c []
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧ (run seed p (old seed)).value.1=spec.answer) ∧
    Model bits spec ((PaperRecordingRun.search succ r V order).value.map StoredMachine.State.base) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
      8589934592*(V.length+order.length+NamedReplay.rowWork succ order+1)*PaperAffineHash.samples width := by
  have hp := search_correct bits graph succ r V order c hg hw hsize hr hv ho htime hnext hslot
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (search width bits graph r V order) old c [] hdict hcursor
    (by have hb := hp.2.2;change 0+_ < _;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1⟩,hp.1,?_⟩
  have hb : (meaning (search width bits graph r V order) c []).words+
      262144*((meaning (search width bits graph r V order) c []).calls+1)≤
      8589934592*(V.length+order.length+NamedReplay.rowWork succ order+1) := by
    have hw' := hp.2.1;have hc' := hp.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperRecordingWordSearch
