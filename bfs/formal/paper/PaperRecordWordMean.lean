module
public import PaperRecordWordProgram

@[expose] public section

namespace DynamicLexBFS.PaperRecordWordMean
open History Completion PaperHashBuckets PaperLinearCursor PaperRequestProgram

theorem record_mean {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) []) (hcursor : ∀ seed,(old seed).cursor=c)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v)
    (hmargin : 2*(V.length+Size.arcs E V+4)<2^bits)
    (hroom : 65536*(V.length+Size.arcs E V+1)<2^(width-2)) :
    let p := PaperRecordWordProgram.record width bits graph r V order
    let spec := meaning p c []
    ∃ actual,Equiv actual (History.run E 1 order (Size.initial r V)) ∧
      TreeCompare.weight actual≤3*V.length+2*Size.arcs E V+3 ∧
      spec.answer=(PaperRecordingRecord.record succ r V order).value ∧
      (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
        (run seed p (old seed)).value.1=some actual) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤
        34359738368*(V.length+Size.arcs E V+1)*PaperAffineHash.samples width := by
  have hp := PaperRecordWordProgram.record_correct bits graph E succ r V order c hr hn hc ho ha hs hg hw hv hmargin
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width)
    (PaperRecordWordProgram.record width bits graph r V order) old c [] hdict hcursor (by have hb := hp.2.2.2;change 0+_ < _;omega)
  obtain ⟨actual,ha',he,hw'⟩ := hp.2.1
  refine ⟨actual,he,hw',hp.1,fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans ha'⟩,?_⟩
  have hb : (meaning (PaperRecordWordProgram.record width bits graph r V order) c []).words+
      262144*((meaning (PaperRecordWordProgram.record width bits graph r V order) c []).calls+1)≤
      34359738368*(V.length+Size.arcs E V+1) := by
    have hwords := hp.2.2.1;have hcalls := hp.2.2.2;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperRecordWordMean
