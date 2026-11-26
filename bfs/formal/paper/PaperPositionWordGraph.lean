module
public import PaperPositionWordProgram
public import PaperPositionGraph

@[expose] public section

/-! Instantiate the SAME concrete deferred position program on the actual
stored graph update. Output membership and suffix multiplicities are derived
from the joint invariant. Numeric word-domain hypotheses remain explicit;
no desired suffix cost or correct next graph is supplied. -/
namespace DynamicLexBFS.PaperPositionWordGraph
open Completion PaperHashBuckets PaperAffineHash PaperLinearCursor PaperLinearDictionary
open PaperRequestProgram PaperPositionWordModel PaperVerifierMeter

theorem actual_update_position {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre post : List Nat) (state : PaperLexCore.State Nat)
    (hm : PaperLexCore.Model E r V (pre++pivot::post) state) (succ pred : Nat → List Nat)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[pivot]) (ha : E pivot y= !ins)
    (hsucc : ∀ v w,w∈succ v ↔ Dynamic.update ins E pivot y v w=true) (hsn : ∀ v,(succ v).Nodup)
    (hpred : ∀ v p,p∈pred v ↔ Dynamic.update ins E pivot y p v=true) (hclosed : Closed (Dynamic.update ins E pivot y) V)
    (c : Cursor) (records : List Entry) (old : Seed width → State)
    (hdict : ∀ seed,Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hrep : Rep bits records state.base.base.core.globalOrder.position)
    (hbits : 2*bits+2≤width) (hkeys : ∀ v,v∈V → v<2^bits) (hvalues : V.length+1≤2^width)
    (hroom : records.length+2*(remaining V (pre++[pivot])).length<2^(width-2)) :
    let out := PaperLexCore.update ins E r pivot y V pre post state hm succ pred
    let program := PaperPositionWordProgram.finish width bits (pre.length+1) out.suffix out.deleted
    let spec := meaning program c records
    (∀ seed,Model seed (run seed program (old seed)).value.2 spec.records) ∧
    Rep bits spec.records out.state.base.base.core.globalOrder.position ∧
    mean (fun seed => units (run seed program (old seed)))≤
      1048576*((remaining V (pre++[pivot])).length+1)*samples width := by
  let out := PaperLexCore.update ins E r pivot y V pre post state hm succ pred
  have hcorrect := PaperLexCore.update_correct_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hnew := hcorrect.1.core.core.core.core.rooted
  have hold := hm.core.core.core.core.rooted
  have holdClosed := PaperRankGraph.old_closed ins E pivot y V hy hclosed
  have hskeys : ∀ v,v∈out.suffix → v<2^bits := by
    intro v hv
    apply hkeys v
    apply reachable_in (Dynamic.update ins E pivot y) r V hclosed hr v
    apply (hnew.2.2.1 v).mpr
    exact List.mem_append_right _ hv
  have hdkeys : ∀ v,v∈out.deleted → v<2^bits := by
    intro v hv
    have hemit := hcorrect.2.2.1
    change out.deleted=post.reverse.filter (fun v => !out.state.base.base.core.machine.visited v) at hemit
    rw [hemit] at hv
    have hpost : v∈post := by simpa only [List.mem_reverse] using (List.mem_filter.mp hv).1
    apply hkeys v
    apply reachable_in E r V holdClosed hr v
    apply (hold.2.2.1 v).mpr
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost)
  have hlen := PaperRankGraph.rooted_length (Dynamic.update ins E pivot y) r V _ hr hclosed hnew
  have htime : pre.length+1+1+out.suffix.length≤2^width := by
    simp only [List.length_append,List.length_singleton] at hlen
    change pre.length+1+out.suffix.length≤V.length at hlen
    omega
  have hreal := PaperPositionGraph.update_position_realized ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hclosed
  have hmets := PaperPositionOps.finish_metrics state.base.base.core.globalOrder.position
    (pre.length+1) out.suffix out.deleted
  have hwords : 16*out.suffix.length+12*out.deleted.length+24≤28*(remaining V (pre++[pivot])).length+24 := by
    rw [←hmets.1];exact hreal.2.2.2.2.2.1
  have hcalls : out.suffix.length+out.deleted.length≤2*(remaining V (pre++[pivot])).length := by
    rw [←hmets.2.1,←hmets.2.2];exact hreal.2.2.2.2.2.2.1
  have hout := PaperPositionWordProgram.correct_mean bits (pre.length+1) out.suffix out.deleted c records
    state.base.base.core.globalOrder.position old hdict hcursor hrep hbits hskeys hdkeys htime (by omega)
  refine ⟨hout.1,?_,?_⟩
  · rw [←hreal.2.1];exact hout.2.1
  · have hbound : 16*out.suffix.length+12*out.deleted.length+24+262144*(out.suffix.length+out.deleted.length+1)≤
        1048576*((remaining V (pre++[pivot])).length+1) := by omega
    exact Nat.le_trans hout.2.2 (Nat.mul_le_mul_right (samples width) hbound)

end DynamicLexBFS.PaperPositionWordGraph
