module
public import PaperInitialIndex
public import PaperPositionWordProgram
public import PaperTreeWordState

@[expose] public section

set_option maxHeartbeats 1000000

/-! The position phase of the frozen complete D3 initializer. The same
computed order is consumed by the existing writes; fresh state, returned
dictionary, cursor, exact positions, growth and expectation are conclusions. -/
namespace DynamicLexBFS.PaperInitializerIndex
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperVerifierMeter

theorem positions {width : Nat} (bits : Nat) (order : List Nat) (fresh : Table)
    (hw : 2*bits+2≤width) (labels : ∀ v,v∈order → v<2^bits)
    (timeRoom : 1+order.length≤2^width) (room : order.length<2^(width-2)) :
    let client := PaperPositionWordProgram.writes width bits 1 order []
    let spec := meaning client ⟨0,0⟩ []
    PaperPositionWordModel.Rep bits spec.records (GlobalOrder.create order).1.position ∧
      spec.records.length≤order.length ∧
      (∀ seed,PaperLinearDictionary.Model seed
          (run seed client (PaperLinearHistory.create fresh).value).value.2 spec.records ∧
        (run seed client (PaperLinearHistory.create fresh).value).value.2.cursor=spec.cursor) ∧
      PaperAffineHash.mean (fun seed => units (run seed client (PaperLinearHistory.create fresh).value))≤
        1048576*(order.length+1)*PaperAffineHash.samples width := by
  let client := PaperPositionWordProgram.writes width bits 1 order []
  let spec := meaning client ⟨0,0⟩ []
  have empty : PaperPositionWordModel.Rep bits [] (fun _ => none) := fun _ _ => rfl
  have view := PaperPositionWordProgram.writes_meaning bits 1 order [] ⟨0,0⟩ [] (fun _ => none)
    empty hw labels (by intro v h;cases h) timeRoom
  have calls : spec.calls=order.length := by simpa only [List.length_nil,Nat.add_zero] using view.2.1
  have words : spec.words=16*order.length+24 := by
    simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero] using view.2.2
  have executed := PaperRequestMean.correct_mean (by omega : 2≤width) client
    (fun _ => (PaperLinearHistory.create fresh).value) ⟨0,0⟩ []
    (fun seed => PaperLinearHistory.create_correct seed fresh) (fun _ => rfl)
    (by change 0+spec.calls<2^(width-2);rw [calls];simpa only [Nat.zero_add] using room)
  have growth := PaperTreeWordState.client_growth client ⟨0,0⟩ []
    (PaperLinearHistory.create_correct (PaperAffineHash.sample width 0 0) fresh).words
  refine ⟨?_,?_,fun seed => ⟨(executed.1 seed).1,(executed.1 seed).2.2⟩,?_⟩
  · have source := congrArg Prod.fst (PaperPositionOps.write_loop_refines (fun _ => none) 1 order)
    change (PaperPositionOps.writeLoop (fun _ => none) 1 order).cells=
      (PositionStore.writeFrom (fun _ => none) 1 order).1 at source
    simpa only [PaperPositionOps.clearLoop,source,GlobalOrder.create,PositionStore.create] using view.1
  · change spec.records.length≤[].length+spec.calls at growth
    simpa only [List.length_nil,Nat.zero_add,calls] using growth
  · have scalar : spec.words+262144*(spec.calls+1)≤1048576*(order.length+1) := by
      rw [words,calls];omega
    exact Nat.le_trans executed.2 (Nat.mul_le_mul_right _ scalar)

theorem native (order V : List Nat) :
    (PaperActiveOrder.append (IndexedLinks.empty none) order).value=(GlobalOrder.create order).1.links ∧
      (PaperOuterModel.rankWrite (fun _ => none) 1 order).value=(RankStore.create order).1 ∧
      (PaperRecordingRecord.count order).value=(GlobalOrder.create order).1.count ∧
      (PaperRecordingRecord.count V).value=V.length := by
  have links := PaperActiveOrder.append_refines (IndexedLinks.empty none) order
  have rank := PaperOuterModel.rankWrite_refines (fun _ => none) 1 order
  have counted := PaperRecordingRecord.count_refines order
  have registered := PaperRecordingRecord.count_refines V
  have countOrder := GraphMeasure.count_correct_cost order
  have countV := GraphMeasure.count_correct_cost V
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [GlobalOrder.create,OrderLinks.create] using links.1
  · simpa only [RankStore.create] using rank.1
  · simpa only [GlobalOrder.create,countOrder] using counted.1
  · simpa only [countV] using registered.1

end DynamicLexBFS.PaperInitializerIndex
