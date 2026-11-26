module
public import PaperBoundaryForkMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! All four boundary-list cases, actual destructive collapse and optional
same-root fork. The old embedded-event model supplies the bounded fragment;
the returned collapse banks enter the fork. No future representation or
desired traversal/cost bound is a premise. -/
namespace DynamicLexBFS.PaperBoundarySurgeryMean
open History CertificateHeap CertificateContext PaperHashBuckets PaperLinearCursor PaperLeafFringeMean PaperBoundaryForkMean

structure Output where
  rows : List (Nat × List Nat)
  registers : Registers

def surgery {width : Nat} (bits next slot target : Nat) (ins : Bool) (pivot y time : Nat)
    (event : MemberLists.CellEvent Nat) (seed : PaperAffineHash.Seed width) (old : Banks) : PaperVerifierMeter.Result Output :=
  let held := PaperBoundaryRows.edit ins y event
  let cleared := PaperCollapseMean.collapse bits next target slot seed old
  match held.value with
  | .unsplit C => ⟨⟨BoundaryLocal.row slot C,⟨next,slot+1,cleared.value⟩⟩,held.words+PaperVerifierMeter.units cleared+128,0⟩
  | .split H M =>
    let recorded := PaperBoundaryForkMean.fork bits next (slot+1) target slot pivot time seed cleared.value
    let rows := PaperBoundaryRows.append (BoundaryLocal.row (slot+1) H) (BoundaryLocal.row slot M)
    ⟨⟨rows.value,recorded.value⟩,held.words+PaperVerifierMeter.units cleared+PaperVerifierMeter.units recorded+rows.words+128,0⟩

theorem cell_next (bits slot : Nat) (h : PaperMemberWordModel.Cell bits (slot+2)) :
    PaperMemberWordModel.Cell bits slot ∧ PaperMemberWordModel.Cell bits (slot+1) := by
  change 2*(slot+2)<2^bits at h
  constructor
  · change 2*slot<2^bits;omega
  · change 2*(slot+1)<2^bits;omega

theorem surgery_mean {width : Nat} (bits : Nat) (state : CollapseView.State Nat) (partition : IndexedRefinement.State Nat)
    (cells : Nat → List Nat) (ctx : Context Nat) (fragment : Shape Nat) (ins : Bool) (pivot y time : Nat)
    (event : MemberLists.CellEvent Nat) (hm : CollapseView.Model state cells (plug ctx fragment))
    (he : interpret cells fragment=embed pivot time event) (hs : BoundaryLocal.Side ins y event)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (hc : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (hd : PaperPositionWordModel.Rep bits doneRecords state.stores.done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hnext : state.nextNode+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+2)) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hroom : records.length+64<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    let source := BoundaryLocal.surgery state (root fragment) ins pivot y time event
    ∃ nr dr nc nd newCells newShape,
      (∀ seed,Models seed nr dr nc nd
          (surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)).value.registers.banks ∧
        (surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)).value.rows=source.rows ∧
        (surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)).value.registers.nextNode=source.state.nextNode ∧
        (surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)).value.registers.nextSlot=source.state.nextSlot) ∧
      Post bits records doneRecords nr dr source.state partition 40 ∧
      BoundaryLocal.Result state cells ctx fragment ins pivot y time event source newCells newShape ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)))≤
        274877906944*((MemberLists.contents event).length+1)*PaperAffineHash.samples width := by
  let source := BoundaryLocal.surgery state (root fragment) ins pivot y time event
  let held := PaperBoundaryRows.edit ins y event
  have listCorrect := BoundaryLists.edit_correct_cost ins y event
  have edited := (PaperBoundaryRows.edit_refines ins y event).1
  have members : (MemberLists.contents (BoundaryLists.edit ins y event).1).Perm (vertices (interpret cells fragment)) := by
    rw [listCorrect.1,he,embed_vertices]
    exact BoundaryLocal.edit_preserves ins y event hs
  have clearModel := CollapseView.collapse_correct_cost state cells ctx fragment _ hm members
  have target : root fragment<2^bits := Nat.lt_trans
    (hm.stored.bounded (root fragment) ((mem_handles_plug ctx fragment _).mpr (Or.inr (root_member fragment))))
    (by change state.nextNode<2^bits;omega)
  let a := fun seed => PaperCollapseMean.collapse bits state.nextNode (root fragment) state.nextSlot seed (old seed)
  obtain ⟨ar,ad,ac,adc,postA,stableA,meanA⟩ := PaperCollapseMean.collapse_mean bits state.nextNode (root fragment) state.nextSlot
    state.stores records doneRecords cc dc old hold ⟨hrep.certificate,hrep.map,hd⟩ hc.certificate (by omega) hsize target
    (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) (by omega) droom
  let middle := (CollapseView.collapse state (root fragment)).1
  let next := fun seed => (a seed).value
  have middleRep : PaperMachineWord.Rep bits ar (CollapseView.join middle partition) :=
    ⟨PaperCutMeanDomains.partition_frame bits records ar partition hrep.partition hsize stableA.frame,
      stableA.represented.heap,stableA.represented.cell⟩
  have middleClosed : PaperMachineWord.Closed bits (CollapseView.join middle partition) :=
    ⟨hc.partition,hc.cells,stableA.heap_closed,
      PaperBoundaryQuery.model_cell_closed bits middle _ _ clearModel.1 (by change state.nextNode<2^bits;omega),
      by change state.nextNode<2^bits;omega,(cell_next bits state.nextSlot hslot).2⟩
  have heldBound : held.words≤1536*(MemberLists.contents event).length+2624 := by
    have h := (PaperBoundaryRows.edit_refines ins y event).2
    change held.words+held.requests≤512*(BoundaryLists.edit ins y event).2+64 at h
    have hcost := listCorrect.2
    omega
  have clearBound : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤68719476736*PaperAffineHash.samples width := by
    have nodes := BoundaryLocal.event_nodes cells fragment pivot time event he
    have cost := clearModel.2
    change (CertificateCollapse.collapse state.nextNode (root fragment) state.nextSlot state.stores).2+3≤4*(handles fragment).length+7 at cost
    have coefficient : 2147483648*((CertificateCollapse.collapse state.nextNode (root fragment) state.nextSlot state.stores).2+1)≤68719476736 := by omega
    exact Nat.le_trans meanA (Nat.mul_le_mul_right (PaperAffineHash.samples width) coefficient)
  obtain ⟨newCells,newShape,result⟩ := BoundaryLocal.surgery_correct_cost state cells ctx fragment ins pivot y time event hm he hs
  cases hv : (BoundaryLists.edit ins y event).1 with
  | unsplit C =>
    have execution : ∀ seed,surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)=
        ⟨⟨BoundaryLocal.row state.nextSlot C,⟨state.nextNode,state.nextSlot+1,(a seed).value⟩⟩,
          held.words+PaperVerifierMeter.units (a seed)+128,0⟩ := by
      intro seed;rw [surgery,edited,hv]
    have same : (BoundaryLocal.surgery state (root fragment) ins pivot y time event).state=middle := by
      simp only [BoundaryLocal.surgery,hv] <;> rfl
    refine ⟨ar,ad,ac,adc,newCells,newShape,?_,?_,result,?_⟩
    · intro seed;rw [execution seed]
      refine ⟨postA seed,by simp only [BoundaryLocal.surgery,hv],?_,?_⟩
      · change state.nextNode=(BoundaryLocal.surgery state (root fragment) ins pivot y time event).state.nextNode
        rw [same];rfl
      · change state.nextSlot+1=(BoundaryLocal.surgery state (root fragment) ins pivot y time event).state.nextSlot
        rw [same];rfl
    · change Post bits records doneRecords ar ad source.state partition 40
      change Post bits records doneRecords ar ad (BoundaryLocal.surgery state (root fragment) ins pivot y time event).state partition 40
      rw [same]
      exact ⟨middleRep,middleClosed,stableA.represented.done,by have h:=stableA.certificate_length;omega,stableA.done_length⟩
    · have cost : (fun seed => PaperVerifierMeter.units (surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)))=
          (fun seed => held.words+PaperVerifierMeter.units (a seed)+128) := by
        funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,PaperAffineHash.mean_constant]
      rw [Nat.mul_comm (PaperAffineHash.samples width) held.words]
      have bound : held.words+68719476736+128≤274877906944*((MemberLists.contents event).length+1) := by omega
      have final := Nat.mul_le_mul_right (PaperAffineHash.samples width) bound
      simp only [Nat.add_mul] at final
      omega
  | split H M =>
    obtain ⟨br,bc,postB,stableB,meanB⟩ := fork_mean bits (root fragment) state.nextSlot pivot time middle partition ar ad ac adc next
      postA middleRep middleClosed stableA.represented.done hw hsize target
      (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) hnext hslot hpivot htime
      (by have h:=stableA.certificate_length;omega)
    let b := fun seed => PaperBoundaryForkMean.fork bits state.nextNode (state.nextSlot+1) (root fragment) state.nextSlot pivot time seed (next seed)
    let rows := PaperBoundaryRows.append (BoundaryLocal.row (state.nextSlot+1) H) (BoundaryLocal.row state.nextSlot M)
    have rowBound : rows.words≤192 := by
      have h := (PaperBoundaryRows.append_refines (BoundaryLocal.row (state.nextSlot+1) H) (BoundaryLocal.row state.nextSlot M)).2
      have l := PaperBoundarySurgery.row_length (state.nextSlot+1) H
      have ha := (BoundaryLists.append_correct_cost (BoundaryLocal.row (state.nextSlot+1) H) (BoundaryLocal.row state.nextSlot M)).2
      change rows.words+rows.requests≤128*(BoundaryLists.append (BoundaryLocal.row (state.nextSlot+1) H) (BoundaryLocal.row state.nextSlot M)).2+64 at h
      omega
    have rowsValue : rows.value=BoundaryLocal.row (state.nextSlot+1) H++BoundaryLocal.row state.nextSlot M :=
      (PaperBoundaryRows.append_refines _ _).1.trans (BoundaryLists.append_correct_cost _ _).1
    have execution : ∀ seed,surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)=
        ⟨⟨rows.value,(b seed).value⟩,held.words+PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+rows.words+128,0⟩ := by
      intro seed;rw [surgery,edited,hv]
    have same : (BoundaryLocal.surgery state (root fragment) ins pivot y time event).state=
        (PaperBoundarySurgery.fork middle (root fragment) state.nextSlot pivot time).value := by
      simp only [BoundaryLocal.surgery,hv,(PaperBoundarySurgery.fork_refines middle (root fragment) state.nextSlot pivot time).1] <;> rfl
    refine ⟨br,ad,bc,adc,newCells,newShape,?_,?_,result,?_⟩
    · intro seed;rw [execution seed]
      have h := postB seed
      refine ⟨h.1,by simp only [BoundaryLocal.surgery,hv,rowsValue,CollapseView.collapse],?_,?_⟩
      · change (b seed).value.nextNode=(BoundaryLocal.surgery state (root fragment) ins pivot y time event).state.nextNode
        rw [same];exact h.2.1
      · change (b seed).value.nextSlot=(BoundaryLocal.surgery state (root fragment) ins pivot y time event).state.nextSlot
        rw [same];exact h.2.2
    · change Post bits records doneRecords br ad (BoundaryLocal.surgery state (root fragment) ins pivot y time event).state partition 40
      rw [same]
      exact ⟨stableB.represented,stableB.closed,stableB.done,by have h1:=stableA.certificate_length;have h2:=stableB.certificate_length;omega,stableA.done_length⟩
    · have cost : (fun seed => PaperVerifierMeter.units (surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)))=
          (fun seed => held.words+PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+rows.words+128) := by
        funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
        PaperAffineHash.mean_constant,PaperAffineHash.mean_constant,PaperAffineHash.mean_constant]
      rw [Nat.mul_comm (PaperAffineHash.samples width) held.words,Nat.mul_comm (PaperAffineHash.samples width) rows.words]
      have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤33554432*PaperAffineHash.samples width := meanB
      have bound : held.words+68719476736+33554432+rows.words+128≤274877906944*((MemberLists.contents event).length+1) := by omega
      have final := Nat.mul_le_mul_right (PaperAffineHash.samples width) bound
      simp only [Nat.add_mul] at final
      omega

end DynamicLexBFS.PaperBoundarySurgeryMean
