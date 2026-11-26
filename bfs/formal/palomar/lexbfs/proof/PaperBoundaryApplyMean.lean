module
public import PaperBoundarySurgeryMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Consume the already executed discovery result, then perform actual
surgery and paid ordered row splicing. The complete caller proves that this
argument is the discovery's returned value; no second discovery is executed. -/
namespace DynamicLexBFS.PaperBoundaryApplyMean
open History CertificateHeap CertificateContext PaperHashBuckets PaperLinearCursor PaperLeafFringeMean PaperBoundaryForkMean

def apply {width : Nat} (bits next slot : Nat) (rows : List (Nat × List Nat)) (ins : Bool) (pivot y time : Nat)
    (found : Option ((Nat × MemberLists.CellEvent Nat) × List Nat)) (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result PaperBoundarySurgeryMean.Output :=
  match found with
  | none => ⟨⟨rows,⟨next,slot,old⟩⟩,64,0⟩
  | some ((handle,event),oldSlots) =>
    let changed := PaperBoundarySurgeryMean.surgery bits next slot handle ins pivot y time event seed old
    let spliced := PaperBoundarySplice.replace oldSlots changed.value.rows rows
    ⟨⟨spliced.value,changed.value.registers⟩,PaperVerifierMeter.units changed+spliced.words+128,0⟩

theorem apply_mean {width : Nat} (bits : Nat) (state : CollapseView.State Nat) (partition : IndexedRefinement.State Nat)
    (cells : Nat → List Nat) (shape : Shape Nat) (ins : Bool) (pivot y time : Nat) (A : Nat → Bool)
    (hm : CollapseView.Model state cells shape)
    (hclass : BoundaryClassified.Classified pivot time A (interpret cells shape))
    (hy : y∈(fringe (interpret cells shape)).flatten) (ha : A y = !ins)
    (hz : ∀ c,c∈(CutContext.liveCells cells shape).map Prod.fst → 0<c)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hrep : PaperMachineWord.Rep bits records (CollapseView.join state partition))
    (hc : PaperMachineWord.Closed bits (CollapseView.join state partition))
    (hd : PaperPositionWordModel.Rep bits doneRecords state.stores.done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hnext : state.nextNode+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+2)) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hroom : records.length+64<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    let rows := CutContext.liveCells cells shape
    let found := PaperBoundaryQuery.source state rows pivot y time
    let source := BoundaryAssemble.assemble state rows ins pivot y time
    ∃ nr dr nc nd newCells newShape,
      (∀ seed,Models seed nr dr nc nd
          (apply bits state.nextNode state.nextSlot rows ins pivot y time found seed (old seed)).value.registers.banks ∧
        (apply bits state.nextNode state.nextSlot rows ins pivot y time found seed (old seed)).value.rows=source.rows ∧
        (apply bits state.nextNode state.nextSlot rows ins pivot y time found seed (old seed)).value.registers.nextNode=source.state.nextNode ∧
        (apply bits state.nextNode state.nextSlot rows ins pivot y time found seed (old seed)).value.registers.nextSlot=source.state.nextSlot) ∧
      Post bits records doneRecords nr dr source.state partition 40 ∧
      BoundaryAssemble.Result state cells shape ins pivot y time source newCells newShape ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (apply bits state.nextNode state.nextSlot rows ins pivot y time found seed (old seed)))≤
        1099511627776*((fringe (interpret cells shape)).flatten.length+1)*PaperAffineHash.samples width := by
  let rows := CutContext.liveCells cells shape
  let source := BoundaryAssemble.assemble state rows ins pivot y time
  obtain ⟨ctx,fragment,event,hshape,he,hEvent,hmember,hsep,hfind,_⟩ :=
    BoundaryLocate.locate_correct_cost state cells shape pivot y time A hm hclass hy
  have localModel : CollapseView.Model state cells (plug ctx fragment) := hshape ▸ hm
  have find : (BoundaryLocate.locate state rows pivot y time).1=some (root fragment,event) := hfind
  have side := BoundaryClassified.event_side ins A y event hEvent hmember ha
  have slotsRead := BoundarySlots.read_correct_cost state cells ctx fragment pivot time event localModel he
  have located : PaperBoundaryQuery.source state rows pivot y time=some ((root fragment,event),CertificateHeap.slots fragment) := by
    unfold PaperBoundaryQuery.source
    rw [(PaperBoundaryLocate.locate_refines state rows pivot y time).1,find]
    simp only [Option.map_some,(PaperBoundaryLocate.slots_refines state (root fragment)).1,slotsRead.1]
  obtain ⟨nr,dr,nc,nd,_,_,post,stable,localResult,mean⟩ := PaperBoundarySurgeryMean.surgery_mean bits state partition cells ctx fragment
    ins pivot y time event localModel he side records doneRecords cc dc old hold hrep hc hd hw hsize hnext hslot hpivot htime hroom droom
  let a := fun seed => PaperBoundarySurgeryMean.surgery bits state.nextNode state.nextSlot (root fragment) ins pivot y time event seed (old seed)
  let changed := BoundaryLocal.surgery state (root fragment) ins pivot y time event
  let spliced := PaperBoundarySplice.replace (CertificateHeap.slots fragment) changed.rows rows
  have spliceValue := (PaperBoundarySplice.replace_refines (CertificateHeap.slots fragment) changed.rows rows).1
  have freshCount := BoundaryRowsCorrect.replacement_bound state cells ctx fragment ins pivot y time event changed _ _ localResult
  have rowsCount : rows.length≤(fringe (interpret cells shape)).flatten.length := by
    have h := BoundaryProgram.rows_count rows (fun row hr => (CutContext.live_cell_contents cells shape row hr).2)
    rw [CutContext.live_cells_fringe] at h
    exact h
  have spliceBound : spliced.words≤4096*(fringe (interpret cells shape)).flatten.length+1600 := by
    have h := (PaperBoundarySplice.replace_refines (CertificateHeap.slots fragment) changed.rows rows).2
    have b := BoundarySplice.replace_bound (CertificateHeap.slots fragment) changed.rows rows (by rw [←slotsRead.1];exact slotsRead.2.2)
    change spliced.words+spliced.requests≤512*(BoundarySplice.replace (CertificateHeap.slots fragment) changed.rows rows).2+64 at h
    omega
  have mass : (MemberLists.contents event).length≤(fringe (interpret cells shape)).flatten.length := by
    have h := BoundaryProgram.fill_active_bound cells ctx (interpret cells fragment)
    rw [←interpret_plug,←hshape,he,BoundaryProgram.embed_active] at h
    exact h
  have sourceState : source.state=changed.state := by simp only [source,BoundaryAssemble.assemble,find] <;> rfl
  have sourceRows : source.rows=spliced.value := by
    simp only [source,BoundaryAssemble.assemble,find,slotsRead.1]
    exact spliceValue.symm
  have execution : ∀ seed,apply bits state.nextNode state.nextSlot rows ins pivot y time
      (PaperBoundaryQuery.source state rows pivot y time) seed (old seed)=
      ⟨⟨spliced.value,(a seed).value.registers⟩,PaperVerifierMeter.units (a seed)+spliced.words+128,0⟩ := by
    intro seed
    unfold PaperBoundaryApplyMean.apply
    rw [located]
    change (let out := PaperBoundarySplice.replace (CertificateHeap.slots fragment) (a seed).value.rows rows
      ;(⟨⟨out.value,(a seed).value.registers⟩,PaperVerifierMeter.units (a seed)+out.words+128,0⟩ :
        PaperVerifierMeter.Result PaperBoundarySurgeryMean.Output))=_
    rw [(post seed).2.1]
  obtain ⟨newCells,newShape,result⟩ := BoundaryAssemble.assemble_correct_cost state cells shape ins pivot y time A hm hclass hy ha hz
  refine ⟨nr,dr,nc,nd,newCells,newShape,?_,?_,result,?_⟩
  · intro seed;rw [execution seed]
    exact ⟨(post seed).1,sourceRows.symm,
      (post seed).2.2.1.trans (congrArg CollapseView.State.nextNode sourceState.symm),
      (post seed).2.2.2.trans (congrArg CollapseView.State.nextSlot sourceState.symm)⟩
  · rw [sourceState];exact stable
  · have cost : (fun seed => PaperVerifierMeter.units (apply bits state.nextNode state.nextSlot rows ins pivot y time
        (PaperBoundaryQuery.source state rows pivot y time) seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+spliced.words+128) := by
      funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,PaperAffineHash.mean_constant]
    rw [Nat.mul_comm (PaperAffineHash.samples width) spliced.words]
    have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤
        274877906944*((MemberLists.contents event).length+1)*PaperAffineHash.samples width := mean
    have bound : 274877906944*((MemberLists.contents event).length+1)+spliced.words+128≤
        1099511627776*((fringe (interpret cells shape)).flatten.length+1) := by omega
    have final := Nat.mul_le_mul_right (PaperAffineHash.samples width) bound
    simp only [Nat.add_mul] at final
    omega

end DynamicLexBFS.PaperBoundaryApplyMean
