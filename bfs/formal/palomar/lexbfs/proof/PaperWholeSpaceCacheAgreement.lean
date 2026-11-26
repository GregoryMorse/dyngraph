module
public import PaperWholeSpaceSearchAgreement
public import PaperCacheNormSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-! LEX:extra:cache and LEX:thm:correct. The walks see the same live
heap, and normalizing the rightmost leaf keeps both continuations related. -/
namespace DynamicLexBFS.PaperWholeSpaceCacheAgreement
open History CertificateHeap PaperWholeSpaceStoredFinish PaperWholeSpaceSweep

theorem walks_agree (l r : LeafMachine.State Nat) (same : Common l r) (T fuel oldTip anchor : Nat) :
    PaperActiveCache.ascend l.base.certificate.heap T fuel oldTip =
      PaperActiveCache.ascend r.base.certificate.heap T fuel oldTip ∧
    PaperActiveCache.descend l.base.certificate.heap fuel anchor =
      PaperActiveCache.descend r.base.certificate.heap fuel anchor := by
  rw [same.fields.certificate]
  exact ⟨rfl,rfl⟩

private theorem zero_fields (l r : LeafMachine.State Nat) (same : Common l r) (tip : Nat) :
    let a := (PaperCacheNormalize.atZero l tip).state
    let b := (PaperCacheNormalize.atZero r tip).state
    SameFields a.base b.base ∧ a.visited=b.visited ∧ a.done=b.done := by
  have view : CollapseView.ofMachine l.base l.done = CollapseView.ofMachine r.base r.done := by
    simp only [CollapseView.ofMachine,same.fields.certificate,same.fields.map,same.fields.slot,same.done]
  have result := congrArg (fun v : CollapseView.State Nat => (CollapseView.collapse v tip).1) view
  exact ⟨⟨same.fields.members,congrArg CollapseView.certificate result,
    congrArg (fun v => v.stores.cell) result,congrArg (fun v => v.nextSlot) result⟩,
    same.visited,congrArg (fun v => v.stores.done) result⟩

private theorem normalize_fields (l r : LeafMachine.State Nat) (same : Common l r) (tip : Nat) :
    let a := (PaperCacheNormalize.normalize l tip).state
    let b := (PaperCacheNormalize.normalize r tip).state
    SameFields a.base b.base ∧ a.visited=b.visited ∧ a.done=b.done := by
  have heap : l.base.certificate.heap tip = r.base.certificate.heap tip :=
    congrArg (fun h => h.heap tip) same.fields.certificate
  have sameBefore := And.intro same.fields (And.intro same.visited same.done)
  cases read : l.base.certificate.heap tip with
  | none => simpa [PaperCacheNormalize.normalize,read,←heap] using sameBefore
  | some node =>
    obtain ⟨parent,born,row⟩ := node
    have read' := heap.symm.trans read
    cases row with
    | done w stamp => simpa [PaperCacheNormalize.normalize,read,read'] using sameBefore
    | branch kind stamp left right => simpa [PaperCacheNormalize.normalize,read,read'] using sameBefore
    | cell slot =>
      by_cases zero : slot=0
      · simpa [PaperCacheNormalize.normalize,read,read',zero] using zero_fields l r same tip
      · simpa [PaperCacheNormalize.normalize,read,read',zero] using sameBefore

theorem normalize_agrees (l r : LeafMachine.State Nat) (same : Common l r) (seen : List Nat)
    (history : Tree Nat) (logical : LeafMachine.Model l seen history) (tip : Nat)
    (ending : ∃ cells order shape, CertificateMachine.Model l.base cells order shape ∧ PaperCacheWalk.Ending shape tip) :
    let left := PaperCacheNormalize.normalize l tip
    let right := PaperCacheNormalize.normalize r tip
    left.tip=right.tip ∧ Common left.state right.state := by
  obtain ⟨cells,order,shape,left,right⟩ := same.cells
  obtain ⟨lc,lo,ls,lm,replay,done⟩ := logical.2
  have ghosts := PartitionIdentity.valid_unique l.base.partition lc cells lo order lm.partition left.partition
  have shapeEq := CertificateIdentity.model_shape_unique l.base lc cells lo order ls shape lm left
  have replay' : Equiv (interpret cells shape) history := by
    rw [←ghosts.1,←shapeEq]
    exact replay
  have doneLeft : CertificateLeafMap.Rep l.done shape := shapeEq ▸ done
  have doneRight : CertificateLeafMap.Rep r.done shape := same.done ▸ doneLeft
  obtain ⟨_,_,es,em,tail⟩ := ending
  have matchEnd := CertificateIdentity.valid_exact_unique l.base.certificate es shape em.certificate left.certificate em.footprint
  have tail' : PaperCacheWalk.Ending shape tip := matchEnd ▸ tail
  obtain ⟨_,_,_,_,visited,_,_⟩ := logical.1
  have rightVisited : IndexedReach.Seen r.visited seen := same.visited ▸ visited
  have ready := PartitionIdentity.leaf_fringe l seen history cells order shape logical left replay'
  have rightLogical := PaperStoredRegistration.leaf_model r seen history cells order shape right ready rightVisited doneRight replay'
  have updatedLeft := (PaperCacheNormalize.normalize_correct l seen history cells order shape tip logical left replay' doneLeft tail').1
  have updatedRight := (PaperCacheNormalize.normalize_correct r seen history cells order shape tip rightLogical right replay' doneRight tail').1
  let a := (PaperCacheNormalize.normalize l tip).state
  let b := (PaperCacheNormalize.normalize r tip).state
  obtain ⟨outCells,live,outShape,aModel,_,_⟩ := updatedLeft.2
  obtain ⟨bc,bo,bs,bModel,_,_⟩ := updatedRight.2
  have aFrame : a.base.partition=l.base.partition := (PaperCacheNormSource.normalize_frames l tip left.certificate.allocated).1
  have bFrame : b.base.partition=r.base.partition := (PaperCacheNormSource.normalize_frames r tip right.certificate.allocated).1
  have aRep : IndexedRefinement.Valid l.base.partition outCells live := aFrame ▸ aModel.partition
  have bRep : IndexedRefinement.Valid r.base.partition bc bo := bFrame ▸ bModel.partition
  have aGhost := PartitionIdentity.valid_unique l.base.partition outCells cells live order aRep left.partition
  have bGhost := PartitionIdentity.valid_unique r.base.partition bc cells bo order bRep right.partition
  obtain ⟨fields,seenEq,doneEq⟩ := normalize_fields l r same tip
  have valid : CertificateRecord.Valid a.base.certificate bs := fields.certificate.symm ▸ bModel.certificate
  have sameShape := CertificateIdentity.valid_exact_unique a.base.certificate outShape bs aModel.certificate valid aModel.footprint
  rw [aGhost.1,aGhost.2] at aModel
  rw [bGhost.1,bGhost.2,←sameShape] at bModel
  exact ⟨(PaperCacheNormSource.normalize_tip l tip).trans (PaperCacheNormSource.normalize_tip r tip).symm,
    ⟨fields,seenEq,doneEq,⟨cells,order,outShape,aModel,bModel⟩⟩⟩

end DynamicLexBFS.PaperWholeSpaceCacheAgreement
