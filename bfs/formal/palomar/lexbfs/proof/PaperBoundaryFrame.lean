module
public import PaperCutFrame

@[expose] public section

/-! S02.correct/S03.maintenance / LEX:extra:cache and lem:correction.
All four concrete boundary cases preserve earlier branch records. The
input describes the old certificate and graph edit, never a new frame. -/
namespace DynamicLexBFS.PaperBoundaryFrame
open History CertificateHeap CertificateContext PaperHeapFrame
variable {α : Type} [DecidableEq α]

theorem assemble_before (state : CollapseView.State α) (cells : Nat → List α) (shape : Shape α)
    (ins : Bool) (pivot y : α) (time : Nat) (A : α → Bool)
    (hm : CollapseView.Model state cells shape)
    (hc : BoundaryClassified.Classified pivot time A (interpret cells shape))
    (hy : y ∈ (fringe (interpret cells shape)).flatten) (ha : A y = !ins) :
    Before time state.stores.heap
      (BoundaryAssemble.assemble state (CutContext.liveCells cells shape) ins pivot y time).state.stores.heap := by
  obtain ⟨ctx,fragment,event,hshape,he,hEvent,hhead,hsep,hfind,_⟩ :=
    BoundaryLocate.locate_correct_cost state cells shape pivot y time A hm hc hy
  have hmodel : CollapseView.Model state cells (plug ctx fragment) := hshape ▸ hm
  have hside := BoundaryClassified.event_side ins A y event hEvent hhead ha
  obtain ⟨newCells,newShape,hout⟩ := BoundaryLocal.surgery_correct_cost state cells ctx fragment ins pivot y time event hmodel he hside
  have hlow : Low time (interpret cells fragment) := by
    rw [he]
    cases event <;> simp [embed,Low]
  have hf := replacement_before _ _ cells ctx fragment newShape time hmodel.stored hmodel.footprint hout.model.stored hout.sameRoot hlow
  simpa only [BoundaryAssemble.assemble,hfind,CollapseView.certificate,CollapseStore.record] using hf

theorem recorded_rebuild_before (state : CollapseView.State α) (partition : IndexedRefinement.State α)
    (cells : Nat → List α) (shape : Shape α) (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix : List α) (stored : Tree α) (hm : CollapseView.Model state cells shape)
    (hold : Equiv stored (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hcut : interpret cells shape = cut (pre.length+1) stored)
    (hy : y ∈ (fringe (cut (pre.length+1) stored)).flatten) (ha : E pivot y = !ins) :
    Before (pre.length+1) state.stores.heap
      (BoundarySeed.rebuild state partition (CutContext.liveCells cells shape) ins pivot y (pre.length+1)).state.certificate.heap := by
  have hc : BoundaryClassified.Classified pivot (pre.length+1) (E pivot) (interpret cells shape) := by
    rw [hcut]
    exact BoundaryClassified.recorded_cut_classified E r pivot V pre suffix stored hold
  have hf := assemble_before state cells shape ins pivot y (pre.length+1) (E pivot) hm hc
    (by simpa only [hcut] using hy) ha
  simpa only [BoundarySeed.rebuild,BoundarySeed.seed,CollapseView.join,CollapseView.certificate,CollapseStore.record] using hf

theorem correct_before (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix input : List α) (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ pivot :: suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten)
    (hy : y ∈ (fringe (cut (pre.length+1) (interpret cells shape))).flatten) (ha : E pivot y = !ins) :
    Before (pre.length+1) state.certificate.heap
      (StoredBoundary.correct state done shape (pre.length+1) hm.certificate hm.footprint input ins pivot y).state.certificate.heap := by
  have hv' : Execution.Valid E r [] 1 ((pre ++ [pivot]) ++ suffix) (Size.initial r V) := by
    simpa only [List.append_assoc,List.singleton_append] using hv
  have he' : Equiv (interpret cells shape) (run E 1 ((pre ++ [pivot]) ++ suffix) (Size.initial r V)) := by
    simpa only [List.append_assoc,List.singleton_append] using he
  obtain ⟨cutCells,cutShape,hp⟩ := CutPending.prepare_correct_cost E r V (pre ++ [pivot]) suffix input
    state done cells order shape hm hd hr hn hv' he' hi
  have hf := PaperCutFrame.pending_before E r V (pre ++ [pivot]) suffix input state done cells order shape hm hd hr hn hv' he' hi
  simp only [List.length_append,List.length_singleton] at hp hf
  let prepared := CutPending.prepare state done shape (pre.length+1) hm.certificate hm.footprint input
  have hb := recorded_rebuild_before prepared.view prepared.partition cutCells cutShape ins E r pivot y V pre suffix
    (interpret cells shape) hp.model he hp.history hy ha
  rw [← hp.rows] at hb
  simpa only [StoredBoundary.correct,prepared] using before_trans (pre.length+1) _ _ _ hf hb

end DynamicLexBFS.PaperBoundaryFrame
