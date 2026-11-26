module
public import PaperHeapFrame

@[expose] public section

/-! S02.correct/S03.maintenance / LEX:extra:cache. Retained branch
records survive the actual reconstructed-group cut loop. No output-frame
or desired intermediate-state property is supplied by the caller. -/
namespace DynamicLexBFS.PaperCutFrame
open History CertificateHeap CertificateContext PaperHeapFrame
variable {α : Type} [DecidableEq α]

theorem execute_before (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (T born : Nat)
    (hm : CollapseView.Model state cells (plug ctx shape))
    (hs : RecordedSupport.Supported (interpret cells shape))
    (hc : Fringe.Chronological born (interpret cells shape)) :
    Before T state.stores.heap (CutLoop.execute (StoredCut.cutCells cells T shape) state).1.stores.heap := by
  induction shape generalizing state cells ctx born with
  | cell id slot =>
    obtain ⟨newCells,newShape,hout⟩ := CutRebuild.execute_correct state cells ctx (.cell id slot) T hm hs
    exact replacement_before _ _ cells ctx _ _ T hm.stored hm.footprint hout.model.stored hout.sameRoot True.intro
  | done id v time =>
    obtain ⟨newCells,newShape,hout⟩ := CutRebuild.execute_correct state cells ctx (.done id v time) T hm hs
    exact replacement_before _ _ cells ctx _ _ T hm.stored hm.footprint hout.model.stored hout.sameRoot True.intro
  | branch id kind time left right ihl ihr =>
    by_cases ht : T < time
    · obtain ⟨newCells,newShape,hout⟩ := CutRebuild.execute_correct state cells ctx (.branch id kind time left right) T hm hs
      have hlow : Low T (interpret cells (.branch id kind time left right)) :=
        chronological_low _ T ⟨by omega,hc.2.1,hc.2.2⟩
      exact replacement_before _ _ cells ctx _ _ T hm.stored hm.footprint hout.model.stored hout.sameRoot hlow
    · let leftCtx := CutContext.compose ctx (.left id kind time .hole right)
      have hml : CollapseView.Model state cells (plug leftCtx left) := by
        simpa only [leftCtx,CutContext.plug_compose,plug] using hm
      have hleft := ihl state cells leftCtx time hml hs.2.1 hc.2.1
      obtain ⟨cellsL,left',hl⟩ := CutRebuild.execute_correct state cells leftCtx left T hml hs.2.1
      let outL := CutLoop.execute (StoredCut.cutCells cells T left) state
      have hframe : ∀ c ∈ slots right, cellsL c = cells c := by
        intro c hmem
        apply hl.frame c
        apply CutContext.outside_inner
        simpa only [outsideSlots,List.nil_append] using hmem
      have hhistory := interpret_frame cells cellsL right hframe
      have hgroups := CutContext.cut_cells_frame cells cellsL T right hframe
      let rightCtx := CutContext.compose ctx (.right id kind time left' .hole)
      have hmr : CollapseView.Model outL.1 cellsL (plug rightCtx right) := by
        simpa only [outL,leftCtx,rightCtx,CutContext.plug_compose,plug] using hl.model
      have hsr : RecordedSupport.Supported (interpret cellsL right) := by rw [hhistory]; exact hs.2.2
      have hcr : Fringe.Chronological time (interpret cellsL right) := by rw [hhistory]; exact hc.2.2
      have hright := ihr outL.1 cellsL rightCtx time hmr hsr hcr
      have hrun : (CutLoop.execute (StoredCut.cutCells cells T (.branch id kind time left right)) state).1 =
          (CutLoop.execute (StoredCut.cutCells cellsL T right) outL.1).1 := by
        simp only [StoredCut.cutCells,ite_eq_right ht,CutLoop.execute_append]
        rw [← hgroups]
      rw [hrun]
      exact before_trans T _ _ _ hleft hright

theorem pending_before (E : α → α → Bool) (r : α) (V pre suffix input : List α)
    (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (cells : Nat → List α) (order : List Nat) (shape : Shape α)
    (hm : CertificateMachine.Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ suffix) (Size.initial r V))
    (he : Equiv (interpret cells shape) (run E 1 (pre ++ suffix) (Size.initial r V)))
    (hi : input = suffix ++ (fringe (interpret cells shape)).flatten) :
    Before pre.length state.certificate.heap
      (CutPending.prepare state done shape pre.length hm.certificate hm.footprint input).view.stores.heap := by
  have hfound := StoredFringeProgram.recorded_correct_cost E r V pre suffix input state done cells order shape hm hd hr hn hv he hi
  have hmodel := CollapseView.of_machine_model state done cells order shape hm hd
  have hsupport := RecordedSupport.recorded_supported E r V (pre ++ suffix) (interpret cells shape) he
  have hchrono : Fringe.Chronological 0 (interpret cells shape) :=
    (Fringe.chronological_equiv _ _ he 0).mpr (Fringe.recorded_chronological E r V (pre ++ suffix))
  have hf := execute_before (CollapseView.ofMachine state done) cells .hole shape pre.length 0 hmodel hsupport hchrono
  simpa only [CutPending.prepare,hfound.1,CutCollect.state_eq,CollapseView.ofMachine] using hf

end DynamicLexBFS.PaperCutFrame
