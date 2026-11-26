module
public import CutLoop

@[expose] public section

/-! Composition of the actual cut-group collapses. The proof follows a ghost
tree, while execution follows only the reconstructed list of cut roots. -/
namespace DynamicLexBFS.CutRebuild
open History CertificateHeap CertificateContext CutLoop
variable {α : Type} [DecidableEq α]

theorem execute_correct (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (T : Nat)
    (hm : CollapseView.Model state cells (plug ctx shape))
    (hs : RecordedSupport.Supported (interpret cells shape)) :
    ∃ newCells newShape, Result state cells ctx shape T
      (execute (StoredCut.cutCells cells T shape) state) newCells newShape := by
  induction shape generalizing state cells ctx with
  | cell i c =>
    by_cases hc : cells c = []
    · refine ⟨cells,.cell i c,⟨?_,rfl,rfl,fun _ _ => rfl,?_,?_⟩⟩
      · simpa only [StoredCut.cutCells,ite_eq_left hc,execute] using hm
      · simp [CutContext.liveCells,StoredCut.cutCells,hc,CutContext.assign]
      · simp [StoredCut.cutCells,hc,execute,StoredCutForest.roots,StoredCutForest.nodeMass]
    · apply single_result state cells ctx (.cell i c) T hm hc
      · simp [StoredCut.cutCells,hc,root,interpret,vertices]
      · simp [StoredCutForest.roots,hc]
      · rfl
  | done i v t =>
    by_cases ht : T < t
    · apply single_result state cells ctx (.done i v t) T hm (by simp [interpret,vertices])
      · simp [StoredCut.cutCells,ht,root,interpret,vertices]
      · simp [StoredCutForest.roots,ht]
      · simp [interpret,cut,ht,vertices]
    · refine ⟨cells,.done i v t,⟨?_,rfl,?_,fun _ _ => rfl,?_,?_⟩⟩
      · simpa only [StoredCut.cutCells,ite_eq_right ht,execute] using hm
      · simp [interpret,cut,ht]
      · simp [CutContext.liveCells,StoredCut.cutCells,ht,CutContext.assign]
      · simp [StoredCut.cutCells,ht,execute,StoredCutForest.roots,StoredCutForest.nodeMass]
  | branch i k t left right ihl ihr =>
    by_cases ht : T < t
    · apply single_result state cells ctx (.branch i k t left right) T hm hs.1
      · simp [StoredCut.cutCells,ht,hs.1,root,interpret,vertices]
      · simp [StoredCutForest.roots,ht,hs.1]
      · simp [interpret,cut,ht,vertices]
    · let leftCtx : Context α := CutContext.compose ctx (.left i k t .hole right)
      have hml : CollapseView.Model state cells (plug leftCtx left) := by
        simpa only [leftCtx,CutContext.plug_compose,plug] using hm
      obtain ⟨cellsL,left',hl⟩ := ihl state cells leftCtx hml hs.2.1
      let outL := execute (StoredCut.cutCells cells T left) state
      have frameR : ∀ c ∈ slots right, cellsL c = cells c := by
        intro c hc
        apply hl.frame c
        apply CutContext.outside_inner
        simpa only [outsideSlots,List.nil_append] using hc
      have histR := interpret_frame cells cellsL right frameR
      have groupsR := CutContext.cut_cells_frame cells cellsL T right frameR
      have rootsR := roots_frame cells cellsL T right frameR
      let rightCtx : Context α := CutContext.compose ctx (.right i k t left' .hole)
      have hmr : CollapseView.Model outL.1 cellsL (plug rightCtx right) := by
        simpa only [rightCtx,leftCtx,CutContext.plug_compose,plug,outL] using hl.model
      have hsr : RecordedSupport.Supported (interpret cellsL right) := by
        rw [histR]
        exact hs.2.2
      obtain ⟨cellsR,right',hr⟩ := ihr outL.1 cellsL rightCtx hmr hsr
      let outR := execute (StoredCut.cutCells cellsL T right) outL.1
      have hrun : execute (StoredCut.cutCells cells T (.branch i k t left right)) state =
          (outR.1,outL.2+outR.2) := by
        simp only [StoredCut.cutCells,ite_eq_right ht,execute_append]
        rw [← groupsR]
      have frameL : ∀ c ∈ slots left', cellsR c = cellsL c := by
        intro c hc
        apply hr.frame c
        apply CutContext.outside_inner
        simpa only [outsideSlots,List.append_nil] using hc
      refine ⟨cellsR,.branch i k t left' right',⟨?_,rfl,?_,?_,?_,?_⟩⟩
      · simpa only [hrun,rightCtx,CutContext.plug_compose,plug,outR] using hr.model
      · change Tree.branch k t [] (interpret cellsR left') (interpret cellsR right') = _
        simp only [interpret,cut,ite_eq_right ht]
        rw [interpret_frame cellsL cellsR left' frameL,hl.history,hr.history,histR]
      · intro c hc
        exact (hr.frame c (CutContext.outside_outer ctx _ c hc)).trans
          (hl.frame c (CutContext.outside_outer ctx _ c hc))
      · simp only [CutContext.liveCells,CutContext.live_cells_frame cellsL cellsR left' frameL,
          hl.live,hr.live,StoredCut.cutCells,ite_eq_right ht,List.map_append,CutContext.assign_append,
          List.length_map]
        rw [groupsR,next_slot]
      · have hcl := hl.charge
        have hcr : outR.2 ≤ 4 * StoredCutForest.nodeMass (StoredCutForest.roots cells T right) +
            8 * (StoredCut.cutCells cells T right).length := by
          calc outR.2 ≤ 4 * StoredCutForest.nodeMass (StoredCutForest.roots cellsL T right) +
              8 * (StoredCut.cutCells cellsL T right).length := hr.charge
            _ = _ := by rw [rootsR,groupsR]
        rw [hrun]
        simp only [StoredCutForest.roots,ite_eq_right ht,mass_append,StoredCut.cutCells,
          List.length_append]
        change outL.2 + outR.2 ≤ _
        change outL.2 ≤ _ at hcl
        omega

end DynamicLexBFS.CutRebuild
