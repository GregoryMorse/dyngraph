module
public import PaperWholeSpaceStoredFinishModel
public import PaperResumeFrame

@[expose] public section

/-! LEX:extra:cache and S04.space. The release-aware stored suffix preserves
the earlier certificate branches that the next cache traversal reads. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredFinish
open History PaperHeapFrame PaperWholeSpaceStoredStep

theorem source_before (T : Nat) (E : Nat → Nat → Bool) (succ pred : Nat → List Nat)
    (r fuel time : Nat) (state : LeafMachine.State Nat) (seen : List Nat) (h : Tree Nat)
    (neighbors : ∀ v w, w ∈ succ v ↔ E v w = true) (distinct : ∀ v, (succ v).Nodup)
    (logical : LeafMachine.Model state seen h) :
    Before T state.base.certificate.heap (source succ pred r fuel time state).state.base.certificate.heap := by
  induction fuel generalizing time state seen h with
  | zero => exact before_refl _ _
  | succ fuel ih =>
    cases front : (IndexedFront.peek state.base.partition).1 with
    | none => simpa only [source,front] using before_refl T state.base.certificate.heap
    | some pair =>
      rcases pair with ⟨cell,v⟩
      by_cases enabled : (IndexedReach.test pred r state.visited v).1 = true
      · let next := advanced succ state cell v time
        have step := PaperResumeFrame.advance_before T E succ state seen h cell v time logical
          front (neighbors v) (distinct v)
        have fields := (advanced_fields succ state cell v time).1.certificate
        rw [←fields] at step
        have ready := advanced_model E succ state seen h cell v time logical front (neighbors v) (distinct v)
        have tail := ih (time+1) next (seen++[v]) (History.step E v time h) ready
        simpa only [source,front,ite_eq_left enabled] using before_trans T _ _ _ step tail
      · simpa only [source,front,ite_eq_right enabled] using before_refl T state.base.certificate.heap

end DynamicLexBFS.PaperWholeSpaceStoredFinish
