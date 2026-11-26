module
public import PaperWholeSpaceCache

@[expose] public section

/-! D4 / LEX:extra:cache. The allocation observer charges each executed
walk frame and follows the real leaf collapse. The record peak includes
the heap with the zero-slot leaf removed and the heap after its reinstall. -/
namespace DynamicLexBFS.PaperWholeSpaceCacheBound
open History CertificateHeap PaperCertificatePeakProgram PaperCertificatePeakBasic
open PaperWholeSpaceBoundary PaperWholeSpaceCache

theorem ascent (heap : Heap Nat) (cutoff fuel tip : Nat) :
    64 * ascendFrames heap cutoff fuel tip = (PaperActiveCache.ascend heap cutoff fuel tip).words ∧
      ascendFrames heap cutoff fuel tip ≤ fuel + 1 := by
  induction fuel generalizing tip with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ fuel ih =>
    cases hit : heap tip with
    | none =>
      simp only [ascendFrames,PaperActiveCache.ascend,hit,Nat.mul_one,true_and]
      omega
    | some node =>
      by_cases climb : cutoff ≤ node.born
      · have tail := ih node.parent
        simp only [ascendFrames,PaperActiveCache.ascend,hit,ite_eq_left climb,Nat.mul_add,Nat.mul_one]
        exact ⟨by rw [tail.1,Nat.add_comm], by have size := tail.2; omega⟩
      · simp only [ascendFrames,PaperActiveCache.ascend,hit,ite_eq_right climb,Nat.mul_one,true_and]
        omega

theorem descent (heap : Heap Nat) (fuel tip : Nat) :
    64 * descendFrames heap fuel tip = (PaperActiveCache.descend heap fuel tip).words ∧
      descendFrames heap fuel tip ≤ fuel + 1 := by
  induction fuel generalizing tip with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ fuel ih =>
    cases hit : heap tip with
    | none =>
      simp only [descendFrames,PaperActiveCache.descend,hit,Nat.mul_one,true_and]
      omega
    | some node =>
      rcases node with ⟨parent,born,data⟩
      cases data with
      | cell slot =>
        simp only [descendFrames,PaperActiveCache.descend,hit,Nat.mul_one,true_and]
        omega
      | done vertex time =>
        simp only [descendFrames,PaperActiveCache.descend,hit,Nat.mul_one,true_and]
        omega
      | branch kind time left right =>
        have tail := ih right
        simp only [descendFrames,PaperActiveCache.descend,hit,Nat.mul_add,Nat.mul_one]
        exact ⟨by rw [tail.1,Nat.add_comm], by have size := tail.2; omega⟩

theorem clear_cell (fuel tip : Nat) (stores : CertificateReclaim.Stores Nat) (parent born slot : Nat)
    (found : stores.heap tip = some ⟨parent,born,.cell slot⟩) :
    clearAlloc fuel tip stores = 128 := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [clearAlloc,found]

theorem normalize_allocation (state : LeafMachine.State Nat) (tip : Nat) :
    normalizeAlloc state tip ≤ 384 := by
  cases hit : state.base.certificate.heap tip with
  | none => simpa only [normalizeAlloc,hit] using (show (128:Nat) ≤ 384 by decide)
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | branch kind time left right =>
      simpa only [normalizeAlloc,hit] using (show (128:Nat) ≤ 384 by decide)
    | done vertex time =>
      simpa only [normalizeAlloc,hit] using (show (128:Nat) ≤ 384 by decide)
    | cell slot =>
      cases slot with
      | succ slot => simpa only [normalizeAlloc,hit] using (show (128:Nat) ≤ 384 by decide)
      | zero =>
        let view := CollapseView.ofMachine state.base state.done
        have read : view.stores.heap tip = some ⟨parent,born,.cell 0⟩ := hit
        have fixed := clear_cell view.nextNode tip view.stores parent born 0 read
        have collapsed : collapseAlloc view tip = 256 := by
          simp only [collapseAlloc,read,fixed]
        simp only [normalizeAlloc,hit]
        change 128 + collapseAlloc view tip ≤ 384
        rw [collapsed]
        exact Nat.le_refl _

theorem normalize_footprint (state : LeafMachine.State Nat) (tip : Nat)
    (valid : CertificateRecord.StoreBound state.base.certificate) :
    Below (observe (PaperActiveCache.normalize state tip).value.1.base.certificate ::
      normalizePoints state tip) (observe state.base.certificate) := by
  let here := observe state.base.certificate
  have one := below_single here valid
  have stay (before : normalizePoints state tip = [here])
      (after : (PaperActiveCache.normalize state tip).value.1 = state) :
      Below (observe (PaperActiveCache.normalize state tip).value.1.base.certificate ::
        normalizePoints state tip) here := by
    rw [before,after]
    exact below_append [here] [here] here one one
  cases hit : state.base.certificate.heap tip with
  | none => exact stay (by simp only [normalizePoints,hit,here]) (by simp only [PaperActiveCache.normalize,hit])
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | branch kind time left right =>
      exact stay (by simp only [normalizePoints,hit,here]) (by simp only [PaperActiveCache.normalize,hit])
    | done vertex time =>
      exact stay (by simp only [normalizePoints,hit,here]) (by simp only [PaperActiveCache.normalize,hit])
    | cell slot =>
      cases slot with
      | succ slot =>
        exact stay (by simp only [normalizePoints,hit,here])
          (by simp only [PaperActiveCache.normalize,hit,ite_eq_right (Nat.succ_ne_zero slot)])
      | zero =>
        let view := CollapseView.ofMachine state.base state.done
        let collapsed := (CollapseView.collapse view tip).1
        have checked := PaperCertificatePeakReclaim.collapse view tip valid
        have observed : normalizePoints state tip = collapse view tip := by
          simp only [normalizePoints,hit,view]
        have returned : (PaperActiveCache.normalize state tip).value.1.base.certificate =
            CollapseView.certificate collapsed := by
          rw [(PaperActiveCache.normalize_refines state tip).1]
          simp [PaperCacheNormalize.normalize,hit,PaperCacheNormalize.atZero,collapsed,view,CollapseView.join]
        rw [observed,returned]
        have sameLimit : (observe (CollapseView.certificate collapsed)).limit = here.limit := rfl
        have finalPoint : Below [observe (CollapseView.certificate collapsed)] here := by
          intro point member
          have equal := List.mem_singleton.mp member
          subst point
          exact ⟨checked.1, Nat.le_of_eq sameLimit, checked.2.1⟩
        exact below_append [_] _ here finalPoint checked.2.2

theorem call_scratch (old : OrderCore.State Nat) (tip pivot : Nat) (changed : LeafMachine.State Nat) :
    (observeCall old tip pivot changed).scratch ≤ 2048 * (old.registered + 1) := by
  let cutoff := (old.globalOrder.position pivot).getD 0
  let fuel := old.registered + 3
  let up := PaperActiveCache.ascend old.machine.base.certificate.heap cutoff fuel tip
  let down := PaperActiveCache.descend changed.base.certificate.heap fuel up.value
  have before := (ascent old.machine.base.certificate.heap cutoff fuel tip).2
  have after := (descent changed.base.certificate.heap fuel up.value).2
  have norm := normalize_allocation changed down.value
  change 128 * (ascendFrames old.machine.base.certificate.heap cutoff fuel tip +
    descendFrames changed.base.certificate.heap fuel up.value) + normalizeAlloc changed down.value + 128 ≤ _
  change _ ≤ old.registered + 3 + 1 at before after
  omega

theorem call_heap (old : OrderCore.State Nat) (tip pivot : Nat) (changed : LeafMachine.State Nat)
    (validOld : CertificateRecord.StoreBound old.machine.base.certificate)
    (validNew : CertificateRecord.StoreBound changed.base.certificate) :
    let trace := observeCall old tip pivot changed
    let before := observe old.machine.base.certificate
    let after := observe changed.base.certificate
    ∀ point, point ∈ observe trace.output.1.base.certificate :: trace.nodes →
      bounded point ∧ nodes point ≤ max (nodes before) (nodes after) := by
  let before := observe old.machine.base.certificate
  let after := observe changed.base.certificate
  let fuel := old.registered + 3
  let up := PaperActiveCache.ascend before.heap ((old.globalOrder.position pivot).getD 0) fuel tip
  let down := PaperActiveCache.descend after.heap fuel up.value
  have reduced := normalize_footprint changed down.value validNew
  have covered := PaperCertificatePeakSource.below_count _ _ reduced
  dsimp only
  intro point member
  change point ∈ observe (PaperActiveCache.normalize changed down.value).value.1.base.certificate ::
    before :: after :: normalizePoints changed down.value at member
  simp only [List.mem_cons] at member
  rcases member with final | rfl | rfl | localPoint
  · have count := covered point (List.mem_cons.mpr (Or.inl final))
    exact ⟨count.1, Nat.le_trans count.2 (Nat.le_max_right _ _)⟩
  · exact ⟨validOld, Nat.le_max_left _ _⟩
  · exact ⟨validNew, Nat.le_max_right _ _⟩
  · have count := covered point (List.mem_cons.mpr (Or.inr localPoint))
    exact ⟨count.1, Nat.le_trans count.2 (Nat.le_max_right _ _)⟩

end DynamicLexBFS.PaperWholeSpaceCacheBound
