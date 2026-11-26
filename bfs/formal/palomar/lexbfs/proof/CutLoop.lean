module
public import CutContext

@[expose] public section

/-! Executable clearing of the maximal cut groups. The group list is supplied
by the stored fringe reconstruction; neither a tree nor a context is scanned.
Each iteration retains the group's member list for subsequent list seeding. -/
namespace DynamicLexBFS.CutLoop
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

def execute : List (Nat × List α) → CollapseView.State α → CollapseView.State α × Nat
  | [], state => (state,0)
  | entry :: rest, state =>
    let first := CollapseView.collapse state entry.1
    let out := execute rest first.1
    (out.1,first.2 + out.2 + 1)

theorem execute_append (Q R : List (Nat × List α)) (state : CollapseView.State α) :
    execute (Q ++ R) state =
      let first := execute Q state
      let rest := execute R first.1
      (rest.1,first.2 + rest.2) := by
  induction Q generalizing state with
  | nil => simp [execute]
  | cons q Q ih => simp [execute,ih,Nat.add_assoc,Nat.add_comm]

theorem next_node (Q : List (Nat × List α)) (state : CollapseView.State α) :
    (execute Q state).1.nextNode = state.nextNode := by
  induction Q generalizing state with
  | nil => rfl
  | cons q Q ih => simpa only [execute,CollapseView.collapse] using ih (CollapseView.collapse state q.1).1

theorem next_slot (Q : List (Nat × List α)) (state : CollapseView.State α) :
    (execute Q state).1.nextSlot = state.nextSlot + Q.length := by
  induction Q generalizing state with
  | nil => simp [execute]
  | cons q Q ih =>
    change (execute Q (CollapseView.collapse state q.1).1).1.nextSlot = _
    rw [ih]
    change state.nextSlot+1+Q.length = state.nextSlot+(q::Q).length
    simp only [List.length_cons]
    omega

omit [DecidableEq α] in
theorem roots_frame (old new : Nat → List α) (T : Nat) (shape : Shape α)
    (he : ∀ c ∈ slots shape, new c = old c) :
    StoredCutForest.roots new T shape = StoredCutForest.roots old T shape := by
  induction shape with
  | cell _ c => simp only [StoredCutForest.roots,he c (by simp [slots])]
  | done _ _ _ => rfl
  | branch _ _ _ left right ihl ihr =>
    have hl : ∀ c ∈ slots left, new c = old c := fun c hc => he c (by simp [slots,hc])
    have hr : ∀ c ∈ slots right, new c = old c := fun c hc => he c (by simp [slots,hc])
    simp only [StoredCutForest.roots,interpret_frame old new left hl,interpret_frame old new right hr,ihl hl,ihr hr]

omit [DecidableEq α] in
theorem mass_append (left right : List (Shape α)) :
    StoredCutForest.nodeMass (left ++ right) = StoredCutForest.nodeMass left + StoredCutForest.nodeMass right := by
  simp only [StoredCutForest.nodeMass,List.map_append,List.sum_append]

structure Result (state : CollapseView.State α) (cells : Nat → List α) (ctx : Context α)
    (shape : Shape α) (T : Nat) (out : CollapseView.State α × Nat)
    (newCells : Nat → List α) (newShape : Shape α) : Prop where
  model : CollapseView.Model out.1 newCells (plug ctx newShape)
  sameRoot : root newShape = root shape
  history : interpret newCells newShape = cut T (interpret cells shape)
  frame : ∀ c ∈ outsideSlots ctx, newCells c = cells c
  live : CutContext.liveCells newCells newShape =
    CutContext.assign ((StoredCut.cutCells cells T shape).map Prod.snd) state.nextSlot
  charge : out.2 ≤ 4 * StoredCutForest.nodeMass (StoredCutForest.roots cells T shape) +
    8 * (StoredCut.cutCells cells T shape).length

theorem single_result (state : CollapseView.State α) (cells : Nat → List α) (ctx : Context α)
    (shape : Shape α) (T : Nat) (hm : CollapseView.Model state cells (plug ctx shape))
    (hne : vertices (interpret cells shape) ≠ [])
    (hg : StoredCut.cutCells cells T shape = [(root shape,vertices (interpret cells shape))])
    (hr : StoredCutForest.roots cells T shape = [shape])
    (hh : cut T (interpret cells shape) = .cell (vertices (interpret cells shape))) :
    ∃ newCells newShape, Result state cells ctx shape T (execute (StoredCut.cutCells cells T shape) state) newCells newShape := by
  let newCells := CollapseView.collapseCells cells shape state.nextSlot (vertices (interpret cells shape))
  have hc := CollapseView.collapse_correct_cost state cells ctx shape _ hm (List.Perm.refl _)
  have hf : state.nextSlot ∉ slots (plug ctx shape) := by
    intro h
    have hb := hm.slotBound state.nextSlot h
    omega
  refine ⟨newCells,.cell (root shape) state.nextSlot,⟨?_,rfl,?_,?_,?_,?_⟩⟩
  · simpa only [hg,execute] using hc.1
  · simp [hh,interpret,newCells,CollapseView.collapseCells]
  · exact CollapseView.cells_frame cells ctx shape state.nextSlot _ hm.slotsUnique hf
  · simp [CutContext.liveCells,newCells,CollapseView.collapseCells,hne,hg,CutContext.assign]
  · simp only [hg,hr,execute,StoredCutForest.nodeMass,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,List.length_cons,List.length_nil,Nat.add_zero]
    omega

end DynamicLexBFS.CutLoop
