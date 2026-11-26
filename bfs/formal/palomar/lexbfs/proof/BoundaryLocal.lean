module
public import BoundaryLists

@[expose] public section

/-! Actual local boundary surgery. Clear the identified old cell/event,
then install the computed unsplit cell or hit event at the same root.
Only this fragment and its held member lists are visited. Target discovery
and its connection to the old graph are proved separately. -/
namespace DynamicLexBFS.BoundaryLocal
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

def Side (ins : Bool) (y : α) (event : MemberLists.CellEvent α) : Prop :=
  if ins then match event with
    | .unsplit C => y ∈ C
    | .split _ M => y ∈ M
  else match event with
    | .unsplit _ => True
    | .split H _ => y ∈ H

theorem edit_preserves (ins : Bool) (y : α) (event : MemberLists.CellEvent α)
    (hs : Side ins y event) :
    (MemberLists.contents (Dynamic.edit ins y event)).Perm (MemberLists.contents event) := by
  cases ins with
  | false => exact MemberLists.delete_contents event y hs
  | true => exact MemberLists.insert_contents event y hs

def row (slot : Nat) (C : List α) : List (Nat × List α) := if C = [] then [] else [(slot,C)]

omit [DecidableEq α] in
theorem row_positive (slot : Nat) (C : List α) (hp : 0 < slot) :
    ∀ c ∈ (row slot C).map Prod.fst, 0 < c := by
  intro c hc
  unfold row at hc
  split at hc
  · simp at hc
  · have he : c = slot := by simpa using hc
    simpa only [he] using hp

structure Output (α : Type) where
  state : CollapseView.State α
  rows : List (Nat × List α)
  charge : Nat

def surgery (state : CollapseView.State α) (target : Nat) (ins : Bool) (pivot y : α)
    (time : Nat) (event : MemberLists.CellEvent α) : Output α :=
  let held := BoundaryLists.edit ins y event
  let cleared := CollapseView.collapse state target
  match held.1 with
  | .unsplit C =>
    ⟨cleared.1,row state.nextSlot C,held.2+cleared.2+5⟩
  | .split H M =>
    let recorded := BoundaryFork.fork cleared.1 target state.nextSlot pivot time
    ⟨recorded.1,row cleared.1.nextSlot H ++ row state.nextSlot M,
      held.2+cleared.2+recorded.2+10⟩

structure Result (state : CollapseView.State α) (cells : Nat → List α) (ctx : Context α)
    (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat) (event : MemberLists.CellEvent α)
    (out : Output α) (newCells : Nat → List α) (newShape : Shape α) : Prop where
  model : CollapseView.Model out.state newCells (plug ctx newShape)
  sameRoot : root newShape = root shape
  history : interpret newCells newShape = embed pivot time (Dynamic.edit ins y event)
  frame : ∀ c ∈ outsideSlots ctx, newCells c = cells c
  rows : CutContext.liveCells newCells newShape = out.rows
  positive : ∀ c ∈ out.rows.map Prod.fst, 0 < c
  charge : out.charge ≤ 3 * (MemberLists.contents event).length + 4 * (handles shape).length + 34

theorem surgery_correct_cost (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat)
    (event : MemberLists.CellEvent α) (hm : CollapseView.Model state cells (plug ctx shape))
    (he : interpret cells shape = embed pivot time event) (hs : Side ins y event) :
    ∃ newCells newShape, Result state cells ctx shape ins pivot y time event
      (surgery state (root shape) ins pivot y time event) newCells newShape := by
  have hlist := BoundaryLists.edit_correct_cost ins y event
  have hp : (MemberLists.contents (BoundaryLists.edit ins y event).1).Perm (vertices (interpret cells shape)) := by
    rw [hlist.1,he,embed_vertices]
    exact edit_preserves ins y event hs
  have hclear := CollapseView.collapse_correct_cost state cells ctx shape _ hm hp
  have hf : state.nextSlot ∉ slots (plug ctx shape) := by
    intro hc
    have hb := hm.slotBound state.nextSlot hc
    omega
  cases hvalue : (BoundaryLists.edit ins y event).1 with
  | unsplit C =>
    have hc := hclear
    rw [hvalue] at hc
    let newCells := CollapseView.collapseCells cells shape state.nextSlot C
    refine ⟨newCells,.cell (root shape) state.nextSlot,⟨?_,rfl,?_,?_,?_,?_,?_⟩⟩
    · simpa only [surgery,hvalue,newCells,MemberLists.contents] using hc.1
    · rw [← hlist.1,hvalue]
      simp [interpret,newCells,CollapseView.collapseCells,embed]
    · exact CollapseView.cells_frame cells ctx shape state.nextSlot C hm.slotsUnique hf
    · simp [surgery,hvalue,CutContext.liveCells,newCells,CollapseView.collapseCells,row]
    · simpa only [surgery,hvalue] using row_positive state.nextSlot C hm.positive
    · simp only [surgery,hvalue]
      have hl := hlist.2
      have hn := hc.2
      omega
  | split H M =>
    have hc := hclear
    rw [hvalue] at hc
    let middle := (CollapseView.collapse state (root shape)).1
    let middleCells := CollapseView.collapseCells cells shape state.nextSlot (H ++ M)
    have hmembers : (H ++ M).Perm (middleCells state.nextSlot) := by
      simp [middleCells,CollapseView.collapseCells]
    have hfork := BoundaryFork.fork_correct_cost middle middleCells ctx (root shape) state.nextSlot
      pivot time H M hc.1 hmembers
    have hdiff : middle.nextSlot ≠ state.nextSlot := by
      change state.nextSlot+1 ≠ state.nextSlot
      omega
    have hnext : middle.nextSlot ∉ slots (plug ctx (.cell (root shape) state.nextSlot)) := by
      intro hj
      have hb := hc.1.slotBound middle.nextSlot hj
      change middle.nextSlot < middle.nextSlot at hb
      omega
    let newCells := BoundaryFork.cellsAfter middleCells state.nextSlot middle.nextSlot H M
    let newShape := CertificateRecord.forkShape (root shape) middle.nextNode (.hit pivot) time
      (.cell middle.nextSlot) (.cell state.nextSlot)
    refine ⟨newCells,newShape,⟨?_,rfl,?_,?_,?_,?_,?_⟩⟩
    · simpa only [surgery,hvalue] using hfork.1
    · rw [← hlist.1,hvalue]
      exact BoundaryFork.local_history middleCells (root shape) state.nextSlot middle.nextSlot middle.nextNode
        pivot time H M hdiff
    · intro c hc'
      exact (BoundaryFork.cells_frame middleCells ctx (root shape) state.nextSlot middle.nextSlot H M
        hc.1.slotsUnique hnext c hc').trans
        (CollapseView.cells_frame cells ctx shape state.nextSlot (H ++ M) hm.slotsUnique hf c hc')
    · simp [surgery,hvalue,newShape,CertificateRecord.forkShape,CertificateRecord.childShape,
        CutContext.liveCells,newCells,BoundaryFork.cellsAfter,Ne.symm hdiff,row,middle]
    · simp only [surgery,hvalue,List.map_append]
      intro c hc'
      rcases List.mem_append.mp hc' with hl | hr
      · exact row_positive middle.nextSlot H (by change 0 < state.nextSlot+1; omega) c hl
      · exact row_positive state.nextSlot M hm.positive c hr
    · simp only [surgery,hvalue]
      have hl := hlist.2
      have hn := hc.2
      have hp := hfork.2
      change (BoundaryFork.fork (CollapseView.collapse state (root shape)).1 (root shape)
        state.nextSlot pivot time).2 = 12 at hp
      omega

omit [DecidableEq α] in
theorem event_nodes (cells : Nat → List α) (shape : Shape α) (pivot : α) (time : Nat)
    (event : MemberLists.CellEvent α) (he : interpret cells shape = embed pivot time event) :
    (handles shape).length ≤ 3 := by
  rw [← interpret_nodes cells shape,he]
  cases event <;> simp [embed,Size.nodes]

theorem surgery_linear (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat)
    (event : MemberLists.CellEvent α) (hm : CollapseView.Model state cells (plug ctx shape))
    (he : interpret cells shape = embed pivot time event) (hs : Side ins y event) :
    (surgery state (root shape) ins pivot y time event).charge ≤
      3 * (MemberLists.contents event).length + 46 := by
  obtain ⟨_,_,h⟩ := surgery_correct_cost state cells ctx shape ins pivot y time event hm he hs
  have hn := event_nodes cells shape pivot time event he
  have hc := h.charge
  omega

end DynamicLexBFS.BoundaryLocal
