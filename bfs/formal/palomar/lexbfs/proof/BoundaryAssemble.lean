module
public import BoundaryRowsCorrect

@[expose] public section

/-! The computed boundary edit now returns the complete corrected held
fringe in order. It reads the old slot identifiers before changing nodes
and splices only those rows. The result is ready for named partition seeding. -/
namespace DynamicLexBFS.BoundaryAssemble
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

def assemble (state : CollapseView.State α) (rows : List (Nat × List α))
    (ins : Bool) (pivot y : α) (time : Nat) : BoundaryLocal.Output α :=
  let found := BoundaryLocate.locate state rows pivot y time
  match found.1 with
  | none => ⟨state,rows,found.2+1⟩
  | some (handle,event) =>
    let oldSlots := BoundarySlots.read state handle
    let changed := BoundaryLocal.surgery state handle ins pivot y time event
    let spliced := BoundarySplice.replace oldSlots.1 changed.rows rows
    ⟨changed.state,spliced.1,found.2+oldSlots.2+changed.charge+spliced.2+3⟩

structure Result (state : CollapseView.State α) (cells : Nat → List α) (shape : Shape α)
    (ins : Bool) (pivot y : α) (time : Nat) (out : BoundaryLocal.Output α)
    (newCells : Nat → List α) (newShape : Shape α) : Prop where
  model : CollapseView.Model out.state newCells newShape
  history : interpret newCells newShape = Dynamic.amend ins pivot y time (interpret cells shape)
  rows : out.rows = CutContext.liveCells newCells newShape
  positive : ∀ c ∈ out.rows.map Prod.fst, 0 < c
  members : (out.rows.map Prod.snd).flatten.Perm (fringe (interpret cells shape)).flatten
  charge : out.charge ≤ 21*(fringe (interpret cells shape)).flatten.length+80

theorem assemble_correct_cost (state : CollapseView.State α) (cells : Nat → List α) (shape : Shape α)
    (ins : Bool) (pivot y : α) (time : Nat) (A : α → Bool)
    (hm : CollapseView.Model state cells shape)
    (hc : BoundaryClassified.Classified pivot time A (interpret cells shape))
    (hy : y ∈ (fringe (interpret cells shape)).flatten) (ha : A y = !ins)
    (hz : ∀ c ∈ (CutContext.liveCells cells shape).map Prod.fst, 0 < c) :
    ∃ newCells newShape, Result state cells shape ins pivot y time
      (assemble state (CutContext.liveCells cells shape) ins pivot y time) newCells newShape := by
  obtain ⟨ctx,fragment,event,hshape,he,hEvent,hhead,hsep,hfind,hfindCost⟩ :=
    BoundaryLocate.locate_correct_cost state cells shape pivot y time A hm hc hy
  subst shape
  have hside := BoundaryClassified.event_side ins A y event hEvent hhead ha
  obtain ⟨newCells,newShape,hout,hcorrect⟩ :=
    BoundaryContext.surgery_history state cells ctx fragment ins pivot y time event hm he hside hhead hsep
  have hslots := BoundarySlots.read_correct_cost state cells ctx fragment pivot time event hm he
  have hsplice := BoundaryRowsCorrect.splice_correct state cells ctx fragment ins pivot y time event _
    newCells newShape hm he hhead hout
  have hrows : (assemble state (CutContext.liveCells cells (plug ctx fragment)) ins pivot y time).rows =
      CutContext.liveCells newCells (plug ctx newShape) := by
    simpa only [assemble,hfind,hslots.1] using hsplice
  refine ⟨newCells,plug ctx newShape,⟨?_,hcorrect,hrows,?_,?_,?_⟩⟩
  · simpa only [assemble,hfind] using hout.model
  · rw [hrows]
    exact BoundaryRowsCorrect.positive_rows state cells ctx fragment ins pivot y time event _
      newCells newShape hz hout
  · rw [hrows,CutContext.live_cells_fringe]
    exact BoundaryRowsCorrect.active_preserved state cells ctx fragment ins pivot y time event _
      newCells newShape he hside hout
  · have hsurgery := BoundaryLocal.surgery_linear state cells ctx fragment ins pivot y time event hm he hside
    have hsmall := BoundaryRowsCorrect.replacement_bound state cells ctx fragment ins pivot y time event _
      newCells newShape hout
    have hspcost := BoundarySplice.replace_bound (BoundarySlots.read state (root fragment)).1
      (BoundaryLocal.surgery state (root fragment) ins pivot y time event).rows
      (CutContext.liveCells cells (plug ctx fragment)) hslots.2.2
    have hmass : (MemberLists.contents event).length ≤
        (fringe (interpret cells (plug ctx fragment))).flatten.length := by
      have h := BoundaryProgram.fill_active_bound cells ctx (interpret cells fragment)
      rw [← interpret_plug,he,BoundaryProgram.embed_active] at h
      exact h
    have hcount := BoundaryProgram.rows_count (CutContext.liveCells cells (plug ctx fragment))
      (fun row hr => (CutContext.live_cell_contents cells (plug ctx fragment) row hr).2)
    rw [CutContext.live_cells_fringe] at hcount
    simp only [assemble,hfind]
    have hreadCost := hslots.2.1
    omega

theorem recorded_assemble_correct_cost (state : CollapseView.State α) (cells : Nat → List α)
    (shape : Shape α) (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix : List α) (stored : Tree α) (hm : CollapseView.Model state cells shape)
    (hold : Equiv stored (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hcut : interpret cells shape = cut (pre.length+1) stored)
    (hy : y ∈ (fringe (cut (pre.length+1) stored)).flatten) (ha : E pivot y = !ins)
    (hz : ∀ c ∈ (CutContext.liveCells cells shape).map Prod.fst, 0 < c) :
    ∃ newCells newShape, Result state cells shape ins pivot y (pre.length+1)
      (assemble state (CutContext.liveCells cells shape) ins pivot y (pre.length+1)) newCells newShape := by
  have hc : BoundaryClassified.Classified pivot (pre.length+1) (E pivot) (interpret cells shape) := by
    rw [hcut]
    exact BoundaryClassified.recorded_cut_classified E r pivot V pre suffix stored hold
  exact assemble_correct_cost state cells shape ins pivot y (pre.length+1) (E pivot) hm hc
    (by simpa only [hcut] using hy) ha hz

end DynamicLexBFS.BoundaryAssemble
