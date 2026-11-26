module
public import BoundaryLocate

@[expose] public section

/-! Compose actual indexed target discovery and local node/list surgery.
The returned rows replace the affected fragment only. Splicing them into
the held fringe, partition seeding and continuation are subsequent stages. -/
namespace DynamicLexBFS.BoundaryProgram
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem embed_active (pivot : α) (time : Nat) (event : MemberLists.CellEvent α) :
    (fringe (embed pivot time event)).flatten = MemberLists.contents event := by
  cases event with
  | unsplit C =>
    by_cases hc : C = [] <;> simp [embed,fringe,MemberLists.contents,hc]
  | split H M =>
    by_cases hh : H = [] <;> by_cases hm : M = [] <;>
      simp [embed,fringe,MemberLists.contents,hh,hm]

omit [DecidableEq α] in
theorem fill_active_bound (cells : Nat → List α) (ctx : Context α) (tree : Tree α) :
    (fringe tree).flatten.length ≤ (fringe (fill cells ctx tree)).flatten.length := by
  induction ctx with
  | hole => exact Nat.le_refl _
  | left i k t inner right ih =>
    simp only [fill,fringe,List.flatten_append,List.length_append]
    omega
  | right i k t left inner ih =>
    simp only [fill,fringe,List.flatten_append,List.length_append]
    omega

omit [DecidableEq α] in
theorem rows_count (rows : List (Nat × List α)) (hne : ∀ row ∈ rows, row.2 ≠ []) :
    rows.length ≤ (rows.map Prod.snd).flatten.length := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have hp := List.length_pos_iff.mpr (hne row List.mem_cons_self)
    have ht := ih (fun r hr => hne r (List.mem_cons_of_mem _ hr))
    simp only [List.length_cons,List.map_cons,List.flatten_cons,List.length_append]
    omega

def repair (state : CollapseView.State α) (rows : List (Nat × List α))
    (ins : Bool) (pivot y : α) (time : Nat) : Option (BoundaryLocal.Output α) × Nat :=
  let found := BoundaryLocate.locate state rows pivot y time
  match found.1 with
  | none => (none,found.2+1)
  | some (handle,event) =>
    let out := BoundaryLocal.surgery state handle ins pivot y time event
    (some out,found.2+out.charge+3)

theorem repair_correct_cost (state : CollapseView.State α) (cells : Nat → List α) (shape : Shape α)
    (ins : Bool) (pivot y : α) (time : Nat) (A : α → Bool)
    (hm : CollapseView.Model state cells shape)
    (hc : BoundaryClassified.Classified pivot time A (interpret cells shape))
    (hy : y ∈ (fringe (interpret cells shape)).flatten) (ha : A y = !ins) :
    ∃ ctx fragment event out newCells newShape,
      shape = plug ctx fragment ∧
      (repair state (CutContext.liveCells cells shape) ins pivot y time).1 = some out ∧
      BoundaryLocal.Result state cells ctx fragment ins pivot y time event out newCells newShape ∧
      interpret newCells (plug ctx newShape) = Dynamic.amend ins pivot y time (interpret cells shape) ∧
      (repair state (CutContext.liveCells cells shape) ins pivot y time).2 ≤
        13*(fringe (interpret cells shape)).flatten.length+71 := by
  obtain ⟨ctx,fragment,event,hshape,he,hEvent,hhead,hsep,hfind,hfindCost⟩ :=
    BoundaryLocate.locate_correct_cost state cells shape pivot y time A hm hc hy
  have hmodel : CollapseView.Model state cells (plug ctx fragment) := hshape ▸ hm
  have hside := BoundaryClassified.event_side ins A y event hEvent hhead ha
  obtain ⟨newCells,newShape,hout,hcorrect⟩ :=
    BoundaryContext.surgery_history state cells ctx fragment ins pivot y time event hmodel he hside hhead hsep
  have hsurgery := BoundaryLocal.surgery_linear state cells ctx fragment ins pivot y time event hmodel he hside
  have hmass : (MemberLists.contents event).length ≤ (fringe (interpret cells shape)).flatten.length := by
    have h := fill_active_bound cells ctx (interpret cells fragment)
    rw [← interpret_plug,← hshape,he,embed_active] at h
    exact h
  have hcount := rows_count (CutContext.liveCells cells shape)
    (fun row hr => (CutContext.live_cell_contents cells shape row hr).2)
  rw [CutContext.live_cells_fringe] at hcount
  refine ⟨ctx,fragment,event,BoundaryLocal.surgery state (root fragment) ins pivot y time event,
    newCells,newShape,hshape,?_,hout,?_,?_⟩
  · simp only [repair,hfind]
  · simpa only [hshape] using hcorrect
  · simp only [repair,hfind]
    omega

theorem recorded_repair_correct_cost (state : CollapseView.State α) (cells : Nat → List α)
    (shape : Shape α) (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre suffix : List α) (stored : Tree α) (hm : CollapseView.Model state cells shape)
    (hold : Equiv stored (run E 1 (pre ++ pivot :: suffix) (Size.initial r V)))
    (hcut : interpret cells shape = cut (pre.length+1) stored)
    (hy : y ∈ (fringe (cut (pre.length+1) stored)).flatten) (ha : E pivot y = !ins) :
    ∃ ctx fragment event out newCells newShape,
      shape = plug ctx fragment ∧
      (repair state (CutContext.liveCells cells shape) ins pivot y (pre.length+1)).1 = some out ∧
      BoundaryLocal.Result state cells ctx fragment ins pivot y (pre.length+1) event out newCells newShape ∧
      interpret newCells (plug ctx newShape) = Dynamic.amend ins pivot y (pre.length+1) (cut (pre.length+1) stored) ∧
      (repair state (CutContext.liveCells cells shape) ins pivot y (pre.length+1)).2 ≤
        13*(fringe (cut (pre.length+1) stored)).flatten.length+71 := by
  have hc : BoundaryClassified.Classified pivot (pre.length+1) (E pivot) (interpret cells shape) := by
    rw [hcut]
    exact BoundaryClassified.recorded_cut_classified E r pivot V pre suffix stored hold
  have hactive : y ∈ (fringe (interpret cells shape)).flatten := by simpa only [hcut] using hy
  simpa only [hcut] using repair_correct_cost state cells shape ins pivot y (pre.length+1) (E pivot)
    hm hc hactive ha

end DynamicLexBFS.BoundaryProgram
