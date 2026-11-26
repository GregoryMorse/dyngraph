module
public import BoundarySplice

@[expose] public section

/-! Relate the actual row splice to the whole corrected certificate view,
including row order, active-member mass and positive live slot identifiers. -/
namespace DynamicLexBFS.BoundaryRowsCorrect
open History CertificateHeap CertificateContext BoundaryRowContext
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem embed_row_bound (pivot : α) (time : Nat) (event : MemberLists.CellEvent α) :
    (fringe (embed pivot time event)).length ≤ 2 := by
  cases event with
  | unsplit C => by_cases hc : C = [] <;> simp [embed,fringe,hc]
  | split H M =>
    by_cases hh : H = [] <;> by_cases hm : M = [] <;> simp [embed,fringe,hh,hm]

omit [DecidableEq α] in
theorem active_fill_perm (cells : Nat → List α) (ctx : Context α) (old new : Tree α)
    (hp : (fringe new).flatten.Perm (fringe old).flatten) :
    (fringe (fill cells ctx new)).flatten.Perm (fringe (fill cells ctx old)).flatten := by
  induction ctx with
  | hole => exact hp
  | left i k t inner right ih =>
    simpa only [fill,fringe,List.flatten_append] using ih.append_right (fringe (interpret cells right)).flatten
  | right i k t left inner ih =>
    simpa only [fill,fringe,List.flatten_append] using ih.append_left (fringe (interpret cells left)).flatten

theorem replacement_bound (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat)
    (event : MemberLists.CellEvent α) (out : BoundaryLocal.Output α) (newCells : Nat → List α)
    (newShape : Shape α) (hout : BoundaryLocal.Result state cells ctx shape ins pivot y time event out newCells newShape) :
    out.rows.length ≤ 2 := by
  rw [← hout.rows]
  have h := congrArg List.length (CutContext.live_cells_fringe newCells newShape)
  simp only [List.length_map] at h
  rw [h,hout.history]
  exact embed_row_bound pivot time (Dynamic.edit ins y event)

theorem splice_correct (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat)
    (event : MemberLists.CellEvent α) (out : BoundaryLocal.Output α) (newCells : Nat → List α)
    (newShape : Shape α) (hm : CollapseView.Model state cells (plug ctx shape))
    (he : interpret cells shape = embed pivot time event) (hy : y ∈ MemberLists.contents event)
    (hout : BoundaryLocal.Result state cells ctx shape ins pivot y time event out newCells newShape) :
    (BoundarySplice.replace (slots shape) out.rows (CutContext.liveCells cells (plug ctx shape))).1 =
      CutContext.liveCells newCells (plug ctx newShape) := by
  have hd := (List.nodup_append.mp ((slots_plug ctx shape).nodup hm.slotsUnique)).2.2
  have hpre : ∀ row ∈ beforeRows cells ctx, row.1 ∉ slots shape := by
    intro row hr hs
    exact hd row.1 (before_slot cells ctx row hr) row.1 hs rfl
  have hpost : ∀ row ∈ afterRows cells ctx, row.1 ∉ slots shape := by
    intro row hr hs
    exact hd row.1 (after_slot cells ctx row hr) row.1 hs rfl
  have hn : CutContext.liveCells cells shape ≠ [] := by
    intro hz
    have hmem : y ∈ ((CutContext.liveCells cells shape).map Prod.snd).flatten := by
      rw [CutContext.live_cells_fringe,he,BoundaryProgram.embed_active]
      exact hy
    simp [hz] at hmem
  rw [decompose,BoundarySplice.replace_correct _ _ _ _ _ hn
    (fun row hr => live_slot cells shape row hr) hpre hpost]
  rw [decompose,before_frame cells newCells ctx hout.frame,after_frame cells newCells ctx hout.frame,hout.rows]

theorem active_preserved (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat)
    (event : MemberLists.CellEvent α) (out : BoundaryLocal.Output α) (newCells : Nat → List α)
    (newShape : Shape α) (he : interpret cells shape = embed pivot time event)
    (hs : BoundaryLocal.Side ins y event)
    (hout : BoundaryLocal.Result state cells ctx shape ins pivot y time event out newCells newShape) :
    (fringe (interpret newCells (plug ctx newShape))).flatten.Perm
      (fringe (interpret cells (plug ctx shape))).flatten := by
  rw [interpret_plug,interpret_plug,fill_frame cells newCells ctx _ hout.frame]
  apply active_fill_perm cells ctx
  rw [hout.history,he,BoundaryProgram.embed_active,BoundaryProgram.embed_active]
  exact BoundaryLocal.edit_preserves ins y event hs

theorem positive_rows (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat)
    (event : MemberLists.CellEvent α) (out : BoundaryLocal.Output α) (newCells : Nat → List α)
    (newShape : Shape α) (hz : ∀ c ∈ (CutContext.liveCells cells (plug ctx shape)).map Prod.fst, 0 < c)
    (hout : BoundaryLocal.Result state cells ctx shape ins pivot y time event out newCells newShape) :
    ∀ c ∈ (CutContext.liveCells newCells (plug ctx newShape)).map Prod.fst, 0 < c := by
  intro c hc
  obtain ⟨row,hr,hkey⟩ := List.mem_map.mp hc
  rw [decompose,before_frame cells newCells ctx hout.frame,after_frame cells newCells ctx hout.frame,hout.rows] at hr
  rw [← hkey]
  rcases List.mem_append.mp hr with hfirst | hpost
  · rcases List.mem_append.mp hfirst with hpre | hnew
    · exact hz row.1 (List.mem_map.mpr ⟨row,before_member cells ctx shape row hpre,rfl⟩)
    · exact hout.positive row.1 (List.mem_map.mpr ⟨row,hnew,rfl⟩)
  · exact hz row.1 (List.mem_map.mpr ⟨row,after_member cells ctx shape row hpost,rfl⟩)

end DynamicLexBFS.BoundaryRowsCorrect
