module
public import BoundaryParent

@[expose] public section

/-! Executable boundary-target discovery. Search the held rows for the
updated head, read its indexed leaf and parent, then read at most two cell
payloads. No proof witness or retained tree is traversed by this program. -/
namespace DynamicLexBFS.BoundaryLocate
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

def target (state : CollapseView.State α) (pivot : α) (time slot : Nat) : Option Nat × Nat :=
  match state.stores.cell slot with
  | none => (none,1)
  | some leaf => match state.stores.heap leaf with
    | none => (none,2)
    | some node =>
      if BoundaryParent.isBoundary state.stores.heap pivot time node.parent then (some node.parent,6)
      else (some leaf,6)

def readEvent (state : CollapseView.State α) (rows : List (Nat × List α))
    (handle : Nat) : Option (MemberLists.CellEvent α) × Nat :=
  match state.stores.heap handle with
  | none => (none,1)
  | some node => match node.data with
    | .done _ _ => (none,2)
    | .cell c =>
      let out := BoundaryRows.get c rows
      (some (.unsplit out.1),out.2+3)
    | .branch _ _ left right =>
      match state.stores.heap left, state.stores.heap right with
      | some ⟨_,_,.cell c⟩, some ⟨_,_,.cell d⟩ =>
        let hit := BoundaryRows.get c rows
        let miss := BoundaryRows.get d rows
        (some (.split hit.1 miss.1),hit.2+miss.2+8)
      | _, _ => (none,4)

theorem target_correct_cost (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (pivot : α) (time slot : Nat)
    (event : MemberLists.CellEvent α) (hm : CollapseView.Model state cells (plug ctx shape))
    (he : interpret cells shape = embed pivot time event)
    (hs : BoundaryContext.Separated pivot time ctx) (hc : slot ∈ slots shape) :
    (target state pivot time slot).1 = some (root shape) ∧ (target state pivot time slot).2 = 6 := by
  cases event with
  | unsplit C =>
    obtain ⟨i,c,hshape,_⟩ := BoundaryParent.cell_shape cells shape C he
    subst shape
    have hslot : slot = c := List.mem_singleton.mp hc
    subst slot
    have hmap : state.stores.cell c = some i := (hm.cellMap c i).mpr
      ((CertificateCellMap.rows_plug ctx (.cell i c) c i).mpr (Or.inr (by simp [CertificateCellMap.rows])))
    have hread := rep_at state.stores.heap 0 0 ctx (.cell i c) hm.stored.stored
    simp only [Rep] at hread
    have hparent := BoundaryParent.stored_separated_parent state cells ctx (.cell i c) pivot time hm hs
    simp only [target,hmap,hread,hparent,Bool.false_eq_true,ite_false,root,and_self]
  | split H M =>
    obtain ⟨i,l,lc,r,rc,hshape,_,_⟩ := BoundaryParent.split_shape cells shape pivot time H M he
    subst shape
    have hread := rep_at state.stores.heap 0 0 ctx
      (.branch i (.hit pivot) time (.cell l lc) (.cell r rc)) hm.stored.stored
    simp only [Rep,root] at hread
    have hparent : BoundaryParent.isBoundary state.stores.heap pivot time i = true := by
      simp [BoundaryParent.isBoundary,hread.1]
    have hslots : slot = lc ∨ slot = rc := by simpa [slots] using hc
    rcases hslots with hslot | hslot
    · subst slot
      have hmap : state.stores.cell lc = some l := (hm.cellMap lc l).mpr
        ((CertificateCellMap.rows_plug ctx _ lc l).mpr (Or.inr (by simp [CertificateCellMap.rows])))
      simp only [target,hmap,hread.2.1,hparent,ite_true,root,and_self]
    · subst slot
      have hmap : state.stores.cell rc = some r := (hm.cellMap rc r).mpr
        ((CertificateCellMap.rows_plug ctx _ rc r).mpr (Or.inr (by simp [CertificateCellMap.rows])))
      simp only [target,hmap,hread.2.2,hparent,ite_true,root,and_self]

omit [DecidableEq α] in
theorem read_correct_cost (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (pivot : α) (time : Nat)
    (event : MemberLists.CellEvent α) (hm : CollapseView.Model state cells (plug ctx shape))
    (he : interpret cells shape = embed pivot time event) :
    (readEvent state (CutContext.liveCells cells (plug ctx shape)) (root shape)).1 = some event ∧
    (readEvent state (CutContext.liveCells cells (plug ctx shape)) (root shape)).2 ≤
      4*(CutContext.liveCells cells (plug ctx shape)).length+10 := by
  cases event with
  | unsplit C =>
    obtain ⟨i,c,hshape,hC⟩ := BoundaryParent.cell_shape cells shape C he
    subst shape
    have hread := rep_at state.stores.heap 0 0 ctx (.cell i c) hm.stored.stored
    simp only [Rep] at hread
    have hget := BoundaryRows.get_live cells (plug ctx (.cell i c)) hm.active c
    have hcost := (BoundaryRows.get_correct_cost c (CutContext.liveCells cells (plug ctx (.cell i c)))).2
    simp only [readEvent,root,hread,hget,hC]
    exact ⟨True.intro,by omega⟩
  | split H M =>
    obtain ⟨i,l,lc,r,rc,hshape,hH,hM⟩ := BoundaryParent.split_shape cells shape pivot time H M he
    subst shape
    have hread := rep_at state.stores.heap 0 0 ctx
      (.branch i (.hit pivot) time (.cell l lc) (.cell r rc)) hm.stored.stored
    simp only [Rep,root] at hread
    have hh := BoundaryRows.get_live cells _ hm.active lc
    have hm' := BoundaryRows.get_live cells _ hm.active rc
    have hcH := (BoundaryRows.get_correct_cost lc (CutContext.liveCells cells
      (plug ctx (.branch i (.hit pivot) time (.cell l lc) (.cell r rc))))).2
    have hcM := (BoundaryRows.get_correct_cost rc (CutContext.liveCells cells
      (plug ctx (.branch i (.hit pivot) time (.cell l lc) (.cell r rc))))).2
    simp only [readEvent,root,hread.1,hread.2.1,hread.2.2,hh,hm',hH,hM]
    exact ⟨True.intro,by omega⟩

def locate (state : CollapseView.State α) (rows : List (Nat × List α))
    (pivot y : α) (time : Nat) : Option (Nat × MemberLists.CellEvent α) × Nat :=
  let found := BoundaryRows.seek y rows
  match found.1 with
  | none => (none,found.2+1)
  | some row =>
    let picked := target state pivot time row.1
    match picked.1 with
    | none => (none,found.2+picked.2+2)
    | some handle =>
      let event := readEvent state rows handle
      (event.1.map (fun e => (handle,e)),found.2+picked.2+event.2+5)

theorem locate_correct_cost (state : CollapseView.State α) (cells : Nat → List α) (shape : Shape α)
    (pivot y : α) (time : Nat) (A : α → Bool) (hm : CollapseView.Model state cells shape)
    (hc : BoundaryClassified.Classified pivot time A (interpret cells shape))
    (hy : y ∈ (fringe (interpret cells shape)).flatten) :
    ∃ ctx fragment event, shape = plug ctx fragment ∧
      interpret cells fragment = embed pivot time event ∧ BoundaryClassified.Event A event ∧
      y ∈ MemberLists.contents event ∧ BoundaryContext.Separated pivot time ctx ∧
      (locate state (CutContext.liveCells cells shape) pivot y time).1 = some (root fragment,event) ∧
      (locate state (CutContext.liveCells cells shape) pivot y time).2 ≤
        2*(fringe (interpret cells shape)).flatten.length+8*(CutContext.liveCells cells shape).length+22 := by
  have hinput : y ∈ ((CutContext.liveCells cells shape).map Prod.snd).flatten := by
    simpa only [CutContext.live_cells_fringe] using hy
  obtain ⟨row,hfind⟩ := BoundaryRows.seek_complete y (CutContext.liveCells cells shape) hinput
  have hrow := BoundaryRows.seek_sound y (CutContext.liveCells cells shape) row hfind
  have hvalue := (CutContext.live_cell_contents cells shape row hrow.1).1
  have hslot : row.1 ∈ slots shape := (CutContext.live_keys_sublist cells shape).subset
    (List.mem_map.mpr ⟨row,hrow.1,rfl⟩)
  obtain ⟨ctx,fragment,event,hshape,he,hEvent,hhead,hsep⟩ :=
    BoundaryFragment.active_fragment cells shape pivot y time A hc hy
  have hmodel : CollapseView.Model state cells (plug ctx fragment) := hshape ▸ hm
  have hmember : y ∈ cells row.1 := hvalue ▸ hrow.2
  have hlocal : row.1 ∈ slots fragment := BoundaryParent.fragment_slot cells ctx fragment row.1 y
    hmodel.verticesUnique (hshape ▸ hslot) hmember (by simpa only [he,embed_vertices] using hhead)
  have ht := target_correct_cost state cells ctx fragment pivot time row.1 event hmodel he hsep hlocal
  have hr := read_correct_cost state cells ctx fragment pivot time event hmodel he
  rw [← hshape] at hr
  have hf := (BoundaryRows.seek_correct_cost y (CutContext.liveCells cells shape)).2
  rw [CutContext.live_cells_fringe] at hf
  refine ⟨ctx,fragment,event,hshape,he,hEvent,hhead,hsep,?_,?_⟩
  · simp only [locate,hfind,ht.1,hr.1,Option.map_some]
  · simp only [locate,hfind,ht.1,ht.2]
    omega

end DynamicLexBFS.BoundaryLocate
