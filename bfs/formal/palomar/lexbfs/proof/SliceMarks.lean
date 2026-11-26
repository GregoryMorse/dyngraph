module
public import PopValidity
public import SelectedStamps

@[expose] public section

/-! An explicit traversal replaces each pop's left selected leaf by the
pop node itself. It emits one mark per selected vertex, in replay order.
The list definition here specifies the output; a separate accumulator
procedure will avoid repeated concatenation when constructing that output. -/
namespace DynamicLexBFS.SliceMarks
open History RecordedSubtree
variable {α : Type}

structure Mark (α : Type) where
  vertex : α
  time : Nat
  subtree : Tree α

def marks : Tree α → List (Mark α)
  | .cell _ => []
  | .done v t => [⟨v,t,.done v t⟩]
  | .branch (.pop v) t cache l r => ⟨v,t,.branch (.pop v) t cache l r⟩ :: marks r
  | .branch .root _ _ l r | .branch (.hit _) _ _ l r => marks l ++ marks r

theorem marked_stamps (h : Tree α) (hv : PopValidity.Valid h) :
    (marks h).map (fun m => (m.vertex,m.time)) = SelectedStamps.stamps h := by
  induction h with
  | cell C => rfl
  | done v t => rfl
  | branch k t cache l r ihl ihr =>
    cases k with
    | root => simp only [marks, List.map_append, ihl hv.1, ihr hv.2, SelectedStamps.stamps]
    | hit v => simp only [marks, List.map_append, ihl hv.1, ihr hv.2, SelectedStamps.stamps]
    | pop v =>
      obtain ⟨hl, hr⟩ := hv
      simp only [marks, List.map_cons, ihr hr, SelectedStamps.stamps, hl,
        List.singleton_append]

theorem stored_mark_stamps [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 order (Size.initial r V))
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    (marks stored).map (fun m => (m.vertex,m.time)) = HistoryLinear.stamp 1 order := by
  rw [marked_stamps stored (PopValidity.stored_valid E r V order stored he)]
  exact SelectedStamps.stored_stamps E r V order stored hr hn hv he

theorem stored_mark_order [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 order (Size.initial r V))
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    (marks stored).map Mark.vertex = order := by
  have hs := congrArg (List.map Prod.fst) (stored_mark_stamps E r V order stored hr hn hv he)
  simpa only [List.map_map, Function.comp_def, HistoryLinear.stamp_vertices] using hs

theorem mark_subtree (h : Tree α) (m : Mark α) (hm : m ∈ marks h) :
    IsSubtree m.subtree h := by
  induction h with
  | cell C => simp [marks] at hm
  | done v t =>
    have he := List.mem_singleton.mp hm
    subst m
    exact .here _
  | branch k t cache l r ihl ihr =>
    cases k with
    | root =>
      rcases List.mem_append.mp hm with hl | hr
      · exact .left _ _ _ (ihl hl)
      · exact .right _ _ _ (ihr hr)
    | hit v =>
      rcases List.mem_append.mp hm with hl | hr
      · exact .left _ _ _ (ihl hl)
      · exact .right _ _ _ (ihr hr)
    | pop v =>
      rcases List.mem_cons.mp hm with he | hr
      · subst m; exact .here _
      · exact .right _ _ _ (ihr hr)

theorem stored_marks_unique [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : Completion.RootedOrder E r V order)
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    ((marks stored).map Mark.vertex).Nodup ∧ (marks stored).length = order.length := by
  have hm := stored_mark_order E r V order stored hr hn ho.2.2.2 he
  exact ⟨hm.symm ▸ ho.2.1, by simpa only [List.length_map] using congrArg List.length hm⟩

end DynamicLexBFS.SliceMarks
