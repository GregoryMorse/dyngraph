module
public import SliceMarkProgram

@[expose] public section

/-! The marking program's structural counts are bounded by the actual
certificate size and hence by the graph's vertex/arc count. Its emitted
constructor pairs include the otherwise discarded first root mark. -/
namespace DynamicLexBFS.SliceMarkBound
open History Completion SliceMarks SliceMarkProgram
variable {α : Type}

theorem nodes_equiv (h h' : Tree α) (he : Equiv h h') : Size.nodes h = Size.nodes h' := by
  induction he with
  | cell hp => rfl
  | done v t => rfl
  | branch hl hr ihl ihr => simp only [Size.nodes, ihl, ihr]

theorem graph_counts [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (ho : RootedOrder E r V order)
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    (program r stored).visits ≤ 2 * (V.length + Size.arcs E V) + 4 ∧
      (program r stored).emitted ≤ 2 * (V.length + Size.arcs E V) + 4 := by
  have hsub : ∀ v ∈ order, v ∈ V := by
    intro v hv
    exact reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv)
  have hncount := Size.certificate_size_bound E r V order hr hn ho.2.1 hsub
  rw [← nodes_equiv stored _ he] at hncount
  have hp := program_counts r stored
  omega

theorem emitted_exact [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    (program r stored).emitted = order.length + 1 := by
  have hm := stored_mark_order E r V order stored hr hn ho.2.2.2 he
  have hlen : (marks stored).length = order.length := by
    simpa only [List.length_map] using congrArg List.length hm
  rw [← hlen]
  cases hs : marks stored with
  | nil =>
    have heq : order = [] := by simpa [hs] using hm.symm
    have hhead := ho.1
    simp [heq] at hhead
  | cons first tail => simp [program, collect_emitted, collect_items, hs]

end DynamicLexBFS.SliceMarkBound
