module
public import GenericForest

@[expose] public section

namespace DynamicLexBFS.SpanForest
open History SliceMarks SpanAnnotation GenericForest
variable {α : Type}

abbrev MarkForest (α : Type) := Forest (Mark α)

def labels (f : MarkForest α) : List α := GenericForest.labels Mark.vertex f

structure Result (α : Type) where
  forest : MarkForest α
  visits : Nat
  emitted : Nat

/-- The executable pass uses a tail accumulator. The append operations in
    entries specify the output and are not called by collect. -/
def collect : SpanTree α → MarkForest α → Result α
  | .leaf h lo hi, tail =>
      match h with
      | .done v t => ⟨.node ⟨v,t,h⟩ lo hi .empty tail, 1, 1⟩
      | _ => ⟨tail, 1, 0⟩
  | .fork h lo hi l r, tail =>
      match h with
      | .branch (.pop v) t _ _ _ =>
          let children := collect r .empty
          ⟨.node ⟨v,t,h⟩ lo hi children.forest tail,
            1 + children.visits, 1 + children.emitted⟩
      | _ =>
          let right := collect r tail
          let left := collect l right.forest
          ⟨left.forest, 1 + right.visits + left.visits,
            right.emitted + left.emitted⟩

theorem labels_empty : labels (Forest.empty : MarkForest α) = [] := rfl

theorem labels_node (m : Mark α) (lo hi : Nat) (children siblings : MarkForest α) :
    labels (.node m lo hi children siblings) =
      m.vertex :: (labels children ++ labels siblings) := by
  exact GenericForest.labels_node Mark.vertex m lo hi children siblings

theorem entries_length (f : MarkForest α) : (entries f).length = nodes f :=
  GenericForest.entries_length f

theorem collect_entries (hd : Decorates h start ann) (tail : MarkForest α) :
    entries (collect ann tail).forest = marks h ++ entries tail := by
  induction hd generalizing tail with
  | cell => rfl
  | done => rfl
  | branch hl hr ihl ihr =>
      cases ‹Kind α› <;> simp [collect, entries, marks, ihl, ihr, List.append_assoc]

theorem collect_counts (hd : Decorates h start ann) (tail : MarkForest α) :
    (collect ann tail).visits ≤ Size.nodes h ∧
      (collect ann tail).emitted ≤ (collect ann tail).visits := by
  induction hd generalizing tail with
  | cell => simp [collect, Size.nodes]
  | done => simp [collect, Size.nodes]
  | @branch l lo left r right k t cache hl hr ihl ihr =>
      have hr := ihr tail
      have hl := ihl (collect right tail).forest
      have hp := ihr .empty
      cases k <;> simp only [collect, Size.nodes] at * <;> omega

theorem collect_nodes (hd : Decorates h start ann) (tail : MarkForest α) :
    nodes (collect ann tail).forest = (collect ann tail).emitted + nodes tail := by
  induction hd generalizing tail with
  | cell => simp [collect]
  | done => simp [collect, nodes]
  | @branch l lo left r right k t cache hl hr ihl ihr =>
      have hr := ihr tail
      have hl := ihl (collect right tail).forest
      have hp := ihr .empty
      cases k <;> simp only [collect, nodes] at * <;> omega

theorem collect_emitted (hd : Decorates h start ann) (tail : MarkForest α) :
    (collect ann tail).emitted = (marks h).length := by
  have he := congrArg List.length (collect_entries hd tail)
  have hn := collect_nodes hd tail
  simp only [List.length_append, entries_length] at he
  omega

theorem collect_labels (hd : Decorates h start ann) (tail : MarkForest α) :
    labels (collect ann tail).forest = (marks h).map Mark.vertex ++ labels tail := by
  simp only [labels, GenericForest.labels, collect_entries hd, List.map_append]

end DynamicLexBFS.SpanForest
