module
public import SpanAnnotation

@[expose] public section

namespace DynamicLexBFS.GenericForest
variable {α β γ : Type}

inductive Forest (β : Type) where
  | empty
  | node (payload : β) (lower upper : Nat) (children siblings : Forest β)

def entries : Forest β → List β
  | .empty => []
  | .node m _ _ children siblings => m :: (entries children ++ entries siblings)

def labels (label : β → α) (f : Forest β) : List α := (entries f).map label

def nodes : Forest β → Nat
  | .empty => 0
  | .node _ _ _ children siblings => 1 + nodes children + nodes siblings

def map (g : β → γ) : Forest β → Forest γ
  | .empty => .empty
  | .node m lo hi children siblings =>
      .node (g m) lo hi (map g children) (map g siblings)

structure MapResult (γ : Type) where
  forest : Forest γ
  visits : Nat
  emitted : Nat

/-- Each nonempty case makes one payload-function call and one output node.
    The projection uses a single payload field access for that call. -/
def mapProgram (g : β → γ) : Forest β → MapResult γ
  | .empty => ⟨.empty, 1, 0⟩
  | .node m lo hi children siblings =>
      let c := mapProgram g children
      let s := mapProgram g siblings
      ⟨.node (g m) lo hi c.forest s.forest,
        1 + c.visits + s.visits, 1 + c.emitted + s.emitted⟩

theorem labels_empty (label : β → α) : labels label Forest.empty = [] := rfl

theorem labels_node (label : β → α) (m : β) (lo hi : Nat)
    (children siblings : Forest β) :
    labels label (.node m lo hi children siblings) =
      label m :: (labels label children ++ labels label siblings) := by
  simp only [labels, entries, List.map_cons, List.map_append]

theorem entries_length (f : Forest β) : (entries f).length = nodes f := by
  induction f with
  | empty => rfl
  | node m lo hi children siblings ihc ihs =>
      simp only [entries, List.length_cons, List.length_append, ihc, ihs, nodes]
      omega

theorem map_entries (g : β → γ) (f : Forest β) :
    entries (map g f) = (entries f).map g := by
  induction f with
  | empty => rfl
  | node m lo hi children siblings ihc ihs =>
      simp [map, entries, ihc, ihs]

theorem map_labels (g : β → γ) (label : γ → α) (f : Forest β) :
    labels label (map g f) = labels (fun m => label (g m)) f := by
  simp only [labels, map_entries, List.map_map, Function.comp_def]

theorem map_nodes (g : β → γ) (f : Forest β) : nodes (map g f) = nodes f := by
  induction f with
  | empty => rfl
  | node m lo hi children siblings ihc ihs => simp only [map, nodes, ihc, ihs]

theorem mapProgram_forest (g : β → γ) (f : Forest β) :
    (mapProgram g f).forest = map g f := by
  induction f with
  | empty => rfl
  | node m lo hi children siblings ihc ihs => simp only [mapProgram, map, ihc, ihs]

theorem mapProgram_counts (g : β → γ) (f : Forest β) :
    (mapProgram g f).visits = 2 * nodes f + 1 ∧
      (mapProgram g f).emitted = nodes f := by
  induction f with
  | empty => simp [mapProgram, nodes]
  | node m lo hi children siblings ihc ihs =>
      simp only [mapProgram, nodes]
      omega

theorem labels_length (label : β → α) (f : Forest β) :
    (labels label f).length = nodes f := by
  simp only [labels, List.length_map, entries_length]

end DynamicLexBFS.GenericForest
