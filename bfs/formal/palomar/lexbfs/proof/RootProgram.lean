module
public import RootForm
public import ForestRange

@[expose] public section

namespace DynamicLexBFS.RootProgram
open History CertificateIntervals SliceMarks SpanAnnotation GenericForest SpanForest
variable {α : Type}

/-- Keep one root for the complete reachable slice and collect its descendants. -/
def run (r : α) : SpanTree α → SpanForest.Result α
  | .leaf h lo hi =>
      match h with
      | .done _ _ => ⟨.node ⟨r,1,h⟩ lo hi .empty .empty, 1, 1⟩
      | _ => ⟨.empty, 1, 0⟩
  | .fork h lo hi _ right =>
      match h with
      | .branch .root _ _ _ _ =>
          let children := collect right .empty
          ⟨.node ⟨r,1,h⟩ lo hi children.forest .empty,
            1 + children.visits, 1 + children.emitted⟩
      | _ => ⟨.empty, 1, 0⟩

def Correct (r : α) (h : Tree α) (start : Nat) (ann : SpanTree α)
    (out : SpanForest.Result α) : Prop :=
  entries out.forest = SliceMarkRoot.normalized r h ∧
  ForestSound.Sound out.forest ∧
  ForestRange.Range start (upper ann) out.forest ∧
  out.visits ≤ Size.nodes h ∧ out.emitted ≤ out.visits ∧
  nodes out.forest = out.emitted

theorem correct (r : α) (hd : Decorates h start ann) (hf : RootForm.Form r h)
    (hv : PopValidity.Valid h) : Correct r h start ann (run r ann) := by
  rcases hf with he | ⟨right, he⟩
  · subst h
    cases hd
    simp [Correct, run, SliceMarkRoot.normalized, SliceMarkRoot.normalize, marks, entries,
      ForestSound.Sound, SpanForest.labels, GenericForest.labels, project,
      ForestRange.Range, upper, Size.nodes, nodes]
  · subst h
    cases hd with
    | branch hl hr =>
        cases hl
        have he := collect_entries hr (.empty : MarkForest α)
        have hs := ForestSound.collect_sound hr hv.2 .empty True.intro
        have hl := ForestSound.collect_labels hr hv.2 (.empty : MarkForest α)
        have hb := collect_counts hr (.empty : MarkForest α)
        have hn := collect_nodes hr (.empty : MarkForest α)
        have hi := ForestRange.collect_range hr hv.2 (.empty : MarkForest α) _ rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [run, SliceMarkRoot.normalized, SliceMarkRoot.normalize, marks, entries] using
            congrArg (List.cons ⟨r,1,Tree.branch Kind.root 0 [] (.done r 1) right⟩) he
        · simp only [run, ForestSound.Sound, project, List.singleton_append]
          refine ⟨?_, hs, True.intro⟩
          simpa only [SpanForest.labels_empty, List.append_nil] using
            congrArg (List.cons r) hl
        · exact ⟨rfl, hi, rfl⟩
        · simp only [run, Size.nodes]
          omega
        · simp only [run]
          omega
        · simpa [run, nodes] using hn

theorem stored_correct [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α)
    (ho : Completion.RootedOrder E r V order)
    (he : Equiv h (History.run E 1 order (Size.initial r V))) :
    Correct r h 0 (annotate h 0).tree (run r (annotate h 0).tree) :=
  correct r (annotate_correct h 0) (RootForm.stored E r V order h ho he)
    (PopValidity.stored_valid E r V order h he)

theorem root_shape (r : α) (hd : Decorates h start ann) (hf : RootForm.Form r h) :
    ∃ children, (run r ann).forest =
      .node ⟨r,1,h⟩ start (upper ann) children .empty := by
  rcases hf with he | ⟨right, he⟩
  · subst h
    cases hd
    exact ⟨.empty,rfl⟩
  · subst h
    cases hd with
    | branch hl hr =>
        cases hl
        exact ⟨_,rfl⟩

end DynamicLexBFS.RootProgram
