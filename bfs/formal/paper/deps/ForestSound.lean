module
public import SpanForest

@[expose] public section

namespace DynamicLexBFS.ForestSound
open History CertificateIntervals SpanAnnotation SpanForest
variable {α : Type}

def Sound : MarkForest α → Prop
  | .empty => True
  | .node m _ _ children siblings =>
      m.vertex :: labels children = project false m.subtree ∧
        Sound children ∧ Sound siblings

theorem selected_labels (h : Tree α) (hv : PopValidity.Valid h) :
    (SliceMarks.marks h).map SliceMarks.Mark.vertex = project false h := by
  induction h with
  | cell C => rfl
  | done v t => rfl
  | branch k t cache l r ihl ihr =>
      cases k with
      | root => simp only [SliceMarks.marks, List.map_append, ihl hv.1, ihr hv.2, project]
      | hit v => simp only [SliceMarks.marks, List.map_append, ihl hv.1, ihr hv.2, project]
      | pop v =>
          simp only [SliceMarks.marks, List.map_cons, ihr hv.2, project, hv.1,
            List.singleton_append]

theorem collect_labels (hd : Decorates h start ann) (hv : PopValidity.Valid h)
    (tail : MarkForest α) :
    labels (collect ann tail).forest = project false h ++ labels tail := by
  rw [SpanForest.collect_labels hd, selected_labels h hv]

theorem collect_sound (hd : Decorates h start ann) (hv : PopValidity.Valid h)
    (tail : MarkForest α) (ht : Sound tail) : Sound (collect ann tail).forest := by
  induction hd generalizing tail with
  | cell => exact ht
  | done => exact ⟨rfl, True.intro, ht⟩
  | @branch l lo left r right k t cache hl hr ihl ihr =>
      cases k with
      | root => exact ihl hv.1 _ (ihr hv.2 tail ht)
      | hit v => exact ihl hv.1 _ (ihr hv.2 tail ht)
      | pop v =>
          refine ⟨?_, ihr hv.2 .empty True.intro, ht⟩
          simp only [project, hv.1, List.singleton_append]
          rw [collect_labels hr hv.2]
          simp only [labels_empty, List.append_nil]

end DynamicLexBFS.ForestSound
