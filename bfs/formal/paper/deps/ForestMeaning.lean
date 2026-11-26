module
public import ForestSound
public import ForestFamily

@[expose] public section

namespace DynamicLexBFS.ForestMeaning
open History CertificateIntervals GenericForest ForestFamily
variable {α : Type}

theorem member_sound (f : SpanForest.MarkForest α) (hf : ForestSound.Sound f)
    (q : Node (SliceMarks.Mark α)) (hq : q ∈ family f) :
    contents SliceMarks.Mark.vertex q = project false q.mark.subtree := by
  induction f generalizing q with
  | empty => simp [family] at hq
  | node m lo hi children siblings ihc ihs =>
      simp only [family, List.mem_cons, List.mem_append] at hq
      rcases hq with he | hc | hs
      · subst q
        exact hf.1
      · exact ihc hf.2.1 q hc
      · exact ihs hf.2.2 q hs

theorem mark_member (f : SpanForest.MarkForest α) (q : Node (SliceMarks.Mark α))
    (hq : q ∈ family f) : q.mark ∈ entries f := by
  rw [← family_marks]
  exact List.mem_map.mpr ⟨q,hq,rfl⟩

end DynamicLexBFS.ForestMeaning
