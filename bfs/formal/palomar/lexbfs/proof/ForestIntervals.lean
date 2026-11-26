module
public import ForestRange
public import ForestFamily

@[expose] public section

namespace DynamicLexBFS.ForestIntervals
open GenericForest ForestFamily ForestRange
variable {α β : Type}

theorem roots_lower (f : Forest β) (start finish : Nat)
    (hf : Range start finish f) (q : Node β) (hq : q ∈ roots f) :
    start ≤ q.lower := by
  induction f generalizing start finish with
  | empty => simp [roots] at hq
  | node m lo hi children siblings ihc ihs =>
      simp only [roots, List.mem_cons] at hq
      rcases hq with he | hs
      · subst q
        exact Nat.le_of_eq hf.1.symm
      · have hq := ihs hi finish hf.2.2 hs
        have hc := width children (lo + 1) hi hf.2.1
        have hl := hf.1
        omega

theorem roots_ordered (f : Forest β) (start finish : Nat)
    (hf : Range start finish f) :
    (roots f).Pairwise (fun p q => p.lower < q.lower) := by
  induction f generalizing start finish with
  | empty => exact List.Pairwise.nil
  | node m lo hi children siblings ihc ihs =>
      apply List.Pairwise.cons
      · intro q hq
        have hq := roots_lower siblings hi finish hf.2.2 q hq
        have hc := width children (lo + 1) hi hf.2.1
        change lo < q.lower
        omega
      · exact ihs hi finish hf.2.2

theorem member_range (f : Forest β) (start finish : Nat)
    (hf : Range start finish f) (q : Node β) (hq : q ∈ family f) :
    Range (q.lower + 1) q.upper q.children := by
  induction f generalizing start finish q with
  | empty => simp [family] at hq
  | node m lo hi children siblings ihc ihs =>
      simp only [family, List.mem_cons, List.mem_append] at hq
      rcases hq with he | hc | hs
      · subst q
        exact hf.2.1
      · exact ihc (lo + 1) hi hf.2.1 q hc
      · exact ihs hi finish hf.2.2 q hs

theorem children_ordered (f : Forest β) (start finish : Nat)
    (hf : Range start finish f) (q : Node β) (hq : q ∈ family f) :
    (roots q.children).Pairwise (fun p q => p.lower < q.lower) :=
  roots_ordered q.children (q.lower + 1) q.upper (member_range f start finish hf q hq)

theorem located (label : β → α) (f : Forest β) (start finish : Nat)
    (hf : Range start finish f) (q : Node β) (hq : q ∈ family f) :
    ∃ before after,
      labels label f = before ++ contents label q ++ after ∧
      q.lower = start + before.length ∧
      q.upper = q.lower + (contents label q).length := by
  induction f generalizing start finish q with
  | empty => simp [family] at hq
  | node m lo hi children siblings ihc ihs =>
      simp only [family, List.mem_cons, List.mem_append] at hq
      rcases hq with he | hc | hs
      · subst q
        refine ⟨[], labels label siblings, ?_, ?_, ?_⟩
        · simp [labels_node, contents]
        · simpa using hf.1
        · have hw := width children (lo + 1) hi hf.2.1
          simp only [contents, List.length_cons, labels_length]
          omega
      · rcases ihc (lo + 1) hi hf.2.1 q hc with ⟨before, after, he, hl, hu⟩
        refine ⟨label m :: before, after ++ labels label siblings, ?_, ?_, hu⟩
        · rw [labels_node, he]
          simp only [List.cons_append, List.append_assoc]
        · simp only [List.length_cons]
          have hh := hf.1
          omega
      · rcases ihs hi finish hf.2.2 q hs with ⟨before, after, he, hl, hu⟩
        refine ⟨label m :: (labels label children ++ before), after, ?_, ?_, hu⟩
        · rw [labels_node, he]
          simp only [List.cons_append, List.append_assoc]
        · have hw := width children (lo + 1) hi hf.2.1
          have hh := hf.1
          simp only [List.length_cons, List.length_append, labels_length]
          omega

theorem interval (label : β → α) (f : Forest β) (finish : Nat)
    (hf : Range 0 finish f) (q : Node β) (hq : q ∈ family f) :
    ((labels label f).drop q.lower).take (q.upper - q.lower) = contents label q := by
  rcases located label f 0 finish hf q hq with ⟨before, after, he, hl, hu⟩
  have hl : q.lower = before.length := by simpa using hl
  have hu : q.upper - q.lower = (contents label q).length := by omega
  rw [he, hu, hl]
  simp [List.append_assoc]

end DynamicLexBFS.ForestIntervals
