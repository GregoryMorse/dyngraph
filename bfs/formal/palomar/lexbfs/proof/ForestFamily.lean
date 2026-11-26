module
public import GenericForest

@[expose] public section

namespace DynamicLexBFS.ForestFamily
open GenericForest
variable {α β : Type}

structure Node (β : Type) where
  mark : β
  lower : Nat
  upper : Nat
  children : Forest β

def family : Forest β → List (Node β)
  | .empty => []
  | .node m lo hi children siblings =>
      ⟨m,lo,hi,children⟩ :: (family children ++ family siblings)

def roots : Forest β → List (Node β)
  | .empty => []
  | .node m lo hi children siblings => ⟨m,lo,hi,children⟩ :: roots siblings

def contents (label : β → α) (q : Node β) : List α :=
  label q.mark :: labels label q.children

theorem family_marks (f : Forest β) : (family f).map Node.mark = entries f := by
  induction f with
  | empty => rfl
  | node m lo hi children siblings ihc ihs => simp [family, entries, ihc, ihs]

theorem family_labels (label : β → α) (f : Forest β) :
    (family f).map (fun q => label q.mark) = labels label f := by
  have hm := congrArg (List.map label) (family_marks f)
  simpa only [List.map_map, Function.comp_def, labels] using hm

theorem roots_family (f : Forest β) (q : Node β) (hq : q ∈ roots f) :
    q ∈ family f := by
  induction f with
  | empty => simp [roots] at hq
  | node m lo hi children siblings ihc ihs =>
      simp only [roots, List.mem_cons] at hq
      rcases hq with he | hs
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr (ihs hs))))

theorem contents_subset (label : β → α) (f : Forest β) (q : Node β)
    (hq : q ∈ family f) : ∀ w ∈ contents label q, w ∈ labels label f := by
  induction f generalizing q with
  | empty => simp [family] at hq
  | node m lo hi children siblings ihc ihs =>
      intro w hw
      simp only [family, List.mem_cons, List.mem_append] at hq
      simp only [labels_node, List.mem_cons, List.mem_append]
      rcases hq with he | hc | hs
      · subst q
        simp only [contents, List.mem_cons] at hw
        exact hw.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (ihc q hc w hw))
      · exact Or.inr (Or.inr (ihs q hs w hw))

theorem label_member (label : β → α) (f : Forest β) (q : Node β)
    (hq : q ∈ family f) : label q.mark ∈ labels label f := by
  exact contents_subset label f q hq (label q.mark) (List.mem_cons_self)

theorem children_nodup (label : β → α) (m : β) (lo hi : Nat)
    (children siblings : Forest β)
    (hn : (labels label (.node m lo hi children siblings)).Nodup) :
    (labels label children).Nodup := by
  rw [labels_node] at hn
  exact (List.nodup_append.mp (List.nodup_cons.mp hn).2).1

theorem siblings_nodup (label : β → α) (m : β) (lo hi : Nat)
    (children siblings : Forest β)
    (hn : (labels label (.node m lo hi children siblings)).Nodup) :
    (labels label siblings).Nodup := by
  rw [labels_node] at hn
  exact (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1

theorem branches_disjoint (label : β → α) (m : β) (lo hi : Nat)
    (children siblings : Forest β)
    (hn : (labels label (.node m lo hi children siblings)).Nodup) :
    ∀ w ∈ labels label children, w ∉ labels label siblings := by
  rw [labels_node] at hn
  intro w hc hs
  exact (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.2 w hc w hs rfl

theorem root_omits_children (label : β → α) (m : β) (lo hi : Nat)
    (children siblings : Forest β)
    (hn : (labels label (.node m lo hi children siblings)).Nodup) :
    label m ∉ labels label children := by
  rw [labels_node] at hn
  intro hm
  exact (List.nodup_cons.mp hn).1 (List.mem_append.mpr (Or.inl hm))

theorem root_omits_siblings (label : β → α) (m : β) (lo hi : Nat)
    (children siblings : Forest β)
    (hn : (labels label (.node m lo hi children siblings)).Nodup) :
    label m ∉ labels label siblings := by
  rw [labels_node] at hn
  intro hm
  exact (List.nodup_cons.mp hn).1 (List.mem_append.mpr (Or.inr hm))

theorem contents_nodup (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (q : Node β) (hq : q ∈ family f) :
    (contents label q).Nodup := by
  induction f generalizing q with
  | empty => simp [family] at hq
  | node m lo hi children siblings ihc ihs =>
      simp only [family, List.mem_cons, List.mem_append] at hq
      rcases hq with he | hc | hs
      · subst q
        exact List.nodup_cons.mpr ⟨root_omits_children label m lo hi children siblings hn,
          children_nodup label m lo hi children siblings hn⟩
      · exact ihc (children_nodup label m lo hi children siblings hn) q hc
      · exact ihs (siblings_nodup label m lo hi children siblings hn) q hs

theorem descendant_omits (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (p q : Node β)
    (hp : p ∈ family f) (hq : q ∈ family p.children) :
    label p.mark ∉ contents label q := by
  intro hm
  have hh := contents_nodup label f hn p hp
  exact (List.nodup_cons.mp hh).1
    (contents_subset label p.children q hq (label p.mark) hm)

end DynamicLexBFS.ForestFamily
