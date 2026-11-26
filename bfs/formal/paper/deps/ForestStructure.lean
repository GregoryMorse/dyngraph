module
public import ForestFamily

@[expose] public section

namespace DynamicLexBFS.ForestStructure
open GenericForest ForestFamily
variable {α β : Type}

theorem descendants_member (f : Forest β) (p q : Node β)
    (hp : p ∈ family f) (hq : q ∈ family p.children) : q ∈ family f := by
  induction f generalizing p with
  | empty => simp [family] at hp
  | node m lo hi children siblings ihc ihs =>
      simp only [family, List.mem_cons, List.mem_append] at hp ⊢
      rcases hp with he | hc | hs
      · subst p
        exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inl (ihc p hc hq))
      · exact Or.inr (Or.inr (ihs p hs hq))

theorem descendants_contents (label : β → α) (p q : Node β)
    (hq : q ∈ family p.children) :
    ∀ w ∈ contents label q, w ∈ contents label p := by
  intro w hw
  exact List.mem_cons.mpr (Or.inr (contents_subset label p.children q hq w hw))

theorem irreflexive (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (p : Node β) (hp : p ∈ family f) :
    p ∉ family p.children := by
  intro hh
  exact descendant_omits label f hn p p hp hh (List.mem_cons_self)

theorem root_contents_disjoint (label : β → α) (m : β) (lo hi : Nat)
    (children siblings : Forest β)
    (hn : (labels label (.node m lo hi children siblings)).Nodup) :
    ∀ w ∈ contents label (⟨m,lo,hi,children⟩ : Node β), w ∉ labels label siblings := by
  intro w hw
  simp only [contents, List.mem_cons] at hw
  rcases hw with he | hc
  · subst w
    exact root_omits_siblings label m lo hi children siblings hn
  · exact branches_disjoint label m lo hi children siblings hn w hc

theorem intersecting (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (p q : Node β)
    (hp : p ∈ family f) (hq : q ∈ family f) (w : α)
    (hwp : w ∈ contents label p) (hwq : w ∈ contents label q) :
    p = q ∨ p ∈ family q.children ∨ q ∈ family p.children := by
  induction f generalizing p q with
  | empty => simp [family] at hp
  | node m lo hi children siblings ihc ihs =>
      simp only [family, List.mem_cons, List.mem_append] at hp hq
      rcases hp with hp | hp | hp
      · subst p
        rcases hq with hq | hq | hq
        · exact Or.inl hq.symm
        · exact Or.inr (Or.inr hq)
        · exact False.elim (root_contents_disjoint label m lo hi children siblings hn
            w hwp (contents_subset label siblings q hq w hwq))
      · rcases hq with hq | hq | hq
        · subst q
          exact Or.inr (Or.inl hp)
        · exact ihc (children_nodup label m lo hi children siblings hn) p q hp hq hwp hwq
        · exact False.elim (branches_disjoint label m lo hi children siblings hn w
            (contents_subset label children p hp w hwp)
            (contents_subset label siblings q hq w hwq))
      · rcases hq with hq | hq | hq
        · subst q
          exact False.elim (root_contents_disjoint label m lo hi children siblings hn
            w hwq (contents_subset label siblings p hp w hwp))
        · exact False.elim (branches_disjoint label m lo hi children siblings hn w
            (contents_subset label children q hq w hwq)
            (contents_subset label siblings p hp w hwp))
        · exact ihs (siblings_nodup label m lo hi children siblings hn) p q hp hq hwp hwq

theorem inclusion (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (p q : Node β)
    (hp : p ∈ family f) (hq : q ∈ family f) :
    (∀ w ∈ contents label q, w ∈ contents label p) ↔
      p = q ∨ q ∈ family p.children := by
  constructor
  · intro hi
    have hqv : label q.mark ∈ contents label q := List.mem_cons_self
    rcases intersecting label f hn p q hp hq (label q.mark) (hi _ hqv) hqv
        with he | he | he
    · exact Or.inl he
    · exact False.elim (descendant_omits label f hn q p hq he (hi _ hqv))
    · exact Or.inr he
  · rintro (he | he)
    · subst q
      exact fun _ hw => hw
    · exact descendants_contents label p q he

theorem roots_no_ancestor (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (q : Node β) (hq : q ∈ roots f) :
    ∀ p ∈ family f, q ∉ family p.children := by
  induction f generalizing q with
  | empty => simp [roots] at hq
  | node m lo hi children siblings ihc ihs =>
      intro p hp hc
      simp only [roots, List.mem_cons] at hq
      simp only [family, List.mem_cons, List.mem_append] at hp
      have hv := label_member label p.children q hc
      rcases hq with he | hs
      · subst q
        rcases hp with he | hp | hp
        · subst p
          exact root_omits_children label m lo hi children siblings hn hv
        · exact root_omits_children label m lo hi children siblings hn
            (contents_subset label children p hp (label m) (List.mem_cons.mpr (Or.inr hv)))
        · exact root_omits_siblings label m lo hi children siblings hn
            (contents_subset label siblings p hp (label m) (List.mem_cons.mpr (Or.inr hv)))
      · have hvs := label_member label siblings q (roots_family siblings q hs)
        rcases hp with he | hp | hp
        · subst p
          exact branches_disjoint label m lo hi children siblings hn _ hv hvs
        · exact branches_disjoint label m lo hi children siblings hn _
            (contents_subset label children p hp _ (List.mem_cons.mpr (Or.inr hv))) hvs
        · exact ihs (siblings_nodup label m lo hi children siblings hn) q hs p hp hc

theorem roots_of_no_ancestor (f : Forest β) (q : Node β) (hq : q ∈ family f)
    (ha : ∀ p ∈ family f, q ∉ family p.children) : q ∈ roots f := by
  induction f generalizing q with
  | empty => simp [family] at hq
  | node m lo hi children siblings ihc ihs =>
      simp only [family, List.mem_cons, List.mem_append] at hq
      rcases hq with he | hc | hs
      · exact List.mem_cons.mpr (Or.inl he)
      · exact False.elim (ha ⟨m,lo,hi,children⟩ (List.mem_cons_self) hc)
      · apply List.mem_cons.mpr
        apply Or.inr
        apply ihs q hs
        intro p hp
        exact ha p (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hp))))

theorem direct_child (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (p q : Node β)
    (hp : p ∈ family f) (_hq : q ∈ family f) :
    q ∈ roots p.children ↔
      q ∈ family p.children ∧
      ¬ ∃ z ∈ family f, z ∈ family p.children ∧ q ∈ family z.children := by
  constructor
  · intro hh
    refine ⟨roots_family p.children q hh, ?_⟩
    rintro ⟨z, _, hz, hqz⟩
    have hnp := (List.nodup_cons.mp (contents_nodup label f hn p hp)).2
    exact roots_no_ancestor label p.children hnp q hh z hz hqz
  · rintro ⟨hh, ha⟩
    apply roots_of_no_ancestor p.children q hh
    intro z hz hqz
    exact ha ⟨z, descendants_member f p z hp hz, hz, hqz⟩

def Proper (label : β → α) (q p : Node β) : Prop :=
  (∀ w ∈ contents label q, w ∈ contents label p) ∧
    ¬ (∀ w ∈ contents label p, w ∈ contents label q)

theorem proper_inclusion (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (p q : Node β)
    (hp : p ∈ family f) (hq : q ∈ family f) :
    Proper label q p ↔ q ∈ family p.children := by
  constructor
  · rintro ⟨hs, hnq⟩
    rcases (inclusion label f hn p q hp hq).mp hs with he | he
    · subst q
      exact False.elim (hnq (fun _ hw => hw))
    · exact he
  · intro hh
    refine ⟨descendants_contents label p q hh, ?_⟩
    intro hr
    exact descendant_omits label f hn p q hp hh
      (hr _ (List.mem_cons_self))

theorem direct_inclusion (label : β → α) (f : Forest β)
    (hn : (labels label f).Nodup) (p q : Node β)
    (hp : p ∈ family f) (hq : q ∈ family f) :
    q ∈ roots p.children ↔ Proper label q p ∧
      ¬ ∃ z ∈ family f, Proper label z p ∧ Proper label q z := by
  rw [direct_child label f hn p q hp hq]
  constructor
  · rintro ⟨hh, ha⟩
    refine ⟨(proper_inclusion label f hn p q hp hq).mpr hh, ?_⟩
    rintro ⟨z, hz, hzp, hqz⟩
    exact ha ⟨z, hz, (proper_inclusion label f hn p z hp hz).mp hzp,
      (proper_inclusion label f hn z q hz hq).mp hqz⟩
  · rintro ⟨hh, ha⟩
    refine ⟨(proper_inclusion label f hn p q hp hq).mp hh, ?_⟩
    rintro ⟨z, hz, hzp, hqz⟩
    exact ha ⟨z, hz, (proper_inclusion label f hn p z hp hz).mpr hzp,
      (proper_inclusion label f hn z q hz hq).mpr hqz⟩

end DynamicLexBFS.ForestStructure
