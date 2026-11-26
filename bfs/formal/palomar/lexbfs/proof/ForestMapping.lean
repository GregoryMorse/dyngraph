module
public import ForestStructure

@[expose] public section

namespace DynamicLexBFS.ForestMapping
open GenericForest ForestFamily
variable {α β γ : Type}

def mapNode (g : β → γ) (q : Node β) : Node γ :=
  ⟨g q.mark,q.lower,q.upper,GenericForest.map g q.children⟩

theorem family_map (g : β → γ) (f : Forest β) :
    family (GenericForest.map g f) = (family f).map (mapNode g) := by
  induction f with
  | empty => rfl
  | node m lo hi children siblings ihc ihs =>
      simp [GenericForest.map, family, mapNode, ihc, ihs]

theorem roots_map (g : β → γ) (f : Forest β) :
    roots (GenericForest.map g f) = (roots f).map (mapNode g) := by
  induction f with
  | empty => rfl
  | node m lo hi children siblings ihc ihs =>
      simp [GenericForest.map, roots, mapNode, ihs]

theorem contents_map (label : γ → α) (g : β → γ) (q : Node β) :
    contents label (mapNode g q) = contents (label ∘ g) q := by
  simp only [contents, mapNode, GenericForest.map_labels, Function.comp_def]

theorem member_lift (g : β → γ) (f : Forest β) (q : Node γ)
    (hq : q ∈ family (GenericForest.map g f)) :
    ∃ p ∈ family f, q = mapNode g p := by
  rw [family_map, List.mem_map] at hq
  obtain ⟨p, hp, he⟩ := hq
  exact ⟨p, hp, he.symm⟩

end DynamicLexBFS.ForestMapping
