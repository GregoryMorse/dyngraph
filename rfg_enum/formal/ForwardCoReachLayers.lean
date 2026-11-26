module
public import HeaderCoReachability

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {A : Type u} {B : Type v}

def forwardLayerRelation (left : A → A → Prop) (right : B → B → Prop) (cross : A → B → Prop)
    (first last : Sum A B) : Prop :=
  triangularRelation right left cross (Sum.swap first) (Sum.swap last)

theorem forward_layer_swapped_reach {left : A → A → Prop} {right : B → B → Prop} {cross : A → B → Prop}
    {first last : Sum A B} (path : Reach (forwardLayerRelation left right cross) first last) :
    Reach (triangularRelation right left cross) (Sum.swap first) (Sum.swap last) :=
  reach_map Sum.swap (fun _ _ edge => edge) path

theorem forward_layer_unswapped_reach {left : A → A → Prop} {right : B → B → Prop} {cross : A → B → Prop}
    {first last : Sum B A} (path : Reach (triangularRelation right left cross) first last) :
    Reach (forwardLayerRelation left right cross) (Sum.swap first) (Sum.swap last) :=
  reach_map Sum.swap (fun first last edge => by cases first <;> cases last <;> exact edge) path

theorem forward_layer_acyclic_iff (left : A → A → Prop) (right : B → B → Prop) (cross : A → B → Prop) :
    Acyclic (forwardLayerRelation left right cross) ↔ Acyclic left ∧ Acyclic right := by
  constructor
  · intro acyclic
    exact ⟨fun first last edge path => acyclic (.inl first) (.inl last) edge
        (reach_map Sum.inl (fun _ _ arc => arc) path),
      fun first last edge path => acyclic (.inr first) (.inr last) edge
        (reach_map Sum.inr (fun _ _ arc => arc) path)⟩
  · intro ⟨leftAcyclic, rightAcyclic⟩ first last edge path
    exact (triangular_acyclic_iff right left cross).mpr ⟨rightAcyclic, leftAcyclic⟩
      (Sum.swap first) (Sum.swap last) edge (forward_layer_swapped_reach path)

theorem forward_layer_left_reach {left : A → A → Prop} {right : B → B → Prop} {cross : A → B → Prop}
    {first last : A} (path : Reach (forwardLayerRelation left right cross) (.inl first) (.inl last)) :
    Reach left first last := triangular_right_reach (forward_layer_swapped_reach path)

theorem forward_layer_no_backward_reach {left : A → A → Prop} {right : B → B → Prop} {cross : A → B → Prop}
    {first : B} {last : A} : ¬ Reach (forwardLayerRelation left right cross) (.inr first) (.inl last) := by
  intro path
  obtain ⟨target, impossible, _⟩ := triangular_left_reach (forward_layer_swapped_reach path)
  cases impossible

theorem forward_layer_left_selected_iff (left : A → A → Prop) (right : B → B → Prop)
    (cross : A → B → Prop) (selected : A → Prop) (vertex : A) :
    ReachesSelected (forwardLayerRelation left right cross) (Sum.elim selected (fun _ => False)) (.inl vertex) ↔
      ReachesSelected left selected vertex := by
  constructor
  · intro ⟨target, chosen, path⟩
    cases target with
    | inl target => exact ⟨target, chosen, forward_layer_left_reach path⟩
    | inr target => exact False.elim chosen
  · intro ⟨target, chosen, path⟩
    exact ⟨.inl target, chosen, reach_map Sum.inl (fun _ _ edge => edge) path⟩

theorem forward_layer_right_unselected (left : A → A → Prop) (right : B → B → Prop)
    (cross : A → B → Prop) (selected : A → Prop) (vertex : B) :
    ¬ ReachesSelected (forwardLayerRelation left right cross) (Sum.elim selected (fun _ => False)) (.inr vertex) := by
  intro ⟨target, chosen, path⟩
  cases target with
  | inl target => exact forward_layer_no_backward_reach path
  | inr target => exact chosen

theorem forward_layer_exact_co_reachability (left : A → A → Prop) (right : B → B → Prop)
    (cross : A → B → Prop) (selected : A → Prop) (allLeft : ∀ vertex, ReachesSelected left selected vertex)
    (vertex : Sum A B) :
    ReachesSelected (forwardLayerRelation left right cross) (Sum.elim selected (fun _ => False)) vertex ↔
      leftSourceRequired vertex := by
  cases vertex with
  | inl vertex => exact ⟨fun _ => True.intro,
      fun _ => (forward_layer_left_selected_iff left right cross selected vertex).mpr (allLeft vertex)⟩
  | inr vertex => exact ⟨forward_layer_right_unselected left right cross selected vertex, False.elim⟩

end ReducibleFlow.Formal

