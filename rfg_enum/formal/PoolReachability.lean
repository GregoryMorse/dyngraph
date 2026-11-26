module
public import HeaderGraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v
variable {P : Type u} {A : Type w} {B : Type v}

def PoolReached {C : Type w} (edges : C → C → Prop) (feeds : P → C → Prop) (head : C) : Prop :=
  ∃ pool start, feeds pool start ∧ Reach edges start head

theorem pool_reached_feed {C : Type w} {edges : C → C → Prop} {feeds : P → C → Prop}
    {pool : P} {head : C} (feed : feeds pool head) : PoolReached edges feeds head :=
  ⟨pool, head, feed, Reach.refl⟩

theorem pool_reached_step {C : Type w} {edges : C → C → Prop} {feeds : P → C → Prop}
    {first second : C} (before : PoolReached edges feeds first) (edge : edges first second) :
    PoolReached edges feeds second := by
  obtain ⟨pool, start, feed, path⟩ := before
  exact ⟨pool, start, feed, Reach.tail path edge⟩

theorem pool_reached_path {C : Type w} {edges : C → C → Prop} {feeds : P → C → Prop}
    {first second : C} (before : PoolReached edges feeds first) (path : Reach edges first second) :
    PoolReached edges feeds second := by
  obtain ⟨pool, start, feed, beforePath⟩ := before
  exact ⟨pool, start, feed, reach_trans beforePath path⟩

def triangularRelation (left : A → A → Prop) (right : B → B → Prop) (cross : B → A → Prop) :
    Sum A B → Sum A B → Prop
  | .inl a, .inl b => left a b
  | .inl _, .inr _ => False
  | .inr b, .inl a => cross b a
  | .inr a, .inr b => right a b

theorem triangular_left_reach {left : A → A → Prop} {right : B → B → Prop} {cross : B → A → Prop}
    {start : A} {target : Sum A B} (path : Reach (triangularRelation left right cross) (.inl start) target) :
    ∃ last, target = .inl last ∧ Reach left start last := by
  induction path with
  | refl => exact ⟨start, rfl, Reach.refl⟩
  | @tail previous target _ edge ih =>
    obtain ⟨last, same, before⟩ := ih
    subst previous
    cases target with
    | inl target => exact ⟨target, rfl, Reach.tail before edge⟩
    | inr target => exact False.elim edge

theorem triangular_right_reach {left : A → A → Prop} {right : B → B → Prop} {cross : B → A → Prop}
    {start last : B} (path : Reach (triangularRelation left right cross) (.inr start) (.inr last)) :
    Reach right start last := by
  have helper : ∀ target, Reach (triangularRelation left right cross) (.inr start) target →
      ∀ last, target = .inr last → Reach right start last := by
    intro target walk
    induction walk with
    | refl =>
      intro last same
      have equal := Sum.inr.inj same
      subst last
      exact Reach.refl
    | @tail previous target _ edge ih =>
      intro last same
      subst target
      cases previous with
      | inl previous => exact False.elim edge
      | inr previous => exact Reach.tail (ih previous rfl) edge
  exact helper _ path last rfl

theorem triangular_left_reach_lift {left : A → A → Prop} {right : B → B → Prop} {cross : B → A → Prop}
    {first last : A} (path : Reach left first last) :
    Reach (triangularRelation left right cross) (.inl first) (.inl last) :=
  reach_map Sum.inl (fun _ _ edge => edge) path

theorem triangular_right_reach_lift {left : A → A → Prop} {right : B → B → Prop} {cross : B → A → Prop}
    {first last : B} (path : Reach right first last) :
    Reach (triangularRelation left right cross) (.inr first) (.inr last) :=
  reach_map Sum.inr (fun _ _ edge => edge) path

theorem triangular_acyclic_iff (left : A → A → Prop) (right : B → B → Prop) (cross : B → A → Prop) :
    Acyclic (triangularRelation left right cross) ↔ Acyclic left ∧ Acyclic right := by
  constructor
  · intro acyclic
    exact ⟨fun first last edge back => acyclic (.inl first) (.inl last) edge (triangular_left_reach_lift back),
      fun first last edge back => acyclic (.inr first) (.inr last) edge (triangular_right_reach_lift back)⟩
  · intro ⟨leftAcyclic, rightAcyclic⟩ first last edge back
    cases first with
    | inl first =>
      cases last with
      | inl last =>
        obtain ⟨target, same, path⟩ := triangular_left_reach back
        have equal : first = target := Sum.inl.inj same
        subst target
        exact leftAcyclic first last edge path
      | inr last => exact edge
    | inr first =>
      cases last with
      | inl last =>
        obtain ⟨target, impossible, _⟩ := triangular_left_reach back
        cases impossible
      | inr last => exact rightAcyclic first last edge (triangular_right_reach back)

def leftPoolFeeds (feeds : P → A → Prop) (pool : P) : Sum A B → Prop
  | .inl head => feeds pool head
  | .inr _ => False

theorem triangular_pool_reached_left_iff (left : A → A → Prop) (right : B → B → Prop)
    (cross : B → A → Prop) (feeds : P → A → Prop) (head : A) :
    PoolReached (triangularRelation left right cross) (leftPoolFeeds feeds) (.inl head) ↔
      PoolReached left feeds head := by
  constructor
  · intro ⟨pool, start, feed, path⟩
    cases start with
    | inl start =>
      obtain ⟨last, same, path⟩ := triangular_left_reach path
      have equal : head = last := Sum.inl.inj same
      subst last
      exact ⟨pool, start, feed, path⟩
    | inr start => exact False.elim feed
  · intro ⟨pool, start, feed, path⟩
    exact ⟨pool, .inl start, feed, triangular_left_reach_lift path⟩

theorem triangular_pool_unreached_right (left : A → A → Prop) (right : B → B → Prop)
    (cross : B → A → Prop) (feeds : P → A → Prop) (head : B) :
    ¬ PoolReached (triangularRelation left right cross) (leftPoolFeeds feeds) (.inr head) := by
  intro ⟨pool, start, feed, path⟩
  cases start with
  | inl start =>
    obtain ⟨last, impossible, _⟩ := triangular_left_reach path
    cases impossible
  | inr start => exact feed

end ReducibleFlow.Formal

