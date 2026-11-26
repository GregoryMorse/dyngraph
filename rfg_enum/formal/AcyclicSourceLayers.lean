module
public import DAGLayers
public import AcyclicFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {A : Type u} {B : Type w}

theorem finite_acyclic_source_reaches (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (target : V) : ∃ source, Source E source ∧ Reach E source target := by
  classical
  apply (finite_acyclic_wellFounded vertices.elements vertices.complete acyclic).induction target
  intro v ih
  by_cases incoming : ∃ p, E p v
  · obtain ⟨p, edge⟩ := incoming
    obtain ⟨source, noIncoming, path⟩ := ih p edge
    exact ⟨source, noIncoming, Reach.tail path edge⟩
  · exact ⟨v, fun p edge => incoming ⟨p, edge⟩, Reach.refl⟩

theorem finite_acyclic_has_source (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) (nonempty : Nonempty V) : ∃ source, Source E source := by
  obtain ⟨v⟩ := nonempty
  obtain ⟨source, noIncoming, _⟩ := finite_acyclic_source_reaches vertices acyclic v
  exact ⟨source, noIncoming⟩

def sourceLayerRelation (core : B → B → Prop) (cross : A → B → Prop) :
    Sum A B → Sum A B → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr b => cross a b
  | .inr _, .inl _ => False
  | .inr a, .inr b => core a b

theorem source_layer_right_reach {core : B → B → Prop} {cross : A → B → Prop}
    {a : B} {target : Sum A B} (path : Reach (sourceLayerRelation core cross) (.inr a) target) :
    ∃ b, target = .inr b ∧ Reach core a b := by
  induction path with
  | refl => exact ⟨a, rfl, Reach.refl⟩
  | @tail p q before edge ih =>
    obtain ⟨b, same, corePath⟩ := ih
    subst p
    cases q with
    | inl q => exact False.elim edge
    | inr q => exact ⟨q, rfl, Reach.tail corePath edge⟩

theorem source_layer_core_reach {core : B → B → Prop} {cross : A → B → Prop}
    {a b : B} (path : Reach core a b) :
    Reach (sourceLayerRelation core cross) (.inr a) (.inr b) := by
  induction path with
  | refl => exact Reach.refl
  | tail before edge ih => exact Reach.tail ih edge

theorem source_layer_acyclic_iff (core : B → B → Prop) (cross : A → B → Prop) :
    Acyclic (sourceLayerRelation core cross) ↔ Acyclic core := by
  constructor
  · intro acyclic a b edge back
    exact acyclic (.inr a) (.inr b) edge (source_layer_core_reach back)
  · intro acyclic a b edge back
    cases a with
    | inl a =>
      cases b with
      | inl b => exact edge
      | inr b =>
        obtain ⟨c, impossible, _⟩ := source_layer_right_reach back
        cases impossible
    | inr a =>
      cases b with
      | inl b => exact edge
      | inr b =>
        obtain ⟨c, same, coreBack⟩ := source_layer_right_reach back
        have equal : a = c := Sum.inr.inj same
        subst c
        exact acyclic a b edge coreBack

theorem source_layer_left_source (core : B → B → Prop) (cross : A → B → Prop) (a : A) :
    Source (sourceLayerRelation core cross) (.inl a) := by
  intro v edge
  cases v <;> exact edge

theorem source_layer_relation_roundtrip (E : Sum A B → Sum A B → Prop)
    (sources : ∀ a : A, Source E (.inl a)) :
    sourceLayerRelation (fun a b => E (.inr a) (.inr b))
      (fun a b => E (.inl a) (.inr b)) = E := by
  funext a b
  cases a <;> cases b
  · apply propext
    exact ⟨False.elim, fun edge => sources _ _ edge⟩
  · rfl
  · apply propext
    exact ⟨False.elim, fun edge => sources _ _ edge⟩
  · rfl

end ReducibleFlow.Formal

