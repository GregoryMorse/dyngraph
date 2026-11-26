module
public import SourceLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}

def headerCondensation {V : Type u} {C : Type v} {D : Type z} (owner : V → C)
    (edges : V → D → Prop) (i : C) (j : D) : Prop := ∃ tail, owner tail = i ∧ edges tail j

def ProperHeaderEdges {V : Type u} {C : Type v} (owner : V → C) (edges : V → C → Prop) : Prop :=
  ∀ tail head, edges tail head → owner tail ≠ head

def sourceHeaderLayerEdges (core : B → J → Prop) (cross : A → J → Prop) :
    Sum A B → Sum I J → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr j => cross a j
  | .inr _, .inl _ => False
  | .inr b, .inr j => core b j

theorem header_source_layer_condensation (leftOwner : A → I) (rightOwner : B → J)
    (core : B → J → Prop) (cross : A → J → Prop) :
    headerCondensation (Sum.map leftOwner rightOwner) (sourceHeaderLayerEdges core cross) =
      sourceLayerRelation (headerCondensation rightOwner core) (headerCondensation leftOwner cross) := by
  funext i j
  apply propext
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      constructor
      · intro ⟨tail, _, edge⟩
        cases tail <;> exact edge
      · exact False.elim
    | inr j =>
      constructor
      · intro ⟨tail, owner, edge⟩
        cases tail with
        | inl a => exact ⟨a, Sum.inl.inj owner, edge⟩
        | inr b => cases owner
      · intro ⟨tail, owner, edge⟩
        exact ⟨.inl tail, congrArg Sum.inl owner, edge⟩
  | inr i =>
    cases j with
    | inl j =>
      constructor
      · intro ⟨tail, _, edge⟩
        cases tail <;> exact edge
      · exact False.elim
    | inr j =>
      constructor
      · intro ⟨tail, owner, edge⟩
        cases tail with
        | inl a => cases owner
        | inr b => exact ⟨b, Sum.inr.inj owner, edge⟩
      · intro ⟨tail, owner, edge⟩
        exact ⟨.inr tail, congrArg Sum.inr owner, edge⟩

theorem header_source_layer_acyclic_iff (leftOwner : A → I) (rightOwner : B → J)
    (core : B → J → Prop) (cross : A → J → Prop) :
    Acyclic (headerCondensation (Sum.map leftOwner rightOwner) (sourceHeaderLayerEdges core cross)) ↔
      Acyclic (headerCondensation rightOwner core) := by
  rw [header_source_layer_condensation, source_layer_acyclic_iff]

theorem header_source_layer_proper_iff (leftOwner : A → I) (rightOwner : B → J)
    (core : B → J → Prop) (cross : A → J → Prop) :
    ProperHeaderEdges (Sum.map leftOwner rightOwner) (sourceHeaderLayerEdges core cross) ↔
      ProperHeaderEdges rightOwner core := by
  constructor
  · intro proper tail head edge same
    exact proper (.inr tail) (.inr head) edge (congrArg Sum.inr same)
  · intro proper tail head edge same
    cases tail with
    | inl a =>
      cases head with
      | inl i => exact edge
      | inr j => cases same
    | inr b =>
      cases head with
      | inl i => exact edge
      | inr j => exact proper b j edge (Sum.inr.inj same)

theorem header_source_layer_left_source (leftOwner : A → I) (rightOwner : B → J)
    (core : B → J → Prop) (cross : A → J → Prop) (i : I) :
    Source (headerCondensation (Sum.map leftOwner rightOwner) (sourceHeaderLayerEdges core cross)) (.inl i) := by
  rw [header_source_layer_condensation]
  exact source_layer_left_source _ _ i

theorem header_source_no_incoming (leftOwner : A → I) (rightOwner : B → J)
    (edges : Sum A B → Sum I J → Prop)
    (sources : ∀ i : I, Source (headerCondensation (Sum.map leftOwner rightOwner) edges) (.inl i))
    (tail : Sum A B) (i : I) : ¬ edges tail (.inl i) := by
  intro edge
  exact sources i (Sum.map leftOwner rightOwner tail) ⟨tail, rfl, edge⟩

theorem header_source_layer_roundtrip (leftOwner : A → I) (rightOwner : B → J)
    (edges : Sum A B → Sum I J → Prop)
    (sources : ∀ i : I, Source (headerCondensation (Sum.map leftOwner rightOwner) edges) (.inl i)) :
    sourceHeaderLayerEdges (fun b j => edges (.inr b) (.inr j))
      (fun a j => edges (.inl a) (.inr j)) = edges := by
  funext tail head
  cases tail <;> cases head
  · apply propext
    exact ⟨False.elim, header_source_no_incoming leftOwner rightOwner edges sources _ _⟩
  · rfl
  · apply propext
    exact ⟨False.elim, header_source_no_incoming leftOwner rightOwner edges sources _ _⟩
  · rfl

end ReducibleFlow.Formal

