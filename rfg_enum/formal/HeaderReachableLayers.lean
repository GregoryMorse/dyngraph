module
public import PoolReachability
public import MarkedHeaderGraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z} {P : Type p}

def reachableLayerHeaderEdges (left : A → I → Prop) (right : B → J → Prop) (cross : B → I → Prop) :
    Sum A B → Sum I J → Prop
  | .inl a, .inl i => left a i
  | .inl _, .inr _ => False
  | .inr b, .inl i => cross b i
  | .inr b, .inr j => right b j

theorem reachable_layer_header_condensation (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : B → I → Prop) :
    headerCondensation (Sum.map leftOwner rightOwner) (reachableLayerHeaderEdges left right cross) =
      triangularRelation (headerCondensation leftOwner left) (headerCondensation rightOwner right)
        (headerCondensation rightOwner cross) := by
  funext first last
  apply propext
  cases first with
  | inl first =>
    cases last with
    | inl last =>
      constructor
      · intro ⟨tail, owner, edge⟩
        cases tail with
        | inl tail => exact ⟨tail, Sum.inl.inj owner, edge⟩
        | inr tail => cases owner
      · intro ⟨tail, owner, edge⟩
        exact ⟨.inl tail, congrArg Sum.inl owner, edge⟩
    | inr last =>
      constructor
      · intro ⟨tail, owner, edge⟩
        cases tail with
        | inl tail => exact edge
        | inr tail => cases owner
      · exact False.elim
  | inr first =>
    cases last with
    | inl last =>
      constructor
      · intro ⟨tail, owner, edge⟩
        cases tail with
        | inl tail => cases owner
        | inr tail => exact ⟨tail, Sum.inr.inj owner, edge⟩
      · intro ⟨tail, owner, edge⟩
        exact ⟨.inr tail, congrArg Sum.inr owner, edge⟩
    | inr last =>
      constructor
      · intro ⟨tail, owner, edge⟩
        cases tail with
        | inl tail => exact False.elim edge
        | inr tail => exact ⟨tail, Sum.inr.inj owner, edge⟩
      · intro ⟨tail, owner, edge⟩
        exact ⟨.inr tail, congrArg Sum.inr owner, edge⟩

theorem reachable_layer_header_proper_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : B → I → Prop) :
    ProperHeaderEdges (Sum.map leftOwner rightOwner) (reachableLayerHeaderEdges left right cross) ↔
      ProperHeaderEdges leftOwner left ∧ ProperHeaderEdges rightOwner right := by
  constructor
  · intro proper
    exact ⟨fun tail head edge same => proper (.inl tail) (.inl head) edge (congrArg Sum.inl same),
      fun tail head edge same => proper (.inr tail) (.inr head) edge (congrArg Sum.inr same)⟩
  · intro ⟨leftProper, rightProper⟩ tail head edge same
    cases tail with
    | inl tail =>
      cases head with
      | inl head => exact leftProper tail head edge (Sum.inl.inj same)
      | inr head => exact edge
    | inr tail =>
      cases head with
      | inl head => cases same
      | inr head => exact rightProper tail head edge (Sum.inr.inj same)

theorem reachable_layer_header_acyclic_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : B → I → Prop) :
    Acyclic (headerCondensation (Sum.map leftOwner rightOwner) (reachableLayerHeaderEdges left right cross)) ↔
      Acyclic (headerCondensation leftOwner left) ∧ Acyclic (headerCondensation rightOwner right) := by
  rw [reachable_layer_header_condensation, triangular_acyclic_iff]

theorem reachable_layer_header_pool_left_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : B → I → Prop)
    (feeds : P → I → Prop) (head : I) :
    PoolReached (headerCondensation (Sum.map leftOwner rightOwner) (reachableLayerHeaderEdges left right cross))
      (leftPoolFeeds feeds) (.inl head) ↔ PoolReached (headerCondensation leftOwner left) feeds head := by
  rw [reachable_layer_header_condensation]
  exact triangular_pool_reached_left_iff _ _ _ feeds head

theorem reachable_layer_header_pool_right_false (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : B → I → Prop)
    (feeds : P → I → Prop) (head : J) :
    ¬ PoolReached (headerCondensation (Sum.map leftOwner rightOwner) (reachableLayerHeaderEdges left right cross))
      (leftPoolFeeds feeds) (.inr head) := by
  rw [reachable_layer_header_condensation]
  exact triangular_pool_unreached_right _ _ _ feeds head

theorem exact_reachable_layer_no_exit (leftOwner : A → I) (rightOwner : B → J)
    (edges : Sum A B → Sum I J → Prop) (feeds : P → Sum I J → Prop)
    (exactReach : ∀ head, PoolReached (headerCondensation (Sum.map leftOwner rightOwner) edges) feeds head ↔
      leftSourceRequired head) (tail : A) (head : J) : ¬ edges (.inl tail) (.inr head) := by
  intro edge
  have reached := (exactReach (.inl (leftOwner tail))).mpr True.intro
  have next := pool_reached_step reached ⟨.inl tail, rfl, edge⟩
  exact (exactReach (.inr head)).mp next

theorem exact_reachable_layer_no_right_feed (leftOwner : A → I) (rightOwner : B → J)
    (edges : Sum A B → Sum I J → Prop) (feeds : P → Sum I J → Prop)
    (exactReach : ∀ head, PoolReached (headerCondensation (Sum.map leftOwner rightOwner) edges) feeds head ↔
      leftSourceRequired head) (pool : P) (head : J) : ¬ feeds pool (.inr head) := by
  intro feed
  exact (exactReach (.inr head)).mp (pool_reached_feed feed)

theorem reachable_layer_header_roundtrip (leftOwner : A → I) (rightOwner : B → J)
    (edges : Sum A B → Sum I J → Prop) (feeds : P → Sum I J → Prop)
    (exactReach : ∀ head, PoolReached (headerCondensation (Sum.map leftOwner rightOwner) edges) feeds head ↔
      leftSourceRequired head) :
    reachableLayerHeaderEdges (fun tail head => edges (.inl tail) (.inl head))
      (fun tail head => edges (.inr tail) (.inr head))
      (fun tail head => edges (.inr tail) (.inl head)) = edges := by
  funext tail head
  cases tail with
  | inl tail =>
    cases head with
    | inl head => rfl
    | inr head =>
      apply propext
      exact ⟨False.elim, exact_reachable_layer_no_exit leftOwner rightOwner edges feeds exactReach tail head⟩
  | inr tail => cases head <;> rfl

theorem reachable_layer_pool_feeds_roundtrip (leftOwner : A → I) (rightOwner : B → J)
    (edges : Sum A B → Sum I J → Prop) (feeds : P → Sum I J → Prop)
    (exactReach : ∀ head, PoolReached (headerCondensation (Sum.map leftOwner rightOwner) edges) feeds head ↔
      leftSourceRequired head) : leftPoolFeeds (fun pool head => feeds pool (.inl head)) = feeds := by
  funext pool head
  cases head with
  | inl head => rfl
  | inr head =>
    apply propext
    exact ⟨False.elim, exact_reachable_layer_no_right_feed leftOwner rightOwner edges feeds exactReach pool head⟩

end ReducibleFlow.Formal

