module
public import ForwardCoReachLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {A : Type u} {B : Type v} {I : Type w} {J : Type z} {P : Type p}

def coReachLayerHeaderEdges (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop)
    (tail : Sum A B) (head : Sum I J) : Prop :=
  reachableLayerHeaderEdges right left cross (Sum.swap tail) (Sum.swap head)

def coReachLayerPoolFeeds (left : P → I → Prop) (right : P → J → Prop) (pool : P) : Sum I J → Prop :=
  Sum.elim (left pool) (right pool)

def coReachRemainingPoolFeeds (right : P → J → Prop) (cross : A → J → Prop) : Sum P A → J → Prop :=
  Sum.elim right cross

theorem co_reach_layer_header_condensation (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) :
    headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross) =
      forwardLayerRelation (headerCondensation leftOwner left) (headerCondensation rightOwner right)
        (headerCondensation leftOwner cross) := by
  funext first last
  apply propext
  cases first with
  | inl first =>
    cases last with
    | inl last =>
      constructor
      · intro ⟨tail, same, edge⟩
        cases tail with
        | inl tail => exact ⟨tail, Sum.inl.inj same, edge⟩
        | inr tail => cases same
      · intro ⟨tail, same, edge⟩
        exact ⟨.inl tail, congrArg Sum.inl same, edge⟩
    | inr last =>
      constructor
      · intro ⟨tail, same, edge⟩
        cases tail with
        | inl tail => exact ⟨tail, Sum.inl.inj same, edge⟩
        | inr tail => cases same
      · intro ⟨tail, same, edge⟩
        exact ⟨.inl tail, congrArg Sum.inl same, edge⟩
  | inr first =>
    cases last with
    | inl last =>
      constructor
      · intro ⟨tail, same, edge⟩
        cases tail with
        | inl tail => cases same
        | inr tail => exact edge
      · exact False.elim
    | inr last =>
      constructor
      · intro ⟨tail, same, edge⟩
        cases tail with
        | inl tail => cases same
        | inr tail => exact ⟨tail, Sum.inr.inj same, edge⟩
      · intro ⟨tail, same, edge⟩
        exact ⟨.inr tail, congrArg Sum.inr same, edge⟩

theorem co_reach_layer_header_proper_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) :
    ProperHeaderEdges (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross) ↔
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
      | inr head => cases same
    | inr tail =>
      cases head with
      | inl head => exact edge
      | inr head => exact rightProper tail head edge (Sum.inr.inj same)

theorem co_reach_layer_header_acyclic_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) :
    Acyclic (headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross)) ↔
      Acyclic (headerCondensation leftOwner left) ∧ Acyclic (headerCondensation rightOwner right) := by
  rw [co_reach_layer_header_condensation, forward_layer_acyclic_iff]

theorem co_reach_layer_header_selected_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) (selected : I → Prop) (head : I) :
    HeaderCoReaches (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross)
      (Sum.elim selected (fun _ => False)) (.inl head) ↔ HeaderCoReaches leftOwner left selected head := by
  unfold HeaderCoReaches
  rw [co_reach_layer_header_condensation]
  exact forward_layer_left_selected_iff _ _ _ selected head

theorem co_reach_layer_header_right_unselected (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) (selected : I → Prop) (head : J) :
    ¬ HeaderCoReaches (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross)
      (Sum.elim selected (fun _ => False)) (.inr head) := by
  unfold HeaderCoReaches
  rw [co_reach_layer_header_condensation]
  exact forward_layer_right_unselected _ _ _ selected head

theorem co_reach_layer_header_exact_core (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) (selected : I → Prop)
    (allLeft : ∀ head, HeaderCoReaches leftOwner left selected head) (head : Sum I J) :
    HeaderCoReaches (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross)
      (Sum.elim selected (fun _ => False)) head ↔ leftSourceRequired head := by
  unfold HeaderCoReaches
  rw [co_reach_layer_header_condensation]
  exact forward_layer_exact_co_reachability _ _ _ selected allLeft head

theorem co_reach_layer_pool_left_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop)
    (leftFeeds : P → I → Prop) (rightFeeds : P → J → Prop) (head : I) :
    PoolReached (headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross))
      (coReachLayerPoolFeeds leftFeeds rightFeeds) (.inl head) ↔
      PoolReached (headerCondensation leftOwner left) leftFeeds head := by
  rw [co_reach_layer_header_condensation]
  constructor
  · intro ⟨pool, start, feed, path⟩
    cases start with
    | inl start => exact ⟨pool, start, feed, forward_layer_left_reach path⟩
    | inr start => exact False.elim (forward_layer_no_backward_reach path)
  · intro ⟨pool, start, feed, path⟩
    exact ⟨pool, .inl start, feed, reach_map Sum.inl (fun _ _ edge => edge) path⟩

theorem co_reach_layer_pool_right_remaining (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop)
    (leftFeeds : P → I → Prop) (rightFeeds : P → J → Prop) (head : J)
    (reached : PoolReached (headerCondensation (Sum.map leftOwner rightOwner)
      (coReachLayerHeaderEdges left right cross)) (coReachLayerPoolFeeds leftFeeds rightFeeds) (.inr head)) :
    PoolReached (headerCondensation rightOwner right) (coReachRemainingPoolFeeds rightFeeds cross) head := by
  rw [co_reach_layer_header_condensation] at reached
  obtain ⟨pool, start, feed, path⟩ := reached
  have helper : ∀ target, Reach (forwardLayerRelation (headerCondensation leftOwner left)
      (headerCondensation rightOwner right) (headerCondensation leftOwner cross)) start target →
      ∀ last, target = .inr last →
        PoolReached (headerCondensation rightOwner right) (coReachRemainingPoolFeeds rightFeeds cross) last := by
    intro target walk
    induction walk with
    | refl =>
      intro last same
      cases start with
      | inl start => cases same
      | inr start =>
        have equal := Sum.inr.inj same
        subst last
        have direct : coReachRemainingPoolFeeds rightFeeds cross (.inl pool) start := feed
        exact pool_reached_feed direct
    | @tail previous target _ edge ih =>
      intro last same
      subst target
      cases previous with
      | inl previous =>
        obtain ⟨tail, _, arc⟩ := edge
        have direct : coReachRemainingPoolFeeds rightFeeds cross (.inr tail) last := arc
        exact pool_reached_feed direct
      | inr previous => exact pool_reached_step (ih previous rfl) edge
  exact helper _ path head rfl

theorem co_reach_layer_pool_right_lift (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop)
    (leftFeeds : P → I → Prop) (rightFeeds : P → J → Prop) (head : J)
    (allLeft : ∀ head, PoolReached (headerCondensation leftOwner left) leftFeeds head)
    (reached : PoolReached (headerCondensation rightOwner right) (coReachRemainingPoolFeeds rightFeeds cross) head) :
    PoolReached (headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross))
      (coReachLayerPoolFeeds leftFeeds rightFeeds) (.inr head) := by
  rw [co_reach_layer_header_condensation]
  obtain ⟨pool, start, feed, path⟩ := reached
  have startReached : PoolReached (forwardLayerRelation (headerCondensation leftOwner left)
      (headerCondensation rightOwner right) (headerCondensation leftOwner cross))
      (coReachLayerPoolFeeds leftFeeds rightFeeds) (.inr start) := by
    cases pool with
    | inl original =>
      have direct : coReachLayerPoolFeeds leftFeeds rightFeeds original (.inr start) := feed
      exact pool_reached_feed direct
    | inr tail =>
      have before := (co_reach_layer_pool_left_iff leftOwner rightOwner left right cross leftFeeds rightFeeds
        (leftOwner tail)).mpr (allLeft (leftOwner tail))
      rw [co_reach_layer_header_condensation] at before
      exact pool_reached_step before ⟨tail, rfl, feed⟩
  exact pool_reached_path startReached (reach_map Sum.inr (fun _ _ edge => edge) path)

theorem co_reach_layer_all_pool_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop)
    (leftFeeds : P → I → Prop) (rightFeeds : P → J → Prop) :
    (∀ head, PoolReached (headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross))
      (coReachLayerPoolFeeds leftFeeds rightFeeds) head) ↔
      (∀ head, PoolReached (headerCondensation leftOwner left) leftFeeds head) ∧
      (∀ head, PoolReached (headerCondensation rightOwner right) (coReachRemainingPoolFeeds rightFeeds cross) head) := by
  constructor
  · intro reached
    exact ⟨fun head => (co_reach_layer_pool_left_iff leftOwner rightOwner left right cross leftFeeds rightFeeds head).mp
        (reached (.inl head)),
      fun head => co_reach_layer_pool_right_remaining leftOwner rightOwner left right cross leftFeeds rightFeeds head
        (reached (.inr head))⟩
  · intro ⟨leftReached, rightReached⟩ head
    cases head with
    | inl head =>
      exact (co_reach_layer_pool_left_iff leftOwner rightOwner left right cross leftFeeds rightFeeds head).mpr
        (leftReached head)
    | inr head =>
      exact co_reach_layer_pool_right_lift leftOwner rightOwner left right cross leftFeeds rightFeeds head
        leftReached (rightReached head)

end ReducibleFlow.Formal

