module
public import CoReachability

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {C : Type v} {P : Type p}

def HeaderCoReaches (owner : V → C) (edges : V → C → Prop) (selected : C → Prop) : C → Prop :=
  ReachesSelected (headerCondensation owner edges) selected

def coCoreHeaderEdges (owner : V → C) (edges : V → C → Prop) (selected : C → Prop)
    (tail : V) (head : C) : Prop :=
  HeaderCoReaches owner edges selected (owner tail) ∧ HeaderCoReaches owner edges selected head ∧ edges tail head

def coResidualHeaderEdges (owner : V → C) (edges : V → C → Prop) (selected : C → Prop)
    (tail : V) (head : C) : Prop :=
  ¬ HeaderCoReaches owner edges selected (owner tail) ∧ ¬ HeaderCoReaches owner edges selected head ∧ edges tail head

def coCorePoolFeeds (owner : V → C) (edges : V → C → Prop) (selected : C → Prop)
    (feeds : P → C → Prop) (pool : P) (head : C) : Prop :=
  feeds pool head ∧ HeaderCoReaches owner edges selected head

def coResidualPoolFeeds (owner : V → C) (edges : V → C → Prop) (selected : C → Prop)
    (feeds : P → C → Prop) : Sum P {tail : V // HeaderCoReaches owner edges selected (owner tail)} → C → Prop
  | .inl pool, head => feeds pool head ∧ ¬ HeaderCoReaches owner edges selected head
  | .inr tail, head => edges tail.val head ∧ ¬ HeaderCoReaches owner edges selected head

theorem co_core_header_condensation (owner : V → C) (edges : V → C → Prop) (selected : C → Prop) :
    headerCondensation owner (coCoreHeaderEdges owner edges selected) =
      inside (headerCondensation owner edges) (HeaderCoReaches owner edges selected) := by
  funext first last
  apply propext
  constructor
  · intro ⟨tail, same, coreTail, coreLast, edge⟩
    exact ⟨same ▸ coreTail, coreLast, tail, same, edge⟩
  · intro ⟨coreFirst, coreLast, tail, same, edge⟩
    exact ⟨tail, same, same.symm ▸ coreFirst, coreLast, edge⟩

theorem co_residual_header_condensation (owner : V → C) (edges : V → C → Prop) (selected : C → Prop) :
    headerCondensation owner (coResidualHeaderEdges owner edges selected) =
      inside (headerCondensation owner edges) (fun head => ¬ HeaderCoReaches owner edges selected head) := by
  funext first last
  apply propext
  constructor
  · intro ⟨tail, same, outsideTail, outsideLast, edge⟩
    exact ⟨same ▸ outsideTail, outsideLast, tail, same, edge⟩
  · intro ⟨outsideFirst, outsideLast, tail, same, edge⟩
    exact ⟨tail, same, same.symm ▸ outsideFirst, outsideLast, edge⟩

theorem co_reaching_header_no_incoming {owner : V → C} {edges : V → C → Prop} {selected : C → Prop}
    {tail : V} {head : C} (outside : ¬ HeaderCoReaches owner edges selected (owner tail))
    (member : HeaderCoReaches owner edges selected head) : ¬ edges tail head :=
  fun edge => co_reaching_no_incoming outside member ⟨tail, rfl, edge⟩

theorem co_core_header_selected_reach {owner : V → C} {edges : V → C → Prop} {selected : C → Prop}
    {head : C} (member : HeaderCoReaches owner edges selected head) :
    ReachesSelected (headerCondensation owner (coCoreHeaderEdges owner edges selected)) selected head := by
  rw [co_core_header_condensation]
  exact co_reaching_selected_restriction member

theorem co_core_header_pool_reached {owner : V → C} {edges : V → C → Prop} {selected : C → Prop}
    {feeds : P → C → Prop} {head : C}
    (reached : PoolReached (headerCondensation owner edges) feeds head)
    (member : HeaderCoReaches owner edges selected head) :
    PoolReached (headerCondensation owner (coCoreHeaderEdges owner edges selected))
      (coCorePoolFeeds owner edges selected feeds) head := by
  rw [co_core_header_condensation]
  exact co_reaching_pool_restriction reached member

theorem co_core_header_pool_lift {owner : V → C} {edges : V → C → Prop} {selected : C → Prop}
    {feeds : P → C → Prop} {head : C}
    (reached : PoolReached (headerCondensation owner (coCoreHeaderEdges owner edges selected))
      (coCorePoolFeeds owner edges selected feeds) head) :
    PoolReached (headerCondensation owner edges) feeds head := by
  rw [co_core_header_condensation] at reached
  obtain ⟨pool, start, feed, path⟩ := reached
  exact ⟨pool, start, feed.1, reach_mono (fun _ _ edge => edge.2.2) path⟩

theorem co_residual_header_pool_reached {owner : V → C} {edges : V → C → Prop} {selected : C → Prop}
    {feeds : P → C → Prop} {head : C}
    (reached : PoolReached (headerCondensation owner edges) feeds head)
    (outside : ¬ HeaderCoReaches owner edges selected head) :
    PoolReached (headerCondensation owner (coResidualHeaderEdges owner edges selected))
      (coResidualPoolFeeds owner edges selected feeds) head := by
  rw [co_residual_header_condensation]
  obtain ⟨pool, start, feed, path⟩ := reached
  revert outside
  induction path with
  | refl =>
    intro outside
    have direct : coResidualPoolFeeds owner edges selected feeds (.inl pool) start := ⟨feed, outside⟩
    exact pool_reached_feed direct
  | @tail previous last _ edge ih =>
    intro outside
    classical
    by_cases corePrevious : HeaderCoReaches owner edges selected previous
    · obtain ⟨tail, same, arc⟩ := edge
      have coreTail : HeaderCoReaches owner edges selected (owner tail) := same.symm ▸ corePrevious
      have direct : coResidualPoolFeeds owner edges selected feeds (.inr ⟨tail, coreTail⟩) last := ⟨arc, outside⟩
      exact pool_reached_feed direct
    · exact pool_reached_step (ih corePrevious) ⟨corePrevious, outside, edge⟩

theorem co_residual_header_pool_lift {owner : V → C} {edges : V → C → Prop} {selected : C → Prop}
    {feeds : P → C → Prop} {head : C}
    (coreReached : ∀ core, HeaderCoReaches owner edges selected core →
      PoolReached (headerCondensation owner edges) feeds core)
    (reached : PoolReached (headerCondensation owner (coResidualHeaderEdges owner edges selected))
      (coResidualPoolFeeds owner edges selected feeds) head) :
    PoolReached (headerCondensation owner edges) feeds head := by
  rw [co_residual_header_condensation] at reached
  obtain ⟨pool, start, feed, path⟩ := reached
  have startReached : PoolReached (headerCondensation owner edges) feeds start := by
    cases pool with
    | inl original => exact pool_reached_feed feed.1
    | inr tail => exact pool_reached_step (coreReached (owner tail.val) tail.property) ⟨tail.val, rfl, feed.1⟩
  exact pool_reached_path startReached (reach_mono (fun _ _ edge => edge.2.2) path)

theorem header_co_reachability_pool_decomposition (owner : V → C) (edges : V → C → Prop)
    (selected : C → Prop) (feeds : P → C → Prop) :
    (∀ head, PoolReached (headerCondensation owner edges) feeds head) ↔
      (∀ head, HeaderCoReaches owner edges selected head →
        PoolReached (headerCondensation owner (coCoreHeaderEdges owner edges selected))
          (coCorePoolFeeds owner edges selected feeds) head) ∧
      (∀ head, ¬ HeaderCoReaches owner edges selected head →
        PoolReached (headerCondensation owner (coResidualHeaderEdges owner edges selected))
          (coResidualPoolFeeds owner edges selected feeds) head) := by
  constructor
  · intro allReached
    exact ⟨fun head member => co_core_header_pool_reached (allReached head) member,
      fun head outside => co_residual_header_pool_reached (allReached head) outside⟩
  · intro ⟨coreReached, residualReached⟩ head
    classical
    by_cases member : HeaderCoReaches owner edges selected head
    · exact co_core_header_pool_lift (coreReached head member)
    · exact co_residual_header_pool_lift
        (fun core inside => co_core_header_pool_lift (coreReached core inside)) (residualReached head member)

end ReducibleFlow.Formal

