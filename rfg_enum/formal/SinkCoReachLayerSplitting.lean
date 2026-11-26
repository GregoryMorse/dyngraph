module
public import SinkCoReachGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {A : Type u} {B : Type v} {I : Type w} {J : Type z} {P : Type p}

theorem co_reach_layer_sink_targets (leftOwner : A → I) (rightOwner : B → J) (sinks : A → Prop) :
    headerSinkTargets (Sum.map leftOwner rightOwner) (Sum.elim sinks (fun _ => False)) =
      Sum.elim (headerSinkTargets leftOwner sinks) (fun _ => False) := by
  funext head
  apply propext
  cases head with
  | inl head =>
    constructor
    · intro ⟨tail, same, marked⟩
      cases tail with
      | inl tail => exact ⟨tail, Sum.inl.inj same, marked⟩
      | inr tail => exact False.elim marked
    · intro ⟨tail, same, marked⟩
      exact ⟨.inl tail, congrArg Sum.inl same, marked⟩
  | inr head =>
    constructor
    · intro ⟨tail, same, marked⟩
      cases tail with
      | inl tail => cases same
      | inr tail => exact marked
    · exact False.elim

theorem co_reach_layer_pool_feeds_roundtrip (feeds : P → Sum I J → Prop) :
    coReachLayerPoolFeeds (fun pool head => feeds pool (.inl head))
      (fun pool head => feeds pool (.inr head)) = feeds := by
  funext pool head
  cases head <;> rfl

theorem co_reach_remaining_pool_feeds_roundtrip (feeds : Sum P A → J → Prop) :
    coReachRemainingPoolFeeds (fun pool head => feeds (.inl pool) head)
      (fun tail head => feeds (.inr tail) head) = feeds := by
  funext pool head
  cases pool <;> rfl

theorem exact_sink_co_layer_edges_roundtrip (leftOwner : A → I) (rightOwner : B → J)
    (graph : ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired) :
    coReachLayerHeaderEdges
      (fun tail head => graph.val.fst.val.fst.val (.inl tail) (.inl head))
      (fun tail head => graph.val.fst.val.fst.val (.inr tail) (.inr head))
      (fun tail head => graph.val.fst.val.fst.val (.inl tail) (.inr head)) = graph.val.fst.val.fst.val := by
  funext tail head
  cases tail with
  | inl tail => cases head <;> rfl
  | inr tail =>
    cases head with
    | inl head =>
      apply propext
      exact ⟨False.elim, exact_sink_pool_no_incoming graph (.inr tail) (.inl head) (fun h => h) True.intro⟩
    | inr head => rfl

theorem exact_sink_co_layer_marks_roundtrip (leftOwner : A → I) (rightOwner : B → J)
    (graph : ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired) :
    Sum.elim (fun tail => graph.val.snd (.inl tail)) (fun _ => False) = graph.val.snd := by
  funext tail
  cases tail with
  | inl tail => rfl
  | inr tail =>
    apply propext
    exact ⟨False.elim, exact_sink_pool_unmarked_outside graph (.inr tail) (fun h => h)⟩

abbrev CoReachSinkLayerPieces (P : Type p) (leftOwner : A → I) (rightOwner : B → J) :=
  CoReachSinkPoolHeaderGraph P leftOwner × ReachablePoolHeaderGraph (Sum P A) rightOwner

def coReachSinkLayerDecode (leftOwner : A → I) (rightOwner : B → J)
    (pieces : CoReachSinkLayerPieces P leftOwner rightOwner) :
    ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired := by
  let left := pieces.fst.val.fst.val.fst.val
  let right := pieces.snd.val.fst.val
  let cross := fun tail head => pieces.snd.val.snd (.inr tail) head
  let leftFeeds := pieces.fst.val.fst.val.snd
  let rightFeeds := fun pool head => pieces.snd.val.snd (.inl pool) head
  let marks := pieces.fst.val.snd
  have poolSame : coReachRemainingPoolFeeds rightFeeds cross = pieces.snd.val.snd :=
    co_reach_remaining_pool_feeds_roundtrip _
  have poolReached : ∀ head,
      PoolReached (headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross))
        (coReachLayerPoolFeeds leftFeeds rightFeeds) head := by
    apply (co_reach_layer_all_pool_iff leftOwner rightOwner left right cross leftFeeds rightFeeds).mpr
    refine ⟨pieces.fst.val.fst.property, ?_⟩
    rw [poolSame]
    exact pieces.snd.property
  refine ⟨(⟨(⟨coReachLayerHeaderEdges left right cross,
      (co_reach_layer_header_proper_iff leftOwner rightOwner left right cross).mpr
        ⟨pieces.fst.val.fst.val.fst.property.1, pieces.snd.val.fst.property.1⟩,
      (co_reach_layer_header_acyclic_iff leftOwner rightOwner left right cross).mpr
        ⟨pieces.fst.val.fst.val.fst.property.2, pieces.snd.val.fst.property.2⟩⟩,
    coReachLayerPoolFeeds leftFeeds rightFeeds), poolReached⟩, Sum.elim marks (fun _ => False)), ?_⟩
  intro head
  change HeaderCoReaches (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross)
    (headerSinkTargets (Sum.map leftOwner rightOwner) (Sum.elim marks (fun _ => False))) head ↔ _
  rw [co_reach_layer_sink_targets]
  exact co_reach_layer_header_exact_core leftOwner rightOwner left right cross
    (headerSinkTargets leftOwner marks) pieces.fst.property head

def coReachSinkLayerEncode (leftOwner : A → I) (rightOwner : B → J)
    (graph : ExactCoReachSinkPoolHeaderGraph P (Sum.map leftOwner rightOwner) leftSourceRequired) :
    CoReachSinkLayerPieces P leftOwner rightOwner := by
  let left := fun tail head => graph.val.fst.val.fst.val (.inl tail) (.inl head)
  let right := fun tail head => graph.val.fst.val.fst.val (.inr tail) (.inr head)
  let cross := fun tail head => graph.val.fst.val.fst.val (.inl tail) (.inr head)
  let leftFeeds := fun pool head => graph.val.fst.val.snd pool (.inl head)
  let rightFeeds := fun pool head => graph.val.fst.val.snd pool (.inr head)
  let marks := fun tail => graph.val.snd (.inl tail)
  have edgesSame : coReachLayerHeaderEdges left right cross = graph.val.fst.val.fst.val :=
    exact_sink_co_layer_edges_roundtrip leftOwner rightOwner graph
  have feedsSame : coReachLayerPoolFeeds leftFeeds rightFeeds = graph.val.fst.val.snd :=
    co_reach_layer_pool_feeds_roundtrip _
  have marksSame : Sum.elim marks (fun _ => False) = graph.val.snd :=
    exact_sink_co_layer_marks_roundtrip leftOwner rightOwner graph
  have proper : ProperHeaderEdges leftOwner left ∧ ProperHeaderEdges rightOwner right :=
    (co_reach_layer_header_proper_iff leftOwner rightOwner left right cross).mp
      (edgesSame.symm ▸ graph.val.fst.val.fst.property.1)
  have acyclic : Acyclic (headerCondensation leftOwner left) ∧ Acyclic (headerCondensation rightOwner right) :=
    (co_reach_layer_header_acyclic_iff leftOwner rightOwner left right cross).mp
      (edgesSame.symm ▸ graph.val.fst.val.fst.property.2)
  have poolReached := (co_reach_layer_all_pool_iff leftOwner rightOwner left right cross leftFeeds rightFeeds).mp (by
    rw [edgesSame, feedsSame]
    exact graph.val.fst.property)
  refine (⟨(⟨(⟨left, proper.1, acyclic.1⟩, leftFeeds), poolReached.1⟩, marks), ?_⟩,
    ⟨(⟨right, proper.2, acyclic.2⟩, coReachRemainingPoolFeeds rightFeeds cross), poolReached.2⟩)
  intro head
  have original := (graph.property (.inl head)).mpr True.intro
  change HeaderCoReaches (Sum.map leftOwner rightOwner) graph.val.fst.val.fst.val
    (headerSinkTargets (Sum.map leftOwner rightOwner) graph.val.snd) (.inl head) at original
  rw [← edgesSame, ← marksSame, co_reach_layer_sink_targets] at original
  exact (co_reach_layer_header_selected_iff leftOwner rightOwner left right cross
    (headerSinkTargets leftOwner marks) head).mp original

end ReducibleFlow.Formal

