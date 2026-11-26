module
public import PointedCoReachGraphs
public import SinkCoReachLayerSplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {A : Type u} {B : Type v} {I : Type w} {J : Type z} {P : Type p}

theorem co_reach_layer_pointed_left_iff (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) (exit head : I) :
    Reach (headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross))
      (.inl head) (.inl exit) ↔ Reach (headerCondensation leftOwner left) head exit := by
  rw [co_reach_layer_header_condensation]
  exact ⟨forward_layer_left_reach, fun path => reach_map Sum.inl (fun _ _ edge => edge) path⟩

theorem co_reach_layer_pointed_exact_core (leftOwner : A → I) (rightOwner : B → J)
    (left : A → I → Prop) (right : B → J → Prop) (cross : A → J → Prop) (exit : I)
    (allLeft : ∀ head, Reach (headerCondensation leftOwner left) head exit) (head : Sum I J) :
    Reach (headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross))
      head (.inl exit) ↔ leftSourceRequired head := by
  cases head with
  | inl head =>
    exact ⟨fun _ => True.intro, fun _ =>
      (co_reach_layer_pointed_left_iff leftOwner rightOwner left right cross exit head).mpr (allLeft head)⟩
  | inr head =>
    rw [co_reach_layer_header_condensation]
    exact ⟨forward_layer_no_backward_reach, False.elim⟩

theorem exact_pointed_co_layer_edges_roundtrip (leftOwner : A → I) (rightOwner : B → J) (exit : I)
    (graph : ExactCoReachPointedPoolHeaderGraph P (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired) :
    coReachLayerHeaderEdges
      (fun tail head => graph.val.val.fst.val (.inl tail) (.inl head))
      (fun tail head => graph.val.val.fst.val (.inr tail) (.inr head))
      (fun tail head => graph.val.val.fst.val (.inl tail) (.inr head)) = graph.val.val.fst.val := by
  funext tail head
  cases tail with
  | inl tail => cases head <;> rfl
  | inr tail =>
    cases head with
    | inl head =>
      apply propext
      exact ⟨False.elim, exact_pointed_pool_no_incoming graph (.inr tail) (.inl head) (fun h => h) True.intro⟩
    | inr head => rfl

abbrev CoReachPointedLayerPieces (P : Type p) (leftOwner : A → I) (rightOwner : B → J) (exit : I) :=
  CoReachPointedPoolHeaderGraph P leftOwner exit × ReachablePoolHeaderGraph (Sum P A) rightOwner

def coReachPointedLayerDecode (leftOwner : A → I) (rightOwner : B → J) (exit : I)
    (pieces : CoReachPointedLayerPieces P leftOwner rightOwner exit) :
    ExactCoReachPointedPoolHeaderGraph P (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired := by
  let left := pieces.fst.val.val.fst.val
  let right := pieces.snd.val.fst.val
  let cross := fun tail head => pieces.snd.val.snd (.inr tail) head
  let leftFeeds := pieces.fst.val.val.snd
  let rightFeeds := fun pool head => pieces.snd.val.snd (.inl pool) head
  have poolSame : coReachRemainingPoolFeeds rightFeeds cross = pieces.snd.val.snd :=
    co_reach_remaining_pool_feeds_roundtrip _
  have poolReached : ∀ head,
      PoolReached (headerCondensation (Sum.map leftOwner rightOwner) (coReachLayerHeaderEdges left right cross))
        (coReachLayerPoolFeeds leftFeeds rightFeeds) head := by
    apply (co_reach_layer_all_pool_iff leftOwner rightOwner left right cross leftFeeds rightFeeds).mpr
    refine ⟨pieces.fst.val.property, ?_⟩
    rw [poolSame]
    exact pieces.snd.property
  refine ⟨⟨(⟨coReachLayerHeaderEdges left right cross,
      (co_reach_layer_header_proper_iff leftOwner rightOwner left right cross).mpr
        ⟨pieces.fst.val.val.fst.property.1, pieces.snd.val.fst.property.1⟩,
      (co_reach_layer_header_acyclic_iff leftOwner rightOwner left right cross).mpr
        ⟨pieces.fst.val.val.fst.property.2, pieces.snd.val.fst.property.2⟩⟩,
    coReachLayerPoolFeeds leftFeeds rightFeeds), poolReached⟩, ?_⟩
  exact co_reach_layer_pointed_exact_core leftOwner rightOwner left right cross exit pieces.fst.property

def coReachPointedLayerEncode (leftOwner : A → I) (rightOwner : B → J) (exit : I)
    (graph : ExactCoReachPointedPoolHeaderGraph P (Sum.map leftOwner rightOwner) (.inl exit) leftSourceRequired) :
    CoReachPointedLayerPieces P leftOwner rightOwner exit := by
  let left := fun tail head => graph.val.val.fst.val (.inl tail) (.inl head)
  let right := fun tail head => graph.val.val.fst.val (.inr tail) (.inr head)
  let cross := fun tail head => graph.val.val.fst.val (.inl tail) (.inr head)
  let leftFeeds := fun pool head => graph.val.val.snd pool (.inl head)
  let rightFeeds := fun pool head => graph.val.val.snd pool (.inr head)
  have edgesSame : coReachLayerHeaderEdges left right cross = graph.val.val.fst.val :=
    exact_pointed_co_layer_edges_roundtrip leftOwner rightOwner exit graph
  have feedsSame : coReachLayerPoolFeeds leftFeeds rightFeeds = graph.val.val.snd :=
    co_reach_layer_pool_feeds_roundtrip _
  have proper : ProperHeaderEdges leftOwner left ∧ ProperHeaderEdges rightOwner right :=
    (co_reach_layer_header_proper_iff leftOwner rightOwner left right cross).mp
      (edgesSame.symm ▸ graph.val.val.fst.property.1)
  have acyclic : Acyclic (headerCondensation leftOwner left) ∧ Acyclic (headerCondensation rightOwner right) :=
    (co_reach_layer_header_acyclic_iff leftOwner rightOwner left right cross).mp
      (edgesSame.symm ▸ graph.val.val.fst.property.2)
  have poolReached := (co_reach_layer_all_pool_iff leftOwner rightOwner left right cross leftFeeds rightFeeds).mp (by
    rw [edgesSame, feedsSame]
    exact graph.val.property)
  refine (⟨⟨(⟨left, proper.1, acyclic.1⟩, leftFeeds), poolReached.1⟩, ?_⟩,
    ⟨(⟨right, proper.2, acyclic.2⟩, coReachRemainingPoolFeeds rightFeeds cross), poolReached.2⟩)
  intro head
  have original := (graph.property (.inl head)).mpr True.intro
  rw [← edgesSame] at original
  exact (co_reach_layer_pointed_left_iff leftOwner rightOwner left right cross exit head).mp original

end ReducibleFlow.Formal

