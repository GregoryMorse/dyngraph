module
public import RootedHeaderRegionCounting
public import RootReturnCoverage

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p u c
variable {P : Type p} {V : Type u} {C : Type c}

def rootPoolHeaderOwner (owner : V → C) : Sum P V → Sum Unit C := Sum.map (fun _ => ()) owner

abbrev RootFlowHeaderGraph (P : Type p) {V : Type u} {C : Type c} (owner : V → C) :=
  {graph : AcyclicHeaderGraph (rootPoolHeaderOwner (P := P) owner) //
    Flow (headerCondensation (rootPoolHeaderOwner owner) graph.val) (.inl ())}

noncomputable def rootFlowHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) : FiniteListing (RootFlowHeaderGraph P owner) :=
  subtypeListing (acyclicHeaderGraphListing (sumListing pools tails) (sumListing unitListing heads) (rootPoolHeaderOwner owner)) _

theorem source_layer_pool_root_reach_iff (edges : C → C → Prop) (feeds : P → C → Prop) (head : C) :
    Reach (sourceLayerRelation edges (headerCondensation (fun _ : P => ()) feeds)) (.inl ()) (.inr head) ↔
      PoolReached edges feeds head := by
  constructor
  · intro path
    have classify : ∀ target, Reach (sourceLayerRelation edges (headerCondensation (fun _ : P => ()) feeds))
        (.inl ()) target → target = .inl () ∨ ∃ c, target = .inr c ∧ PoolReached edges feeds c := by
      intro target walk
      induction walk with
      | refl => exact Or.inl rfl
      | @tail previous target _ edge ih =>
        rcases ih with root | ⟨before, label, reached⟩
        · subst previous
          cases target with
          | inl tag => exact False.elim edge
          | inr target =>
            obtain ⟨pool, _, feed⟩ := edge
            exact Or.inr ⟨target, rfl, pool_reached_feed feed⟩
        · subst previous
          cases target with
          | inl tag => exact False.elim edge
          | inr target => exact Or.inr ⟨target, rfl, pool_reached_step reached edge⟩
    rcases classify (.inr head) path with impossible | ⟨last, label, reached⟩
    · cases impossible
    · exact (Sum.inr.inj label).symm ▸ reached
  · rintro ⟨pool, start, feed, path⟩
    have initial : sourceLayerRelation edges (headerCondensation (fun _ : P => ()) feeds) (.inl ()) (.inr start) :=
      ⟨pool, rfl, feed⟩
    exact reach_trans (reach_edge initial) (reach_map Sum.inr (fun _ _ edge => edge) path)

def rootFlowToSourceHeaderLayer (owner : V → C) (graph : RootFlowHeaderGraph P owner) :
    SourceHeaderLayerGraph (fun _ : P => ()) owner :=
  ⟨graph.val.val, graph.val.property.1, graph.val.property.2, fun tag => by
    cases tag
    exact acyclic_flow_source graph.val.property.2 graph.property⟩

noncomputable def rootFlowToPoolHeaderGraph (owner : V → C) (graph : RootFlowHeaderGraph P owner) :
    PoolHeaderGraph P owner :=
  let extracted := sourceHeaderLayerEncode (fun _ : P => ()) owner (rootFlowToSourceHeaderLayer owner graph)
  (extracted.fst, fun pool head => extracted.snd (pool, head))

theorem root_flow_pool_relation_reconstructed (owner : V → C) (graph : RootFlowHeaderGraph P owner) :
    sourceHeaderLayerEdges (rootFlowToPoolHeaderGraph owner graph).fst.val
      (rootFlowToPoolHeaderGraph owner graph).snd = graph.val.val :=
  header_source_layer_roundtrip (fun _ : P => ()) owner graph.val.val
    (rootFlowToSourceHeaderLayer owner graph).property.2.2

theorem root_flow_pool_reached (owner : V → C) (graph : RootFlowHeaderGraph P owner) (head : C) :
    PoolHeaderReached (rootFlowToPoolHeaderGraph owner graph) head := by
  have path := graph.property (.inr head)
  rw [← root_flow_pool_relation_reconstructed owner graph] at path
  change Reach (headerCondensation (Sum.map (fun _ : P => ()) owner)
    (sourceHeaderLayerEdges (rootFlowToPoolHeaderGraph owner graph).fst.val
      (rootFlowToPoolHeaderGraph owner graph).snd)) (.inl ()) (.inr head) at path
  rw [header_source_layer_condensation] at path
  exact (source_layer_pool_root_reach_iff _ _ head).mp path

noncomputable def rootFlowToReachablePool (owner : V → C) (graph : RootFlowHeaderGraph P owner) :
    ReachablePoolHeaderGraph P owner :=
  ⟨rootFlowToPoolHeaderGraph owner graph, root_flow_pool_reached owner graph⟩

def reachablePoolToRootFlow (owner : V → C) (graph : ReachablePoolHeaderGraph P owner) :
    RootFlowHeaderGraph P owner :=
  ⟨⟨sourceHeaderLayerEdges graph.val.fst.val graph.val.snd,
      (header_source_layer_proper_iff (fun _ : P => ()) owner _ _).mpr graph.val.fst.property.1,
      (header_source_layer_acyclic_iff (fun _ : P => ()) owner _ _).mpr graph.val.fst.property.2⟩, by
    change Flow (headerCondensation (Sum.map (fun _ : P => ()) owner)
      (sourceHeaderLayerEdges graph.val.fst.val graph.val.snd)) (.inl ())
    rw [header_source_layer_condensation]
    intro head
    cases head with
    | inl tag => cases tag; exact Reach.refl
    | inr head => exact (source_layer_pool_root_reach_iff _ _ head).mpr (graph.property head)⟩

theorem root_flow_reachable_pool_root_flow (owner : V → C) (graph : RootFlowHeaderGraph P owner) :
    reachablePoolToRootFlow owner (rootFlowToReachablePool owner graph) = graph :=
  Subtype.ext (Subtype.ext (root_flow_pool_relation_reconstructed owner graph))

theorem reachable_pool_root_flow_reachable_pool (owner : V → C) (graph : ReachablePoolHeaderGraph P owner) :
    rootFlowToReachablePool owner (reachablePoolToRootFlow owner graph) = graph := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext rfl
  · funext pool head
    rfl

noncomputable def rootFlowPoolLabels (P : Type p) (owner : V → C) :
    LabelIso (RootFlowHeaderGraph P owner) (ReachablePoolHeaderGraph P owner) where
  forward := rootFlowToReachablePool owner
  backward := reachablePoolToRootFlow owner
  left_inverse := root_flow_reachable_pool_root_flow owner
  right_inverse := reachable_pool_root_flow_reachable_pool owner

theorem root_flow_header_pool_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) :
    finiteCardinality ⟨rootFlowHeaderGraphListing pools tails heads owner⟩ =
      finiteCardinality ⟨reachablePoolHeaderGraphListing pools tails heads owner⟩ :=
  cardinality_bijection _ _ (rootFlowPoolLabels P owner).forward (rootFlowPoolLabels P owner).backward
    (rootFlowPoolLabels P owner).left_inverse (rootFlowPoolLabels P owner).right_inverse

end ReducibleFlow.Formal

