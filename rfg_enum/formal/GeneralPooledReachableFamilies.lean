module
public import GeneralRootReachableCounts
public import PoolReachability

@[expose] public section

/-! Robinson's unrestricted lambda family: a loopless internal digraph and
one directed feed bit from each pool label to each internal vertex.
There is no acyclicity or reducibility restriction. -/
namespace ReducibleFlow.Formal

universe p u
variable {P : Type p} {V : Type u}

abbrev GeneralPooledGraph (P : Type p) (V : Type u) :=
  GeneralLooplessGraph V × (P → V → Prop)

def GeneralPooledCfg (P : Type p) (V : Type u) :=
  {graph : GeneralPooledGraph P V // ∀ v, PoolReached graph.fst.val graph.snd v}

noncomputable def generalPoolFeedsListing (pools : FiniteListing P) (vertices : FiniteListing V) :
    FiniteListing (P → V → Prop) := by
  let pairs := productListing pools vertices
  let bits := predicateListing pairs.elements pairs.complete
  exact listingFromCover (bits.elements.map (fun bits pool v => bits (pool, v))) (by
    intro feeds
    exact List.mem_map.mpr ⟨fun pair => feeds pair.fst pair.snd, bits.complete _, rfl⟩)

noncomputable def generalPooledGraphListing (pools : FiniteListing P) (vertices : FiniteListing V) :
    FiniteListing (GeneralPooledGraph P V) :=
  productListing (generalLooplessGraphListing vertices) (generalPoolFeedsListing pools vertices)

noncomputable def generalPooledCfgListing (pools : FiniteListing P) (vertices : FiniteListing V) :
    FiniteListing (GeneralPooledCfg P V) :=
  subtypeListing (generalPooledGraphListing pools vertices) _

theorem general_pool_feed_matrix_count (pools : FiniteListing P) (vertices : FiniteListing V) :
    finiteCardinality ⟨generalPoolFeedsListing pools vertices⟩ =
      2 ^ (pools.elements.length * vertices.elements.length) := by
  let pairs := productListing pools vertices
  rw [cardinality_bijection _ ⟨predicateListing pairs.elements pairs.complete⟩
    (fun feeds pair => feeds pair.fst pair.snd) (fun bits pool v => bits (pool, v))
    (fun _ => rfl) (fun _ => rfl), cardinality_predicates pairs]
  exact congrArg (2 ^ ·) (listProduct_length _ _)

theorem general_pooled_graph_cardinality (pools : FiniteListing P) (vertices : FiniteListing V) :
    finiteCardinality ⟨generalPooledGraphListing pools vertices⟩ =
      2 ^ (vertices.elements.length * (vertices.elements.length + pools.elements.length - 1)) := by
  rw [cardinality_product ⟨generalLooplessGraphListing vertices⟩ ⟨generalPoolFeedsListing pools vertices⟩,
    general_loopless_graph_cardinality vertices, general_pool_feed_matrix_count pools vertices, ← Nat.pow_add]
  apply congrArg (2 ^ ·)
  cases size : vertices.elements.length with
  | zero => simp
  | succ n =>
    rw [show n + 1 - 1 = n by omega, show n + 1 + pools.elements.length - 1 = n + pools.elements.length by omega,
      Nat.mul_comm pools.elements.length (n + 1), Nat.mul_add]

def GeneralPooledReachableFiber (P : Type p) (selected : V → Prop) :=
  {graph : GeneralPooledGraph P V // ∀ v, PoolReached graph.fst.val graph.snd v ↔ selected v}

abbrev GeneralPooledReachableData (P : Type p) (selected : V → Prop) :=
  GeneralPooledCfg P {v : V // selected v} × (GeneralRootFreeEdge selected → Prop)

end ReducibleFlow.Formal

