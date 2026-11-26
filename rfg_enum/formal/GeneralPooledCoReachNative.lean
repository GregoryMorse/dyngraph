module
public import GeneralPooledReachableNative

@[expose] public section

/-! The lossless reversal between both actual readings of Robinson's
lambda: every internal vertex is reached from the external pool, or every
internal vertex reaches that pool. Every internal and external edge is retained. -/
namespace ReducibleFlow.Formal

universe p u
variable {P : Type p} {V : Type u}

def GeneralPooledCoCfg (P : Type p) (V : Type u) :=
  {graph : GeneralLooplessGraph V × (V → P → Prop) //
    ∀ v, ∃ last pool, Reach graph.fst.val v last ∧ graph.snd last pool}

noncomputable def generalPooledCoCfgListing (pools : FiniteListing P) (vertices : FiniteListing V) :
    FiniteListing (GeneralPooledCoCfg P V) :=
  subtypeListing (productListing (generalLooplessGraphListing vertices) (generalPoolFeedsListing vertices pools)) _

def generalPooledCfgReverse (graph : GeneralPooledCfg P V) : GeneralPooledCoCfg P V := by
  refine ⟨(⟨fun a b => graph.val.fst.val b a, graph.val.fst.property⟩,
    fun v pool => graph.val.snd pool v), ?_⟩
  intro v
  obtain ⟨pool, start, feed, path⟩ := graph.property v
  exact ⟨start, pool, reach_reverse path, feed⟩

def generalPooledCoCfgReverse (graph : GeneralPooledCoCfg P V) : GeneralPooledCfg P V := by
  refine ⟨(⟨fun a b => graph.val.fst.val b a, graph.val.fst.property⟩,
    fun pool v => graph.val.snd v pool), ?_⟩
  intro v
  obtain ⟨last, pool, path, exit⟩ := graph.property v
  exact ⟨pool, last, exit, reach_reverse path⟩

theorem general_pooled_cfg_reverse_roundtrip (graph : GeneralPooledCfg P V) :
    generalPooledCoCfgReverse (generalPooledCfgReverse graph) = graph := Subtype.ext rfl

theorem general_pooled_co_cfg_reverse_roundtrip (graph : GeneralPooledCoCfg P V) :
    generalPooledCfgReverse (generalPooledCoCfgReverse graph) = graph := Subtype.ext rfl

theorem general_pooled_co_cfg_count (pools : FiniteListing P) (vertices : FiniteListing V) :
    finiteCardinality ⟨generalPooledCoCfgListing pools vertices⟩ =
      GeneralPooledCfgNumber pools.elements.length vertices.elements.length :=
  (cardinality_bijection _ ⟨generalPooledCfgListing pools vertices⟩ generalPooledCoCfgReverse generalPooledCfgReverse
    general_pooled_co_cfg_reverse_roundtrip general_pooled_cfg_reverse_roundtrip).trans
      (general_pooled_cfg_count_by_size pools vertices)

theorem general_pooled_native_coreach_arbitrary_frame (pools : FiniteListing P) (vertices : FiniteListing V) :
    generalPooledNative pools.elements.length vertices.elements.length =
      finiteCardinality ⟨generalPooledCoCfgListing pools vertices⟩ :=
  (general_pooled_native_export _ _).trans (general_pooled_co_cfg_count pools vertices).symm

end ReducibleFlow.Formal

