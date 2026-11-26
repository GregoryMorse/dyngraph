module
public import GeneralPooledCoReachNative
public import GeneralRootReachableNative

@[expose] public section

/-! Literal unrestricted loopless fixed-entry/fixed-exit graphs.
Entry may have incoming arcs and exit may have outgoing arcs. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev GeneralEntryExitCfg (V : Type u) (h t : V) :=
  {E : V → V → Prop // oeisBaselineSimpleEntryExit E h t}

abbrev GeneralCoreachableCfg (V : Type u) (t : V) :=
  {E : V → V → Prop // Loopless E ∧ ∀ v, Reach E v t}

noncomputable def generalEntryExitCfgListing (vertices : FiniteListing V) (h t : V) :
    FiniteListing (GeneralEntryExitCfg V h t) := subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def generalCoreachableCfgListing (vertices : FiniteListing V) (t : V) :
    FiniteListing (GeneralCoreachableCfg V t) := subtypeListing (relationListing vertices.elements vertices.complete) _

def generalCoreachableCfgReverse {t : V} (graph : GeneralCoreachableCfg V t) : GeneralRootedCfg V t :=
  ⟨fun a b => graph.val b a, graph.property.1, fun v => reach_reverse (graph.property.2 v)⟩

def generalRootedCfgReverse {t : V} (graph : GeneralRootedCfg V t) : GeneralCoreachableCfg V t :=
  ⟨fun a b => graph.val b a, graph.property.1, fun v => reach_reverse (graph.property.2 v)⟩

theorem general_coreachable_cfg_reverse_roundtrip {t : V} (graph : GeneralCoreachableCfg V t) :
    generalRootedCfgReverse (generalCoreachableCfgReverse graph) = graph := Subtype.ext rfl

theorem general_rooted_cfg_reverse_roundtrip {t : V} (graph : GeneralRootedCfg V t) :
    generalCoreachableCfgReverse (generalRootedCfgReverse graph) = graph := Subtype.ext rfl

theorem general_coreachable_cfg_count (vertices : FiniteListing V) (t : V) :
    finiteCardinality ⟨generalCoreachableCfgListing vertices t⟩ = GeneralRootedCfgNumber vertices.elements.length :=
  (cardinality_bijection _ ⟨generalRootedCfgListing vertices t⟩ generalCoreachableCfgReverse generalRootedCfgReverse
    general_coreachable_cfg_reverse_roundtrip general_rooted_cfg_reverse_roundtrip).trans
      (general_rooted_cfg_count_by_size vertices t)

def GeneralEntryExitReachableFiber (h t : V) (selected : V → Prop) :=
  {graph : GeneralCoreachableCfg V t // ∀ v, Reach graph.val h v ↔ selected v}

abbrev GeneralEntryExitReachableData (h t : V) (selected : V → Prop)
    (entrySelected : selected h) (exitSelected : selected t) :=
  GeneralEntryExitCfg {v : V // selected v} ⟨h, entrySelected⟩ ⟨t, exitSelected⟩ ×
    GeneralPooledCoCfg {v : V // selected v} {v : V // ¬ selected v}

noncomputable def generalEntryExitFreeBits {h t : V} {selected : V → Prop}
    {entrySelected : selected h} {exitSelected : selected t}
    (data : GeneralEntryExitReachableData h t selected entrySelected exitSelected) : GeneralRootFreeEdge selected → Prop := by
  classical
  exact fun pair => if inside : selected pair.val.snd then
    data.snd.val.snd ⟨pair.val.fst, pair.property.1⟩ ⟨pair.val.snd, inside⟩
  else data.snd.val.fst.val ⟨pair.val.fst, pair.property.1⟩ ⟨pair.val.snd, inside⟩

noncomputable def generalEntryExitRootData {h t : V} {selected : V → Prop}
    {entrySelected : selected h} {exitSelected : selected t}
    (data : GeneralEntryExitReachableData h t selected entrySelected exitSelected) :
    GeneralRootReachableData h selected entrySelected :=
  (⟨data.fst.val, data.fst.property.1, data.fst.property.2.1⟩, generalEntryExitFreeBits data)

end ReducibleFlow.Formal

