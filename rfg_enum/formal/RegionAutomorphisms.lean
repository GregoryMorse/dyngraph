module
public import ComponentAutomorphisms
public import RootedGraphHeaderPartition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

/-- The specified assembly header, not merely an unspecified existential
header, supplies the standalone SCC region. -/
theorem assembly_region_at {E : V → V → Prop} {root : V}
    {label : V → I} {header : I → V} (vertices : FiniteListing V)
    (assembly : RegionAssembly E root label header) (t : V) :
    SCCRegion E root t (header (label t)) := by
  let h := header (label t)
  have member : SameSCC E t h := (assembly_scc_iff assembly).mpr
    (assembly.header_in (label t)).symm
  have classEq : SameSCC E t = (fun v => label v = label t) := by
    funext v
    exact propext ((assembly_scc_iff assembly).trans eq_comm)
  have localHu : HUreducible (inside E (SameSCC E t)) h := by
    rw [classEq]
    exact hu_from_induced ⟨h, assembly.header_in (label t)⟩
      (collapse_hu (assembly.reducible (label t)))
  refine ⟨member, ?_, ?_, ?_⟩
  · intro rootIn
    exact (congrArg header ((assembly_scc_iff assembly).mp rootIn)).trans assembly.root_header
  · intro a b outside memberB edge
    have same := (assembly_scc_iff assembly).mp memberB
    have different : label a ≠ label b := by
      intro equal
      exact outside ((assembly_scc_iff assembly).mpr (same.trans equal.symm))
    exact (assembly.entry a b edge different).trans (congrArg header same.symm)
  · exact region_standalone_collapse vertices.elements (fun v _ => vertices.complete v) ⟨h, member⟩
      (fun v hv => scc_class_strong member hv) localHu

theorem assembly_header_automorphism {E : V → V → Prop} {root : V}
    {label : V → I} {header : I → V} (vertices : FiniteListing V)
    (assembly : RegionAssembly E root label header) (iso : GraphIso E E)
    (fixed : iso.forward root = root) (t : V) :
    iso.forward (header (label t)) = header (label (iso.forward t)) := by
  have transported := iso_region iso vertices.elements vertices.complete (assembly_region_at vertices assembly t)
  rw [fixed] at transported
  exact region_header_unique (assembly_flow assembly) transported
    (assembly_region_at vertices assembly (iso.forward t))

theorem rooted_graph_header_automorphism {root : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible root)) (iso : GraphIso graph.val graph.val)
    (fixed : iso.forward root = root) (v : V) :
    iso.forward ((rootedGraphHeaderPartition vertices graph).owner v) =
      (rootedGraphHeaderPartition vertices graph).owner (iso.forward v) :=
  assembly_header_automorphism vertices (rooted_graph_canonical_assembly vertices graph) iso fixed v

theorem automorphism_return_scc_invariant {E : V → V → Prop} (iso : GraphIso E E)
    {t : V} (returns : SameSCC E t (iso.forward t)) (v : V) :
    SameSCC E t v ↔ SameSCC E t (iso.forward v) := by
  constructor
  · intro same
    exact sameSCC_trans returns ((iso_scc_iff iso).mp same)
  · intro same
    exact (iso_scc_iff iso).mpr (sameSCC_trans (sameSCC_symm returns) same)

def sccReturnAutomorphism {E : V → V → Prop} (iso : GraphIso E E)
    {t : V} (returns : SameSCC E t (iso.forward t)) :
    GraphIso (inducedRelation E (SameSCC E t)) (inducedRelation E (SameSCC E t)) :=
  iso.restrict (SameSCC E t) (automorphism_return_scc_invariant iso returns)

theorem assembly_return_header_fixed {E : V → V → Prop} {root : V}
    {label : V → I} {header : I → V} (vertices : FiniteListing V)
    (assembly : RegionAssembly E root label header) (iso : GraphIso E E)
    (fixed : iso.forward root = root) {t : V} (returns : SameSCC E t (iso.forward t)) :
    iso.forward (header (label t)) = header (label t) :=
  (assembly_header_automorphism vertices assembly iso fixed t).trans
    (congrArg header ((assembly_scc_iff assembly).mp returns).symm)

theorem scc_return_automorphism_header_fixed {E : V → V → Prop} {root : V}
    {label : V → I} {header : I → V} (vertices : FiniteListing V)
    (assembly : RegionAssembly E root label header) (iso : GraphIso E E)
    (fixed : iso.forward root = root) {t : V} (returns : SameSCC E t (iso.forward t)) :
    (sccReturnAutomorphism iso returns).forward
      ⟨header (label t), (assembly_region_at vertices assembly t).member⟩ =
        ⟨header (label t), (assembly_region_at vertices assembly t).member⟩ :=
  Subtype.ext (assembly_return_header_fixed vertices assembly iso fixed returns)

theorem rooted_graph_return_power_header_fixed {root : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible root)) (iso : GraphIso graph.val graph.val)
    (fixed : iso.forward root = root) (length : Nat) {t : V}
    (returns : componentOf graph.val t = componentOf graph.val ((iso.power length).forward t)) :
    (iso.power length).forward ((rootedGraphHeaderPartition vertices graph).owner t) =
      (rootedGraphHeaderPartition vertices graph).owner t :=
  assembly_return_header_fixed vertices (rooted_graph_canonical_assembly vertices graph)
    (iso.power length) (automorphism_power_root_fixed iso fixed length) (component_eq_iff.mp returns)

end ReducibleFlow.Formal

