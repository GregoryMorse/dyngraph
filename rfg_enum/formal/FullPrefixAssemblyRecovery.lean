module
public import LayerCanonicalAssemblyPlan
public import LevelAssemblyRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Recover the literal focus, free arcs, and root arcs from a complete
prefix. No choices of edge representatives or topological orders occur. -/
def fullPrefixAssemblyData (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) : LevelAssemblyData C F where
  focus := plan.focus
  freeEdges := fun f target => graph.val (some ⟨.inr f, placed (.inr f)⟩) (some ⟨target, placed target⟩)
  direct := fun target => graph.val none (some ⟨target, placed target⟩)

def fullPrefixAssemblyGraphIso (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) :
    GraphIso graph.val (levelFedRelation (fullPrefixAssemblyData plan placed graph)) where
  forward := (fullLayerPrefixFedLabels plan placed).forward
  backward := (fullLayerPrefixFedLabels plan placed).backward
  left_inverse := (fullLayerPrefixFedLabels plan placed).left_inverse
  right_inverse := (fullLayerPrefixFedLabels plan placed).right_inverse
  edge_iff := by
    intro source target
    cases target with
    | none =>
      constructor
      · intro edge
        exact False.elim (graph.property.1 source edge)
      · intro edge
        cases source <;> exact False.elim edge
    | some target =>
      rcases target with ⟨target, positive⟩
      cases source with
      | none => rfl
      | some source =>
        rcases source with ⟨source, active⟩
        cases source with
        | inl c =>
          cases target with
          | inl t => exact graph.property.2 ⟨.inl c, active⟩ ⟨.inl t, positive⟩
          | inr f => exact graph.property.2 ⟨.inl c, active⟩ ⟨.inr f, positive⟩
        | inr f => rfl

theorem full_prefix_assembly_acyclic (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) :
    Acyclic (levelFedRelation (fullPrefixAssemblyData plan placed graph)) :=
  graph_iso_acyclic (fullPrefixAssemblyGraphIso plan placed graph) (layer_prefix_graph_acyclic plan graph)

theorem full_prefix_assembly_free_acyclic (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) :
    Acyclic (levelFreeRelation (fullPrefixAssemblyData plan placed graph)) := by
  intro a b edge back
  exact full_prefix_assembly_acyclic plan placed graph (some (.inr a)) (some (.inr b)) edge
    (reach_map (fun (f : F) => (some (Sum.inr f) : Option (Sum C F))) (fun _ _ e => e) back)

theorem full_prefix_assembly_return (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) (r : F) (selected : plan.ret = some r) (v : Sum C F) :
    ¬ (fullPrefixAssemblyData plan placed graph).freeEdges r v := by
  intro edge
  have eligible := graph.property.2 ⟨.inr r, placed (.inr r)⟩ ⟨v, placed v⟩ edge
  exact eligible.2.2 selected

theorem full_prefix_assembly_coverage (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) (good : LayerPrefixGraphGood plan graph.val) :
    ConeAvoidCoverage (levelFedRelation (fullPrefixAssemblyData plan placed graph)) none LevelConeNode :=
  (iso_cone_avoid_coverage_iff (fullPrefixAssemblyGraphIso plan placed graph) none
    (LayerPrefixConeNode plan) LevelConeNode (full_layer_prefix_cone_kind plan placed)).mp
      (layer_good_prefix_cone_coverage cones frees plan graph good)

noncomputable def fullPrefixLevelAssembly (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (placed : ∀ v, 0 < plan.position v)
    (graph : LayerPrefixGraphFamily plan) (good : LayerPrefixGraphGood plan graph.val)
    (allowed : C → Prop) (portals : ∀ c, ¬ allowed c → ∃ a, plan.focus a = some c) :
    LevelAssembly C F allowed plan.ret :=
  ⟨fullPrefixAssemblyData plan placed graph, plan.acyclic,
    full_prefix_assembly_free_acyclic plan placed graph,
    full_prefix_assembly_return plan placed graph, portals,
    full_prefix_assembly_coverage cones frees plan placed graph good⟩

theorem full_prefix_assembly_graph_inverse (plan : LayerPrefixPlan C F)
    (placed : ∀ v, 0 < plan.position v) (graph : LayerPrefixGraphFamily plan) :
    levelAssemblyPrefixRelation plan (fullPrefixAssemblyData plan placed graph) = graph.val := by
  funext source target
  apply propext
  have same := (fullPrefixAssemblyGraphIso plan placed graph).edge_iff source target
  change graph.val source target ↔ levelFedRelation (fullPrefixAssemblyData plan placed graph)
    ((fullLayerPrefixFedLabels plan placed).forward source)
    ((fullLayerPrefixFedLabels plan placed).forward target) at same
  simpa only [full_layer_prefix_fed_label, levelAssemblyPrefixRelation] using same.symm

theorem canonical_full_prefix_data_inverse (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) :
    fullPrefixAssemblyData (levelAssemblyCanonicalPlan cones frees allowed ret assembly)
      (level_assembly_canonical_all_placed cones frees allowed ret assembly)
      (levelAssemblyCanonicalPrefixGraph cones frees allowed ret assembly) = assembly.val := by
  apply level_assembly_data_ext <;> rfl

theorem canonical_full_prefix_assembly_inverse (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) :
    fullPrefixLevelAssembly cones frees (levelAssemblyCanonicalPlan cones frees allowed ret assembly)
      (level_assembly_canonical_all_placed cones frees allowed ret assembly)
      (levelAssemblyCanonicalPrefixGraph cones frees allowed ret assembly)
      (level_assembly_canonical_prefix_good cones frees allowed ret assembly)
      allowed assembly.property.2.2.2.1 = assembly := by
  apply Subtype.ext
  exact canonical_full_prefix_data_inverse cones frees allowed ret assembly

end ReducibleFlow.Formal

