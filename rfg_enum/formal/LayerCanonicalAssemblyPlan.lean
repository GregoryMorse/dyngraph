module
public import DAGDepthFiniteBounds
public import LayerFullPrefixLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def levelAssemblyCanonicalRank (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) : Option (Sum C F) → Nat :=
  DAGDepth (optionListing (sumListing cones frees)) (level_assembly_fed_acyclic allowed ret assembly)

theorem level_assembly_canonical_positive (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) (v : Sum C F) :
    0 < levelAssemblyCanonicalRank cones frees allowed ret assembly (some v) := by
  have positive : levelAssemblyCanonicalRank cones frees allowed ret assembly (some v) ≠ 0 := by
    intro zero
    have impossible := (dag_depth_zero_iff (optionListing (sumListing cones frees))
      (level_assembly_fed_acyclic allowed ret assembly) assembly.property.2.2.2.2.1 (some v)).mp zero
    cases impossible
  omega

noncomputable def levelAssemblyCanonicalPlan (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) : LayerPrefixPlan C F where
  focus := assembly.val.focus
  acyclic := assembly.property.1
  position := fun v => levelAssemblyCanonicalRank cones frees allowed ret assembly (some v)
  depth := (optionListing (sumListing cones frees)).elements.length
  bounded := fun v => by
    have bound := finite_dag_depth_bound (optionListing (sumListing cones frees))
      (level_assembly_fed_acyclic allowed ret assembly) assembly.property.2.2.2.2.1 (some v)
    change levelAssemblyCanonicalRank cones frees allowed ret assembly (some v) + 1 ≤ _ at bound
    omega
  ret := ret
  focusEarlier := by
    intro a c edge _
    refine ⟨level_assembly_canonical_positive cones frees allowed ret assembly (.inl a), ?_⟩
    have increase := dag_depth_edge (optionListing (sumListing cones frees))
      (level_assembly_fed_acyclic allowed ret assembly)
      (show levelFedRelation assembly.val (some (.inl a)) (some (.inl c)) from edge)
    change levelAssemblyCanonicalRank cones frees allowed ret assembly (some (.inl a)) + 1 ≤
      levelAssemblyCanonicalRank cones frees allowed ret assembly (some (.inl c)) at increase
    omega

theorem level_assembly_canonical_all_placed (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) (v : Sum C F) :
    0 < (levelAssemblyCanonicalPlan cones frees allowed ret assembly).position v :=
  level_assembly_canonical_positive cones frees allowed ret assembly v

def levelAssemblyPrefixRelation (plan : LayerPrefixPlan C F) (data : LevelAssemblyData C F) :
    Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop :=
  fun a b => levelFedRelation data (layerPrefixSourceLabel plan a) (layerPrefixSourceLabel plan b)

theorem level_assembly_canonical_graph_spec (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) :
    LayerPrefixGraphSpec (levelAssemblyCanonicalPlan cones frees allowed ret assembly)
      (levelAssemblyPrefixRelation (levelAssemblyCanonicalPlan cones frees allowed ret assembly) assembly.val) := by
  let plan := levelAssemblyCanonicalPlan cones frees allowed ret assembly
  constructor
  · intro source
    cases source <;> exact id
  · intro source target
    rcases source with ⟨node, active⟩
    cases node with
    | inl c =>
      rcases target with ⟨node, positive⟩
      cases node <;> exact Iff.rfl
    | inr f =>
      intro edge
      change assembly.val.freeEdges f target.val at edge
      change 0 < plan.position (.inr f) ∧ plan.position (.inr f) < plan.position target.val ∧ ret ≠ some f
      refine ⟨active, ?_, ?_⟩
      · have increase := dag_depth_edge (optionListing (sumListing cones frees))
          (level_assembly_fed_acyclic allowed ret assembly)
          (show levelFedRelation assembly.val (some (.inr f)) (some target.val) from edge)
        change plan.position (.inr f) + 1 ≤ plan.position target.val at increase
        omega
      · intro selected
        exact assembly.property.2.2.1 f selected target.val edge

noncomputable def levelAssemblyCanonicalPrefixGraph (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) :
    LayerPrefixGraphFamily (levelAssemblyCanonicalPlan cones frees allowed ret assembly) :=
  ⟨levelAssemblyPrefixRelation (levelAssemblyCanonicalPlan cones frees allowed ret assembly) assembly.val,
    level_assembly_canonical_graph_spec cones frees allowed ret assembly⟩

theorem level_assembly_canonical_prefix_coverage (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) :
    ConeAvoidCoverage (levelAssemblyCanonicalPrefixGraph cones frees allowed ret assembly).val none
      (LayerPrefixConeNode (levelAssemblyCanonicalPlan cones frees allowed ret assembly)) :=
  (full_layer_prefix_cone_coverage (levelAssemblyCanonicalPlan cones frees allowed ret assembly)
    (level_assembly_canonical_all_placed cones frees allowed ret assembly) (levelFedRelation assembly.val)).mpr
      assembly.property.2.2.2.2

/-- Every actual level assembly gives a complete valid prefix graph
using its canonical longest-path positions, with no arbitrary ordering. -/
theorem level_assembly_canonical_prefix_good (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret) :
    LayerPrefixGraphGood (levelAssemblyCanonicalPlan cones frees allowed ret assembly)
      (levelAssemblyCanonicalPrefixGraph cones frees allowed ret assembly).val := by
  let plan := levelAssemblyCanonicalPlan cones frees allowed ret assembly
  let graph := levelAssemblyCanonicalPrefixGraph cones frees allowed ret assembly
  have noSingle := cone_coverage_no_single_predecessor (layer_prefix_graph_acyclic plan graph)
    (level_assembly_canonical_prefix_coverage cones frees allowed ret assembly)
  intro target
  have predecessor := (dag_longest_path_layers (optionListing (sumListing cones frees))
    (level_assembly_fed_acyclic allowed ret assembly) assembly.property.2.2.2.2.1).2.2.1
      (some target.val) (by intro impossible; cases impossible)
  obtain ⟨previous, edge, next⟩ := predecessor
  change plan.position target.val = levelAssemblyCanonicalRank cones frees allowed ret assembly previous + 1 at next
  by_cases first : plan.position target.val = 1
  · rw [if_pos first]
    intro source
    constructor
    · intro incoming
      cases source with
      | none => rfl
      | some source =>
        have strict := layer_prefix_edge_strict_rank plan graph (some source) (some target) incoming
        change plan.position source.val < plan.position target.val at strict
        have positive : 0 < plan.position source.val := source.property
        have belowOne : plan.position source.val < 1 := by simpa only [first] using strict
        omega
    · intro sourceRoot
      subst source
      have previousZero : levelAssemblyCanonicalRank cones frees allowed ret assembly previous = 0 := by omega
      have previousRoot := (dag_depth_zero_iff (optionListing (sumListing cones frees))
        (level_assembly_fed_acyclic allowed ret assembly) assembly.property.2.2.2.2.1 previous).mp previousZero
      subst previous
      exact edge
  · rw [if_neg first]
    constructor
    · cases previous with
      | none =>
        have rootZero := dag_depth_source (optionListing (sumListing cones frees))
          (level_assembly_fed_acyclic allowed ret assembly)
          (acyclic_flow_source (level_assembly_fed_acyclic allowed ret assembly) assembly.property.2.2.2.2.1)
        change levelAssemblyCanonicalRank cones frees allowed ret assembly none = 0 at rootZero
        exact False.elim (first (by omega))
      | some node =>
        exact ⟨⟨node, level_assembly_canonical_all_placed cones frees allowed ret assembly node⟩, next.symm, edge⟩
    · rintro ⟨c, active, incoming, only⟩
      exact noSingle (some ⟨.inl c, active⟩) True.intro (some target) ⟨incoming, only⟩

end ReducibleFlow.Formal

