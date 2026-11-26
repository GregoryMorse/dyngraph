module
public import FullPrefixCanonicalRecovery
public import FixedFocusAssemblyRelabeling
public import SigmaCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def fullLayerDepth (cones : FiniteListing C) (frees : FiniteListing F) : Nat :=
  (optionListing (sumListing cones frees)).elements.length

def FullLayerPositionSpec (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C)
    (position : Sum C F → Fin (fullLayerDepth cones frees + 1)) : Prop :=
  (∀ v, 0 < (position v).val) ∧
    (∀ a c, forest.val a = some c → (position (.inl a)).val < (position (.inl c)).val)

abbrev FullLayerPosition (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) :=
  {position : Sum C F → Fin (fullLayerDepth cones frees + 1) //
    FullLayerPositionSpec cones frees forest position}

/-- All bounded complete rank functions, independently enumerated
before any assembly or edge matrix is chosen. -/
noncomputable def fullLayerPositionListing (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) : FiniteListing (FullLayerPosition cones frees forest) :=
  subtypeListing (functionListing (sumListing cones frees)
    (finListing (fullLayerDepth cones frees + 1)) ⟨0, by omega⟩)
    (FullLayerPositionSpec cones frees forest)

noncomputable def fullLayerPositionPlan (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (position : FullLayerPosition cones frees forest) : LayerPrefixPlan C F where
  focus := forest.val
  acyclic := forest.property
  position := fun v => (position.val v).val
  depth := fullLayerDepth cones frees
  bounded := fun v => by have bound := (position.val v).isLt; omega
  ret := ret
  focusEarlier := fun a c edge _ => ⟨position.property.1 (.inl a), position.property.2 a c edge⟩

theorem full_layer_position_all_placed (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (position : FullLayerPosition cones frees forest) (v : Sum C F) :
    0 < (fullLayerPositionPlan cones frees forest ret position).position v :=
  position.property.1 v

abbrev FullLayerSchedule (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :=
  Sigma (fun position : FullLayerPosition cones frees forest =>
    {graph : LayerPrefixGraphFamily (fullLayerPositionPlan cones frees forest ret position) //
      LayerPrefixGraphGood (fullLayerPositionPlan cones frees forest ret position) graph.val})

/-- Independent finite schedules with independently enumerated good
edge matrices. Canonical-rank recovery is needed to prove no multiplicity. -/
noncomputable def fullLayerScheduleListing (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    FiniteListing (FullLayerSchedule cones frees forest ret) :=
  sigmaListing (fullLayerPositionListing cones frees forest) (fun position =>
    layerGoodPrefixGraphListing cones frees (fullLayerPositionPlan cones frees forest ret position))

noncomputable def assemblyFullLayerPosition (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (assembly : FixedFocusLevelAssembly forest allowed ret) : FullLayerPosition cones frees forest := by
  let plan := levelAssemblyCanonicalPlan cones frees allowed ret assembly.val
  let position : Sum C F → Fin (fullLayerDepth cones frees + 1) :=
    fun v => ⟨plan.position v, by have bound := plan.bounded v; change plan.position v ≤ fullLayerDepth cones frees at bound; omega⟩
  refine ⟨position, ?_, ?_⟩
  · intro v
    exact level_assembly_canonical_all_placed cones frees allowed ret assembly.val v
  · intro a c edge
    have actualEdge : plan.focus a = some c := by
      change assembly.val.val.focus a = some c
      rw [assembly.property]
      exact edge
    exact (plan.focusEarlier a c actualEdge
      (level_assembly_canonical_all_placed cones frees allowed ret assembly.val (.inl c))).2

theorem assembly_full_layer_plan (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (assembly : FixedFocusLevelAssembly forest allowed ret) :
    fullLayerPositionPlan cones frees forest ret (assemblyFullLayerPosition cones frees forest allowed ret assembly) =
      levelAssemblyCanonicalPlan cones frees allowed ret assembly.val := by
  apply layer_prefix_plan_ext
  · exact assembly.property.symm
  · rfl
  · rfl
  · rfl

noncomputable def fixedFocusAssemblyToSchedule (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (assembly : FixedFocusLevelAssembly forest allowed ret) : FullLayerSchedule cones frees forest ret := by
  let position := assemblyFullLayerPosition cones frees forest allowed ret assembly
  let plan := fullLayerPositionPlan cones frees forest ret position
  let E := levelAssemblyPrefixRelation plan assembly.val.val
  have spec : LayerPrefixGraphSpec plan E := by
    dsimp only [E]
    rw [show plan = levelAssemblyCanonicalPlan cones frees allowed ret assembly.val from
      assembly_full_layer_plan cones frees forest allowed ret assembly]
    exact level_assembly_canonical_graph_spec cones frees allowed ret assembly.val
  have good : LayerPrefixGraphGood plan E := by
    dsimp only [E]
    rw [show plan = levelAssemblyCanonicalPlan cones frees allowed ret assembly.val from
      assembly_full_layer_plan cones frees forest allowed ret assembly]
    exact level_assembly_canonical_prefix_good cones frees allowed ret assembly.val
  exact ⟨position, ⟨⟨E, spec⟩, good⟩⟩

noncomputable def scheduleToFixedFocusAssembly (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (schedule : FullLayerSchedule cones frees forest ret) : FixedFocusLevelAssembly forest allowed ret :=
  ⟨fullPrefixLevelAssembly cones frees (fullLayerPositionPlan cones frees forest ret schedule.fst)
    (full_layer_position_all_placed cones frees forest ret schedule.fst)
    schedule.snd.val schedule.snd.property allowed portals, rfl⟩

theorem fixed_focus_assembly_schedule_inverse (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (assembly : FixedFocusLevelAssembly forest allowed ret) :
    scheduleToFixedFocusAssembly cones frees forest allowed ret portals
      (fixedFocusAssemblyToSchedule cones frees forest allowed ret assembly) = assembly := by
  apply Subtype.ext
  apply Subtype.ext
  change fullPrefixAssemblyData
    (fullLayerPositionPlan cones frees forest ret (assemblyFullLayerPosition cones frees forest allowed ret assembly))
    (full_layer_position_all_placed cones frees forest ret (assemblyFullLayerPosition cones frees forest allowed ret assembly))
    ⟨levelAssemblyPrefixRelation
      (fullLayerPositionPlan cones frees forest ret (assemblyFullLayerPosition cones frees forest allowed ret assembly))
      assembly.val.val, _⟩ = assembly.val.val
  apply level_assembly_data_ext
  · exact assembly.property.symm
  · rfl
  · rfl

end ReducibleFlow.Formal

