module
public import NaturalFiniteImageSums
public import GraphInvariantInventoryClasses
public import RootedGraphBurnsideFactorial

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev RootFixingCycleClass (vertices : FiniteListing V) (root : V) :=
  FiniteTagImage (rootFixingCycleInventory vertices root)

noncomputable def rootFixingCycleClassListing (vertices : FiniteListing V) (root : V) :
    FiniteListing (RootFixingCycleClass vertices root) :=
  finiteTagImageListing (rootFixingLabelIsoListing vertices root) (rootFixingCycleInventory vertices root)

noncomputable def rootFixingCycleClassWeight (vertices : FiniteListing V) (root : V)
    (cycleClass : RootFixingCycleClass vertices root) : Nat :=
  (tagFiberListing (rootFixingLabelIsoListing vertices root)
    (finiteTagImageTag (rootFixingCycleInventory vertices root)) cycleClass).elements.length

noncomputable def rootFixingCycleClassFixedCount (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (cycleClass : RootFixingCycleClass vertices root) : Nat :=
  (rootedGraphInvariantListing vertices family
    (finiteTagImageRepresentative (rootFixingCycleInventory vertices root) cycleClass).val).elements.length

theorem rooted_graph_cycle_class_sum (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) :
    ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
      (rootedGraphInvariantListing vertices family labels.val).elements.length)).sum =
        ((rootFixingCycleClassListing vertices root).elements.map (fun cycleClass =>
          rootFixingCycleClassWeight vertices root cycleClass *
            rootFixingCycleClassFixedCount vertices root family cycleClass)).sum :=
  finite_tag_image_weighted_sum (rootFixingLabelIsoListing vertices root)
    (rootFixingCycleInventory vertices root)
    (fun labels => (rootedGraphInvariantListing vertices family labels.val).elements.length)
    (rooted_graph_invariant_count_cycle_constant vertices root family stable)

theorem rooted_graph_cycle_class_burnside (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) :
    (rootedGraphFamilyOrbitListing vertices root family).elements.length =
      ((rootFixingCycleClassListing vertices root).elements.map (fun cycleClass =>
        rootFixingCycleClassWeight vertices root cycleClass *
          rootFixingCycleClassFixedCount vertices root family cycleClass)).sum /
            Factorial (vertices.elements.length - 1) := by
  rw [rooted_graph_family_burnside_factorial_average vertices root family stable,
    rooted_graph_cycle_class_sum vertices root family stable]

abbrev RootExitFixingCycleClass (vertices : FiniteListing V) (root exit : V) :=
  FiniteTagImage (rootExitFixingCycleInventory vertices root exit)

noncomputable def rootExitFixingCycleClassListing (vertices : FiniteListing V) (root exit : V) :
    FiniteListing (RootExitFixingCycleClass vertices root exit) :=
  finiteTagImageListing (rootExitFixingLabelIsoListing vertices root exit)
    (rootExitFixingCycleInventory vertices root exit)

noncomputable def rootExitFixingCycleClassWeight (vertices : FiniteListing V) (root exit : V)
    (cycleClass : RootExitFixingCycleClass vertices root exit) : Nat :=
  (tagFiberListing (rootExitFixingLabelIsoListing vertices root exit)
    (finiteTagImageTag (rootExitFixingCycleInventory vertices root exit)) cycleClass).elements.length

noncomputable def rootExitFixingCycleClassFixedCount (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (cycleClass : RootExitFixingCycleClass vertices root exit) : Nat :=
  (rootedGraphInvariantListing vertices family
    (finiteTagImageRepresentative (rootExitFixingCycleInventory vertices root exit) cycleClass).val).elements.length

theorem root_exit_graph_cycle_class_sum (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (stable : RootExitRelabelingStable root exit family) :
    ((rootExitFixingLabelIsoListing vertices root exit).elements.map (fun labels =>
      (rootedGraphInvariantListing vertices family labels.val).elements.length)).sum =
        ((rootExitFixingCycleClassListing vertices root exit).elements.map (fun cycleClass =>
          rootExitFixingCycleClassWeight vertices root exit cycleClass *
            rootExitFixingCycleClassFixedCount vertices root exit family cycleClass)).sum :=
  finite_tag_image_weighted_sum (rootExitFixingLabelIsoListing vertices root exit)
    (rootExitFixingCycleInventory vertices root exit)
    (fun labels => (rootedGraphInvariantListing vertices family labels.val).elements.length)
    (root_exit_graph_invariant_count_cycle_constant vertices root exit family stable)

theorem root_exit_graph_cycle_class_burnside (vertices : FiniteListing V) (root exit : V)
    (away : exit ≠ root) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) :
    (rootExitGraphFamilyOrbitListing vertices root exit family).elements.length =
      ((rootExitFixingCycleClassListing vertices root exit).elements.map (fun cycleClass =>
        rootExitFixingCycleClassWeight vertices root exit cycleClass *
          rootExitFixingCycleClassFixedCount vertices root exit family cycleClass)).sum /
            Factorial (vertices.elements.length - 2) := by
  rw [root_exit_graph_family_burnside_factorial_average vertices root exit away family stable,
    root_exit_graph_cycle_class_sum vertices root exit family stable]

end ReducibleFlow.Formal

