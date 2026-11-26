module
public import LayerSieveModels

/-! One pointwise inclusion-exclusion factor, used on both incoming columns
and outgoing edge rows. All sums have actual finite bit-matrix domains. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

/-- The first layer has only its root edge. Later columns must meet the
previous layer and must not consist of a single forced cone edge. -/
def layerBooleanFactor {C : Type u} {F : Type v}
    (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Int :=
  if profile.first then (if LayerOnlyRootIncoming profile bits then 1 else 0) else
    (1-(if ¬LayerForcedPrevious profile ∧ ¬LayerChosenPrevious profile bits then 1 else 0))*
      (1-(if LayerOnlyConeIncoming profile bits then 1 else 0))

theorem layer_all_columns_finite {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) :
    Finite (LayerIncomingConfiguration profiles) := by
  let listing := layerIncomingConfigurationListing vertices frees profiles
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem layer_all_rows_finite {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) :
    Finite (LayerEligibleOptionalEdges profiles) := by
  let listing := layerEligibleOptionalEdgesListing vertices frees profiles
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Each eligible bit matrix is weighed by the product of local factors.
The factors are explicit Boolean arithmetic, not a supplied graph census. -/
def factoredLayerKernel {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_all_columns_finite vertices frees profiles
  populationSum (fun config : LayerIncomingConfiguration profiles =>
    (vertices.elements.map (fun target => layerBooleanFactor (profiles target) (config target).val)).prod*weight config)

/-- The same arithmetic on outgoing rows: the free-edge matrix and direct
bits are chosen independently, with eligibility at every matrix entry. -/
def factoredLayerRows {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_all_rows_finite vertices frees profiles
  populationSum (fun rows : LayerEligibleOptionalEdges profiles =>
    let config := (layerIncomingOptionalEdgeLabels profiles).backward rows
    (vertices.elements.map (fun target => layerBooleanFactor (profiles target) (config target).val)).prod*weight config)

def factoredLayerPrefix {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  factoredLayerKernel (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
    (fun config => weight (layerPrefixGraphFromOptional plan
      ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config)))

def factoredLayerRowPrefix {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  factoredLayerRows (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
    (fun config => weight (layerPrefixGraphFromOptional plan
      ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config)))

def factoredLayerWhole {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_positions_finite cones frees forest
  populationSum (fun position : FullLayerPosition cones frees forest =>
    factoredLayerPrefix cones frees (fullLayerPositionPlan cones frees forest ret position)
      (fun graph => weight (fullLayerRawAssemblyData cones frees forest ret position graph)))

def factoredLayerEvaluator {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int) : Int :=
  if ∀ c, ¬allowed c → ∃ a, forest.val a=some c then factoredLayerWhole cones frees forest ret weight else 0

/-- All eight weighted/physical layer laws. Only the arithmetic coordinate
system changes; graph populations, portal guards and boundaries do not. -/
structure FactoredLayerSpecification : Prop where
  column : ∀ {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F),
    layerBooleanFactor profile bits=if LayerColumnGood profile bits then 1 else 0
  configurations : ∀ {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int),
    factoredLayerKernel vertices frees profiles weight=layerGoodMass vertices frees profiles weight
  prefixGraphs : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    factoredLayerPrefix cones frees plan weight=layerPrefixMass cones frees plan weight
  sourceRows : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    factoredLayerRowPrefix cones frees plan weight=factoredLayerPrefix cones frees plan weight
  whole : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (∀ c, ¬allowed c → ∃ a, forest.val a=some c) →
      factoredLayerWhole cones frees forest ret weight=layerAssemblyMass cones frees forest allowed ret weight
  invalid : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (¬∀ c, ¬allowed c → ∃ a, forest.val a=some c) → layerAssemblyMass cones frees forest allowed ret weight=0
  evaluator : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    factoredLayerEvaluator cones frees forest allowed ret weight=layerAssemblyMass cones frees forest allowed ret weight
  count : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F),
    factoredLayerEvaluator cones frees forest allowed ret (fun _ => 1)=(Nat.card (FixedFocusLevelAssembly forest allowed ret) : Int)

end ReducibleFlow.Statement
