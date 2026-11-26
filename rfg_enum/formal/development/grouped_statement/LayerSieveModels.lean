module
public import CompleteLayerWeightedSieve
public import LayerPrefixSourceRowSieve
public import PopulationSums

/-! Literal signed U/P/N transitions, on actual incoming edge configurations,
their graph interpretation and the complete canonical-layer assembly sum. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

theorem layer_regimes_finite : Finite LayerIncomingRegime := by
  letI := Fintype.ofList layerIncomingRegimeListing.elements layerIncomingRegimeListing.complete
  infer_instance

theorem layer_assignments_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) :
    Finite {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} := by
  let listing := layerEnabledRegimeAssignmentListing vertices profiles
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem layer_configurations_finite {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) :
    Finite {config : LayerIncomingConfiguration profiles // LayerRegimeConfigurationCompatible profiles regimes config} := by
  let listing := layerRegimeConfigurationListing vertices frees profiles regimes
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem layer_good_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) :
    Finite {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} := by
  let listing := layerGoodConfigurationListing vertices frees profiles
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem layer_prefix_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : Finite {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} := by
  let listing := layerGoodPrefixGraphListing cones frees plan
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem layer_positions_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) : Finite (FullLayerPosition cones frees forest) := by
  let listing := fullLayerPositionListing cones frees forest
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem layer_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusLevelAssembly forest allowed ret) := by
  let listing := fixedFocusLevelAssemblyListing cones frees forest allowed ret
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Literal U/P/N outgoing-target eligibility, using the inductive eliminator
instead of a project-specific generated pattern-match helper. -/
def layerRowAllowed {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F)
    (regime : LayerIncomingRegime) (f : F) : Prop :=
  profile.eligibleFrees f ∧ LayerIncomingRegime.casesOn (motive := fun _ => Prop) regime
    False (fun _ => True) (fun _ => ¬ profile.previousFrees f) False

/-- Independent subsets of the explicitly eligible targets at each source. -/
abbrev LayerSourceRows {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :=
  ∀ f, {target : V // layerRowAllowed (profiles target) (regimes target) f} → Prop

/-- Direct bits of the first/U/P/N regimes, given by their literal cases. -/
def layerDirectBit (regime : LayerIncomingRegime) : Bool :=
  LayerIncomingRegime.casesOn (motive := fun _ => Bool) regime true id id false

theorem layer_rows_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :
    Finite (LayerSourceRows profiles regimes) := by
  let listing := generalPiListing frees (fun f =>
    let targets := subtypeListing vertices (fun target => layerRowAllowed (profiles target) (regimes target) f)
    predicateListing targets.elements targets.complete)
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Independent subsets of eligible targets, one per free source. Direct
bits are fixed by the selected regime; forced cone arcs are not choices. -/
def layerSourceColumns {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime)
    (rows : LayerSourceRows profiles regimes) : LayerIncomingConfiguration profiles :=
  fun target => ⟨⟨layerDirectBit (regimes target),
    fun f => ∃ member : layerRowAllowed (profiles target) (regimes target) f, rows f ⟨target, member⟩⟩,
    fun _ edge => edge.1.1⟩

/-- Every enabled U/P/N tuple contributes its sign times the sum of its
actual compatible incoming columns. Disabled tuples are not counted. -/
def layerKernel {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_assignments_finite vertices profiles
  populationSum (fun regimes : {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} =>
    letI := layer_configurations_finite vertices frees profiles regimes.val
    layerRegimeAssignmentSign vertices regimes.val * populationSum
      (fun config : {config : LayerIncomingConfiguration profiles //
        LayerRegimeConfigurationCompatible profiles regimes.val config} => weight config.val))

/-- The independently specified good incoming configurations. -/
def layerGoodMass {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_good_finite vertices frees profiles
  populationSum (fun config : {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} =>
    weight config.val)

/-- Interpret each chosen column as the actual layered free/direct edge
matrix together with the fixed cone-focus arcs. -/
def layerPrefixKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  layerKernel (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
    (fun config => weight (layerPrefixGraphFromOptional plan
      ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config)))

/-- The same transition reindexed as independent outgoing source subsets.
This is the form to which the degree-refined coverage kernels apply. -/
def layerRowKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  let vertices := layerPlacedNodeListing cones frees plan
  let profiles := layerPrefixProfile plan
  letI := layer_assignments_finite vertices profiles
  populationSum (fun regimes : {regimes : LayerPlacedNode plan → LayerIncomingRegime //
      LayerRegimeAssignmentEnabled profiles regimes} =>
    letI := layer_rows_finite vertices frees profiles regimes.val
    layerRegimeAssignmentSign vertices regimes.val * populationSum (fun rows : LayerSourceRows profiles regimes.val =>
      weight (layerPrefixGraphFromOptional plan ((layerIncomingOptionalEdgeLabels profiles).forward
        (layerSourceColumns profiles regimes.val rows)))))

/-- Actual eligible layered graphs satisfying the previous-layer and
non-single-cone conditions; their cardinality is not defined by the sieve. -/
def layerPrefixMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  letI := layer_prefix_finite cones frees plan
  populationSum (fun graph : {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} =>
    weight graph.val.val)

/-- Sum all bounded positive rank functions. The local previous-layer rule
forces canonical longest ranks, so this does not multiply count a graph. -/
def layerWholeKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_positions_finite cones frees forest
  populationSum (fun position : FullLayerPosition cones frees forest =>
    layerPrefixKernel cones frees (fullLayerPositionPlan cones frees forest ret position)
      (fun graph => weight (fullLayerRawAssemblyData cones frees forest ret position graph)))

/-- Complete actual fixed-focus assembly population, before own-escape bits. -/
def layerAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusLevelAssembly forest allowed ret => weight assembly.val.val)

/-- A fully specified finite reference evaluator. Invalid portal patterns
return zero before the signed layered sum is evaluated. -/
def layerEvaluator {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  if ∀ c, ¬ allowed c → ∃ a, forest.val a = some c then layerWholeKernel cones frees forest ret weight else 0

/-- Pointwise U/P/N cancellation, full weighted transition and graph laws,
and the all-schedule join to the actual assembly population. -/
structure LayerSieveSpecification : Prop where
  column : ∀ {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F),
    letI := layer_regimes_finite
    populationSum (layerIncomingRegimeWeight profile bits) = if LayerColumnGood profile bits then 1 else 0
  configurations : ∀ {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int),
    layerKernel vertices frees profiles weight = layerGoodMass vertices frees profiles weight
  prefixGraphs : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    layerPrefixKernel cones frees plan weight = layerPrefixMass cones frees plan weight
  sourceRows : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    layerRowKernel cones frees plan weight = layerPrefixKernel cones frees plan weight
  whole : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) →
      layerWholeKernel cones frees forest ret weight = layerAssemblyMass cones frees forest allowed ret weight
  invalid : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (¬ ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) →
      layerAssemblyMass cones frees forest allowed ret weight = 0
  evaluator : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    layerEvaluator cones frees forest allowed ret weight = layerAssemblyMass cones frees forest allowed ret weight
  count : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F),
    layerEvaluator cones frees forest allowed ret (fun _ => 1) = (Nat.card (FixedFocusLevelAssembly forest allowed ret) : Int)

end ReducibleFlow.Statement
