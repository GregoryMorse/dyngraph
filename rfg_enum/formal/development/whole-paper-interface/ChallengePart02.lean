module
public import Init.Data.Rat.Lemmas
public import Init.Data.List.Sort.Basic
public import ChallengePart01
import all ChallengePart01

@[expose] public section
noncomputable section
set_option maxErrors 1000
namespace ReducibleFlow.Formal
section PublicationInitialUniverses
universe u w
variable {V : Type u}
variable {V : Type u}
universe v
variable {Q : Type v}
variable {W : Type w}

/-! The two protected-root mass family and explicit fixed-root block kernels. -/
open Classical
variable {W : Type w}

/-! Principal AllValid claims with all mathematical inputs exposed. -/
section PublicationFinalAllValid
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {U W A B : Type}
noncomputable def electionSPSeriesReverseLastLabels (frame : ElectionSPSeriesSpineFrame U) :
    LabelIso (ElectionSPSeriesSpinePrefixInterior frame) (ElectionSPSeriesSpineFinalInterior (electionSPSeriesReverseFrame frame)) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    exact ⟨v.val,fun same => frame.joint_right (same ▸ v.property),fun outside => outside.2 v.property⟩
  · intro v
    exact ⟨v.val,Classical.byContradiction (fun outside => v.property.2 ⟨v.property.1,outside⟩)⟩
  · intro v
    exact Subtype.ext rfl
  · intro v
    exact Subtype.ext rfl
end
section
variable {U W A B : Type}
noncomputable def electionSPPhysicalSpineReverse : {U : Type} → ElectionSPPhysicalSeriesSpine U → ElectionSPPhysicalSeriesSpine U
  | _,.atom factor => .atom (electionSPSeriesFactorPoleSwap factor)
  | _,.snoc frame initial last => electionSPPhysicalSpineConcat (electionSPPhysicalSpineReverse initial)
      (electionSPSeriesReverseFrame frame) (.atom (electionSPSeriesFactorPoleSwap last))
      (electionSPSeriesReverseFirstLabels frame) (electionSPSeriesReverseLastLabels frame)
end
section
variable {U W A B : Type}
noncomputable def electionSPPhysicalSpineAction (exchange : Bool) (spine : ElectionSPPhysicalSeriesSpine U)
    (labels : LabelIso U W) : ElectionSPPhysicalSeriesSpine W :=
  match exchange with
  | false => electionSPPhysicalSeriesSpineRelabel spine labels
  | true => electionSPPhysicalSeriesSpineRelabel (electionSPPhysicalSpineReverse spine) labels
end
section
variable {U : Type}
theorem election_sp_branch_ENTIRE_direct_action_factor_length {W : Type} (exchange : Bool) (spine : ElectionSPPhysicalSeriesSpine U) (labels : LabelIso U W) :
    (electionSPSeriesSpineFactorWord (electionSPPhysicalSpineAction exchange spine labels)).length= (electionSPSeriesSpineFactorWord spine).length := by sorry
end
section
variable {U : Type}
noncomputable def electionSPBranchSpineSectionStep {permutation : LabelIso U U}
    (exchange : Bool) (partition : EquivariantSetPartition permutation) (C : Quotient partition.val) :
    ElectionSPBranchSpineFiber partition.val C →
      ElectionSPBranchSpineFiber partition.val ((equivariantPartitionBlockPermutation partition).forward C) :=
  fun spine => ⟨electionSPPhysicalSpineAction exchange spine.val (equivariantPartitionFiberStep partition C),by
    rw [election_sp_branch_ENTIRE_direct_action_factor_length];exact spine.property⟩
end
section
variable {U : Type}
abbrev ElectionSPBranchSpineSection {permutation : LabelIso U U}
    (exchange : Bool) (partition : EquivariantSetPartition permutation) :=
  EquivariantSection (equivariantPartitionBlockPermutation partition)
    (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineSectionStep exchange partition)
end
section
variable {U : Type}
noncomputable def electionSPSeriesSpineNative : {U : Type} → ElectionSPPhysicalSeriesSpine U → ElectionOriginalBlockFiniteState
  | _,.atom factor => electionOriginalBlockFiniteCode factor.val (Sum.inl 0) (Sum.inl 1)
  | _,.snoc _ initial last => electionOriginalExecutableGlueState true (electionSPSeriesSpineNative initial)
      (electionOriginalBlockFiniteCode last.val (Sum.inl 0) (Sum.inl 1))
end
section

abbrev ElectionOriginalParallelHomogeneousBranchSection {U : Type} {labels : LabelIso U U}
    (exchange : Bool) (partition : EquivariantSetPartition labels) (nativeTag : Nat) :=
  {payload : ElectionSPBranchSpineSection exchange partition // ∀ C,
    electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionSPSeriesSpineNative (payload.val C).val))=nativeTag}
end
section

abbrev ElectionOriginalParallelPhysicalDAssembly {U : Type} (labels : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition labels => ElectionOriginalParallelHomogeneousBranchSection false partition 12)
end
section
variable {U : Type}
def ElectionSPActualNonemptyParallelBranch (G : Sum (Fin 2) U → Sum (Fin 2) U → Prop) : Prop :=
  ElectionPhysicalTwoTerminalDomain G ∧ Nonempty U ∧ Strong (electionPhysicalParallelInterior G) ∧
    ¬G (Sum.inl 0) (Sum.inl 1) ∧ ¬G (Sum.inl 1) (Sum.inl 0)
end
section
variable {U : Type}
theorem election_series_cut_ENTIRE_domain_raw_connected (edges : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (domain : ElectionPhysicalTwoTerminalDomain edges) (anchor : U) : Strong
    (UndirectedSupport edges) := by sorry
end
section
variable {U : Type}
def electionSPActualBranchConnectedGraph
    (graph : {G : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionSPActualNonemptyParallelBranch G}) :
    {G : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionPhysicalTwoTerminalDomain G ∧ Strong (UndirectedSupport G)} := by
  refine ⟨graph.val,graph.property.1,?_⟩
  obtain ⟨anchor⟩ := graph.property.2.1
  exact election_series_cut_ENTIRE_domain_raw_connected graph.val graph.property.1 anchor
end
section
variable {U : Type}
def electionSPSeriesSpineFirstEmbedding (frame : ElectionSPSeriesSpineFrame U) :
    Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Sum (Fin 2) U
  | Sum.inl pole => if pole.val=0 then Sum.inl 0 else Sum.inr frame.joint
  | Sum.inr v => Sum.inr v.val
end
section
variable {U : Type}
def electionSPSeriesSpineLastEmbedding (frame : ElectionSPSeriesSpineFrame U) :
    Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Sum (Fin 2) U
  | Sum.inl pole => if pole.val=0 then Sum.inr frame.joint else Sum.inl 1
  | Sum.inr v => Sum.inr v.val
end
section
variable {U : Type}
def electionSPSeriesSpineJoin (frame : ElectionSPSeriesSpineFrame U)
    (first : Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Prop)
    (last : Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Prop)
    (a b : Sum (Fin 2) U) : Prop :=
  (∃ x y,electionSPSeriesSpineFirstEmbedding frame x=a ∧ electionSPSeriesSpineFirstEmbedding frame y=b ∧ first x y) ∨
  (∃ x y,electionSPSeriesSpineLastEmbedding frame x=a ∧ electionSPSeriesSpineLastEmbedding frame y=b ∧ last x y)
end
section
variable {U : Type}
def electionSPPhysicalSeriesSpineEvaluate : {U : Type} → ElectionSPPhysicalSeriesSpine U →
    Sum (Fin 2) U → Sum (Fin 2) U → Prop
  | _,.atom factor => factor.val
  | _,.snoc frame initial last => electionSPSeriesSpineJoin frame (electionSPPhysicalSeriesSpineEvaluate initial) last.val
end
section
variable {U : Type}
def electionSPSeriesSpineFrame {joint : U} (data : ElectionPhysicalSeriesCutData U joint) : ElectionSPSeriesSpineFrame U :=
  ⟨joint,data.left,data.first_left,data.last_right,data.joint_right⟩
end
section
variable {U : Type}
inductive ElectionSPPhysicalSeriesSpineValid : {U : Type} → ElectionSPPhysicalSeriesSpine U → Prop where
  | atom {U : Type} (factor : ElectionSPTerminalIrreducibleFactor U) : ElectionSPPhysicalSeriesSpineValid (.atom factor)
  | snoc {U : Type} {joint : U} (data : ElectionPhysicalSeriesCutData U joint)
      (parent : ElectionPhysicalTwoTerminalDomain (electionPhysicalSeriesCutAssemble data))
      (nearest : ElectionPhysicalLastTerminalSeparator (electionPhysicalSeriesCutAssemble data) joint)
      (initial : ElectionSPPhysicalSeriesSpine (ElectionPhysicalSeriesLeftInterior data))
      (prefixValid : ElectionSPPhysicalSeriesSpineValid initial)
      (prefixGraph : electionSPPhysicalSeriesSpineEvaluate initial=electionPhysicalSeriesFirstGraph data)
      (last : ElectionSPTerminalIrreducibleFactor (ElectionPhysicalSeriesRightInterior data))
      (lastGraph : last.val=electionPhysicalSeriesSecondGraph data) :
      ElectionSPPhysicalSeriesSpineValid (.snoc (electionSPSeriesSpineFrame data) initial last)
end
section
variable {U : Type}
abbrev ElectionSPValidatedPhysicalSeriesSpine (U : Type) :=
  {spine : ElectionSPPhysicalSeriesSpine U // ElectionSPPhysicalSeriesSpineValid spine}
end
section
variable {U : Type}
theorem election_sp_spine_ENTIRE_ALL_order_original_coverage (vertices : FiniteListing U) (E : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (domain : ElectionPhysicalTwoTerminalDomain E)
    (raw : Strong (UndirectedSupport E)) : ∃ spine : ElectionSPPhysicalSeriesSpine U,ElectionSPPhysicalSeriesSpineValid spine ∧ electionSPPhysicalSeriesSpineEvaluate spine=E := by
    sorry
end
section
variable {U : Type}
theorem election_sp_spine_ENTIRE_ALL_valid_spines_graph_injective (vertices : FiniteListing U) (first second : ElectionSPPhysicalSeriesSpine U) (firstValid :
    ElectionSPPhysicalSeriesSpineValid first) (secondValid : ElectionSPPhysicalSeriesSpineValid second) (same : electionSPPhysicalSeriesSpineEvaluate
    first=electionSPPhysicalSeriesSpineEvaluate second) : first=second := by sorry
end
section
variable {U : Type}
theorem election_sp_spine_ENTIRE_valid_domain_and_RAW_connected (spine : ElectionSPPhysicalSeriesSpine U) (valid : ElectionSPPhysicalSeriesSpineValid spine) :
    ElectionPhysicalTwoTerminalDomain (electionSPPhysicalSeriesSpineEvaluate spine) ∧ Strong (UndirectedSupport (electionSPPhysicalSeriesSpineEvaluate spine)) := by sorry
end
section
variable {U : Type}
noncomputable def electionSPPhysicalSeriesSpineLabels (vertices : FiniteListing U) :
    LabelIso {E : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionPhysicalTwoTerminalDomain E ∧ Strong (UndirectedSupport E)}
      (ElectionSPValidatedPhysicalSeriesSpine U) where
  forward graph := ⟨Classical.choose (election_sp_spine_ENTIRE_ALL_order_original_coverage vertices graph.val graph.property.1 graph.property.2),
    (Classical.choose_spec (election_sp_spine_ENTIRE_ALL_order_original_coverage vertices graph.val graph.property.1 graph.property.2)).1⟩
  backward spine := ⟨electionSPPhysicalSeriesSpineEvaluate spine.val,
    election_sp_spine_ENTIRE_valid_domain_and_RAW_connected spine.val spine.property⟩
  left_inverse graph := Subtype.ext
    (Classical.choose_spec (election_sp_spine_ENTIRE_ALL_order_original_coverage vertices graph.val graph.property.1 graph.property.2)).2
  right_inverse spine := by
    apply Subtype.ext
    exact election_sp_spine_ENTIRE_ALL_valid_spines_graph_injective vertices _ spine.val
      (Classical.choose_spec (election_sp_spine_ENTIRE_ALL_order_original_coverage vertices
        (electionSPPhysicalSeriesSpineEvaluate spine.val)
        (election_sp_spine_ENTIRE_valid_domain_and_RAW_connected spine.val spine.property).1
        (election_sp_spine_ENTIRE_valid_domain_and_RAW_connected spine.val spine.property).2)).1 spine.property
      (Classical.choose_spec (election_sp_spine_ENTIRE_ALL_order_original_coverage vertices
        (electionSPPhysicalSeriesSpineEvaluate spine.val)
        (election_sp_spine_ENTIRE_valid_domain_and_RAW_connected spine.val spine.property).1
        (election_sp_spine_ENTIRE_valid_domain_and_RAW_connected spine.val spine.property).2)).2
end
section
variable {U A B : Type}
variable (frame : ElectionSPSeriesSpineFrame U)
variable (E : Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Prop)
variable (F : Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Prop)
theorem election_sp_series_domain_ENTIRE_ALL_raw_spines_domain_and_RAW (spine : ElectionSPPhysicalSeriesSpine U) : ElectionPhysicalTwoTerminalDomain
    (electionSPPhysicalSeriesSpineEvaluate spine) ∧ Strong (UndirectedSupport (electionSPPhysicalSeriesSpineEvaluate spine)) := by sorry
end
section
variable {U A B : Type}
variable (frame : ElectionSPSeriesSpineFrame U)
variable (E : Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Prop)
variable (F : Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Prop)
theorem election_sp_series_domain_ENTIRE_ALL_raw_spines_valid (spine : ElectionSPPhysicalSeriesSpine U) : ElectionSPPhysicalSeriesSpineValid spine := by sorry
end
section
variable {U A B : Type}
variable (frame : ElectionSPSeriesSpineFrame U)
variable (E : Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Sum (Fin 2) (ElectionSPSeriesSpinePrefixInterior frame) → Prop)
variable (F : Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Sum (Fin 2) (ElectionSPSeriesSpineFinalInterior frame) → Prop)
noncomputable def electionSPRawPhysicalSeriesSpineLabels (vertices : FiniteListing U) :
    LabelIso {G : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionPhysicalTwoTerminalDomain G ∧ Strong (UndirectedSupport G)}
      (ElectionSPPhysicalSeriesSpine U) where
  forward graph := ((electionSPPhysicalSeriesSpineLabels vertices).forward graph).val
  backward spine := ⟨electionSPPhysicalSeriesSpineEvaluate spine,election_sp_series_domain_ENTIRE_ALL_raw_spines_domain_and_RAW spine⟩
  left_inverse graph := Subtype.ext (congrArg Subtype.val ((electionSPPhysicalSeriesSpineLabels vertices).left_inverse graph))
  right_inverse spine := congrArg Subtype.val ((electionSPPhysicalSeriesSpineLabels vertices).right_inverse
    ⟨spine,election_sp_series_domain_ENTIRE_ALL_raw_spines_valid spine⟩)
end
section
variable {U : Type}
theorem election_sp_branch_ENTIRE_RAW_spine_TWO_factors_IFF_actual_separator (spine : ElectionSPPhysicalSeriesSpine U) : 2≤(electionSPSeriesSpineFactorWord spine).length ↔ ∃
    joint,ElectionPhysicalTerminalSeparator (electionSPPhysicalSeriesSpineEvaluate spine) joint := by sorry
end
section
variable {U : Type}
theorem election_sp_branch_ENTIRE_actual_branch_has_separator (vertices : FiniteListing U) (G : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (branch :
    ElectionSPActualNonemptyParallelBranch G) : ∃ joint,ElectionPhysicalTerminalSeparator G joint := by sorry
end
section
variable {U : Type}
theorem election_sp_branch_ENTIRE_domain_separator_DERIVES_actual_branch (vertices : FiniteListing U) (G : Sum (Fin 2) U → Sum (Fin 2) U → Prop) (domain :
    ElectionPhysicalTwoTerminalDomain G) (separates : ∃ joint,ElectionPhysicalTerminalSeparator G joint) : ElectionSPActualNonemptyParallelBranch G := by sorry
end
section
variable {U : Type}
noncomputable def electionSPActualParallelBranchSeriesLabels (vertices : FiniteListing U) :
    LabelIso {G : Sum (Fin 2) U → Sum (Fin 2) U → Prop // ElectionSPActualNonemptyParallelBranch G}
      {spine : ElectionSPPhysicalSeriesSpine U // 2≤(electionSPSeriesSpineFactorWord spine).length} where
  forward graph := by
    let encoded := (electionSPRawPhysicalSeriesSpineLabels vertices).forward (electionSPActualBranchConnectedGraph graph)
    have evaluated := congrArg Subtype.val ((electionSPRawPhysicalSeriesSpineLabels vertices).left_inverse (electionSPActualBranchConnectedGraph graph))
    have separated := Eq.mpr (congrArg (fun G => ∃ joint,ElectionPhysicalTerminalSeparator G joint) evaluated)
      (election_sp_branch_ENTIRE_actual_branch_has_separator vertices graph.val graph.property)
    exact ⟨encoded,(election_sp_branch_ENTIRE_RAW_spine_TWO_factors_IFF_actual_separator encoded).mpr separated⟩
  backward spine := ⟨electionSPPhysicalSeriesSpineEvaluate spine.val,
    election_sp_branch_ENTIRE_domain_separator_DERIVES_actual_branch vertices _
      (election_sp_series_domain_ENTIRE_ALL_raw_spines_domain_and_RAW spine.val).1
      ((election_sp_branch_ENTIRE_RAW_spine_TWO_factors_IFF_actual_separator spine.val).mp spine.property)⟩
  left_inverse graph := by
    have law := congrArg Subtype.val ((electionSPRawPhysicalSeriesSpineLabels vertices).left_inverse (electionSPActualBranchConnectedGraph graph))
    apply Subtype.ext
    exact law
  right_inverse spine := by
    have law := (electionSPRawPhysicalSeriesSpineLabels vertices).right_inverse spine.val
    apply Subtype.ext
    exact law
end
section
variable {A : Type u} {B : Type w}
noncomputable def relationListing (vertices : List A) (complete : ∀ a, a ∈ vertices) :
    FiniteListing (A → A → Prop) := by
  let pairs := vertices.flatMap (fun a => vertices.map (fun b => (a, b)))
  have allPairs : ∀ pair : A × A, pair ∈ pairs := by
    intro pair
    exact List.mem_flatMap.mpr ⟨pair.1, complete pair.1,
      List.mem_map.mpr ⟨pair.2, complete pair.2, rfl⟩⟩
  let predicates := predicateListing pairs allPairs
  exact listingFromCover (predicates.elements.map (fun P a b => P (a, b))) (by
    intro E
    exact List.mem_map.mpr ⟨fun pair => E pair.1 pair.2,
      predicates.complete _, rfl⟩)
end
section
variable {U : Type}
noncomputable def electionSPBranchSpineFiberListing (vertices : FiniteListing U) (partition : Setoid U)
    (C : Quotient partition) : FiniteListing (ElectionSPBranchSpineFiber partition C) :=
  let points := partitionBlockListing vertices partition C
  let whole := sumListing (finListing 2) points
  let graphs := subtypeListing (relationListing whole.elements whole.complete) ElectionSPActualNonemptyParallelBranch
  let labels := electionSPActualParallelBranchSeriesLabels points
  listingFromCover (graphs.elements.map labels.forward) (fun spine => List.mem_map.mpr
    ⟨labels.backward spine,graphs.complete _,labels.right_inverse spine⟩)
end
section
variable {I : Type u}
noncomputable def equivariantSectionListing (indices : FiniteListing I) (permutation : LabelIso I I)
    (fiber : I → Type w) (listings : ∀ i, FiniteListing (fiber i))
    (step : ∀ i, fiber i → fiber (permutation.forward i)) :
    FiniteListing (EquivariantSection permutation fiber step) :=
  subtypeListing (generalPiListing indices listings) _
end
section
variable {U : Type}
noncomputable def electionSPBranchSpineSectionListing (vertices : FiniteListing U)
    {permutation : LabelIso U U} (exchange : Bool) (partition : EquivariantSetPartition permutation) :
    FiniteListing (ElectionSPBranchSpineSection exchange partition) :=
  equivariantSectionListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
    (ElectionSPBranchSpineFiber partition.val) (electionSPBranchSpineFiberListing vertices partition.val)
    (electionSPBranchSpineSectionStep exchange partition)
end
section

noncomputable def electionOriginalParallelHomogeneousBranchSectionListing {U : Type}
    (vertices : FiniteListing U) {labels : LabelIso U U} (exchange : Bool) (partition : EquivariantSetPartition labels) (nativeTag : Nat) :
    FiniteListing (ElectionOriginalParallelHomogeneousBranchSection exchange partition nativeTag) :=
  subtypeListing (electionSPBranchSpineSectionListing vertices exchange partition) _
end
section

noncomputable def electionOriginalParallelPhysicalDAssemblyListing {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) : FiniteListing (ElectionOriginalParallelPhysicalDAssembly labels) :=
  sigmaListing (equivariantSetPartitionListing vertices labels)
    (fun partition => electionOriginalParallelHomogeneousBranchSectionListing vertices false partition 12)
end
section

noncomputable def electionOriginalNumericDAssemblyCount (profile : NumericCycleProfile) : Nat :=
  (electionOriginalParallelPhysicalDAssemblyListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.length
end
section

noncomputable def electionOriginalNumericPointedDAssemblyCount (profile : NumericCycleProfile) : Nat :=
  electionOriginalNumericDAssemblyCount
    (actualPermutationNumericProfile (optionListing (numericCycleProfileVertexListing profile))
      (protectedOptionLabels (numericCycleProfilePermutation profile)))
end
section

def electionOriginalBarePrefixNative (mode : Fin 3) (state : ElectionOriginalBlockFiniteState) : ElectionOriginalBlockFiniteState :=
  electionOriginalExecutableGlueState true (electionSPExecutableSeedState (some mode)) state
end
section

noncomputable def electionOriginalBidirectedPrefixSurvival (state : ElectionOriginalBlockFiniteState) : Bool :=
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 2 state))≠0)
end
section

def electionOriginalElevenResidualFromQueries (tag : Nat) (series promoteA promoteB survival : Bool) :
    Option ElectionOriginalElevenResidual :=
  if tag=2 then
    if promoteA then some .ra1 else if series then (if survival then some .ras1 else some .ras0)
      else if survival then none else some .rap
  else if tag=4 then
    if promoteB then some .rb1 else if series then (if survival then some .rbs1 else some .rbs0)
      else if survival then none else some .rbp
  else if tag=10 then some .c else if tag=12 then some .d else if tag=14 then some .e else none
end
section

noncomputable def electionOriginalMirrorOneWayPrefixPromotion (state : ElectionOriginalBlockFiniteState) : Bool :=
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 0 state))=12)
end
section

noncomputable def electionOriginalOneWayPrefixPromotion (state : ElectionOriginalBlockFiniteState) : Bool :=
  decide (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature (electionOriginalBarePrefixNative 1 state))=10)
end
section

noncomputable def electionOriginalElevenNativeClassify (state : ElectionOriginalBlockFiniteState) (series : Bool) :
    Option ElectionOriginalElevenResidual :=
  electionOriginalElevenResidualFromQueries (electionOriginalNetworkClosureTag (electionOriginalNetworkClosureSignature state))
    series (electionOriginalOneWayPrefixPromotion state) (electionOriginalMirrorOneWayPrefixPromotion state)
    (electionOriginalBidirectedPrefixSurvival state)
end
section

abbrev ElectionOriginalSResidualNativeCode (residual : ElectionOriginalElevenResidual) :=
  {state : ElectionOriginalBlockFiniteState // electionOriginalElevenNativeClassify state true=some residual}
end
section

noncomputable def electionOriginalSResidualNativeCodeListing (residual : ElectionOriginalElevenResidual) :
    FiniteListing (ElectionOriginalSResidualNativeCode residual) :=
  subtypeListing electionOriginalBlockFiniteStateListing _
end
section

noncomputable def electionOriginalNumericSResidualSourceEvaluator
    (residual : ElectionOriginalElevenResidual) (profile : NumericCycleProfile) : Nat :=
  ((electionOriginalSResidualNativeCodeListing residual).elements.map
    (fun code => electionSPNumericSeriesEvaluator profile false code.val)).sum
end
section

noncomputable def electionOriginalNumericPointedSDSourceCount (profile : NumericCycleProfile) : Nat :=
  electionOriginalNumericSResidualSourceEvaluator .d
    (actualPermutationNumericProfile (optionListing (numericCycleProfileVertexListing profile))
      (protectedOptionLabels (numericCycleProfilePermutation profile)))
end
section

noncomputable def electionNetworkOriginalRootedBodySourceCount (kind : ElectionNetworkOriginalRootedBodyKind)
    (profile : NumericCycleProfile) : Nat :=
  match kind with
  | .series residual => electionOriginalNumericSResidualSourceEvaluator residual profile
  | .dAssembly => electionOriginalNumericDAssemblyCount profile
  | .pointedSD => electionOriginalNumericPointedSDSourceCount profile
  | .pointedD => electionOriginalNumericPointedDAssemblyCount profile
end
section

noncomputable def electionNetworkOriginalRootedBodySpecificationDictionary (kind : ElectionNetworkOriginalRootedBodyKind)
    (bound : Nat) : ElectionRationalCycleTable :=
  electionRMTNativeIndexComponent bound (electionNetworkOriginalRootedBodySourceCount kind)
end
section

noncomputable def electionElevenBareOriginalSeries (bound : Nat) (residual : ElectionOriginalElevenResidual) : ElectionRationalCycleTable :=
  electionNetworkOriginalRootedBodySpecificationDictionary (.series residual) bound
end
section

structure ElectionAVNetworkSnapshotResult (Dual : Type) where
  primitive : ElectionOriginalElevenResidual→Dual
  promoted : ElectionOriginalElevenResidual→Dual
  joined : ElectionOriginalElevenResidual→Dual
  next : ElectionOriginalElevenResidual→Dual
end
section

structure ElectionAVNetworkDualOps (Dual : Type) where
  zero : Dual
  one : Dual
  add : Dual→List Dual→Dual
  scale : Dual→Rat→Dual
  mul : Dual→Dual→Dual
end
section

def electionAVNetworkSnapshotPrimitive {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (current : ElectionOriginalElevenResidual→Dual) (mC mD : Dual) : ElectionOriginalElevenResidual→Dual
  | .rap=>ops.mul (ops.add (current .ras0) [current .ras1,current .ra1]) (ops.add (ops.scale mD 2) [ops.scale ops.one (-1)])
  | .rbp=>ops.mul (ops.add (current .rbs0) [current .rbs1,current .rb1]) (ops.add (ops.scale mC 2) [ops.scale ops.one (-1)])
  | .c=>ops.add (ops.scale mC 2) [ops.scale ops.one (-2),ops.scale (current .c) (-1)]
  | .d=>ops.add (ops.scale mD 2) [ops.scale ops.one (-2),ops.scale (current .d) (-1)]
  | .e=>ops.add (ops.scale (ops.mul mC mD) 4) [ops.scale mC (-2),ops.scale mD (-2)]
  | _=>ops.zero
end
section

def electionAVNetworkSnapshotPromoted {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (primitive : ElectionOriginalElevenResidual→Dual) (q : ElectionOriginalElevenResidual) : Dual :=
  match q with
  | .c|.d|.e=>ops.add (primitive q) [ops.one]
  | _=>primitive q
end
section

def electionOriginalElevenResidualLiteralKey : ElectionOriginalElevenResidual→Nat×Nat×Option (String×Nat)
  | .rap => (2,0,some ("P",0))
  | .ras0 => (2,0,some ("S",0))
  | .ras1 => (2,0,some ("S",1))
  | .ra1 => (2,1,none)
  | .rbp => (4,0,some ("P",0))
  | .rbs0 => (4,0,some ("S",0))
  | .rbs1 => (4,0,some ("S",1))
  | .rb1 => (4,1,none)
  | .c => (10,0,none)
  | .d => (12,0,none)
  | .e => (14,0,none)
end
section

def electionAVNetworkSnapshotSeriesLoop {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (xd : Dual)
    (A D : ElectionOriginalElevenResidual→Dual) : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual)→
      (ElectionOriginalElevenResidual→Dual)→(ElectionOriginalElevenResidual→Dual)
  | [],stored=>stored
  | pair::rest,stored=>
    match electionOriginalSourceLiteralSeriesTarget pair.fst pair.snd with
    | none=>electionAVNetworkSnapshotSeriesLoop ops xd A D rest stored
    | some target=>electionAVNetworkSnapshotSeriesLoop ops xd A D rest
        (fun q=>if electionOriginalElevenResidualLiteralKey q=electionOriginalElevenResidualLiteralKey target then ops.add (stored q) [ops.mul xd (ops.mul (A pair.fst) (D pair.snd))] else stored q)
end
section
variable {V : Type}
def electionHeadLiteralSeriesSourceOrderedPairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual) :=
  [(.c,.c),(.c,.e),(.c,.rap),(.c,.ras0),(.c,.ras1),(.c,.ra1),
   (.d,.d),(.d,.e),(.d,.rbp),(.d,.rbs0),(.d,.rbs1),(.d,.rb1),
   (.e,.c),(.e,.d),(.e,.ras1),(.e,.rbs1),(.rap,.c),(.rap,.ras1),(.rbp,.d),(.rbp,.rbs1)]
end
section

def electionAVNetworkSnapshotDerived {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (xd mC mD : Dual) (current : ElectionOriginalElevenResidual→Dual) : ElectionAVNetworkSnapshotResult Dual :=
  let primitive := electionAVNetworkSnapshotPrimitive ops current mC mD
  let promoted := electionAVNetworkSnapshotPromoted ops primitive
  let joined := fun q=>ops.add (promoted q) [current q]
  {primitive,promoted,joined,next:=electionAVNetworkSnapshotSeriesLoop ops xd promoted joined
    electionHeadLiteralSeriesSourceOrderedPairs (fun _=>ops.zero)}
end
section

def electionRMTRingBodySourceTableOps (bound : Nat) : ElectionAVNetworkDualOps ElectionRationalCycleTable where
  zero:=[]
  one:=electionRationalCycleOne
  add first rest:=electionRationalCycleAdd bound (first::rest)
  scale table scalar:=electionRationalCycleScale bound table scalar
  mul:=electionRationalCycleMul bound
end
section

noncomputable def electionElevenBareOriginalSnapshot (bound : Nat) : ElectionAVNetworkSnapshotResult ElectionRationalCycleTable :=
  let series:=electionElevenBareOriginalSeries bound
  electionAVNetworkSnapshotDerived (electionRMTRingBodySourceTableOps bound) electionRationalCycleX
    (electionRationalCycleMset bound (series .c)) (electionRationalCycleMset bound (series .d)) series
end
section

theorem election_eleven_bare_ENTIRE_ALL_ELEVEN_original_S_indices_SATISFY_literal_TWENTY_SERIES_equation_BEFORE_articulation (bound : Nat) (positive : 0<bound) (residual :
    ElectionOriginalElevenResidual) : ElectionAVNetworkWordSame (electionElevenBareOriginalSeries bound residual) ((electionElevenBareOriginalSnapshot bound).next residual) := by
    sorry
end
section

noncomputable def electionOriginalA0ScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ras0),
    electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ras1),
    electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .ra1)]
end
section

noncomputable def electionOriginalMDScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMset bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d))
end
section

noncomputable def electionOriginalPAScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound (electionOriginalA0ScalarSourceIndex bound)
    (electionRationalCycleAdd bound [electionRationalCycleScale bound (electionOriginalMDScalarSourceIndex bound) 2,
      electionRationalCycleScale bound electionRationalCycleOne (-1)])
end
section

noncomputable def electionOriginalNumericPointedSResidualSourceCount (residual : ElectionOriginalElevenResidual)
    (profile : NumericCycleProfile) : Nat :=
  electionOriginalNumericSResidualSourceEvaluator residual
    (actualPermutationNumericProfile (optionListing (numericCycleProfileVertexListing profile))
      (protectedOptionLabels (numericCycleProfilePermutation profile)))
end
section

noncomputable def electionBCOriginalSResidualSourceCount (pointed : Bool) (residual : ElectionOriginalElevenResidual) : NumericCycleProfile→Nat :=
  if pointed then electionOriginalNumericPointedSResidualSourceCount residual else electionOriginalNumericSResidualSourceEvaluator residual
end
section

noncomputable def electionOriginalB0ScalarSourceIndex (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRMTNativeIndexComponent bound (electionBCOriginalSResidualSourceCount pointed .rbs0),
    electionRMTNativeIndexComponent bound (electionBCOriginalSResidualSourceCount pointed .rbs1),
    electionRMTNativeIndexComponent bound (electionBCOriginalSResidualSourceCount pointed .rb1)]
end
section

noncomputable def electionOriginalMCScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMset bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c))
end
section

noncomputable def electionOriginalPointedMCScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound (electionOriginalMCScalarSourceIndex bound)
    (electionRMTNativeIndexComponent bound (electionOriginalNumericPointedSResidualSourceCount .c))
end
section

noncomputable def electionOriginalPBBareSourceIndex (pointed : Bool) (bound : Nat) : ElectionRationalCycleTable :=
  let factor := electionRationalCycleAdd bound [electionRationalCycleScale bound (electionOriginalMCScalarSourceIndex bound) 2,
    electionRationalCycleScale bound electionRationalCycleOne (-1)]
  if pointed then electionRationalCycleAdd bound [
    electionRationalCycleMul bound (electionOriginalB0ScalarSourceIndex true bound) factor,
    electionRationalCycleScale bound (electionRationalCycleMul bound (electionOriginalB0ScalarSourceIndex false bound)
      (electionOriginalPointedMCScalarSourceIndex bound)) 2]
  else electionRationalCycleMul bound (electionOriginalB0ScalarSourceIndex false bound) factor
end
section

noncomputable def electionOriginalTruePCScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRationalCycleScale bound (electionOriginalMCScalarSourceIndex bound) 2,
    electionRationalCycleScale bound electionRationalCycleOne (-2),
    electionRationalCycleScale bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) (-1)]
end
section

noncomputable def electionOriginalTruePDScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRationalCycleScale bound (electionOriginalMDScalarSourceIndex bound) 2,
    electionRationalCycleScale bound electionRationalCycleOne (-2),
    electionRationalCycleScale bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)) (-1)]
end
section

noncomputable def electionOriginalTruePEScalarSourceIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleAdd bound [
    electionRationalCycleScale bound (electionRationalCycleMul bound (electionOriginalMCScalarSourceIndex bound)
      (electionOriginalMDScalarSourceIndex bound)) 4,
    electionRationalCycleScale bound (electionOriginalMCScalarSourceIndex bound) (-2),
    electionRationalCycleScale bound (electionOriginalMDScalarSourceIndex bound) (-2)]
end
section

theorem election_eleven_bare_ENTIRE_ALL_FIVE_parallel_equations_JOIN_genuine_original_BARE_PHYSICAL_BODY_ports (bound : Nat) : (electionElevenBareOriginalSnapshot bound).primitive
    .rap=electionOriginalPAScalarSourceIndex bound ∧ (electionElevenBareOriginalSnapshot bound).primitive .rbp=electionOriginalPBBareSourceIndex false bound ∧
    (electionElevenBareOriginalSnapshot bound).primitive .c=electionOriginalTruePCScalarSourceIndex bound ∧ (electionElevenBareOriginalSnapshot bound).primitive
    .d=electionOriginalTruePDScalarSourceIndex bound ∧ (electionElevenBareOriginalSnapshot bound).primitive .e=electionOriginalTruePEScalarSourceIndex bound := by sorry
end
section

theorem election_eleven_bare_ENTIRE_ALL_SIX_other_parallel_classes_ARE_EMPTY_in_same_original_operator (bound : Nat) : (electionElevenBareOriginalSnapshot bound).primitive .ras0=[]
    ∧ (electionElevenBareOriginalSnapshot bound).primitive .ras1=[] ∧ (electionElevenBareOriginalSnapshot bound).primitive .ra1=[] ∧ (electionElevenBareOriginalSnapshot
    bound).primitive .rbs0=[] ∧ (electionElevenBareOriginalSnapshot bound).primitive .rbs1=[] ∧ (electionElevenBareOriginalSnapshot bound).primitive .rb1=[] := by sorry
end
section

def electionElevenBareSnapshot (bound : Nat) (series : ElectionOriginalElevenResidual→ElectionRationalCycleTable) :
    ElectionAVNetworkSnapshotResult ElectionRationalCycleTable :=
  electionAVNetworkSnapshotDerived (electionRMTRingBodySourceTableOps bound) electionRationalCycleX
    (electionRationalCycleMset bound (series .c)) (electionRationalCycleMset bound (series .d)) series
end
section

theorem election_eleven_recursion_ENTIRE_original_BARE_equations_HAVE_UNIQUE_complete_cycle_index_solution (bound : Nat) (positive : 0<bound) (candidate :
    ElectionOriginalElevenResidual→ElectionRationalCycleTable) (fixed : ∀ q,ElectionAVNetworkWordSame (candidate q) ((electionElevenBareSnapshot bound candidate).next q)) : ∀
    q,ElectionAVNetworkWordSame (candidate q) (electionElevenBareOriginalSeries bound q) := by sorry
end
section

def electionRMTLiteralFirstInputZero (table : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  table.filter (fun entry => decide (1∉entry.fst))
end
section

noncomputable def electionRMTNativeDerangementIndex (bound : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleCompose bound (electionRMTLiteralFirstInputZero (electionRMTNativeBlockIndexProducer bound))
    (electionBlockTreeActualRootedArticulationSource bound)
end
section

theorem election_derangement_full_ENTIRE_one_PASS_B_ZERO_X_TWO_EQUALS_original_constructed_CYCLE_INDEX_at_pONE_ZERO (bound : Nat) : ElectionAVNetworkWordSame
    (electionRMTNativeDerangementIndex bound) (electionRMTLiteralFirstInputZero (electionVallFullStateCycleIndexProducer bound)) := by sorry
end
section

def electionRMTNativeArticulationAdamsInput (bound period : Nat) : ElectionRationalCycleTable :=
  electionRationalCycleMul bound (if period≤bound then [([period],1)] else [])
    (electionRationalCycleAdams bound (electionRationalCycleAllValidRootedResult (bound-1)) period)
end
section

theorem election_rmt_sparse_ENTIRE_actual_ARTICULATION_ADAMS_IS_literal_p_d_psi_d_R (bound period : Nat) (positive : 0<period) (observe : List Nat→Rat) :
    electionRationalCycleObservation (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) period) observe= electionRationalCycleObservation
    (electionRMTNativeArticulationAdamsInput bound period) observe := by sorry
end
section

theorem election_derangement_full_ENTIRE_one_PASS_ALL_original_profiles_FULL_centralizer_at_EVERY_containing_order (bound : Nat) (profile : NumericCycleProfile) (positive :
    0<numericCycleProfileWeight profile) (within : numericCycleProfileWeight profile≤bound) (absent : profile.multiplicity 1=0) : electionRationalCycleGet
    (electionRMTNativeDerangementIndex bound) (unrestrictedCycleProfileWord profile)= mkRat (electionNumericAllValidStrongCount profile:Int) (numericCycleCentralizerFactor profile)
    := by sorry
end
section
variable {L R : Type}
theorem publication_final_value_electionMSOGlueSetFilter (series : Bool) (mobile sets rank : Nat) (slot : Fin sets)
    (left right : ElectionMSOFiniteType 2 mobile sets rank) : electionMSOGlueSetFilter series mobile sets rank slot left right = (
  let leftAtoms := electionMSOTypeAtoms 2 mobile sets rank left
  let rightAtoms := electionMSOTypeAtoms 2 mobile sets rank right
  if series=true then decide
    (leftAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true)
  else decide ((leftAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 0) slot=true) ∧
    (leftAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true ↔ rightAtoms.2.2 (electionMSOPoleIndex mobile 2 1) slot=true))
) := by sorry
end
section
variable {L R : Type}
theorem publication_final_value_electionMSOGlueRoleLeft (series : Bool) (role : Fin 5) : electionMSOGlueRoleLeft series role = (
  if role.val=3 then none else
    if series=true then some (if role.val=0 then 0 else 1) else some (if role.val=1 then 1 else 0)
) := by sorry
end
section
variable {L R : Type}
theorem publication_final_value_electionMSOGlueRoleRight (series : Bool) (role : Fin 5) : electionMSOGlueRoleRight series role = (
  if role.val=4 then none else
    if series=true then some (if role.val=2 then 1 else 0) else some (if role.val=1 then 1 else 0)
) := by sorry
end
section
variable {C V L R : Type}
theorem publication_final_value_electionMSOExecutablePoleAtomicMap (mobile sets : Nat) (forward backward : Bool)
    (code : ElectionMSOAtomicBits 2 mobile sets) : electionMSOExecutablePoleAtomicMap mobile sets forward backward code = (
  (code.1,(fun first second => decide (code.2.1 first second=true ∨
    (forward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 0)=true ∧ code.1 second (electionMSOPoleIndex mobile 2 1)=true) ∨
    (backward=true ∧ code.1 first (electionMSOPoleIndex mobile 2 1)=true ∧ code.1 second (electionMSOPoleIndex mobile 2 0)=true))),code.2.2)
) := by sorry
end
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rap : electionOriginalElevenResidualLiteralKey .rap = ((2,0,some ("P",0))) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_ras0 : electionOriginalElevenResidualLiteralKey .ras0 = ((2,0,some ("S",0))) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_ras1 : electionOriginalElevenResidualLiteralKey .ras1 = ((2,0,some ("S",1))) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_ra1 : electionOriginalElevenResidualLiteralKey .ra1 = ((2,1,none)) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rbp : electionOriginalElevenResidualLiteralKey .rbp = ((4,0,some ("P",0))) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rbs0 : electionOriginalElevenResidualLiteralKey .rbs0 = ((4,0,some ("S",0))) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rbs1 : electionOriginalElevenResidualLiteralKey .rbs1 = ((4,0,some ("S",1))) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_rb1 : electionOriginalElevenResidualLiteralKey .rb1 = ((4,1,none)) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_c : electionOriginalElevenResidualLiteralKey .c = ((10,0,none)) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_d : electionOriginalElevenResidualLiteralKey .d = ((12,0,none)) := by sorry
theorem publication_final_value_electionOriginalElevenResidualLiteralKey_e : electionOriginalElevenResidualLiteralKey .e = ((14,0,none)) := by sorry
section
variable {V W A : Type}
theorem publication_final_case_ElectionMSOFiniteType_zero (poles mobile sets : Nat) : ElectionMSOFiniteType poles mobile sets 0 = ( ElectionMSOAtomicBits poles mobile sets ) := by
    sorry
end
section
variable {V W A : Type}
theorem publication_final_case_ElectionMSOFiniteType_succ (poles mobile sets : Nat) (rank : Nat) : ElectionMSOFiniteType poles mobile sets (rank+1) = ( ElectionMSOAtomicBits poles
    mobile sets × ((Fin mobile → ElectionMSOFiniteType poles mobile sets rank → Bool) × (Fin sets → ElectionMSOFiniteType poles mobile sets rank → Bool)) ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOEffectiveType_zero (poles mobile sets : Nat) : electionMSOEffectiveType poles mobile sets 0 = ( electionMSOEffectiveAtoms poles mobile
    sets ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOEffectiveType_succ (poles mobile sets : Nat) (rank : Nat) : electionMSOEffectiveType poles mobile sets (rank+1) = (
  let lower := electionMSOEffectiveType poles mobile sets rank
  let row := electionMSOEffectiveFunction lower electionMSOEffectiveBool false
  let vertices := electionMSOEffectiveFunction (electionMSOEffectiveFin mobile) row (fun _ => false)
  let regions := electionMSOEffectiveFunction (electionMSOEffectiveFin sets) row (fun _ => false)
  electionMSOEffectiveProduct (electionMSOEffectiveAtoms poles mobile sets) (electionMSOEffectiveProduct vertices regions)
) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteTypeListing_zero (poles mobile sets : Nat) : electionMSOFiniteTypeListing poles mobile sets 0 = ( electionMSOAtomicBitsListing poles
    mobile sets ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteTypeListing_succ (poles mobile sets : Nat) (rank : Nat) : electionMSOFiniteTypeListing poles mobile sets (rank+1) = ( productListing
    (electionMSOAtomicBitsListing poles mobile sets) (productListing (generalPiListing (finListing mobile) (fun _ => electionMSOBoolFunctionListing (electionMSOFiniteTypeListing
    poles mobile sets rank))) (generalPiListing (finListing sets) (fun _ => electionMSOBoolFunctionListing (electionMSOFiniteTypeListing poles mobile sets rank)))) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionFiniteClosureStage_zero [DecidableEq A] (seeds : List A) (successors : List A → List A) : electionFiniteClosureStage seeds successors 0 = (
    electionFiniteClosureUnique seeds ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionFiniteClosureStage_succ [DecidableEq A] (seeds : List A) (successors : List A → List A) (stage : Nat) : electionFiniteClosureStage seeds successors (stage+1) = (
  let previous := electionFiniteClosureStage seeds successors stage
  electionFiniteClosureUnique (previous ++ seeds ++ successors previous)
) := by sorry
end
section
variable {U : Type}
variable {U W Z : Type}
theorem publication_final_case_electionSPOrbitPoleParity_zero (exchange : Bool) : electionSPOrbitPoleParity exchange 0 = ( false ) := by sorry
end
section
variable {U : Type}
variable {U W Z : Type}
theorem publication_final_case_electionSPOrbitPoleParity_succ (exchange : Bool) (n : Nat) : electionSPOrbitPoleParity exchange (n+1) = ( Bool.xor (electionSPOrbitPoleParity
    exchange n) exchange ) := by sorry
end
section

theorem publication_final_case_electionVallFullStateRootedIteration_zero (bound : Nat) : electionVallFullStateRootedIteration bound 0 = ( [] ) := by sorry
end
section

theorem publication_final_case_electionVallFullStateRootedIteration_succ (bound : Nat) (steps : Nat) : electionVallFullStateRootedIteration bound (steps+1) = (
    electionVallFullStateRootedStep bound (electionVallFullStateRootedIteration bound steps) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_unit : ElectionSPNetworkInterior .unit = ( Fin 0 ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_edge (state : Fin 3) : ElectionSPNetworkInterior (.edge state) = ( Fin 0 ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_parallel (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.parallel first second) = ( Sum
    (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_series (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.series first second) = ( Sum (Fin 1) (Sum
    (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.add forward backward body)
    = ( ElectionSPNetworkInterior body ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_ElectionSPNetworkInterior_exchange (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.exchange body) = ( ElectionSPNetworkInterior
    body ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_unit : electionSPExecutableNetworkState .unit = ( electionSPExecutableSeedState none ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_edge (state : Fin 3) : electionSPExecutableNetworkState (.edge state) = ( electionSPExecutableSeedState (some state)
    ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_parallel (first second : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.parallel first second) =
    ( electionOriginalExecutableGlueState false (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_series (first second : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.series first second) = (
    electionOriginalExecutableGlueState true (electionSPExecutableNetworkState first) (electionSPExecutableNetworkState second) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.add forward
    backward body) = ( electionOriginalExecutablePoleClosureMap forward backward (electionSPExecutableNetworkState body) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPExecutableNetworkState_exchange (body : ElectionSPNetworkExpression) : electionSPExecutableNetworkState (.exchange body) = (
    electionOriginalExecutablePoleSwap (electionSPExecutableNetworkState body) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_unit : electionSPNetworkGraph .unit = ( fun first second => electionSPSeedBoolRelation none first second=true ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_edge (state : Fin 3) : electionSPNetworkGraph (.edge state) = ( fun first second => electionSPSeedBoolRelation (some state)
    first second=true ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_parallel (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.parallel first second) = (
    electionMSOParallelUnion 2 (electionSPNetworkGraph first) (electionSPNetworkGraph second) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_series (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.series first second) = ( transportedRelation
    (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) (electionMSOSeriesUnion (electionSPNetworkGraph first)
    (electionSPNetworkGraph second)) ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.add forward backward body) = (
    electionOriginalPoleClosure (electionSPNetworkGraph body) (Sum.inl 0) (Sum.inl 1) forward backward ) := by sorry
end
section
variable {A B L R : Type}
theorem publication_final_case_electionSPNetworkGraph_exchange (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.exchange body) = ( transportedRelation
    (electionSPPoleSwapLabels (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body) ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_truth (poles mobile sets : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) :
    electionMSOExecutableFiniteEval poles mobile sets (.truth) (rank) code = ( true ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_eq (poles mobile sets : Nat) (first : Nat) (second : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile
    sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.eq first second) (rank) code = ( if fits : first<mobile+poles ∧ second<mobile+poles then
    (electionMSOTypeAtoms poles mobile sets rank code).1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_edge (poles mobile sets : Nat) (first : Nat) (second : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile
    sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.edge first second) (rank) code = ( if fits : first<mobile+poles ∧ second<mobile+poles then
    (electionMSOTypeAtoms poles mobile sets rank code).2.1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_member (poles mobile sets : Nat) (vertex : Nat) (region : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles
    mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.member vertex region) (rank) code = ( if fits : vertex<mobile+poles ∧ region<sets then
    (electionMSOTypeAtoms poles mobile sets rank code).2.2 ⟨vertex,fits.1⟩ ⟨region,fits.2⟩ else false ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_neg (poles mobile sets : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile
    sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.neg body) (rank) code = ( decide (electionMSOExecutableFiniteEval poles mobile sets body rank code≠true) ) :=
    by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_conj (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.conj first second) (rank) code = ( decide (electionMSOExecutableFiniteEval
    poles mobile sets first rank code=true ∧ electionMSOExecutableFiniteEval poles mobile sets second rank code=true) ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_disj (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.disj first second) (rank) code = ( decide (electionMSOExecutableFiniteEval
    poles mobile sets first rank code=true ∨ electionMSOExecutableFiniteEval poles mobile sets second rank code=true) ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_impl (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOExecutableFiniteEval poles mobile sets (.impl first second) (rank) code = ( decide (electionMSOExecutableFiniteEval
    poles mobile sets first rank code=true → electionMSOExecutableFiniteEval poles mobile sets second rank code=true) ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_allV_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles
    mobile sets (0)) : electionMSOExecutableFiniteEval poles mobile sets (.allV slot body) (0) code = ( false ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_someV_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles
    mobile sets (0)) : electionMSOExecutableFiniteEval poles mobile sets (.someV slot body) (0) code = ( false ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_allS_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles
    mobile sets (0)) : electionMSOExecutableFiniteEval poles mobile sets (.allS slot body) (0) code = ( false ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_allV_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOExecutableFiniteEval poles mobile sets (.allV slot body) (rank+1) code = ( if fits : slot<mobile then
    (electionMSOEffectiveType poles mobile sets rank).listing.elements.all (fun child => if code.2.1 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets
    body rank child else true) else false ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_someV_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOExecutableFiniteEval poles mobile sets (.someV slot body) (rank+1) code = ( if fits : slot<mobile then
    (electionMSOEffectiveType poles mobile sets rank).listing.elements.any (fun child => if code.2.1 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets
    body rank child else false) else false ) := by sorry
end
section
variable {A B V : Type}
theorem publication_final_case_electionMSOExecutableFiniteEval_allS_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOExecutableFiniteEval poles mobile sets (.allS slot body) (rank+1) code = ( if fits : slot<sets then
    (electionMSOEffectiveType poles mobile sets rank).listing.elements.all (fun child => if code.2.2 ⟨slot,fits⟩ child=true then electionMSOExecutableFiniteEval poles mobile sets
    body rank child else true) else false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_truth (poles mobile sets : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval
    poles mobile sets (.truth) (rank) code = ( true ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_eq (poles mobile sets : Nat) (first : Nat) (second : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank))
    : electionMSOFiniteEval poles mobile sets (.eq first second) (rank) code = ( if fits : first<mobile+poles ∧ second<mobile+poles then (electionMSOTypeAtoms poles mobile sets
    rank code).1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_edge (poles mobile sets : Nat) (first : Nat) (second : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets
    (rank)) : electionMSOFiniteEval poles mobile sets (.edge first second) (rank) code = ( if fits : first<mobile+poles ∧ second<mobile+poles then (electionMSOTypeAtoms poles
    mobile sets rank code).2.1 ⟨first,fits.1⟩ ⟨second,fits.2⟩ else false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_member (poles mobile sets : Nat) (vertex : Nat) (region : Nat) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets
    (rank)) : electionMSOFiniteEval poles mobile sets (.member vertex region) (rank) code = ( if fits : vertex<mobile+poles ∧ region<sets then (electionMSOTypeAtoms poles mobile
    sets rank code).2.2 ⟨vertex,fits.1⟩ ⟨region,fits.2⟩ else false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_neg (poles mobile sets : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles mobile sets (rank))
    : electionMSOFiniteEval poles mobile sets (.neg body) (rank) code = ( decide (electionMSOFiniteEval poles mobile sets body rank code≠true) ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_conj (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.conj first second) (rank) code = ( decide (electionMSOFiniteEval poles mobile sets
    first rank code=true ∧ electionMSOFiniteEval poles mobile sets second rank code=true) ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_disj (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.disj first second) (rank) code = ( decide (electionMSOFiniteEval poles mobile sets
    first rank code=true ∨ electionMSOFiniteEval poles mobile sets second rank code=true) ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_impl (poles mobile sets : Nat) (first : ElectionMSOFormula) (second : ElectionMSOFormula) (rank : Nat) (code :
    ElectionMSOFiniteType poles mobile sets (rank)) : electionMSOFiniteEval poles mobile sets (.impl first second) (rank) code = ( decide (electionMSOFiniteEval poles mobile sets
    first rank code=true → electionMSOFiniteEval poles mobile sets second rank code=true) ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_allV_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets
    (0)) : electionMSOFiniteEval poles mobile sets (.allV slot body) (0) code = ( false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_someV_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets
    (0)) : electionMSOFiniteEval poles mobile sets (.someV slot body) (0) code = ( false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_allS_zero (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (code : ElectionMSOFiniteType poles mobile sets
    (0)) : electionMSOFiniteEval poles mobile sets (.allS slot body) (0) code = ( false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_allV_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles
    mobile sets (rank+1)) : electionMSOFiniteEval poles mobile sets (.allV slot body) (rank+1) code = ( if fits : slot<mobile then (electionMSOFiniteTypeListing poles mobile sets
    rank).elements.all (fun child => if code.2.1 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else true) else false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_someV_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles
    mobile sets (rank+1)) : electionMSOFiniteEval poles mobile sets (.someV slot body) (rank+1) code = ( if fits : slot<mobile then (electionMSOFiniteTypeListing poles mobile sets
    rank).elements.any (fun child => if code.2.1 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else false) else false ) := by sorry
end
section
variable {V W A : Type}
theorem publication_final_case_electionMSOFiniteEval_allS_succ (poles mobile sets : Nat) (slot : Nat) (body : ElectionMSOFormula) (rank : Nat) (code : ElectionMSOFiniteType poles
    mobile sets (rank+1)) : electionMSOFiniteEval poles mobile sets (.allS slot body) (rank+1) code = ( if fits : slot<sets then (electionMSOFiniteTypeListing poles mobile sets
    rank).elements.all (fun child => if code.2.2 ⟨slot,fits⟩ child=true then electionMSOFiniteEval poles mobile sets body rank child else true) else false ) := by sorry
end
section
variable {C V L R : Type}
theorem publication_final_case_electionMSOExecutableContextMap_zero (poles mobile sets : Nat) (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles
    mobile sets) (next : C → Fin mobile → C) (context : C) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOExecutableContextMap poles mobile sets atomic next (0)
    context code = ( atomic context code ) := by sorry
end
section
variable {C V L R : Type}
theorem publication_final_case_electionMSOExecutableContextMap_succ (poles mobile sets : Nat) (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles
    mobile sets) (next : C → Fin mobile → C) (rank : Nat) (context : C) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOExecutableContextMap poles mobile
    sets atomic next (rank+1) context code = ( (atomic context code.1, (fun slot target => electionMSOExecutableRowImage poles mobile sets rank (code.2.1 slot)
    (electionMSOExecutableContextMap poles mobile sets atomic next rank (next context slot)) target), fun slot target => electionMSOExecutableRowImage poles mobile sets rank
    (code.2.2 slot) (electionMSOExecutableContextMap poles mobile sets atomic next rank context) target) ) := by sorry
end
section
variable {V C : Type}
theorem publication_final_case_electionMSOTypeContextMap_zero (poles mobile sets : Nat) (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles mobile
    sets) (next : C → Fin mobile → C) (context : C) (code : ElectionMSOFiniteType poles mobile sets (0)) : electionMSOTypeContextMap poles mobile sets atomic next (0) context code
    = ( atomic context code ) := by sorry
end
section
variable {V C : Type}
theorem publication_final_case_electionMSOTypeContextMap_succ (poles mobile sets : Nat) (atomic : C → ElectionMSOAtomicBits poles mobile sets → ElectionMSOAtomicBits poles mobile
    sets) (next : C → Fin mobile → C) (rank : Nat) (context : C) (code : ElectionMSOFiniteType poles mobile sets (rank+1)) : electionMSOTypeContextMap poles mobile sets atomic next
    (rank+1) context code = ( (atomic context code.1, (fun slot target => electionMSOTypeRowImage poles mobile sets rank (code.2.1 slot) (electionMSOTypeContextMap poles mobile
    sets atomic next rank (next context slot)) target), fun slot target => electionMSOTypeRowImage poles mobile sets rank (code.2.2 slot) (electionMSOTypeContextMap poles mobile
    sets atomic next rank context) target) ) := by sorry
end
section
variable {U : Type}
variable {I J U : Type}
theorem publication_final_case_electionSPFiniteParallelFold_nil (state : I→ElectionSPFiniteNetworkState) : electionSPFiniteParallelFold state []=electionSPFiniteUnit := by sorry
theorem publication_final_case_electionSPFiniteParallelFold_cons (state : I→ElectionSPFiniteNetworkState) (head : I) (tail : List I) : electionSPFiniteParallelFold state
    (head::tail)=electionSPFiniteParallel (state head) (electionSPFiniteParallelFold state tail) := by sorry
end
theorem publication_final_case_electionMSOGlueClassTest_some (mobile sets rank : Nat) (slot : Fin mobile) (bound : slot.val < mobile+2) (pole : Fin 2) (code : ElectionMSOFiniteType
    2 mobile sets rank) : electionMSOGlueClassTest mobile sets rank slot (some pole) code = (electionMSOTypeAtoms 2 mobile sets rank code).1 ⟨slot.val,bound⟩ (electionMSOPoleIndex
    mobile 2 pole) := by sorry
theorem publication_final_case_electionMSOGlueClassTest_none (mobile sets rank : Nat) (slot : Fin mobile) (bound : slot.val < mobile+2) (code : ElectionMSOFiniteType 2 mobile sets
    rank) : electionMSOGlueClassTest mobile sets rank slot none code = decide ((electionMSOTypeAtoms 2 mobile sets rank code).1 ⟨slot.val,bound⟩ (electionMSOPoleIndex mobile 2
    0)≠true ∧ (electionMSOTypeAtoms 2 mobile sets rank code).1 ⟨slot.val,bound⟩ (electionMSOPoleIndex mobile 2 1)≠true) := by sorry
theorem publication_final_case_electionMSOSeriesLeftEmbedding_pole {L R : Type} (pole : Fin 2) : electionMSOSeriesLeftEmbedding (L:=L) (R:=R) (Sum.inl pole) = (if pole.val=0 then
    Sum.inl 0 else Sum.inl 1) := by sorry
theorem publication_final_case_electionMSOSeriesLeftEmbedding_vertex {L R : Type} (vertex : L) : electionMSOSeriesLeftEmbedding (L:=L) (R:=R) (Sum.inr vertex) = Sum.inr (Sum.inl
    vertex) := by sorry
theorem publication_final_case_electionMSOSeriesRightEmbedding_pole {L R : Type} (pole : Fin 2) : electionMSOSeriesRightEmbedding (L:=L) (R:=R) (Sum.inl pole) = (if pole.val=0 then
    Sum.inl 1 else Sum.inl 2) := by sorry
theorem publication_final_case_electionMSOSeriesRightEmbedding_vertex {L R : Type} (vertex : R) : electionMSOSeriesRightEmbedding (L:=L) (R:=R) (Sum.inr vertex) = Sum.inr (Sum.inr
    vertex) := by sorry
end PublicationFinalAllValid

/-! Principal Elections claims with all mathematical inputs exposed. -/
section PublicationFinalElections
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {V : Type u}
def LabelIso.restrict (permutation : LabelIso V V) (S : V → Prop)
    (invariant : ∀ v, S v ↔ S (permutation.forward v)) : LabelIso {v // S v} {v // S v} where
  forward := fun v => ⟨permutation.forward v.val, (invariant v.val).mp v.property⟩
  backward := fun v => ⟨permutation.backward v.val, (invariant (permutation.backward v.val)).mpr (by
    simpa only [permutation.right_inverse] using v.property)⟩
  left_inverse := fun v => Subtype.ext (permutation.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (permutation.right_inverse v.val)
end
section
variable {V : Type u} {W : Type w}
def LabelIso.product (first : LabelIso V V) (second : LabelIso W W) : LabelIso (V × W) (V × W) where
  forward := fun v => (first.forward v.fst, second.forward v.snd)
  backward := fun v => (first.backward v.fst, second.backward v.snd)
  left_inverse := fun v => Prod.ext (first.left_inverse v.fst) (second.left_inverse v.snd)
  right_inverse := fun v => Prod.ext (first.right_inverse v.fst) (second.right_inverse v.snd)
end
section
variable {V : Type u}
abbrev ElectionPartitionFiber (partition : Setoid V) (C : Quotient partition) :=
  {v : V // Quotient.mk partition v = C}
end
section
variable {V : Type u}
abbrev ElectionPartitionRegions (partition : Setoid V) :=
  ∀ C : Quotient partition, StrongSimpleGraph (ElectionPartitionFiber partition C)
end
section
variable {V : Type u}
structure ElectionSCCAssembly (V : Type u) where
  partition : Setoid V
  regions : ElectionPartitionRegions partition
  cross : V → V → Prop
  cross_outside : ∀ a b, cross a b → ¬ partition.r a b
  cross_acyclic : Acyclic (BlockCross cross (Quotient.mk partition))
end
section
variable {V : Type u}
def electionPartitionLocal (partition : Setoid V) (regions : ElectionPartitionRegions partition) (a b : V) : Prop :=
  ∃ (C : Quotient partition) (x y : ElectionPartitionFiber partition C),
    x.val = a ∧ y.val = b ∧ (regions C).val x y
end
section
variable {V : Type u}
def ElectionSCCAssembly.relation (data : ElectionSCCAssembly V) (a b : V) : Prop :=
  electionPartitionLocal data.partition data.regions a b ∨ data.cross a b
end
section
variable {V : Type u}
def sccSourceLoopFamily (loops : Bool) (E : V → V → Prop) : Prop :=
  if loops then True else Loopless E
end
section
variable {V : Type u}
abbrev StrongSetAtom (V : Type u) (loops : Bool) :=
  {E : V → V → Prop // Strong E ∧ sccSourceLoopFamily loops E}
end
section
variable {V : Type u}
abbrev StrongSetAtoms (partition : Setoid V) (loops : Bool) :=
  ∀ C : Quotient partition, StrongSetAtom (PartitionBlock partition C) loops
end
section
variable {V : Type u}
structure StrongSetAssembly (V : Type u) (loops : Bool) where
  partition : Setoid V
  atoms : StrongSetAtoms partition loops
end
section
variable {V : Type u}
def StrongSetAssembly.relation {loops : Bool} (data : StrongSetAssembly V loops) (a b : V) : Prop :=
  ∃ (C : Quotient data.partition) (x y : PartitionBlock data.partition C),
    x.val = a ∧ y.val = b ∧ (data.atoms C).val x y
end
section
variable {V : Type u}
def PartitionSingleBlockOrbit {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) : Prop :=
  ∀ block : Quotient partition.val,
    SamePermutationOrbit (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor) block
end
section
variable {V : Type u}
abbrev ExactSingleBlockOrbitPartition (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  {partition : EquivariantSetPartition permutation // PartitionSingleBlockOrbit partition anchor ∧
    ExactPermutationPeriod (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor) (length + 1)}
end
section
variable {V : Type u}
abbrev ExactSingleOrbitDecoratedPartition (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  Sigma (fun partition : ExactSingleBlockOrbitPartition permutation length anchor =>
    EquivariantPartitionRegionFamily vertices partition.val)
end
section
variable {V : Type u} {W : Type w}
noncomputable def strongRootedGraphListing (listing : FiniteListing V) (h : V) :
    FiniteListing (StrongRootedGraph V h) := subtypeListing (relationListing listing.elements listing.complete) _
end
section
variable {V : Type u} {W : Type w}
noncomputable def pointedRegionListing (listing : FiniteListing V) : FiniteListing (PointedRegion V) :=
  sigmaListing listing (strongRootedGraphListing listing)
end
section
variable {V : Type u}
noncomputable def equivariantPartitionRegionFamilyListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (EquivariantPartitionRegionFamily vertices partition) :=
  equivariantSectionListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition)
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (fun block => pointedRegionListing (partitionBlockListing vertices partition.val block))
    (equivariantPartitionRegionStep vertices partition)
end
section
variable {V : Type u}
noncomputable def exactSingleBlockOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (anchor : V) : FiniteListing (ExactSingleBlockOrbitPartition permutation length anchor) :=
  subtypeListing (equivariantSetPartitionListing vertices permutation) _
end
section
variable {V : Type u}
noncomputable def exactSingleOrbitDecoratedPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    FiniteListing (ExactSingleOrbitDecoratedPartition vertices permutation length anchor) :=
  sigmaListing (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition => equivariantPartitionRegionFamilyListing vertices partition.val)
end
section
variable {V : Type u}
noncomputable def ExactSingleOrbitDecoratedNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (anchor : V) : Nat :=
  finiteCardinality ⟨exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor⟩
end
section
variable {V : Type u}
theorem equivariant_election_ordinary_orbit_ENTIRE_phase_fixed_point_W_content {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin
    (slots+1) → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) (anchor : V) (h : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward h=h) : ExactSingleOrbitDecoratedNumber vertices permutation length anchor= (length+1)^slots * (returnFixedCycleListing
    sizes).elements.length * numericFixedHeaderTable (actualPermutationNumericProfile (subtypeListing (returnCycleVertexListing sizes) (fun v => v≠h))
    (fixedRootComplementPermutation (returnCyclePermutation sizes) h fixed)) := by sorry
end
section
variable {V : Type u}
theorem equivariant_election_ordinary_orbit_ENTIRE_no_fixed_point_content_zero {slots : Nat} (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) (sizes : Fin
    (slots+1) → Nat) (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) (anchor : V) (noFixed : ∀ h :
    ReturnCycleVertex sizes,(returnCyclePermutation sizes).forward h≠h) : ExactSingleOrbitDecoratedNumber vertices permutation length anchor=0 := by sorry
end
section
variable {V : Type u}
def orbitCyclePermutation {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    LabelIso (OrbitCycleVertex length sizes) (OrbitCycleVertex length sizes) :=
  cyclicAtlasPermutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)
end
section
variable {V : Type u}
def CyclicOrbitAssignment {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  {position : OrbitCycleVertex length sizes → Fin (length + 1) //
    (∀ v, position ((orbitCyclePermutation length sizes).forward v) = position v + 1) ∧
      position (orbitCycleOrigin length sizes 0) = 0}
end
section

abbrev AssignmentRegion {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :=
  {v : OrbitCycleVertex length sizes // assignment.val v = k}
end
section

def assignmentRegionStep {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :
    LabelIso (AssignmentRegion assignment k) (AssignmentRegion assignment (k + 1)) where
  forward := fun v => ⟨(orbitCyclePermutation length sizes).forward v.val, by
    rw [assignment.property.1, v.property]⟩
  backward := fun v => ⟨(orbitCyclePermutation length sizes).backward v.val, by
    have position := assignment.property.1 ((orbitCyclePermutation length sizes).backward v.val)
    rw [LabelIso.right_inverse, v.property] at position
    grind⟩
  left_inverse := fun v => Subtype.ext ((orbitCyclePermutation length sizes).left_inverse v.val)
  right_inverse := fun v => Subtype.ext ((orbitCyclePermutation length sizes).right_inverse v.val)
end
section
variable {V : Type u} {W : Type w}
def strongSetTransportAtom (labels : LabelIso V W) {loops : Bool} (atom : StrongSetAtom V loops) :
    StrongSetAtom W loops :=
  ⟨transportedRelation labels atom.val,
    graph_iso_strong (transportedRelationIso labels atom.val) atom.property.1, by
      cases loops with
      | true => trivial
      | false => exact fun v => atom.property.2 (labels.backward v)⟩
end
section

abbrev CyclicAssignedStrongFamily {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) :=
  {atoms : (k : Fin (length + 1)) → StrongSetAtom (AssignmentRegion assignment k) loops //
    ∀ k, strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k + 1)}
end
section
variable {V : Type u} {W : Type w}
def strongAtomAllRootsValid {loops : Bool} (atom : StrongSetAtom V loops) : Prop :=
  ∀ root,T1T2Collapse atom.val root
end
section
variable {V : Type u} {W : Type w}
abbrev AllValidCyclicAssignedStrongFamily {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :=
  {family : CyclicAssignedStrongFamily assignment false // ∀ k,strongAtomAllRootsValid (family.val k)}
end
section
variable {V : Type u} {W : Type w}
def AllValidCyclicOrbitRegionData {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  Sigma (fun assignment : CyclicOrbitAssignment length sizes => AllValidCyclicAssignedStrongFamily assignment)
end
section
variable {V : Type u}
abbrev AssignmentZeroRegion {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) := {v : OrbitCycleVertex length sizes // assignment.val v = 0}
end
section
variable {V : Type u}
theorem cyclic_assignment_return_position {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (v : OrbitCycleVertex length sizes)
    : assignment.val (((orbitCyclePermutation length sizes).power (length + 1)).forward v) = assignment.val v := by sorry
end
section
variable {V : Type u}
def assignmentReturnPermutation {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (AssignmentZeroRegion assignment) (AssignmentZeroRegion assignment) :=
  ((orbitCyclePermutation length sizes).power (length + 1)).restrict (fun v => assignment.val v = 0)
    (fun v => by rw [cyclic_assignment_return_position])
end
section
variable {V : Type u}
noncomputable def orbitCycleVertexListing {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    FiniteListing (OrbitCycleVertex length sizes) :=
  sigmaListing (finListing (slots + 1)) (fun i => finListing (orbitCycleSizes length sizes i))
end
section

noncomputable def assignmentZeroRegionListing {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) : FiniteListing (AssignmentZeroRegion assignment) :=
  subtypeListing (orbitCycleVertexListing length sizes) _
end
section
variable {V : Type u}
abbrev StrongSetInvariantAtom (permutation : LabelIso V V) (loops : Bool) :=
  {atom : StrongSetAtom V loops // PermutationInvariant permutation atom.val}
end
section
variable {V : Type u}
abbrev CyclicStrongSequence (returnMap : LabelIso V V) (loops : Bool) (period : Nat) (positive : 0 < period) :=
  {atoms : Fin period → StrongSetAtom V loops //
    (∀ k, k.val + 1 < period → atoms ((cyclicPermutation period positive).forward k) = atoms k) ∧
    (∀ k, k.val + 1 = period → atoms ((cyclicPermutation period positive).forward k) = strongSetTransportAtom returnMap (atoms k))}
end
section

def finiteResidue (size : Nat) (positive : 0 < size) (n : Nat) : Fin size :=
  ⟨n % size, Nat.mod_lt _ positive⟩
end
section
variable {V : Type u}
theorem equivariant_position_power (permutation : LabelIso V V) (length : Nat) (position : V → Fin (length + 1)) (next : ∀ v, position (permutation.forward v) = position v + 1) (n
    : Nat) (v : V) : position ((permutation.power n).forward v) = position v + finiteResidue (length + 1) (Nat.zero_lt_succ length) n := by sorry
end
section

theorem finite_residue_of_fin {length : Nat} (k : Fin (length + 1)) : finiteResidue (length + 1) (Nat.zero_lt_succ length) k.val = k := by sorry
end
section

def assignmentRegionChart {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) :
    LabelIso (AssignmentZeroRegion assignment) (AssignmentRegion assignment k) where
  forward := fun v => ⟨((orbitCyclePermutation length sizes).power k.val).forward v.val, by
    rw [equivariant_position_power _ _ assignment.val assignment.property.1,
      v.property, finite_residue_of_fin, Fin.zero_add]⟩
  backward := fun v => ⟨((orbitCyclePermutation length sizes).power k.val).backward v.val, by
    have position := equivariant_position_power (orbitCyclePermutation length sizes) length assignment.val
      assignment.property.1 k.val (((orbitCyclePermutation length sizes).power k.val).backward v.val)
    rw [LabelIso.right_inverse, v.property, finite_residue_of_fin] at position
    grind⟩
  left_inverse := fun v => Subtype.ext (((orbitCyclePermutation length sizes).power k.val).left_inverse v.val)
  right_inverse := fun v => Subtype.ext (((orbitCyclePermutation length sizes).power k.val).right_inverse v.val)
end
section

theorem assignment_region_chart_next {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) (beforeLast :
    k.val < length) : (assignmentRegionChart assignment k).trans (assignmentRegionStep assignment k) = assignmentRegionChart assignment (k + 1) := by sorry
end
section

theorem assignment_region_chart_wrap {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (k : Fin (length + 1)) (last : k.val =
    length) : (assignmentRegionChart assignment k).trans (assignmentRegionStep assignment k) = (assignmentReturnPermutation assignment).trans (assignmentRegionChart assignment (k +
    1)) := by sorry
end
section
variable {V : Type u} {W : Type w} {Z : Type z}
theorem strong_set_transport_comp (first : LabelIso V W) (second : LabelIso W Z) {loops : Bool} (atom : StrongSetAtom V loops) : strongSetTransportAtom second
    (strongSetTransportAtom first atom) = strongSetTransportAtom (first.trans second) atom := by sorry
end
section

def cyclicAssignedStrongFromSequence {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool)
    (sequence : CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length)) :
    CyclicAssignedStrongFamily assignment loops := by
  refine ⟨fun k => strongSetTransportAtom (assignmentRegionChart assignment k) (sequence.val k), ?_⟩
  intro k
  rw [strong_set_transport_comp]
  by_cases beforeLast : k.val < length
  · rw [assignment_region_chart_next assignment k beforeLast]
    exact congrArg _ (sequence.property.1 k (by omega)).symm
  · have last : k.val = length := by have bound := k.isLt; omega
    rw [assignment_region_chart_wrap assignment k last, ← strong_set_transport_comp]
    exact congrArg _ (sequence.property.2 k (by omega)).symm
end
section
variable {V : Type u} {W : Type w} {Z : Type z}
theorem strong_set_transport_injective (labels : LabelIso V W) {loops : Bool} {first second : StrongSetAtom V loops} (same : strongSetTransportAtom labels first =
    strongSetTransportAtom labels second) : first = second := by sorry
end
section
variable {V : Type u} {W : Type w} {Z : Type z}
theorem strong_set_transport_roundtrip (labels : LabelIso V W) {loops : Bool} (atom : StrongSetAtom V loops) : strongSetTransportAtom labels.symm (strongSetTransportAtom labels
    atom) = atom := by sorry
end
section

def cyclicAssignedStrongToSequence {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) (family : CyclicAssignedStrongFamily assignment loops) :
    CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length) := by
  let sequence := fun k => strongSetTransportAtom (assignmentRegionChart assignment k).symm (family.val k)
  have back k : strongSetTransportAtom (assignmentRegionChart assignment k) (sequence k) = family.val k :=
    strong_set_transport_roundtrip (assignmentRegionChart assignment k).symm (family.val k)
  refine ⟨sequence, ?_, ?_⟩
  · intro k beforeLast
    apply strong_set_transport_injective (assignmentRegionChart assignment (k + 1))
    calc
      _ = family.val (k + 1) := back (k + 1)
      _ = strongSetTransportAtom (assignmentRegionStep assignment k) (family.val k) := (family.property k).symm
      _ = strongSetTransportAtom (assignmentRegionStep assignment k)
          (strongSetTransportAtom (assignmentRegionChart assignment k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [strong_set_transport_comp, assignment_region_chart_next assignment k (by omega)]
  · intro k last
    apply strong_set_transport_injective (assignmentRegionChart assignment (k + 1))
    calc
      _ = family.val (k + 1) := back (k + 1)
      _ = strongSetTransportAtom (assignmentRegionStep assignment k) (family.val k) := (family.property k).symm
      _ = strongSetTransportAtom (assignmentRegionStep assignment k)
          (strongSetTransportAtom (assignmentRegionChart assignment k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [strong_set_transport_comp, assignment_region_chart_wrap assignment k (by omega),
        ← strong_set_transport_comp]
end
section

theorem cyclic_assigned_strong_family_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) (family :
    CyclicAssignedStrongFamily assignment loops) : cyclicAssignedStrongFromSequence assignment loops (cyclicAssignedStrongToSequence assignment loops family) = family := by sorry
end
section

theorem cyclic_assigned_strong_sequence_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) (sequence :
    CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length)) : cyclicAssignedStrongToSequence assignment loops
    (cyclicAssignedStrongFromSequence assignment loops sequence) = sequence := by sorry
end
section

def cyclicAssignedStrongSequenceLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) :
    LabelIso (CyclicAssignedStrongFamily assignment loops)
      (CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length)) where
  forward := cyclicAssignedStrongToSequence assignment loops
  backward := cyclicAssignedStrongFromSequence assignment loops
  left_inverse := cyclic_assigned_strong_family_roundtrip assignment loops
  right_inverse := cyclic_assigned_strong_sequence_roundtrip assignment loops
end
section
variable {V : Type u}
abbrev StrongSetReturnFixed (returnMap : LabelIso V V) (loops : Bool) :=
  {atom : StrongSetAtom V loops // strongSetTransportAtom returnMap atom = atom}
end
section
variable {V : Type u}
theorem cyclic_strong_sequence_constant (returnMap : LabelIso V V) (loops : Bool) (period : Nat) (positive : 0 < period) (sequence : CyclicStrongSequence returnMap loops period
    positive) (k : Fin period) : sequence.val k = sequence.val ⟨0, positive⟩ := by sorry
end
section
variable {V : Type u}
theorem cyclic_strong_sequence_return_fixed (returnMap : LabelIso V V) (loops : Bool) (period : Nat) (positive : 0 < period) (sequence : CyclicStrongSequence returnMap loops period
    positive) : strongSetTransportAtom returnMap (sequence.val ⟨0, positive⟩) = sequence.val ⟨0, positive⟩ := by sorry
end
section
variable {V : Type u}
def cyclicStrongSequenceLabels (returnMap : LabelIso V V) (loops : Bool) (period : Nat) (positive : 0 < period) :
    LabelIso (CyclicStrongSequence returnMap loops period positive) (StrongSetReturnFixed returnMap loops) where
  forward sequence := ⟨sequence.val ⟨0, positive⟩, cyclic_strong_sequence_return_fixed returnMap loops period positive sequence⟩
  backward atom := ⟨fun _ => atom.val, (fun _ _ => rfl), (fun _ _ => atom.property.symm)⟩
  left_inverse sequence := Subtype.ext (funext (fun k =>
    (cyclic_strong_sequence_constant returnMap loops period positive sequence k).symm))
  right_inverse _ := Subtype.ext rfl
end
section
variable {V : Type u}
theorem strong_set_atom_fixed_iff (permutation : LabelIso V V) {loops : Bool} (atom : StrongSetAtom V loops) : strongSetTransportAtom permutation atom = atom ↔ PermutationInvariant
    permutation atom.val := by sorry
end
section
variable {V : Type u}
def strongSetReturnInvariantLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso (StrongSetReturnFixed permutation loops) (StrongSetInvariantAtom permutation loops) where
  forward atom := ⟨atom.val, (strong_set_atom_fixed_iff permutation atom.val).mp atom.property⟩
  backward atom := ⟨atom.val, (strong_set_atom_fixed_iff permutation atom.val).mpr atom.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl
end
section

def cyclicAssignedStrongInvariantLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) :
    LabelIso (CyclicAssignedStrongFamily assignment loops)
      (StrongSetInvariantAtom (assignmentReturnPermutation assignment) loops) :=
  ((cyclicAssignedStrongSequenceLabels assignment loops).trans
    (cyclicStrongSequenceLabels (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length))).trans
      (strongSetReturnInvariantLabels (assignmentReturnPermutation assignment) loops)
end
section
variable {V : Type u}
noncomputable def listingViaLabels {W : Type w} (labels : LabelIso V W) (listing : FiniteListing W) : FiniteListing V :=
  listingFromCover (listing.elements.map labels.backward) (fun v =>
    List.mem_map.mpr ⟨labels.forward v, listing.complete _, labels.left_inverse v⟩)
end
section
variable {V : Type u}
noncomputable def strongSetInvariantAtomListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) : FiniteListing (StrongSetInvariantAtom permutation loops) :=
  rootedGraphInvariantListing vertices (fun E => Strong E ∧ sccSourceLoopFamily loops E) permutation
end
section

noncomputable def cyclicAssignedStrongFamilyListing {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) : FiniteListing (CyclicAssignedStrongFamily assignment loops) :=
  listingViaLabels (cyclicAssignedStrongInvariantLabels assignment loops)
    (strongSetInvariantAtomListing (assignmentZeroRegionListing assignment) (assignmentReturnPermutation assignment) loops)
end
section
variable {V : Type u} {W : Type w}
noncomputable def allValidCyclicAssignedStrongFamilyListing {slots length : Nat}
    {sizes : Fin (slots + 1) → Nat} (assignment : CyclicOrbitAssignment length sizes) :
    FiniteListing (AllValidCyclicAssignedStrongFamily assignment) :=
  subtypeListing (cyclicAssignedStrongFamilyListing assignment false) _
end
section
variable {A : Type u} {B : Type w}
def functionCandidates [DecidableEq A] (values : List B) (defaultValue : B) :
    List A → List (A → B)
  | [] => [fun _ => defaultValue]
  | a :: xs => (functionCandidates values defaultValue xs).flatMap
      (fun g => values.map (fun b x => if x = a then b else g x))
end
section
variable {A : Type u} {B : Type w}
theorem functionCandidates_cover [DecidableEq A] (values : List B) (defaultValue : B) (valuesComplete : ∀ b, b ∈ values) (xs : List A) (f : A → B) : ∃ g, g ∈ functionCandidates
    values defaultValue xs ∧ ∀ a, a ∈ xs → g a = f a := by sorry
end
section
variable {A : Type u} {B : Type w}
noncomputable def functionListing (domain : FiniteListing A) (codomain : FiniteListing B)
    (defaultValue : B) : FiniteListing (A → B) := by
  classical
  exact listingFromCover (functionCandidates codomain.elements defaultValue domain.elements) (by
    intro f
    obtain ⟨g, member, agrees⟩ := functionCandidates_cover codomain.elements defaultValue
      codomain.complete domain.elements f
    have same : g = f := funext (fun a => agrees a (domain.complete a))
    exact same ▸ member)
end
section
variable {V : Type u}
noncomputable def cyclicOrbitAssignmentListing {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    FiniteListing (CyclicOrbitAssignment length sizes) :=
  subtypeListing (functionListing (orbitCycleVertexListing length sizes) (finListing (length + 1)) 0) _
end
section
variable {V : Type u} {W : Type w}
noncomputable def allValidCyclicOrbitRegionDataListing {slots : Nat}
    (length : Nat) (sizes : Fin (slots + 1) → Nat) : FiniteListing (AllValidCyclicOrbitRegionData length sizes) :=
  sigmaListing (cyclicOrbitAssignmentListing length sizes) allValidCyclicAssignedStrongFamilyListing
end
section
variable {V : Type u} {W : Type w}
abbrev AllValidStrongInvariantAtom (permutation : LabelIso V V) :=
  {atom : StrongSetInvariantAtom permutation false // strongAtomAllRootsValid atom.val}
end
section
variable {V : Type u} {W : Type w}
noncomputable def allValidStrongInvariantAtomListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (AllValidStrongInvariantAtom permutation) := subtypeListing (strongSetInvariantAtomListing vertices permutation false) _
end
section
variable {V : Type u} {W : Type w}
theorem equivariant_election_marked_orbit_ENTIRE_unpointed_phase_all_valid_content {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) : finiteCardinality
    ⟨allValidCyclicOrbitRegionDataListing length sizes⟩= (length+1)^slots * finiteCardinality ⟨allValidStrongInvariantAtomListing (returnCycleVertexListing sizes)
    (returnCyclePermutation sizes)⟩ := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem equivariant_election_marked_orbit_ENTIRE_phase_original_Vall_content {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) : finiteCardinality
    ⟨allValidCyclicOrbitRegionDataListing length sizes⟩= (length+1)^slots * actualAllValidStrongFixedNumber (returnCycleVertexListing sizes) (returnCyclePermutation sizes) := by
    sorry
end
section
variable {V : Type u}
def ElectionSCCAssemblyFixed (permutation : LabelIso V V) (data : ElectionSCCAssembly V) : Prop :=
  (∀ a b,data.partition.r a b ↔ data.partition.r (permutation.forward a) (permutation.forward b)) ∧
  (∀ a b,electionPartitionLocal data.partition data.regions a b ↔
    electionPartitionLocal data.partition data.regions (permutation.forward a) (permutation.forward b)) ∧
  (∀ a b,data.cross a b ↔ data.cross (permutation.forward a) (permutation.forward b))
end
section
variable {V : Type u}
def electionRelationFixed (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b,E a b ↔ E (permutation.forward a) (permutation.forward b)
end
section
variable {V : Type u}
theorem election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff (permutation : LabelIso V V) (data : ElectionSCCAssembly V) : electionRelationFixed permutation
    data.relation ↔ ElectionSCCAssemblyFixed permutation data := by sorry
end
section
variable {V : Type u} {W : Type w}
def ElectionGraph (mode : ElectionMode) (V : Type u) :=
  {E : V → V → Prop // Loopless E ∧ ElectionModeValid mode E}
end
section
variable {V : Type u}
abbrev FixedElectionGraph (mode : ElectionMode) (permutation : LabelIso V V) :=
  {graph : ElectionGraph mode V // electionRelationFixed permutation graph.val}
end
section
variable {V : Type u} {W : Type w}
noncomputable def electionGraphListing (vertices : FiniteListing V) (mode : ElectionMode) :
    FiniteListing (ElectionGraph mode V) := subtypeListing (relationListing vertices.elements vertices.complete) _
end
section
variable {V : Type u}
noncomputable def fixedElectionGraphListing (vertices : FiniteListing V) (mode : ElectionMode)
    (permutation : LabelIso V V) : FiniteListing (FixedElectionGraph mode permutation) :=
  subtypeListing (electionGraphListing vertices mode) _
end
section
variable {V : Type u} {W : Type w}
def ElectionAssemblyEntryAt (data : ElectionSCCAssembly V) (C : Quotient data.partition)
    (h : ElectionPartitionFiber data.partition C) : Prop :=
  ∀ a b, data.cross a b → Quotient.mk data.partition b = C → b = h.val
end
section
variable {V : Type u}
abbrev ElectionAcceptedHeader (data : ElectionSCCAssembly V) (C : Quotient data.partition) :=
  {h : ValidHeader (data.regions C).val // ElectionAssemblyEntryAt data C h.val}
end
section
variable {V : Type u}
def fixedElectionSCCPartition (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) : EquivariantSetPartition permutation :=
  ⟨data.partition,((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data).mp fixed).1⟩
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
abbrev FixedElectionSCCOrbitAcceptedHeader (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :=
  {h : ElectionAcceptedHeader data (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit) //
    (strongSetOrbitReturn vertices (fixedElectionSCCPartition permutation data fixed) orbit).forward h.val.val=h.val.val}
end
section
variable {V : Type u}
noncomputable def validHeaderListing (listing : FiniteListing V) (E : V → V → Prop) :
    FiniteListing (ValidHeader E) := subtypeListing listing _
end
section
variable {V : Type u}
noncomputable def electionAcceptedHeaderListing (vertices : FiniteListing V) (data : ElectionSCCAssembly V)
    (C : Quotient data.partition) : FiniteListing (ElectionAcceptedHeader data C) :=
  subtypeListing (validHeaderListing (subtypeListing vertices (fun v => Quotient.mk data.partition v = C))
    (data.regions C).val) _
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionSCCOrbitAcceptedHeaderListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    FiniteListing (FixedElectionSCCOrbitAcceptedHeader vertices permutation data fixed orbit) :=
  subtypeListing (electionAcceptedHeaderListing vertices data
    (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)) _
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionSCCOrbitAcceptedHeaderNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) : Nat :=
  finiteCardinality ⟨fixedElectionSCCOrbitAcceptedHeaderListing vertices permutation data fixed orbit⟩
end
section
variable {V : Type u}
noncomputable def fixedElectionSCCOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation) :=
  quotientListing (quotientListing vertices data.partition)
    (permutationOrbitSetoid (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)))
end
section
variable {V : Type u}
def StrongElectionModeValid (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with
  | .some => ∃ h, T1T2Collapse E h
  | .every => ∀ h, T1T2Collapse E h
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
def fixedElectionSCCOrbitSource (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) : Prop :=
  Source (PermutationOrbitRelation (BlockCross data.cross (Quotient.mk data.partition))
    (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed))) orbit
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionSCCOrbitSourceCorrection (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) : Int :=
  if fixedElectionSCCOrbitSource permutation data fixed orbit then
    (if StrongElectionModeValid .every
      (data.regions (strongSetOrbitBase (fixedElectionSCCPartition permutation data fixed) orbit)).val then 1 else 0) -
      (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int)
  else 0
end
section
variable {A : Type u}
noncomputable def signedMarkedProduct (labels : List A) (ordinary marked : A → Int) (selected : A → Prop) : Int :=
  (labels.map (fun a => if selected a then marked a else ordinary a)).prod
end
section
variable {A : Type u}
noncomputable def signedBinaryProductSum (labels : List A) (ordinary marked : A → Int) : Int :=
  ((predicateCandidates labels).map (signedMarkedProduct labels ordinary marked)).sum
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionSCCOrbitMarkingSum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionSCCAssembly V)
    (fixed : electionRelationFixed permutation data.relation) : Int :=
  signedBinaryProductSum (fixedElectionSCCOrbitListing vertices permutation data fixed).elements
    (fun orbit => (fixedElectionSCCOrbitAcceptedHeaderNumber vertices permutation data fixed orbit : Int))
    (fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed)
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
abbrev FixedElectionUnderlyingSCCAssembly (permutation : LabelIso V V) :=
  {data : ElectionSCCAssembly V // ElectionSCCAssemblyFixed permutation data}
end
section
variable {V : Type u} {W : Type w}
theorem component_relation_strong (E : V → V → Prop) (C : Component E) : Strong (componentRelation E C) := by sorry
end
section
variable {V : Type u}
theorem condensation_acyclic (E : V → V → Prop) : Acyclic (Condensation E) := by sorry
end
section

structure SelfcoreLiteralMLevel where
  size : Nat
  graph : FlatMarkedWholeIsGraph (Fin (size+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
end
section

structure SelfcoreNativeChainState (parts : Nat) where
  carrier : Type
  vertices : FiniteListing carrier
  point : carrier
  mark : carrier
  returned : SelfcoreTowerReturnGraph carrier point
  assignment : {a : carrier // returned.graph.val (some a) none} → Fin parts
end
section

abbrev SelfcoreNativeOneChildCarrier (Q : Type) (child : Q) (C : Type) :=
  Sum {q : Q // q≠child} C
end
section
variable {V : Type u}
structure LevelMarkedFlatSpec (E : V → V → Prop) (h : V) (seeds : V → Prop) (ret : Option V) : Prop where
  seedNonroot : ∀ s, seeds s → s ≠ h
  properReturn : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r
  strong : Strong E
  flat : Acyclic (deleteVertex E h)
  loopless : Loopless E
  marked : ∀ s, seeds s → T1T2Collapse E s
  physical : ∀ r, ret = some r → Strong (inducedRelation E (fun v => v ≠ r)) ∧
    (∀ v, E r v ↔ v = h)
end
section
variable {V : Type u}
abbrev LevelMarkedFlatGraph (V : Type u) (h : V) (seeds : V → Prop) (ret : Option V) :=
  {E : V → V → Prop // LevelMarkedFlatSpec E h seeds ret}
end
section
variable {V : Type u} {Q : Type v}
abbrev SelfcoreTowerCell (label : V → Q) (q : Q) := {a : V // label a=q}
end
section
variable {V : Type u} {Q : Type v}
structure SelfcoreTowerExitFrame (outer : Q → Q → Prop) (label : V → Q) (entry : Q → V)
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) where
  returns : ∀ q,SelfcoreTowerReturnGraph (SelfcoreTowerCell label q) ⟨entry q,entryIn q⟩
  above : ∀ q,SelfcoreTowerCell label q → Prop
  aboveReturn : ∀ q a,above q a → (returns q).graph.val (some a) none
  aboveSupported : ∀ q a,above q a → ∃ r,ret=some r ∧ outer q r
  returnCovered : ∀ q r,ret=some r → outer q r → ∃ a,above q a
end
section
variable {V : Type u} {Q : Type v}
abbrev SelfcoreTowerExitRow {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (q : Q) :=
  {a : SelfcoreTowerCell label q // (frame.returns q).graph.val (some a) none}
end
section
variable {V : Type u} {Q : Type v}
abbrev SelfcoreTowerExitTarget (outer : Q → Q → Prop) (ret : Option Q) (q : Q) :=
  {r : Q // outer q r ∧ ret≠some r}
end
section
variable {V : Type u} {Q : Type v}
abbrev SelfcoreTowerExitMatrices {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) :=
  ∀ q,ExitLiftEdges (SelfcoreTowerExitTarget outer ret q) (SelfcoreTowerExitRow frame q) (fun a => ¬ frame.above q a.val)
end
section

noncomputable def rows {parts : Nat} (state : SelfcoreNativeChainState parts) :=
  subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)
end
section
variable {V : Type u}
theorem flat_root_reducible {E : V → V → Prop} {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E h) (flat : Acyclic (deleteVertex E h)) : T1T2Collapse E h
    := by sorry
end
section
variable {V : Type u}
theorem reach_edge {E : V → V → Prop} {a b : V} (e : E a b) : Reach E a b := by sorry
end
section
variable {V : Type u}
theorem reach_trans {E : V → V → Prop} {a b c : V} (hab : Reach E a b) (hbc : Reach E b c) : Reach E a c := by sorry
end
section
variable {V : Type u} {Q : Type v}
def singletonReturnRelation {C : Type u} (point : C) : Option C → Option C → Prop
  | none,none => False
  | none,some a => a=point
  | some _,none => True
  | some _,some _ => False
end
section
variable {V : Type u} {Q : Type v}
noncomputable def singletonReturn (vertices : FiniteListing V)
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (q : Q) (singleton : ∀ a,label a=q → a=entry q) :
    SelfcoreTowerReturnGraph (SelfcoreTowerCell label q) ⟨entry q,entryIn q⟩ := by
  let point : SelfcoreTowerCell label q := ⟨entry q,entryIn q⟩
  let relation := singletonReturnRelation point
  let native := subtypeListing vertices (fun a => label a=q)
  have one : ∀ a : SelfcoreTowerCell label q,a=point := fun a => Subtype.ext (singleton a.val a.property)
  have strong : Strong relation := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact .refl
      | some b => exact reach_edge (one b)
    | some a =>
      cases b with
      | none => exact reach_edge trivial
      | some b => exact reach_trans (reach_edge (show relation (some a) none from trivial)) (reach_edge (one b))
  have noLoops : Loopless relation := by intro a; cases a <;> exact id
  have flat : Acyclic (deleteVertex relation (some point)) := by
    intro a b edge _path
    cases a with
    | none =>
      cases b with
      | none => exact edge.2.2
      | some b => exact edge.2.1 (congrArg some edge.2.2)
    | some a => exact edge.1 (congrArg some (one a))
  have valid := flat_root_reducible (optionListing native).elements (optionListing native).complete (strong (some point)) flat
  refine ⟨⟨relation,strong,noLoops,valid⟩,?_,?_⟩
  · intro a b; exact (one b).symm ▸ (one a) ▸ Reach.refl
  · intro a; exact Iff.rfl
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreIndependentOneChildReturns (vertices : FiniteListing V)
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (child : Q) (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (q : Q) : SelfcoreTowerReturnGraph (SelfcoreTowerCell label q) ⟨entry q,entryIn q⟩ := by
  by_cases same : q=child
  · subst q; exact childGraph
  · exact singletonReturn vertices entryIn q (singleton q same)
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreIndependentOneChildFrame (vertices : FiniteListing V)
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (ret : Option Q) (child : Q) (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (shotGuard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val) :
    SelfcoreTowerExitFrame outer label entry entryIn ret where
  returns := selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph
  above := fun q a => if q=child then above a.val else ∃ r,ret=some r ∧ outer q r
  aboveReturn := by
    intro q a shot
    by_cases same : q=child
    · subst q
      simp only [ite_true] at shot
      simpa [selfcoreIndependentOneChildReturns] using eligible a shot
    · change (selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph q).graph.val (some a) none
      simp only [selfcoreIndependentOneChildReturns,dite_eq_right same,singletonReturn,singletonReturnRelation]
  aboveSupported := by
    intro q a shot
    by_cases same : q=child
    · subst q
      simp only [ite_true] at shot
      have guarded := shotGuard.mpr ⟨a,shot⟩
      change decide (∃ r,ret=some r ∧ outer child r)=true at guarded
      exact of_decide_eq_true guarded
    · simpa only [ite_eq_right same] using shot
  returnCovered := by
    intro q r returned arc
    by_cases same : q=child
    · subst q
      have guarded : levelActualReturnShot outer ret child=true := by
        change decide (∃ r,ret=some r ∧ outer child r)=true
        exact decide_eq_true ⟨r,returned,arc⟩
      obtain ⟨a,shot⟩ := shotGuard.mp guarded
      exact ⟨a,by simpa only [ite_true] using shot⟩
    · exact ⟨⟨entry q,entryIn q⟩,by simpa only [ite_eq_right same] using (show ∃ r,ret=some r ∧ outer q r from ⟨r,returned,arc⟩)⟩
end
section
variable {V : Type u}
theorem strong_region_has_exit {E : V → V → Prop} {S : V → Prop} {t h : V} (strong : Strong E) (member : S t) (outside : ¬ S h) : ∃ a, ExitSource E S a := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreIndependentWholeMatrices
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (strong : Strong outer) (first second : Q) (different : first≠second)
    (childMatrix : ExitLiftEdges (SelfcoreTowerExitTarget outer ret child)
      (SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) child)
      (fun a => ¬ (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard).above child a.val)) :
    SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) := by
  let frame := selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard
  intro q
  by_cases same : q=child
  · subst q; exact childMatrix
  · refine ⟨(fun _ _ => True),?_,?_⟩
    · intro target
      refine ⟨⟨⟨entry q,entryIn q⟩,?_⟩,trivial⟩
      change (selfcoreIndependentOneChildReturns vertices entryIn child singleton childGraph q).graph.val _ none
      simp only [selfcoreIndependentOneChildReturns,dite_eq_right same]
      trivial
    · intro row mandatory
      have outside : ∃ r,r≠q := by
        by_cases point : first=q
        · exact ⟨second,fun equal => different (point.trans equal.symm)⟩
        · exact ⟨first,point⟩
      obtain ⟨point,pointOutside⟩ := outside
      obtain ⟨a,member,b,_outside,edge⟩ := strong_region_has_exit
        (S := fun a => a=q) (t := q) (h := point) strong rfl pointOutside
      have arc : outer q b := member ▸ edge
      have nonreturn : ret≠some b := by
        intro returned
        apply mandatory
        change (if q=child then above row.val.val else ∃ r,ret=some r ∧ outer q r)
        rw [ite_eq_right same]
        exact ⟨b,returned,arc⟩
      exact ⟨⟨b,arc,nonreturn⟩,trivial⟩
end
section
variable {V : Type u} {Q : Type v}
theorem selfcore_independent_WHOLE_matrix_producer_ALL_cells_roundtrip (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label
    (entry q)=q) (ret : Option Q) (child : Q) (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry
    child,entryIn child⟩) (above : V → Prop) (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none) (guard : levelActualReturnShot outer
    ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val) (strong : Strong outer) (first second : Q) (different : first≠second) (matrices : SelfcoreTowerExitMatrices
    (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard)) : selfcoreIndependentWholeMatrices vertices entryIn ret child singleton
    childGraph above eligible guard strong first second different (matrices child)=matrices := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem selfcore_independent_WHOLE_matrix_producer_actual_child_exact (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label
    (entry q)=q) (ret : Option Q) (child : Q) (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry
    child,entryIn child⟩) (above : V → Prop) (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none) (guard : levelActualReturnShot outer
    ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val) (strong : Strong outer) (first second : Q) (different : first≠second) (childMatrix : ExitLiftEdges
    (SelfcoreTowerExitTarget outer ret child) (SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) child)
    (fun a => ¬ (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard).above child a.val)) : selfcoreIndependentWholeMatrices
    vertices entryIn ret child singleton childGraph above eligible guard strong first second different childMatrix child=childMatrix := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreIndependentWholeMatrixLabels
    (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (strong : Strong outer) (first second : Q) (different : first≠second)
 :
    LabelIso (ExitLiftEdges (SelfcoreTowerExitTarget outer ret child)
      (SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard) child)
      (fun a => ¬ (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard).above child a.val)) (SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible guard)) where
  forward := selfcoreIndependentWholeMatrices vertices entryIn ret child singleton childGraph above eligible guard strong first second different
  backward := fun matrices => matrices child
  left_inverse := selfcore_independent_WHOLE_matrix_producer_actual_child_exact vertices entryIn ret child singleton childGraph above eligible guard strong first second different
  right_inverse := selfcore_independent_WHOLE_matrix_producer_ALL_cells_roundtrip vertices entryIn ret child singleton childGraph above eligible guard strong first second different
end
section
variable {V : Type u} {Q : Type v} {R : Type w} {T : Type z}
noncomputable def selfcorePhysicalBranchAbove {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (a : V) : Prop :=
  ∃ source,(rows.forward source).val.val=a ∧ (assignment source).val<d
end
section
variable {V : Type u} {Q : Type v} {R : Type w} {T : Type z}
theorem aboveEligible {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (child : Q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry
    child,entryIn child⟩) (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}) (d : Nat) (assignment : R → Fin (d+1)) (a :
    SelfcoreTowerCell label child) (above : selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val) : childGraph.graph.val (some a) none := by sorry
end
section
variable {V : Type u} {Q : Type v} {R : Type w} {T : Type z}
theorem literalGuard (previous : List (List Nat × Nat)) (q t a : Nat) (g : Bool) : standaloneValidHeaderSelfcoreReverseGuard (([q,bitValue g],t)::previous) a=true ↔ (g=true ↔ 0<a)
    := by sorry
end
section
variable {A : Type u} {B : Type w}
theorem selection_size_positive_iff_exists (vertices : FiniteListing A) (selected : A → Prop) : 0 < selectionSize vertices.elements selected ↔ ∃ a, selected a := by sorry
end
section
variable {V : Type u} {Q : Type v} {R : Type w} {T : Type z}
noncomputable def selfcorePhysicalBranchNativeFrame
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat)) (q t : Nat)
    (accepted : standaloneValidHeaderSelfcoreReverseGuard (([q,bitValue (levelActualReturnShot outer ret child)],t)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true) :
    SelfcoreTowerExitFrame outer label entry entryIn ret := by
  apply selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph
    (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
    (aboveEligible entryIn child childGraph rows d assignment)
  have guarded := (literalGuard previous q t _ (levelActualReturnShot outer ret child)).mp accepted
  have positive := selection_size_positive_iff_exists sourceRows (fun a => (assignment a).val<d)
  refine guarded.trans (positive.trans ?_)
  constructor
  · rintro ⟨source,optional⟩
    exact ⟨(rows.forward source).val,source,rfl,optional⟩
  · rintro ⟨a,source,_same,optional⟩
    exact ⟨source,optional⟩
end
section
variable {V : Type u} {Q : Type v} {R : Type w} {T : Type z}
theorem aboveRow {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (child : Q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry
    child,entryIn child⟩) (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}) (d : Nat) (assignment : R → Fin (d+1)) (row : {a :
    SelfcoreTowerCell label child // childGraph.graph.val (some a) none}) : selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment row.val.val ↔ (assignment
    (rows.backward row)).val<d := by sorry
end
section
variable {V : Type u} {Q : Type v} {R : Type w} {T : Type z}
noncomputable def selfcorePhysicalBranchNativeMatrixLabels
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (ret : Option Q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (targets : LabelIso T (SelfcoreTowerExitTarget outer ret child))
    (d : Nat) (assignment : R → Fin (d+1)) :
    LabelIso (ExitLiftEdges T R (fun a => ¬ (assignment a).val<d))
      (ExitLiftEdges (SelfcoreTowerExitTarget outer ret child)
        {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}
        (fun a => ¬ selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val.val)) where
  forward := fun matrix => ⟨(fun row target => matrix.val (rows.backward row) (targets.backward target)),(by
    intro target
    obtain ⟨row,edge⟩ := matrix.property.1 (targets.backward target)
    exact ⟨rows.forward row,by simpa only [rows.left_inverse] using edge⟩),(by
    intro row mandatory
    have required : ¬ (assignment (rows.backward row)).val<d := fun optional => mandatory
      ((aboveRow entryIn child childGraph rows d assignment row).mpr optional)
    obtain ⟨target,edge⟩ := matrix.property.2 (rows.backward row) required
    exact ⟨targets.forward target,by simpa only [targets.left_inverse] using edge⟩)⟩
  backward := fun matrix => ⟨(fun row target => matrix.val (rows.forward row) (targets.forward target)),(by
    intro target
    obtain ⟨row,edge⟩ := matrix.property.1 (targets.forward target)
    exact ⟨rows.backward row,by simpa only [rows.right_inverse] using edge⟩),(by
    intro row mandatory
    have required : ¬ selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment (rows.forward row).val.val := by
      intro optional
      have hit := (aboveRow entryIn child childGraph rows d assignment (rows.forward row)).mp optional
      rw [rows.left_inverse] at hit
      exact mandatory hit
    obtain ⟨target,edge⟩ := matrix.property.2 (rows.forward row) required
    exact ⟨targets.backward target,by simpa only [targets.right_inverse] using edge⟩)⟩
  left_inverse := by
    intro matrix
    apply Subtype.ext
    funext row target
    simp only [rows.left_inverse,targets.left_inverse]
  right_inverse := by
    intro matrix
    apply Subtype.ext
    funext row target
    simp only [rows.right_inverse,targets.right_inverse]
end
section
variable {V : Type u}
theorem fin_listing_length (n : Nat) : (finListing n).elements.length = n := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreTowerExitTargetListing (vertices : FiniteListing Q) (outer : Q → Q → Prop) (ret : Option Q) (q : Q) :
    FiniteListing (SelfcoreTowerExitTarget outer ret q) := subtypeListing vertices _
end
section

noncomputable def selfcoreMHistogramRows {V : Type} (vertices : FiniteListing V) (E : V → V → Prop) (child ret : V) :
    FiniteListing {a : V // a≠child ∧ E a ret} := subtypeListing vertices _
end
section

theorem selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates {Q : Type} (targets : FiniteListing Q) (outer : Q → Q → Prop) (child returned : Q) :
    flatMarkedPhysicalMSourceKey targets outer child returned= ((selfcoreMHistogramRows targets outer child returned).elements.length, bitValue (levelActualReturnShot outer (some
    returned) child), (selfcoreTowerExitTargetListing targets outer (some returned) child).elements.length) := by sorry
end
section

noncomputable def selfcorePrimitiveMOutgoingTargetLabels {Q : Type} (targets : FiniteListing Q)
    (outer : Q → Q → Prop) (child returned : Q) :
    LabelIso (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).2.2)
      (SelfcoreTowerExitTarget outer (some returned) child) := by
  have key := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates targets outer child returned
  have size := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.2) key
  exact equalSizeLabelIso (finListing (flatMarkedPhysicalMSourceKey targets outer child returned).2.2)
    (selfcoreTowerExitTargetListing targets outer (some returned) child) ((fin_listing_length _).trans size)
end
section
variable {V : Type u} {Q : Type v}
theorem selfcore_independent_one_child_frame_child_graph_and_shots_exact (vertices : FiniteListing V) {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label
    (entry q)=q) (ret : Option Q) (child : Q) (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q) (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry
    child,entryIn child⟩) (above : V → Prop) (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none) (shotGuard : levelActualReturnShot
    outer ret child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val) : (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible
    shotGuard).returns child=childGraph ∧ ∀ a : SelfcoreTowerCell label child, (selfcoreIndependentOneChildFrame vertices entryIn ret child singleton childGraph above eligible
    shotGuard).above child a ↔ above a.val := by sorry
end
section
variable {V : Type u} {Q : Type} {R : Type w}
noncomputable def selfcoreCountedNativeLevelMatrixLabels
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (_different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer.val child returned).1,
        bitValue (levelActualReturnShot outer.val (some returned) child)],
        (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true)
 :
    LabelIso (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
      (fun a => ¬ (assignment a).val<d)) (SelfcoreTowerExitMatrices (selfcorePhysicalBranchNativeFrame vertices entryIn (some returned) child singleton childGraph
      sourceRows rows d assignment previous
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).1
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2 accepted)) := by
  let frame := (selfcorePhysicalBranchNativeFrame vertices entryIn (some returned) child singleton childGraph
      sourceRows rows d assignment previous
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).1
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2 accepted)
  let above := selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment
  have flags : ∀ a : SelfcoreTowerCell label child,frame.above child a ↔ above a.val := by
    intro a
    simp only [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,ite_true,above]
  have eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none := by
    intro a retained
    obtain ⟨source,same,_⟩ := retained
    have equal : (rows.forward source).val=a := Subtype.ext same
    exact equal ▸ (rows.forward source).property
  have guard : levelActualReturnShot outer.val (some returned) child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val := by
    constructor
    · intro shot
      obtain ⟨r,same,arc⟩ := of_decide_eq_true shot
      obtain ⟨a,covered⟩ := frame.returnCovered child r same arc
      exact ⟨a,(flags a).mp covered⟩
    · rintro ⟨a,retained⟩
      exact decide_eq_true (frame.aboveSupported child a ((flags a).mpr retained))
  let childLabels := selfcorePhysicalBranchNativeMatrixLabels entryIn (some returned) child childGraph rows
    (selfcorePrimitiveMOutgoingTargetLabels targets outer.val child returned) d assignment
  let wholeLabels := selfcoreIndependentWholeMatrixLabels vertices entryIn (some returned) child singleton childGraph above eligible guard
    outer.property.strong root returned (outer.property.properReturn returned rfl).1
  have aligned : LabelIso
      (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
        (fun a => ¬ (assignment a).val<d))
      (ExitLiftEdges (SelfcoreTowerExitTarget outer.val (some returned) child)
        (SelfcoreTowerExitRow (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard) child)
        (fun a => ¬ (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard).above child a.val)) := by
    have recovered := selfcore_independent_one_child_frame_child_graph_and_shots_exact vertices entryIn
      (some returned) child singleton childGraph above eligible guard
    let base := selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard
    have transported : LabelIso
        (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R (fun a => ¬ (assignment a).val<d))
        (ExitLiftEdges (SelfcoreTowerExitTarget outer.val (some returned) child)
          {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}
          (fun a => ¬ base.above child a.val)) := by
      simpa only [base,recovered.2,above] using childLabels
    exact Eq.mpr (congrArg (fun graph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩ =>
      LabelIso (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R (fun a => ¬ (assignment a).val<d))
        (ExitLiftEdges (SelfcoreTowerExitTarget outer.val (some returned) child)
          {a : SelfcoreTowerCell label child // graph.graph.val (some a) none}
          (fun a => ¬ base.above child a.val))) recovered.1) transported

  refine ⟨fun matrix => wholeLabels.forward (aligned.forward matrix),
    fun matrices => aligned.backward (wholeLabels.backward matrices),?_,?_⟩
  · intro matrix
    exact (congrArg aligned.backward (wholeLabels.left_inverse (aligned.forward matrix))).trans (aligned.left_inverse matrix)
  · intro matrices
    exact (congrArg wholeLabels.forward (aligned.right_inverse (wholeLabels.backward matrices))).trans (wholeLabels.right_inverse matrices)
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreNativeExpandedReturnBodyRoot
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned)) :
    {a : V // a≠entry returned} :=
  ⟨entry root,fun same => (outer.property.properReturn returned rfl).1
    ((entryIn root).symm.trans ((congrArg label same).trans (entryIn returned)))⟩
end
section
variable {V : Type u} {Q : Type v}
structure SingleEntryInflationData (outer : Q → Q → Prop) (label : V → Q)
    (entry : Q → V) where
  internal : V → V → Prop
  internal_supported : ∀ a b, internal a b → label a = label b
  internal_loopless : ∀ a, ¬ internal a a
  internal_strong : StrongFibers internal label
  internal_hu : ∀ q, HUreducible (inside internal (fun a => label a = q)) (entry q)
  outgoing : V → Q → Prop
  outgoing_supported : ∀ a q, outgoing a q → outer (label a) q
  outgoing_covered : ∀ q r, outer q r → ∃ a, label a = q ∧ outgoing a r
end
section
variable {V : Type u}
def entryReturnRelation (E : V → V → Prop) (e : V) (exits : V → Prop) :
    Option V → Option V → Prop := hubRelation E (fun v => v = e) exits
end
section
variable {V : Type u}
theorem entry_return_loopless {E : V → V → Prop} (loopless : Loopless E) (e : V) (exits : V → Prop) : Loopless (entryReturnRelation E e exits) := by sorry
end
section
variable {V : Type u}
theorem flat_root_hu {E : V → V → Prop} {h : V} (flat : Acyclic (deleteVertex E h)) : HUreducible E h := by sorry
end
section
variable {V : Type u}
abbrev LevelReturnSurvivor (V : Type u) (r : V) := {v : V // v ≠ r}
end
section
variable {V : Type u}
noncomputable def levelReturnEncode (r v : V) : Option (LevelReturnSurvivor V r) := by
  classical
  exact if different : v ≠ r then some ⟨v, different⟩ else none
end
section
variable {V : Type u}
theorem level_return_encode_survivor (r : V) (v : LevelReturnSurvivor V r) : levelReturnEncode r v.val = some v := by sorry
end
section
variable {V : Type u}
def levelReturnDecode (r : V) : Option (LevelReturnSurvivor V r) → V
  | none => r
  | some v => v.val
end
section
variable {V : Type u}
theorem level_return_decode_encode (r v : V) : levelReturnDecode r (levelReturnEncode r v) = v := by sorry
end
section
variable {V : Type u}
theorem level_return_encode_decode (r : V) (v : Option (LevelReturnSurvivor V r)) : levelReturnEncode r (levelReturnDecode r v) = v := by sorry
end
section
variable {V : Type u} {Q : Type v}
def singleEntryInflationRelation {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (data : SingleEntryInflationData outer label entry) (a b : V) : Prop :=
  data.internal a b ∨
    (label a ≠ label b ∧ b = entry (label b) ∧ data.outgoing a (label b))
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreNativeExpandedReturnRelation
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry) :
    Option {a : V // a≠entry returned} → Option {a : V // a≠entry returned} → Prop :=
  entryReturnRelation (inducedRelation (singleEntryInflationRelation data) (fun a => a≠entry returned))
    (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer)
    (fun a => singleEntryInflationRelation data a.val (entry returned))
end
section
variable {V : Type u} {Q : Type v}
theorem selfcore_native_physical_return_expansion_sole_exit {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (root returned : Q) (seeds : Q → Prop) (outer :
    LevelMarkedFlatGraph Q root seeds (some returned)) (data : SingleEntryInflationData outer.val label entry) (singleton : ∀ a,label a=returned → a=entry returned) (b : V) :
    singleEntryInflationRelation data (entry returned) b ↔ b=entry root := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem single_entry_inflation_loopless {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry) : ∀ a, ¬
    singleEntryInflationRelation data a a := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreNativeExpandedReturnIso
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    GraphIso (singleEntryInflationRelation data)
      (selfcoreNativeExpandedReturnRelation entryIn root returned seeds outer data) :=
  GraphIso.symm {
    forward := levelReturnDecode (entry returned)
    backward := levelReturnEncode (entry returned)
    left_inverse := level_return_encode_decode (entry returned)
    right_inverse := level_return_decode_encode (entry returned)
    edge_iff := by
      intro a b
      cases a with
      | none =>
        cases b with
        | none => exact ⟨False.elim,fun edge => single_entry_inflation_loopless data (entry returned) edge⟩
        | some b =>
          change b=selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer ↔
            singleEntryInflationRelation data (entry returned) b.val
          exact ⟨fun same => (selfcore_native_physical_return_expansion_sole_exit entryIn root returned seeds outer data singleton b.val).mpr
              (congrArg Subtype.val same),
            fun edge => Subtype.ext ((selfcore_native_physical_return_expansion_sole_exit entryIn root returned seeds outer data singleton b.val).mp edge)⟩
      | some a => cases b <;> exact Iff.rfl }
end
section
variable {V : Type u} {Q : Type v}
theorem selfcore_native_physical_return_expansion_survivors_strong {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (root returned : Q) (seeds : Q → Prop) (outer :
    LevelMarkedFlatGraph Q root seeds (some returned)) (data : SingleEntryInflationData outer.val label entry) (singleton : ∀ a,label a=returned → a=entry returned) : Strong
    (inducedRelation (singleEntryInflationRelation data) (fun a => a≠entry returned)) := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem single_entry_inflation_fat_entry_root_hu {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry) (entryIn : ∀ q,label
    (entry q)=q) (loopless : Loopless outer) (strong : Strong outer) (q : Q) (valid : HUreducible outer q) : HUreducible (singleEntryInflationRelation data) (entry q) := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem single_entry_inflation_strong {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry) (entryIn : ∀ q, label (entry q) =
    q) (loopless : ∀ q, ¬ outer q q) (strong : Strong outer) : Strong (singleEntryInflationRelation data) := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreNativeExpandedReturnGraph
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q)
    (root returned : Q) (seeds : Q → Prop) (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    SelfcoreTowerReturnGraph {a : V // a≠entry returned}
      (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer) := by
  let relation := selfcoreNativeExpandedReturnRelation entryIn root returned seeds outer data
  let iso := selfcoreNativeExpandedReturnIso entryIn root returned seeds outer data singleton
  let point := selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer
  let survivors := subtypeListing vertices (fun a => a≠entry returned)
  have strong : Strong relation := graph_iso_strong iso
    (single_entry_inflation_strong data entryIn outer.property.loopless outer.property.strong)
  have rootImage : iso.forward (entry root)=some point := level_return_encode_survivor (entry returned) point
  have hu := single_entry_inflation_fat_entry_root_hu data entryIn outer.property.loopless outer.property.strong root
    (flat_root_hu outer.property.flat)
  have mapped : HUreducible relation (some point) := rootImage ▸ iso_hu iso hu
  have valid := (finite_collapse_iff_hu (optionListing survivors).elements (optionListing survivors).complete
    (strong (some point))).mpr mapped
  refine ⟨⟨relation,strong,?_,valid⟩,?_,?_⟩
  · exact entry_return_loopless (fun a => single_entry_inflation_loopless data a.val) point _
  · exact selfcore_native_physical_return_expansion_survivors_strong entryIn root returned seeds outer data singleton
  · intro a; exact Iff.rfl
end
section
variable {V : Type u} {Q : Type v}
abbrev SelfcoreTowerArc (outer : Q → Q → Prop) := {pair : Q × Q // outer pair.1 pair.2}
end
section
variable {V : Type u} {Q : Type v}
structure SelfcoreTowerReturnChoices (outer : Q → Q → Prop) (label : V → Q) (entry : Q → V)
    (entryIn : ∀ q,label (entry q)=q) where
  returns : ∀ q, SelfcoreTowerReturnGraph (SelfcoreTowerCell label q) ⟨entry q,entryIn q⟩
  sources : ∀ arc : SelfcoreTowerArc outer, {selected : SelfcoreTowerCell label arc.val.1 → Prop // ∃ a,selected a}
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreTowerDecodedExit {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame)
    (q : Q) (a : SelfcoreTowerCell label q) (r : Q) : Prop :=
  (ret=some r ∧ frame.above q a) ∨
    ∃ row : SelfcoreTowerExitRow frame q,row.val=a ∧ ∃ target : SelfcoreTowerExitTarget outer ret q,
      target.val=r ∧ (matrices q).val row target
end
section
variable {V : Type u} {Q : Type v}
theorem selfcore_tower_decoded_exit_ALL_native_arcs_covered {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} {entryIn : ∀ q,label (entry q)=q} {ret : Option Q} (frame :
    SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame) (q r : Q) (arc : outer q r) : ∃ a,selfcoreTowerDecodedExit frame matrices q a
    r := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreTowerExitMatricesToReturnChoices
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame) :
    SelfcoreTowerReturnChoices outer label entry entryIn where
  returns := frame.returns
  sources := fun arc => ⟨(fun a => selfcoreTowerDecodedExit frame matrices arc.val.1 a arc.val.2),
    selfcore_tower_decoded_exit_ALL_native_arcs_covered frame matrices arc.val.1 arc.val.2 arc.property⟩
end
section
variable {V : Type u}
theorem hu_from_induced {E : V → V → Prop} {S : V → Prop} (root : {v : V // S v}) (hu : HUreducible (inducedRelation E S) root) : HUreducible (inside E S) root.val := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem reach_map {E : V → V → Prop} {F : W → W → Prop} (f : V → W) (edgeMap : ∀ a b, E a b → F (f a) (f b)) {a b : V} (path : Reach E a b) : Reach F (f a) (f b) := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem returnBodyHU {C : Type u} (E : Option C → Option C → Prop) (root : C) (valid : HUreducible E (some root)) : HUreducible (fun a b => E (some a) (some b)) root := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreTowerReturnBodyGraph {C : Type u} {root : C} (vertices : FiniteListing C)
    (returned : SelfcoreTowerReturnGraph C root) : StrongRootedGraph C root :=
  ⟨(fun a b => returned.graph.val (some a) (some b)),returned.bodyStrong,
    (fun a => returned.graph.property.2.1 (some a)),
    (finite_collapse_iff_hu vertices.elements vertices.complete (returned.bodyStrong root)).mpr
      (by exact returnBodyHU returned.graph.val root (collapse_hu returned.graph.property.2.2))⟩
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreTowerReturnInternal {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} (choices : SelfcoreTowerReturnChoices outer label entry entryIn) (a b : V) : Prop :=
  ∃ q, ∃ first : label a=q, ∃ second : label b=q,
    (choices.returns q).graph.val (some ⟨a,first⟩) (some ⟨b,second⟩)
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreTowerReturnOutgoing {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    {entryIn : ∀ q,label (entry q)=q} (choices : SelfcoreTowerReturnChoices outer label entry entryIn) (a : V) (q : Q) : Prop :=
  ∃ arc : SelfcoreTowerArc outer, ∃ first : label a=arc.val.1, arc.val.2=q ∧ (choices.sources arc).val ⟨a,first⟩
end
section
variable {V : Type u} {Q : Type v}
theorem selfcore_tower_return_internal_physical_cell_iff {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} {entryIn : ∀ q,label (entry q)=q} (choices :
    SelfcoreTowerReturnChoices outer label entry entryIn) (q : Q) (a b : SelfcoreTowerCell label q) : selfcoreTowerReturnInternal choices a.val b.val ↔ (choices.returns
    q).graph.val (some a) (some b) := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreTowerReturnChoicesToInflationData {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q)
    (choices : SelfcoreTowerReturnChoices outer label entry entryIn) : SingleEntryInflationData outer label entry where
  internal := selfcoreTowerReturnInternal choices
  internal_supported := by rintro a b ⟨q,first,second,_⟩; exact first.trans second.symm
  internal_loopless := by
    rintro a ⟨q,first,second,edge⟩
    exact (choices.returns q).graph.property.2.1 (some ⟨a,first⟩) edge
  internal_strong := by
    intro a b same
    have path := (choices.returns (label a)).bodyStrong ⟨a,rfl⟩ ⟨b,same.symm⟩
    apply reach_map Subtype.val ?_ path
    intro x y edge
    exact ⟨x.property,y.property,label a,x.property,y.property,edge⟩
  internal_hu := by
    intro q
    let body := selfcoreTowerReturnBodyGraph (subtypeListing vertices (fun a => label a=q)) (choices.returns q)
    have relationEq : inducedRelation (selfcoreTowerReturnInternal choices) (fun a => label a=q)=body.val := by
      funext a b
      apply propext
      exact selfcore_tower_return_internal_physical_cell_iff choices q a b
    apply hu_from_induced ⟨entry q,entryIn q⟩
    rw [relationEq]
    exact collapse_hu body.property.2.2
  outgoing := selfcoreTowerReturnOutgoing choices
  outgoing_supported := by
    rintro a q ⟨arc,first,second,_⟩
    exact first.symm ▸ second ▸ arc.property
  outgoing_covered := by
    intro q r edge
    let arc : SelfcoreTowerArc outer := ⟨(q,r),edge⟩
    obtain ⟨a,selected⟩ := (choices.sources arc).property
    exact ⟨a.val,a.property,arc,a.property,rfl,selected⟩
end
section
variable {V : Type u} {Q : Type} {R : Type w}
noncomputable def selfcoreCountedNativeLevelReturnGraph
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (sourceRows : FiniteListing R)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer.val child returned).1,
        bitValue (levelActualReturnShot outer.val (some returned) child)],
        (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2)::previous)
      (selectionSize sourceRows.elements (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2) R
      (fun a => ¬ (assignment a).val<d)) :
    SelfcoreTowerReturnGraph {a : V // a≠entry returned}
      (selfcoreNativeExpandedReturnBodyRoot entryIn root returned seeds outer) :=
  selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices (selfcorePhysicalBranchNativeFrame vertices entryIn (some returned) child singleton childGraph
      sourceRows rows d assignment previous
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).1
      (flatMarkedPhysicalMSourceKey targets outer.val child returned).2.2 accepted)
        ((selfcoreCountedNativeLevelMatrixLabels root returned child seeds outer vertices targets entryIn different singleton childGraph sourceRows rows d assignment previous accepted).forward matrix)))
    (singleton returned (Ne.symm different))
end
section

noncomputable def selfcoreNativeOneChildEntry {Q C : Type} (child : Q) (point : C)
    (q : Q) : SelfcoreNativeOneChildCarrier Q child C :=
  if same : q=child then .inr point else .inl ⟨q,same⟩
end
section

def selfcoreNativeOneChildLabel {Q C : Type} (child : Q) : SelfcoreNativeOneChildCarrier Q child C → Q
  | .inl q => q.val
  | .inr _ => child
end
section

noncomputable def selfcoreNativeOneChildCellLabels {Q C : Type} (child : Q) :
    LabelIso C (SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child) where
  forward := fun a => ⟨.inr a,rfl⟩
  backward := fun a => match same : a.val with
    | .inl q => False.elim (q.property (by have member := a.property; rw [same] at member; exact member))
    | .inr body => body
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨a,member⟩
    cases a with
    | inl q => exact False.elim (q.property member)
    | inr body => rfl
end
section

theorem selfcore_native_one_child_ALL_entries_exact {Q C : Type} (child : Q) (point : C) : ∀ q,selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q)=q := by
    sorry
end
section

noncomputable def selfcoreNativeOneChildReturnGraph {Q C : Type} (child : Q) (point : C)
    (vertices : FiniteListing C) (returned : SelfcoreTowerReturnGraph C point) :
    SelfcoreTowerReturnGraph (SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child)
      ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩ := by
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  let E := fun a b => returned.graph.val (Option.map labels.backward a) (Option.map labels.backward b)
  have optionLeft : ∀ a,Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  have optionRight : ∀ a,Option.map labels.forward (Option.map labels.backward a)=a := by
    intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  let iso : GraphIso returned.graph.val E := {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := optionLeft
    right_inverse := optionRight
    edge_iff := fun a b => by simp only [E,optionLeft] }
  let native : FiniteListing (SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child) := {
    elements := vertices.elements.map labels.forward
    nodup := vertices.nodup.map labels.forward (fun _ _ different same => different (label_iso_injective labels same))
    complete := fun a => List.mem_map.mpr ⟨labels.backward a,vertices.complete _,labels.right_inverse a⟩ }
  have strong := graph_iso_strong iso returned.graph.property.1
  let root := (⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩ :
    SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child)
  have rootSame : labels.forward point=root := by
    apply Subtype.ext
    simp [labels,root,selfcoreNativeOneChildCellLabels,selfcoreNativeOneChildEntry]
  have valid : T1T2Collapse E (some root) := by
    have hu := iso_hu iso (collapse_hu returned.graph.property.2.2)
    have image : iso.forward (some point)=some root := congrArg some rootSame
    rw [image] at hu
    exact (finite_collapse_iff_hu (optionListing native).elements (optionListing native).complete
      (strong (some root))).mpr hu
  refine ⟨⟨E,strong,?_,valid⟩,?_,?_⟩
  · intro a; exact returned.graph.property.2.1 _
  · intro a b
    have path := returned.bodyStrong (labels.backward a) (labels.backward b)
    have moved : Reach (fun a b => E (some a) (some b)) (labels.forward (labels.backward a)) (labels.forward (labels.backward b)) := reach_map labels.forward (fun x y edge => by
      change returned.graph.val (some (labels.backward (labels.forward x))) (some (labels.backward (labels.forward y)))
      simpa only [labels.left_inverse] using edge) path
    simpa only [labels.right_inverse] using moved
  · intro a
    change returned.graph.val none (some (labels.backward a)) ↔ a=root
    rw [returned.returnRow]
    constructor
    · intro same
      exact ((labels.right_inverse a).symm.trans (congrArg labels.forward same)).trans rootSame
    · intro same
      have equal := same.trans rootSame.symm
      exact (congrArg labels.backward equal).trans (labels.left_inverse point)
end
section
variable {V : Type u} {W : Type w}
def markedSubtypeLabels (iso : LabelIso V W) (first : V → Prop) (second : W → Prop)
    (marks : ∀ vertex, second (iso.forward vertex) ↔ first vertex) :
    LabelIso {vertex : V // first vertex} {vertex : W // second vertex} where
  forward := fun vertex => ⟨iso.forward vertex.val, (marks vertex.val).mpr vertex.property⟩
  backward := fun vertex => ⟨iso.backward vertex.val,
    (marks (iso.backward vertex.val)).mp ((iso.right_inverse vertex.val).symm ▸ vertex.property)⟩
  left_inverse := fun vertex => Subtype.ext (iso.left_inverse vertex.val)
  right_inverse := fun vertex => Subtype.ext (iso.right_inverse vertex.val)
end
section

noncomputable def selfcoreNativeOneChildShooterLabels {Q C : Type} (child : Q) (point : C)
    (vertices : FiniteListing C) (returned : SelfcoreTowerReturnGraph C point) :
    LabelIso {a : C // returned.graph.val (some a) none}
      {a : SelfcoreTowerCell (selfcoreNativeOneChildLabel (C := C) child) child //
        (selfcoreNativeOneChildReturnGraph child point vertices returned).graph.val (some a) none} := by
  let labels := selfcoreNativeOneChildCellLabels (C := C) child
  apply markedSubtypeLabels labels (fun a => returned.graph.val (some a) none)
    (fun a => (selfcoreNativeOneChildReturnGraph child point vertices returned).graph.val (some a) none)
  intro a
  change returned.graph.val (some (labels.backward (labels.forward a))) none ↔ returned.graph.val (some a) none
  rw [labels.left_inverse]
end
section

noncomputable def selfcorePrimitiveMNativeLevel {Q : Type} (h child returned : Q)
    (childDifferent : child≠h) (returnDifferent : h≠returned) (returnNotChild : returned≠child)
    (graph : FlatMarkedWholeIsGraph Q h child returned) :
    LevelMarkedFlatGraph Q h (fun q => q=child) (some returned) := by
  refine ⟨graph.val.val.val,?_,?_,graph.val.val.property.1,graph.val.val.property.2.1,
    graph.val.val.property.2.2,?_,?_⟩
  · intro q marked; exact marked ▸ childDifferent
  · intro r same
    have equal := Option.some.inj same
    subst r
    exact ⟨returnDifferent,returnNotChild⟩
  · intro q marked; exact marked.symm ▸ graph.val.property
  · intro r same
    have equal := Option.some.inj same
    subst r
    refine ⟨graph.property.2,?_⟩
    obtain ⟨a,member,b,_outside,edge⟩ := strong_region_has_exit (S := fun a => a=returned) (t := returned) (h := h)
      graph.val.val.property.1 rfl returnDifferent
    have direct : graph.val.val.val returned h := by
      have entryEdge : graph.val.val.val returned b := by simpa only [member] using edge
      have target : b = h := graph.property.1 b entryEdge
      exact (congrArg (graph.val.val.val returned) target).mp entryEdge
    intro b
    exact ⟨graph.property.1 b,fun same => same.symm ▸ direct⟩
end
section

theorem selfcore_native_one_child_ALL_other_cells_are_singletons {Q C : Type} (child : Q) (point : C) (q : Q) (notChild : q≠child) (a : SelfcoreNativeOneChildCarrier Q child C)
    (member : selfcoreNativeOneChildLabel child a=q) : a=selfcoreNativeOneChildEntry child point q := by sorry
end
section

noncomputable def selfcoreIndependentCountedReturnStep
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) :
    SelfcoreTowerReturnGraph {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}
      (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point) h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)) :=
  selfcoreCountedNativeLevelReturnGraph h r child (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive) (sumListing (subtypeListing targets (fun q => q≠child)) body) targets (selfcore_native_one_child_ALL_entries_exact child point)
    (Ne.symm returnNotChild) (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
    (selfcoreNativeOneChildReturnGraph child point body returned) (subtypeListing body (fun a => returned.graph.val (some a) none))
    (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous accepted matrix
end
section

noncomputable def selfcoreIndependentCountedReturnStepMatrixLabels
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)
 :
    LabelIso (ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) (SelfcoreTowerExitMatrices (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)) :=
  selfcoreCountedNativeLevelMatrixLabels h r child (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive) (sumListing (subtypeListing targets (fun q => q≠child)) body) targets (selfcore_native_one_child_ALL_entries_exact child point)
    (Ne.symm returnNotChild) (selfcore_native_one_child_ALL_other_cells_are_singletons child point)
    (selfcoreNativeOneChildReturnGraph child point body returned) (subtypeListing body (fun a => returned.graph.val (some a) none))
    (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous accepted
end
section
variable {V : Type u} {Q : Type} {R : Type w}
noncomputable def selfcoreExpandedNativeReturnShooterLabels
    (vertices : FiniteListing V) {label : V → Q} {entry : Q → V}
    (entryIn : ∀ q,label (entry q)=q) (root returned : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (data : SingleEntryInflationData outer.val label entry)
    (singleton : ∀ a,label a=returned → a=entry returned) :
    LabelIso {a : V // singleEntryInflationRelation data a (entry returned)}
      {a : {a : V // a≠entry returned} //
        (selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer data singleton).graph.val (some a) none} where
  forward := fun a => ⟨⟨a.val,fun same => by
    have edge := a.property
    change singleEntryInflationRelation data a.val (entry returned) at edge
    rw [same] at edge
    exact single_entry_inflation_loopless data (entry returned) edge⟩,a.property⟩
  backward := fun a => ⟨a.val.val,a.property⟩
  left_inverse := by intro a; apply Subtype.ext; rfl
  right_inverse := by intro a; apply Subtype.ext; apply Subtype.ext; rfl
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreTowerMatrixAssembledRelation
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) {ret : Option Q}
    (frame : SelfcoreTowerExitFrame outer label entry entryIn ret) (matrices : SelfcoreTowerExitMatrices frame) : V → V → Prop :=
  singleEntryInflationRelation (selfcoreTowerReturnChoicesToInflationData vertices entryIn
    (selfcoreTowerExitMatricesToReturnChoices frame matrices))
end
section
variable {V : Type u} {Q : Type v}
theorem selfcore_tower_FULL_physical_return_row_exact_above {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q)
    (returned : Q) (frame : SelfcoreTowerExitFrame outer label entry entryIn (some returned)) (matrices : SelfcoreTowerExitMatrices frame) (loopless : Loopless outer) (singleton :
    ∀ a,label a=returned → a=entry returned) (a : V) : selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices a (entry returned) ↔ frame.above (label a) ⟨a,rfl⟩ := by
    sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def selfcoreNativeExpandedReturnRowLabels
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (entryIn : ∀ q,label (entry q)=q) (returned child : Q)
    (different : child≠returned) (loopless : Loopless outer)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (above : V → Prop)
    (eligible : ∀ a : SelfcoreTowerCell label child,above a.val → childGraph.graph.val (some a) none)
    (guard : levelActualReturnShot outer (some returned) child=true ↔ ∃ a : SelfcoreTowerCell label child,above a.val)
    (matrices : SelfcoreTowerExitMatrices
      (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard)) :
    LabelIso (Sum {q : Q // q≠child ∧ outer q returned} {a : SelfcoreTowerCell label child // above a.val})
      {a : V // selfcoreTowerMatrixAssembledRelation vertices entryIn
        (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard) matrices a (entry returned)} := by
  let frame := selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph above eligible guard
  let E := selfcoreTowerMatrixAssembledRelation vertices entryIn frame matrices
  have shot : ∀ a,E a (entry returned) ↔ frame.above (label a) ⟨a,rfl⟩ :=
    fun a => selfcore_tower_FULL_physical_return_row_exact_above vertices entryIn returned frame matrices loopless
      (singleton returned (Ne.symm different)) a
  have flags : ∀ a,frame.above (label a) ⟨a,rfl⟩ ↔
      (if label a=child then above a else outer (label a) returned) := by
    intro a
    by_cases member : label a=child
    · simp only [frame,selfcoreIndependentOneChildFrame,ite_eq_left member]
    · simp only [frame,selfcoreIndependentOneChildFrame,ite_eq_right member,Option.some.injEq]
      simp
  let forward : Sum {q : Q // q≠child ∧ outer q returned} {a : SelfcoreTowerCell label child // above a.val} → {a : V // E a (entry returned)}
    | .inl q => ⟨entry q.val,(shot _).mpr ((flags _).mpr (by
        rw [entryIn q.val,ite_eq_right q.property.1]
        exact q.property.2))⟩
    | .inr a => ⟨a.val.val,(shot _).mpr ((flags _).mpr (by
        rw [ite_eq_left a.val.property]
        exact a.property))⟩
  let backward : {a : V // E a (entry returned)} → Sum {q : Q // q≠child ∧ outer q returned} {a : SelfcoreTowerCell label child // above a.val} := fun a =>
    if member : label a.val=child then
      .inr ⟨⟨a.val,member⟩,by simpa only [ite_eq_left member] using (flags a.val).mp ((shot a.val).mp a.property)⟩
    else .inl ⟨label a.val,member,by simpa only [ite_eq_right member] using (flags a.val).mp ((shot a.val).mp a.property)⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro code
    cases code with
    | inl q =>
      have member : label (entry q.val)≠child := by simpa only [entryIn] using q.property.1
      simp only [forward,backward,dite_eq_right member]
      apply congrArg Sum.inl
      apply Subtype.ext
      exact entryIn q.val
    | inr a =>
      simp only [forward,backward,dite_eq_left a.val.property]
  · intro a
    by_cases member : label a.val=child
    · simp only [backward,dite_eq_left member,forward]
      apply Subtype.ext; rfl
    · simp only [backward,dite_eq_right member,forward]
      apply Subtype.ext
      exact (singleton (label a.val) member a.val rfl).symm
end
section
variable {V : Type u} {Q : Type} {R : Type w}
noncomputable def selfcorePhysicalRetainedShooterLabels
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q,label (entry q)=q) (child : Q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1)) :
    LabelIso {r : R // (assignment r).val<d}
      {a : SelfcoreTowerCell label child // selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val} where
  forward := fun r => ⟨(rows.forward r.val).val,r.val,rfl,r.property⟩
  backward := fun a => ⟨rows.backward ⟨a.val,by
    obtain ⟨source,same,_⟩ := a.property
    have equal : (rows.forward source).val=a.val := Subtype.ext same
    exact equal ▸ (rows.forward source).property⟩,by
      obtain ⟨source,same,optional⟩ := a.property
      have equal : rows.forward source=(⟨a.val,by
        have equalCell : (rows.forward source).val=a.val := Subtype.ext same
        exact equalCell ▸ (rows.forward source).property⟩ : {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none}) := Subtype.ext (Subtype.ext same)
      have back := (congrArg rows.backward equal).symm.trans (rows.left_inverse source)
      exact back.symm ▸ optional⟩
  left_inverse := by
    intro r
    apply Subtype.ext
    exact rows.left_inverse r.val
  right_inverse := by
    intro a
    apply Subtype.ext
    have eligible : childGraph.graph.val (some a.val) none := by
      obtain ⟨source,same,_⟩ := a.property
      have equal : (rows.forward source).val=a.val := Subtype.ext same
      exact equal ▸ (rows.forward source).property
    exact congrArg (fun row : {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none} => row.val) (rows.right_inverse ⟨a.val,eligible⟩)
end
section

theorem selfcore_M_histogram_row_count_exact_source_q {V : Type} (vertices : FiniteListing V) (E : V → V → Prop) (child ret : V) : (selfcoreMHistogramRows vertices E child
    ret).elements.length=(flatMarkedPhysicalMSourceKey vertices E child ret).1 := by sorry
end
section

noncomputable def selfcorePrimitiveMCurrentShooterLabels {Q : Type} (targets : FiniteListing Q)
    (outer : Q → Q → Prop) (child returned : Q) :
    LabelIso (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1)
      {q : Q // q≠child ∧ outer q returned} :=
  equalSizeLabelIso (finListing (flatMarkedPhysicalMSourceKey targets outer child returned).1)
    (selfcoreMHistogramRows targets outer child returned)
    ((fin_listing_length _).trans (selfcore_M_histogram_row_count_exact_source_q targets outer child returned).symm)
end
section
variable {V : Type u} {Q : Type} {R : Type w}
noncomputable def selfcoreNativePhysicalShooterJoin
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (returned child : Q) (different : child≠returned) (loopless : Loopless outer)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard)) :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1)
      {r : R // (assignment r).val<d})
      {a : V // selfcoreTowerMatrixAssembledRelation vertices entryIn (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices a (entry returned)} := by
  let current := selfcorePrimitiveMCurrentShooterLabels targets outer child returned
  let retained := selfcorePhysicalRetainedShooterLabels entryIn child childGraph rows d assignment
  let physical := selfcoreNativeExpandedReturnRowLabels vertices entryIn returned child different loopless singleton childGraph
    (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment) (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard matrices
  let forward := fun (source : Sum (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1) {r : R // (assignment r).val<d}) => physical.forward (match source with
    | .inl q => .inl (current.forward q)
    | .inr r => .inr (retained.forward r))
  let backward : _ → Sum (Fin (flatMarkedPhysicalMSourceKey targets outer child returned).1) {r : R // (assignment r).val<d} := fun a => match physical.backward a with
    | .inl q => .inl (current.backward q)
    | .inr r => .inr (retained.backward r)
  refine ⟨forward,backward,?_,?_⟩
  · intro source
    cases source with
    | inl q => simp only [forward,backward,physical.left_inverse,current.left_inverse]
    | inr r => simp only [forward,backward,physical.left_inverse,retained.left_inverse]
  · intro a
    cases same : physical.backward a with
    | inl q => simpa only [forward,backward,same,current.right_inverse] using physical.right_inverse a
    | inr r => simpa only [forward,backward,same,retained.right_inverse] using physical.right_inverse a
end
section
variable {V : Type u} {Q : Type} {R : Type w}
noncomputable def selfcoreNativeRecursiveShooterLabels
    {label : V → Q} {entry : Q → V} (root returned child : Q) (seeds : Q → Prop)
    (outer : LevelMarkedFlatGraph Q root seeds (some returned))
    (vertices : FiniteListing V) (targets : FiniteListing Q) (entryIn : ∀ q,label (entry q)=q)
    (different : child≠returned)
    (singleton : ∀ q,q≠child → ∀ a,label a=q → a=entry q)
    (childGraph : SelfcoreTowerReturnGraph (SelfcoreTowerCell label child) ⟨entry child,entryIn child⟩)
    (rows : LabelIso R {a : SelfcoreTowerCell label child // childGraph.graph.val (some a) none})
    (d : Nat) (assignment : R → Fin (d+1))
    (guard : levelActualReturnShot outer.val (some returned) child=true ↔
      ∃ a : SelfcoreTowerCell label child,selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val)
    (matrices : SelfcoreTowerExitMatrices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard)) :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey targets outer.val child returned).1)
      {r : R // (assignment r).val<d})
      {a : {a : V // a≠entry returned} // (selfcoreNativeExpandedReturnGraph vertices entryIn root returned seeds outer (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices))
      (singleton returned (Ne.symm different))).graph.val (some a) none} := by
  let physical := selfcoreNativePhysicalShooterJoin vertices targets entryIn returned child different outer.property.loopless singleton childGraph rows d assignment guard matrices
  let native := selfcoreExpandedNativeReturnShooterLabels vertices entryIn root returned seeds outer (selfcoreTowerReturnChoicesToInflationData vertices entryIn
      (selfcoreTowerExitMatricesToReturnChoices (selfcoreIndependentOneChildFrame vertices entryIn (some returned) child singleton childGraph
        (selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment)
        (fun a above => by
          obtain ⟨source,same,_⟩ := above
          have equal : (rows.forward source).val=a := Subtype.ext same
          exact equal ▸ (rows.forward source).property) guard) matrices))
    (singleton returned (Ne.symm different))
  refine ⟨fun a => native.forward (physical.forward a),fun a => physical.backward (native.backward a),?_,?_⟩
  · intro a; exact (congrArg physical.backward (native.left_inverse (physical.forward a))).trans (physical.left_inverse a)
  · intro a; exact (congrArg native.forward (physical.right_inverse (native.backward a))).trans (native.right_inverse a)
end
section

noncomputable def selfcoreIndependentCountedReturnStepShooterLabels
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d)) :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d})
      {a : {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} //
        (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val (some a) none} := by
  let vertices := (sumListing (subtypeListing targets (fun q => q≠child)) body)
  let entryIn := (selfcore_native_one_child_ALL_entries_exact child point)
  let childGraph := (selfcoreNativeOneChildReturnGraph child point body returned)
  let rows := (selfcoreNativeOneChildShooterLabels child point body returned)
  let singleton := selfcore_native_one_child_ALL_other_cells_are_singletons child point
  let outer := (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let frame := (selfcorePhysicalBranchNativeFrame (sumListing (subtypeListing targets (fun q => q≠child)) body) (selfcore_native_one_child_ALL_entries_exact child point) (some r) child
      (selfcore_native_one_child_ALL_other_cells_are_singletons child point) (selfcoreNativeOneChildReturnGraph child point body returned)
      (subtypeListing body (fun a => returned.graph.val (some a) none)) (selfcoreNativeOneChildShooterLabels child point body returned) d assignment previous
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
      (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 accepted)
  let above := selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment
  have flags : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,frame.above child a ↔ above a.val := by
    intro a
    simp only [frame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,ite_true,above]
    rfl
  have eligible : ∀ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,above a.val → childGraph.graph.val (some a) none := by
    intro a retained
    obtain ⟨source,same,_⟩ := retained
    have equal : (rows.forward source).val=a := Subtype.ext same
    exact equal ▸ (rows.forward source).property
  have guard : levelActualReturnShot outer.val (some r) child=true ↔ ∃ a : SelfcoreTowerCell (selfcoreNativeOneChildLabel child) child,above a.val := by
    constructor
    · intro shot
      obtain ⟨q,same,arc⟩ := of_decide_eq_true shot
      obtain ⟨a,covered⟩ := frame.returnCovered child q same arc
      exact ⟨a,(flags a).mp covered⟩
    · rintro ⟨a,retained⟩
      exact decide_eq_true (frame.aboveSupported child a ((flags a).mpr retained))
  let matrices := (selfcoreIndependentCountedReturnStepMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted).forward matrix
  exact selfcoreNativeRecursiveShooterLabels h r child (fun q => q=child) outer vertices targets entryIn
    (Ne.symm returnNotChild) singleton childGraph rows d assignment guard matrices
end
section

noncomputable def selfcoreLiteralMLevelKey (level : SelfcoreLiteralMLevel) : StandaloneValidHeaderFMMP2bMKey :=
  flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩
end
section

noncomputable def selfcoreLiteralMLevelFrame (level : SelfcoreLiteralMLevel) : List Nat × Nat :=
  ([(selfcoreLiteralMLevelKey level).1,(selfcoreLiteralMLevelKey level).2.1],(selfcoreLiteralMLevelKey level).2.2)
end
section

noncomputable def selfcoreLiteralNativeChainChoice (level : SelfcoreLiteralMLevel)
    (remaining : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (remaining.length+2)) : Type :=
  (_current : Fin (selfcoreLiteralMLevelKey level).1 → Fin (remaining.length+1)) ×
    {_matrix : ExitLiftEdges (Fin (selfcoreLiteralMLevelKey level).2.2)
      {a : state.carrier // state.returned.graph.val (some a) none}
      (fun a => ¬ (state.assignment a).val<remaining.length+1) //
      standaloneValidHeaderSelfcoreReverseGuard
        (((selfcoreLiteralMLevelKey level).1 :: [(selfcoreLiteralMLevelKey level).2.1],
          (selfcoreLiteralMLevelKey level).2.2)::remaining.map selfcoreLiteralMLevelFrame)
        (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
          (fun a => (state.assignment a).val<remaining.length+1))=true}
end
section
variable {R : Type u} {D : Type u} {C : Type v}
def selfcorePhysicalReverseRetainedAssignment (d : Nat) (assignment : R → Fin (d+1))
    (a : {a : R // (assignment a).val<d}) : Fin d := ⟨(assignment a.val).val,a.property⟩
end
section

noncomputable def selfcoreLiteralNativeChainAdvance (level : SelfcoreLiteralMLevel)
    (remaining : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) : SelfcoreNativeChainState (remaining.length+1) := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have childDifferent : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have returnDifferent : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have returnNotChild : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  have accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val child r
    have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guarded := choice.snd.property
    change standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.1],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
    rw [shotKey] at guarded
    exact guarded

  let returned := selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val
  let vertices := subtypeListing (sumListing (subtypeListing (finListing (level.size+3)) (fun q => q≠child)) state.vertices)
    (fun a => a≠selfcoreNativeOneChildEntry child state.point r)
  let labels := selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val
  let mark : {a : SelfcoreNativeOneChildCarrier (Fin (level.size+3)) child state.carrier // a≠selfcoreNativeOneChildEntry child state.point r} :=
    ⟨Sum.inr state.mark,by simp [selfcoreNativeOneChildEntry,returnNotChild]⟩
  exact ⟨_,vertices,_,mark,returned,fun a => Sum.elim choice.fst
    (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) (labels.backward a)⟩
end
section

noncomputable def SelfcoreLiteralNativeChainCode : (levels : List SelfcoreLiteralMLevel) →
    SelfcoreNativeChainState (levels.length+1) → Type
  | [],_state => Unit
  | level::remaining,state =>
    (choice : selfcoreLiteralNativeChainChoice level remaining state) ×
      SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice)
termination_by structural levels => levels
end
section

noncomputable def selfcoreLiteralNativeChainProduce : (levels : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState (levels.length+1)) → SelfcoreLiteralNativeChainCode levels state → SelfcoreNativeChainState 1
  | [],state,_code => state
  | level::remaining,state,code =>
    selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
termination_by structural levels => levels
end
section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state)
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
  (matrix : ExitLiftEdges
    (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,by omega⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
  (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
  (fat : ∃ a : state.carrier,a≠state.mark)
theorem different : (⟨1,by omega⟩ : Fin (size+2))≠⟨0,by omega⟩ := by sorry
end
section
variable {V : Type u}
theorem reach_mono {E F : V → V → Prop} {a b : V} (incl : ∀ u v, E u v → F u v) (h : Reach E a b) : Reach F a b := by sorry
end
section
variable {V : Type u}
def canonicalElectionSCCAssembly (E : V → V → Prop) (loopless : Loopless E) : ElectionSCCAssembly V where
  partition := sccSetoid E
  regions C := ⟨componentRelation E C, component_relation_strong E C, fun v => loopless v.val⟩
  cross a b := E a b ∧ ¬ SameSCC E a b
  cross_outside _ _ edge := edge.2
  cross_acyclic := by
    have included : ∀ C D, BlockCross (fun a b => E a b ∧ ¬ SameSCC E a b) (componentOf E) C D →
        Condensation E C D := by
      rintro C D ⟨different, a, b, aMember, bMember, edge⟩
      exact ⟨different, a, b, aMember, bMember, edge.1⟩
    intro C D edge back
    exact condensation_acyclic E C D (included C D edge) (reach_mono included back)
end
section
variable {V : Type u}
theorem election_assembly_loopless (data : ElectionSCCAssembly V) : Loopless data.relation := by sorry
end
section
variable {V : Type u}
theorem canonical_election_assembly_roundtrip (data : ElectionSCCAssembly V) : canonicalElectionSCCAssembly data.relation (election_assembly_loopless data) = data := by sorry
end
section
variable {V : Type u}
abbrev ElectionUnderlyingGraph (V : Type u) := {E : V → V → Prop // Loopless E}
end
section
variable {V : Type u}
def electionAssemblyUnderlying (data : ElectionSCCAssembly V) : ElectionUnderlyingGraph V :=
  ⟨data.relation, election_assembly_loopless data⟩
end
section
variable {V : Type u}
def electionUnderlyingAssembly (graph : ElectionUnderlyingGraph V) : ElectionSCCAssembly V :=
  canonicalElectionSCCAssembly graph.val graph.property
end
section
variable {V : Type u}
noncomputable def electionUnderlyingListing (vertices : FiniteListing V) :
    FiniteListing (ElectionUnderlyingGraph V) := subtypeListing (relationListing vertices.elements vertices.complete) _
end
section
variable {V : Type u}
noncomputable def electionAssemblyListing (vertices : FiniteListing V) : FiniteListing (ElectionSCCAssembly V) :=
  listingFromCover ((electionUnderlyingListing vertices).elements.map electionUnderlyingAssembly) (fun data =>
    List.mem_map.mpr ⟨electionAssemblyUnderlying data, (electionUnderlyingListing vertices).complete _,
      canonical_election_assembly_roundtrip data⟩)
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionUnderlyingSCCAssemblyListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (FixedElectionUnderlyingSCCAssembly permutation) :=
  subtypeListing (electionAssemblyListing vertices) _
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
theorem actual_fixed_election_ENTIRE_original_graph_two_color_orbit_sum (vertices : FiniteListing V) (permutation : LabelIso V V) : (finiteCardinality ⟨fixedElectionGraphListing
    vertices .every permutation⟩ : Int)= ((fixedElectionUnderlyingSCCAssemblyListing vertices permutation).elements.map (fun data => fixedElectionSCCOrbitMarkingSum vertices
    permutation data.val ((election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property))).sum := by sorry
end
section
variable {V : Type u}
abbrev ElectionPartitionCrossGraph (partition : Setoid V) :=
  {cross : V → V → Prop // (∀ a b, cross a b → ¬ partition.r a b) ∧
    Acyclic (BlockCross cross (Quotient.mk partition))}
end
section
variable {V : Type u}
def ElectionMarkedCrossSources (partition : Setoid V) (marked : Quotient partition → Prop)
    (cross : ElectionPartitionCrossGraph partition) : Prop :=
  ∀ C, marked C → Source (BlockCross cross.val (Quotient.mk partition)) C
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
abbrev FixedElectionPartitionCrossGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :=
  {cross : ElectionPartitionCrossGraph partition.val // electionRelationFixed permutation cross.val}
end
section
variable {V : Type u} {W : Type w}
def strongSetAtomStep {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (loops : Bool) (C : Quotient partition.val) :
    StrongSetAtom (PartitionBlock partition.val C) loops →
      StrongSetAtom (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward C)) loops :=
  strongSetTransportAtom (equivariantPartitionFiberStep partition C)
end
section
variable {V : Type u} {W : Type w}
abbrev StrongSetAtomSection {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (loops : Bool) :=
  EquivariantSection (equivariantPartitionBlockPermutation partition)
    (fun C => StrongSetAtom (PartitionBlock partition.val C) loops) (strongSetAtomStep partition loops)
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
theorem fixed_election_marked_cross_ENTIRE_actual_source_orbits_iff {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection
    partition false) (cross : FixedElectionPartitionCrossGraph partition) (marked : StrongSetBlockOrbit partition → Prop) : ElectionMarkedCrossSources partition.val (fun C =>
    marked (permutationOrbitOf (equivariantPartitionBlockPermutation partition) C)) cross.val ↔ ∀ orbit,marked orbit → Source (PermutationOrbitRelation (BlockCross cross.val.val
    (Quotient.mk partition.val)) (equivariantPartitionBlockPermutation partition)) orbit := by sorry
end
section
variable {V : Type u}
abbrev ElectionMarkedCrossGraph (partition : Setoid V) (marked : Quotient partition → Prop) :=
  {cross : ElectionPartitionCrossGraph partition // ElectionMarkedCrossSources partition marked cross}
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
abbrev FixedElectionMarkedCrossGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :=
  {cross : ElectionMarkedCrossGraph partition.val marked.val // electionRelationFixed permutation cross.val.val}
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
abbrev ReturnFixedValidHeader (permutation : LabelIso V V) (E : V → V → Prop) :=
  {h : ValidHeader E // permutation.forward h.val=h.val}
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def returnFixedValidHeaderListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (E : V → V → Prop) : FiniteListing (ReturnFixedValidHeader permutation E) :=
  subtypeListing (validHeaderListing vertices E) _
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def returnFixedValidHeaderNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (E : V → V → Prop) : Nat :=
  finiteCardinality ⟨returnFixedValidHeaderListing vertices permutation E⟩
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def electionIndependentMarkedReturnProduct (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : StrongSetBlockOrbit partition → Prop) : Int :=
  ((subtypeListing (equivariantPartitionBlockOrbitListing vertices partition) marked).elements.map (fun orbit =>
    (if StrongElectionModeValid .every (regions.val (strongSetOrbitBase partition orbit.val)).val then (1 : Int) else 0) -
      (returnFixedValidHeaderNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit.val))
        (strongSetOrbitReturn vertices partition orbit.val) (regions.val (strongSetOrbitBase partition orbit.val)).val : Int))).prod
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
def electionWholeOrbitBlockMarks {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : StrongSetBlockOrbit partition → Prop) : InvariantPredicate (equivariantPartitionBlockPermutation partition) :=
  (invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).backward marked
end
section
variable {V : Type u}
def electionPartitionAssembly (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (cross : ElectionPartitionCrossGraph partition) : ElectionSCCAssembly V :=
  ⟨partition, regions, cross.val, cross.property.1, cross.property.2⟩
end
section
variable {V : Type u}
abbrev StrongSetCovariantAtoms {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (loops : Bool) :=
  {atoms : StrongSetAtoms partition.val loops // ∀ C (x y : PartitionBlock partition.val C),
    (atoms C).val x y ↔
      (atoms ((equivariantPartitionBlockPermutation partition).forward C)).val
        ((equivariantPartitionFiberStep partition C).forward x)
        ((equivariantPartitionFiberStep partition C).forward y)}
end
section
variable {V : Type u} {W : Type w}
theorem strong_set_covariance_section_iff {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) (atoms : StrongSetAtoms partition.val loops)
    : (∀ C (x y : PartitionBlock partition.val C), (atoms C).val x y ↔ (atoms ((equivariantPartitionBlockPermutation partition).forward C)).val ((equivariantPartitionFiberStep
    partition C).forward x) ((equivariantPartitionFiberStep partition C).forward y)) ↔ (∀ C, strongSetAtomStep partition loops C (atoms C) = atoms
    ((equivariantPartitionBlockPermutation partition).forward C)) := by sorry
end
section
variable {V : Type u} {W : Type w}
def strongSetSectionLabels {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (loops : Bool) : LabelIso (StrongSetCovariantAtoms partition loops) (StrongSetAtomSection partition loops) where
  forward atoms := ⟨atoms.val, (strong_set_covariance_section_iff partition loops atoms.val).mp atoms.property⟩
  backward coherent := ⟨coherent.val, (strong_set_covariance_section_iff partition loops coherent.val).mpr coherent.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl
end
section
variable {V : Type u}
abbrev StrongSetEquivariantData (permutation : LabelIso V V) (loops : Bool) :=
  Sigma (fun partition : EquivariantSetPartition permutation => StrongSetCovariantAtoms partition loops)
end
section
variable {V : Type u}
def strongSetEquivariantUnderlying {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetEquivariantData permutation loops) : StrongSetAssembly V loops :=
  ⟨data.fst.val, data.snd.val⟩
end
section
variable {V : Type u}
theorem strong_set_covariance_invariant {permutation : LabelIso V V} {loops : Bool} (data : StrongSetEquivariantData permutation loops) : PermutationInvariant permutation
    (strongSetEquivariantUnderlying data).relation := by sorry
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
def fixedElectionAssemblyFromIndependent {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (cross : FixedElectionPartitionCrossGraph partition) : FixedElectionUnderlyingSCCAssembly permutation := by
  let data := electionPartitionAssembly partition.val regions.val cross.val
  refine ⟨data,partition.property,?_,cross.property⟩
  exact strong_set_covariance_invariant
    ⟨partition,(strongSetSectionLabels partition false).backward regions⟩
end
section
variable {V : Type u}
noncomputable def strongSetBlockCycleLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  (finitePermutationCycleLabels (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition)).symm
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
abbrev FixedElectionSCCWholeOrbitHeaders (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :=
  {headers : (k : Fin (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit)) →
      ElectionAcceptedHeader data ((strongSetBlockCycleLabels vertices
        (fixedElectionSCCPartition permutation data fixed)).forward ⟨orbit,k⟩) //
    ∀ k,(headers ((cyclicPermutation (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit)
      (finite_orbit_period_positive (quotientListing vertices data.partition)
        (equivariantPartitionBlockPermutation (fixedElectionSCCPartition permutation data fixed)) orbit)).forward k)).val.val.val=
      permutation.forward (headers k).val.val.val}
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionSCCWholeOrbitHeaderListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed)) :
    FiniteListing (FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit) :=
  subtypeListing (generalPiListing
    (finListing (StrongSetBlockCyclePeriod vertices (fixedElectionSCCPartition permutation data fixed) orbit))
    (fun k => electionAcceptedHeaderListing vertices data ((strongSetBlockCycleLabels vertices
      (fixedElectionSCCPartition permutation data fixed)).forward ⟨orbit,k⟩))) _
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionSCCUnmarkedWholeHeaderListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) → Prop) :
    FiniteListing ((orbit : {orbit : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) // ¬ marked orbit}) →
      FixedElectionSCCWholeOrbitHeaders vertices permutation data fixed orbit.val) :=
  generalPiListing (subtypeListing (fixedElectionSCCOrbitListing vertices permutation data fixed) (fun orbit => ¬ marked orbit))
    (fun orbit => fixedElectionSCCWholeOrbitHeaderListing vertices permutation data fixed orbit.val)
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionSCCPhysicalColoredWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionSCCAssembly V) (fixed : electionRelationFixed permutation data.relation)
    (marked : StrongSetBlockOrbit (fixedElectionSCCPartition permutation data fixed) → Prop) : Int :=
  ((subtypeListing (fixedElectionSCCOrbitListing vertices permutation data fixed) marked).elements.map
    (fun orbit => fixedElectionSCCOrbitSourceCorrection vertices permutation data fixed orbit.val)).prod *
    (finiteCardinality ⟨fixedElectionSCCUnmarkedWholeHeaderListing vertices permutation data fixed marked⟩ : Int)
end
section
variable {V : Type u}
abbrev ElectionUnmarkedAcceptedSystem (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (cross : ElectionMarkedCrossGraph partition marked) :=
  ∀ C : {C : Quotient partition // ¬ marked C},
    ElectionAcceptedHeader (electionPartitionAssembly partition regions cross.val) C.val
end
section
variable {V : Type u}
abbrev ElectionUnmarkedHeaderSystem (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) :=
  ∀ C : {C : Quotient partition // ¬ marked C}, ValidHeader (regions C.val).val
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
def electionUnmarkedHeadersCovariant {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : ElectionPartitionRegions partition.val)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (headers : ElectionUnmarkedHeaderSystem partition.val regions marked.val) : Prop :=
  ∀ C,(headers ((invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) marked)).forward C)).val.val=
      permutation.forward (headers C).val.val
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
abbrev FixedElectionUnmarkedAcceptedSystem {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (cross : FixedElectionMarkedCrossGraph partition marked) :=
  {headers : ElectionUnmarkedAcceptedSystem partition.val regions.val marked.val cross.val //
    electionUnmarkedHeadersCovariant partition regions.val marked (fun C => (headers C).val)}
end
section
variable {V : Type u}
noncomputable def electionUnmarkedAcceptedSystemListing (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (cross : ElectionMarkedCrossGraph partition marked) :
    FiniteListing (ElectionUnmarkedAcceptedSystem partition regions marked cross) :=
  generalPiListing (subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C))
    (fun C => electionAcceptedHeaderListing vertices (electionPartitionAssembly partition regions cross.val) C.val)
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def fixedElectionUnmarkedAcceptedSystemListing (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (regions : StrongSetAtomSection partition false)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition))
    (cross : FixedElectionMarkedCrossGraph partition marked) :
    FiniteListing (FixedElectionUnmarkedAcceptedSystem partition regions marked cross) :=
  subtypeListing (electionUnmarkedAcceptedSystemListing vertices partition.val regions.val marked.val cross.val) _
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
theorem fixed_election_marked_source_cross_ENTIRE_independent_physical_weight (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : StrongSetAtomSection partition false) (marked : StrongSetBlockOrbit partition → Prop)
    (cross : FixedElectionMarkedCrossGraph partition (electionWholeOrbitBlockMarks partition marked)) :
    let data := fixedElectionAssemblyFromIndependent partition regions ⟨cross.val.val,cross.property⟩
    let fixed := (election_assembly_fixed_ENTIRE_original_partition_internal_cross_iff permutation data.val).mpr data.property
    fixedElectionSCCPhysicalColoredWeight vertices permutation data.val fixed marked=
      electionIndependentMarkedReturnProduct vertices partition regions marked *
        (finiteCardinality ⟨fixedElectionUnmarkedAcceptedSystemListing vertices partition regions
          (electionWholeOrbitBlockMarks partition marked) cross⟩ : Int) := by sorry
end
section
variable {V : Type u} {I : Type v}
def complementHeaderOwner (owner : V → I) (selected : I → Prop) :
    {v // ¬ selected (owner v)} → {i // ¬ selected i} := fun v => ⟨owner v.val, v.property⟩
end
section
variable {V : Type u} {I : Type v}
def ownerPullbackInvariantPredicate (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) : InvariantPredicate tailPermutation :=
  ⟨fun v => selected.val (owner v), fun v => by
    change selected.val (owner v) ↔ selected.val (owner (tailPermutation.forward v))
    rw [commutes]
    exact selected.property (owner v)⟩
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
def electionSourceTailSelection {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : InvariantPredicate permutation :=
  ownerPullbackInvariantPredicate (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
    (fun _ => rfl) selected
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
noncomputable def headerCrossListing {V : Type u} {C : Type v}
    (tails : FiniteListing V) (heads : FiniteListing C) : FiniteListing (V → C → Prop) :=
  let pairs := productListing tails heads
  let predicates := predicateListing pairs.elements pairs.complete
  listingFromCover (predicates.elements.map (fun bits tail head => bits (tail, head))) (by
    intro edges
    exact List.mem_map.mpr ⟨fun pair => edges pair.fst pair.snd, predicates.complete _, rfl⟩)
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
noncomputable def acyclicHeaderGraphListing {V : Type u} {C : Type v}
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) :
    FiniteListing (AcyclicHeaderGraph owner) := subtypeListing (headerCrossListing tails heads) _
end
section
variable {A : Type u} {B : Type w} {I : Type v} {J : Type z}
noncomputable def equivariantAcyclicHeaderGraphListing (tails : FiniteListing B) (heads : FiniteListing J)
    (owner : B → J) (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J) :
    FiniteListing (EquivariantAcyclicHeaderGraph owner tailPermutation headPermutation) :=
  subtypeListing (acyclicHeaderGraphListing tails heads owner) _
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def electionActualRemainingHeaderCoreCount (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : Nat :=
  let tailSelection := electionSourceTailSelection partition selected
  finiteCardinality ⟨equivariantAcyclicHeaderGraphListing
    (subtypeListing vertices (fun v => ¬ selected.val (Quotient.mk partition.val v)))
    (subtypeListing (quotientListing vertices partition.val) (fun C => ¬ selected.val C))
    (complementHeaderOwner (Quotient.mk partition.val) selected.val)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation tailSelection))
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected))⟩
end
section
variable {I : Type u} {J : Type w}
def CycleEdgeKernel (left : FiniteListing I) (right : FiniteListing J)
    (leftSizes : I → Nat) (rightSizes : J → Nat) : Nat :=
  ((productListing left right).elements.map (fun pair => Nat.gcd (leftSizes pair.fst) (rightSizes pair.snd))).sum
end
section
variable {A : Type u} {V : Type u} {W : Type w}
noncomputable def PermutationOrbitCrossKernel (left : FiniteListing V) (right : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) : Nat :=
  CycleEdgeKernel (permutationOrbitListing left first) (permutationOrbitListing right second)
    (PermutationOrbitLength left first) (PermutationOrbitLength right second)
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def electionActualSourceCrossExponent (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : Nat :=
  let tailSelection := electionSourceTailSelection partition selected
  let selectedTails := subtypeListing vertices tailSelection.val
  let remainingHeads := subtypeListing (quotientListing vertices partition.val) (fun C => ¬ selected.val C)
  let selectedPermutation := invariantSubsetPermutation permutation tailSelection
  let remainingPermutation := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selected)
  PermutationOrbitCrossKernel selectedTails remainingHeads selectedPermutation remainingPermutation
end
section
variable {V : Type u} {W : Type w} {C : Type v} {D : Type z}
abbrev MarkedSourceHeaderGraph (owner : V → C) (required : C → Prop) :=
  {graph : AcyclicHeaderGraph owner // ∀ head, required head → Source (headerCondensation owner graph.val) head}
end
section
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z}
abbrev EquivariantMarkedSourceHeaderGraph (owner : V → I) (required : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) :=
  {graph : MarkedSourceHeaderGraph owner required // ∀ v i,
    graph.val.val v i ↔ graph.val.val (tailPermutation.forward v) (headPermutation.forward i)}
end
section
variable {V : Type u} {W : Type w} {C : Type v} {D : Type z}
noncomputable def markedSourceHeaderGraphListing (tails : FiniteListing V) (heads : FiniteListing C)
    (owner : V → C) (required : C → Prop) : FiniteListing (MarkedSourceHeaderGraph owner required) :=
  subtypeListing (acyclicHeaderGraphListing tails heads owner) _
end
section
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z}
noncomputable def equivariantMarkedSourceHeaderGraphListing (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (required : I → Prop) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) :
    FiniteListing (EquivariantMarkedSourceHeaderGraph owner required tailPermutation headPermutation) :=
  subtypeListing (markedSourceHeaderGraphListing tails heads owner required) _
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
theorem fixed_election_ENTIRE_actual_marked_source_header_gcd_factor (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing vertices (quotientListing
    vertices partition.val) (Quotient.mk partition.val) selected.val permutation (equivariantPartitionBlockPermutation partition)⟩= electionActualRemainingHeaderCoreCount vertices
    partition selected * 2 ^ electionActualSourceCrossExponent vertices partition selected := by sorry
end
section
variable {V : Type u}
noncomputable def EquivariantPartitionAcyclicCoreNumber (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  finiteCardinality ⟨equivariantAcyclicHeaderGraphListing vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)⟩
end
section
variable {V : Type u} {A : Type u} {B : Type w}
noncomputable def EquivariantPartitionRegionNumber (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  finiteCardinality ⟨equivariantPartitionRegionFamilyListing vertices partition⟩
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def electionActualReturnOrbitContentProduct (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (marked : StrongSetBlockOrbit partition → Prop) : Int :=
  ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
    if marked orbit then
      (actualAllValidStrongFixedNumber (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (strongSetOrbitReturn vertices partition orbit) : Int) -
        (finiteCardinality ⟨pointedEquivariantRegionListing
          (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
          (strongSetOrbitReturn vertices partition orbit)⟩ : Int)
    else (finiteCardinality ⟨pointedEquivariantRegionListing
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (strongSetOrbitReturn vertices partition orbit)⟩ : Int))).prod
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u}
noncomputable def electionSplitPhysicalCrossExponent (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (remaining : EquivariantSetPartition (invariantSubsetPermutation permutation
      (complementInvariantPredicate permutation selected))) : Nat :=
  OrbitInventoryEdgeKernel (subtypeListing vertices selected.val).elements.length
    (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
    (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) remaining)
end
section
variable {V : Type u}
abbrev EquivariantMarkedPartitionSplit (permutation : LabelIso V V) :=
  Sigma (fun selected : InvariantPredicate permutation =>
    EquivariantSetPartition (invariantSubsetPermutation permutation selected) ×
      EquivariantSetPartition (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
end
section
variable {V : Type u}
noncomputable def equivariantMarkedPartitionSplitListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantMarkedPartitionSplit permutation) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun selected =>
    productListing (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))
end
section
variable {V : Type u} {W : Type w}
variable {V : Type u} {W : Type w}
theorem actual_fixed_election_ENTIRE_original_graph_marked_B_core_inventory_formula (vertices : FiniteListing V) (permutation : LabelIso V V) : (finiteCardinality
    ⟨fixedElectionGraphListing vertices .every permutation⟩ : Int) = ((equivariantMarkedPartitionSplitListing vertices permutation).elements.map (fun data =>
    electionActualReturnOrbitContentProduct (subtypeListing vertices data.fst.val) data.snd.fst (fun _ => True) * (EquivariantPartitionRegionNumber (subtypeListing vertices (fun v
    => ¬ data.fst.val v)) data.snd.snd * EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Nat) * (2 ^
    electionSplitPhysicalCrossExponent vertices permutation data.fst data.snd.snd : Nat))).sum := by sorry
end
section
variable {V : Type u}
structure ParentForest (V : Type u) (selected : V → Prop) where
  parent : V → V
  fixed : ∀ v, ¬ selected v → parent v = v
  acyclic : Acyclic (fun a b => selected b ∧ a = parent b)
end
section

abbrev ElectionT2EqParentForest {V : Type} (permutation : LabelIso V V) (selected : V→Prop) :=
  {forest : ParentForest V selected // ∀ v,forest.parent (permutation.forward v)=permutation.forward (forest.parent v)}
end
section
variable {V : Type u}
abbrev ParentForestCode (V : Type u) (selected : V → Prop) :=
  {parent : V → V // (∀ v, ¬ selected v → parent v = v) ∧
    Acyclic (fun a b => selected b ∧ a = parent b)}
end
section
variable {V : Type u}
def codeToForest {selected : V → Prop} (code : ParentForestCode V selected) : ParentForest V selected :=
  ⟨code.val, code.property.1, code.property.2⟩
end
section
variable {V : Type u}
def forestToCode {selected : V → Prop} (forest : ParentForest V selected) : ParentForestCode V selected :=
  ⟨forest.parent, forest.fixed, forest.acyclic⟩
end
section
variable {V : Type u}
theorem forest_code_forest {selected : V → Prop} (forest : ParentForest V selected) : codeToForest (forestToCode forest) = forest := by sorry
end
section
variable {V : Type u}
noncomputable def parentForestListing (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (ParentForest V selected) :=
  let codes : FiniteListing (ParentForestCode V selected) :=
    subtypeListing (functionListing vertices vertices (Classical.choose proper)) _
  listingFromCover (codes.elements.map codeToForest) (fun forest =>
    List.mem_map.mpr ⟨forestToCode forest, codes.complete _, forest_code_forest forest⟩)
end
section

noncomputable def electionT2EqActualParentForestListing {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : V→Prop) (proper : ∃ root,¬selected root) : FiniteListing (ElectionT2EqParentForest permutation selected) :=
  subtypeListing (parentForestListing vertices selected proper) _
end
section

abbrev ElectionT2EqOriginalFixedSomeStrongGraph {V : Type} (permutation : LabelIso V V) :=
  {graph : SomewhereStrongGraph V // PermutationInvariant permutation graph.val.val}
end
section
variable {V : Type u} {W : Type w}
def UniquePredecessor (E : V → V → Prop) (u v : V) : Prop :=
  E u v ∧ u ≠ v ∧ ∀ x, E x v → x = u ∨ x = v
end
section

abbrev ElectionT2EqOriginalFixedSelectedSomeStrongGraph {V : Type} (permutation : LabelIso V V) (selected : V→Prop) :=
  {graph : ElectionT2EqOriginalFixedSomeStrongGraph permutation //
    ∀ v,selected v→∃ parent,UniquePredecessor graph.val.val.val parent v}
end
section

noncomputable def electionT2EqOriginalFixedSomeStrongListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionT2EqOriginalFixedSomeStrongGraph permutation) :=
  subtypeListing (somewhereStrongGraphListing vertices) _
end
section

noncomputable def electionT2EqOriginalFixedSelectedSomeStrongListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : V→Prop) :
    FiniteListing (ElectionT2EqOriginalFixedSelectedSomeStrongGraph permutation selected) :=
  subtypeListing (electionT2EqOriginalFixedSomeStrongListing vertices permutation) _
end
section
variable {V : Type u}
def ParentForestArc {selected : V → Prop} (forest : ParentForest V selected) (a b : V) : Prop :=
  selected b ∧ a = forest.parent b
end
section
variable {V : Type u}
def SelectedForestLeaf {selected : V → Prop} (forest : ParentForest V selected) (v : V) : Prop :=
  selected v ∧ ∀ w, ¬ ParentForestArc forest v w
end
section

theorem election_t2_optional_ENTIRE_original_selected_LEAF_predicate_IS_invariant {V : Type} (permutation : LabelIso V V) (selected : V→Prop) (selectedAction : ∀ v,selected
    v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected) (v : V) : SelectedForestLeaf forest.val v ↔ SelectedForestLeaf forest.val
    (permutation.forward v) := by sorry
end
section

noncomputable def electionT2ActualLeafPredicate {V : Type} (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected) : InvariantPredicate permutation :=
  ⟨SelectedForestLeaf forest.val,election_t2_optional_ENTIRE_original_selected_LEAF_predicate_IS_invariant permutation selected selectedAction forest⟩
end
section

abbrev ElectionT2ActualLeafOrbit {V : Type} (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected) :=
  {orbit : PermutationOrbit permutation // (invariantPredicateOrbitLabels permutation).forward
    (electionT2ActualLeafPredicate permutation selected selectedAction forest) orbit}
end
section

noncomputable def electionT2ActualLeafOrbitListing {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected) :
    FiniteListing (ElectionT2ActualLeafOrbit permutation selected selectedAction forest) :=
  subtypeListing (permutationOrbitListing vertices permutation) _
end
section
variable {V : Type u}
abbrev ForestRoot {selected : V → Prop} (_forest : ParentForest V selected) := {r : V // ¬ selected r}
end
section

def electionT2EqActualForestRootAction {V : Type} (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ParentForest V selected) :
    LabelIso (ForestRoot forest) (ForestRoot forest) :=
  invariantSubsetPermutation permutation ⟨fun v => ¬selected v,fun v => not_congr (selectedAction v)⟩
end
section
variable {V : Type u} {W : Type w}
theorem permutation_orbit_eq_iff {permutation : LabelIso V V} {a b : V} : permutationOrbitOf permutation a = permutationOrbitOf permutation b ↔ SamePermutationOrbit permutation a b
    := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem same_permutation_orbit_embedding_forward (first : LabelIso V V) (second : LabelIso W W) (embed : V → W) (commutes : ∀ v, embed (first.forward v) = second.forward (embed v))
    {a b : V} (same : SamePermutationOrbit first a b) : SamePermutationOrbit second (embed a) (embed b) := by sorry
end
section
variable {V : Type u} {W : Type w}
def equivariantOrbitMap (first : LabelIso V V) (second : LabelIso W W) (embed : V → W)
    (commutes : ∀ v, embed (first.forward v) = second.forward (embed v)) :
    PermutationOrbit first → PermutationOrbit second :=
  Quotient.lift (fun v => permutationOrbitOf second (embed v))
    (fun _ _ same => permutation_orbit_eq_iff.mpr
      (same_permutation_orbit_embedding_forward first second embed commutes same))
end
section
variable {V : Type u} {W : Type w}
noncomputable def EquivariantCoverTagOrbitKernel (vertices : FiniteListing V) (heads : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (tag : V → W)
    (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (required : InvariantPredicate second) : Nat := by
  classical
  let tails := quotientListing vertices (permutationOrbitSetoid first)
  let classes := quotientListing heads (permutationOrbitSetoid second)
  let orbitTag := equivariantOrbitMap first second tag commutes
  let needed := (invariantPredicateOrbitLabels second).forward required
  exact (classes.elements.map (fun c =>
    if needed c then 2 ^ (tagFiberListing tails orbitTag c).elements.length - 1
    else 2 ^ (tagFiberListing tails orbitTag c).elements.length)).prod
end
section
variable {V : Type u}
structure ForestOwners {selected : V → Prop} (forest : ParentForest V selected) where
  owner : V → V
  root : ∀ v, ¬ selected (owner v)
  fixed : ∀ v, ¬ selected v → owner v = v
  parent : ∀ v, selected v → owner v = owner (forest.parent v)
end
section
variable {V : Type u}
def vertexForestRoot {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (v : V) : ForestRoot forest := ⟨owners.owner v, owners.root v⟩
end
section
variable {V : Type u}
abbrev OptionalQuotientSlot {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop)
    (quotient : ForestRoot forest → ForestRoot forest → Prop) :=
  {arc : V × ForestRoot forest // allowed arc.1 ∧ arc.1 ≠ arc.2.val ∧
    (vertexForestRoot owners arc.1 = arc.2 ∨ quotient (vertexForestRoot owners arc.1) arc.2)}
end
section
variable {V : Type u}
theorem finite_acyclic_wellFounded {E : V → V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (acyclic : Acyclic E) : WellFounded E := by sorry
end
section
variable {V : Type u}
noncomputable def forestOwnerStep {selected : V → Prop} (forest : ParentForest V selected)
    (v : V) (previous : ∀ p, ParentForestArc forest p v → V) : V := by
  classical
  exact if chosen : selected v then previous (forest.parent v) ⟨chosen, rfl⟩ else v
end
section
variable {V : Type u}
noncomputable def resolveForestOwners {selected : V → Prop} (forest : ParentForest V selected)
    (vertices : FiniteListing V) : ForestOwners forest := by
  classical
  let wf := finite_acyclic_wellFounded vertices.elements vertices.complete forest.acyclic
  let owner := wf.fix (forestOwnerStep forest)
  have equation : ∀ v, owner v = forestOwnerStep forest v (fun p _ => owner p) :=
    fun v => wf.fix_eq (forestOwnerStep forest) v
  have parent : ∀ v, selected v → owner v = owner (forest.parent v) := by
    intro v chosen
    rw [equation v]
    simp only [forestOwnerStep, dif_pos chosen]
  have fixed : ∀ v, ¬ selected v → owner v = v := by
    intro v unselected
    rw [equation v]
    simp [forestOwnerStep, unselected]
  refine ⟨owner, ?_, fixed, parent⟩
  intro v
  apply wf.induction v
  intro x ih
  by_cases chosen : selected x
  · rw [parent x chosen]
    exact ih (forest.parent x) ⟨chosen, rfl⟩
  · rw [fixed x chosen]
    exact chosen
end
section

theorem election_t2_optional_ENTIRE_original_PHYSICAL_slot_predicate_IS_invariant {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected) (allowed : InvariantPredicate permutation) (quotient
    : ForestRoot forest.val→ForestRoot forest.val→Prop) (quotientAction : PermutationInvariant (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)
    quotient) (arc : V×ForestRoot forest.val) : (allowed.val arc.fst ∧ arc.fst≠arc.snd.val ∧ (vertexForestRoot (resolveForestOwners forest.val vertices) arc.fst=arc.snd ∨ quotient
    (vertexForestRoot (resolveForestOwners forest.val vertices) arc.fst) arc.snd)) ↔ (allowed.val (permutation.forward arc.fst) ∧ permutation.forward arc.fst≠permutation.forward
    arc.snd.val ∧ (vertexForestRoot (resolveForestOwners forest.val vertices) (permutation.forward arc.fst)= (electionT2EqActualForestRootAction permutation selected selectedAction
    forest.val).forward arc.snd ∨ quotient (vertexForestRoot (resolveForestOwners forest.val vertices) (permutation.forward arc.fst)) ((electionT2EqActualForestRootAction
    permutation selected selectedAction forest.val).forward arc.snd))) := by sorry
end
section

noncomputable def electionT2OptionalPhysicalSlotAction {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : V→Prop) (selectedAction : ∀ v,selected v↔selected (permutation.forward v))
    (forest : ElectionT2EqParentForest permutation selected) (allowed : InvariantPredicate permutation)
    (quotient : ForestRoot forest.val→ForestRoot forest.val→Prop)
    (quotientAction : PermutationInvariant (electionT2EqActualForestRootAction permutation selected selectedAction forest.val) quotient) :
    LabelIso (OptionalQuotientSlot (resolveForestOwners forest.val vertices) allowed.val quotient)
      (OptionalQuotientSlot (resolveForestOwners forest.val vertices) allowed.val quotient) :=
  (permutation.product (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)).restrict _
    (election_t2_optional_ENTIRE_original_PHYSICAL_slot_predicate_IS_invariant vertices permutation selected selectedAction forest allowed quotient quotientAction)
end
section

def electionT2OptionalQuotientRequiredPairs {V : Type} (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected)
    (quotient : ForestRoot forest.val→ForestRoot forest.val→Prop)
    (quotientAction : PermutationInvariant (electionT2EqActualForestRootAction permutation selected selectedAction forest.val) quotient) :
    InvariantPredicate ((electionT2EqActualForestRootAction permutation selected selectedAction forest.val).product
      (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)) :=
  ⟨fun pair => quotient pair.fst pair.snd,fun pair => quotientAction pair.fst pair.snd⟩
end
section
variable {V : Type u}
def optionalQuotientTag {selected : V → Prop} {forest : ParentForest V selected}
    {owners : ForestOwners forest} {allowed : V → Prop}
    {quotient : ForestRoot forest → ForestRoot forest → Prop}
    (arc : OptionalQuotientSlot owners allowed quotient) : ForestRoot forest × ForestRoot forest :=
  (vertexForestRoot owners arc.val.1, arc.val.2)
end
section

theorem election_t2_optional_ENTIRE_original_PHYSICAL_slot_TAG_commutes_with_actual_root_pair_action {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (selected
    : V→Prop) (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected) (allowed : InvariantPredicate permutation)
    (quotient : ForestRoot forest.val→ForestRoot forest.val→Prop) (quotientAction : PermutationInvariant (electionT2EqActualForestRootAction permutation selected selectedAction
    forest.val) quotient) (arc : OptionalQuotientSlot (resolveForestOwners forest.val vertices) allowed.val quotient) : optionalQuotientTag ((electionT2OptionalPhysicalSlotAction
    vertices permutation selected selectedAction forest allowed quotient quotientAction).forward arc)= ((electionT2EqActualForestRootAction permutation selected selectedAction
    forest.val).product (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)).forward (optionalQuotientTag arc) := by sorry
end
section
variable {V : Type u}
noncomputable def optionalQuotientClasses (vertices : FiniteListing V)
    {selected : V → Prop} (forest : ParentForest V selected) :
    FiniteListing (ForestRoot forest × ForestRoot forest) :=
  productListing (subtypeListing vertices (fun v => ¬ selected v))
    (subtypeListing vertices (fun v => ¬ selected v))
end
section
variable {V : Type u}
noncomputable def optionalQuotientSlotListing (vertices : FiniteListing V)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop) :
    FiniteListing (OptionalQuotientSlot owners allowed quotient) :=
  subtypeListing (productListing vertices (subtypeListing vertices (fun v => ¬ selected v))) _
end
section

noncomputable def electionT2EqFixedOptionalOrbitKernel {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected) (allowed : InvariantPredicate permutation) (quotient : ForestRoot forest.val→ForestRoot forest.val→Prop)
    (quotientAction : PermutationInvariant (electionT2EqActualForestRootAction permutation selected selectedAction forest.val) quotient) : Nat :=
  EquivariantCoverTagOrbitKernel (optionalQuotientSlotListing vertices (resolveForestOwners forest.val vertices) allowed.val quotient)
    (optionalQuotientClasses vertices forest.val)
    (electionT2OptionalPhysicalSlotAction vertices permutation selected selectedAction forest allowed quotient quotientAction)
    ((electionT2EqActualForestRootAction permutation selected selectedAction forest.val).product
      (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)) optionalQuotientTag
    (election_t2_optional_ENTIRE_original_PHYSICAL_slot_TAG_commutes_with_actual_root_pair_action vertices permutation selected selectedAction forest allowed quotient quotientAction)
    (electionT2OptionalQuotientRequiredPairs permutation selected selectedAction forest quotient quotientAction)
end
section

noncomputable def electionT2LeafChoiceAllowedSources {V : Type} (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected)
    (chosen : ElectionT2ActualLeafOrbit permutation selected selectedAction forest→Prop) : InvariantPredicate permutation :=
  (invariantPredicateOrbitLabels permutation).backward (fun orbit => ∀ member :
    (invariantPredicateOrbitLabels permutation).forward (electionT2ActualLeafPredicate permutation selected selectedAction forest) orbit,
      chosen ⟨orbit,member⟩)
end
section

noncomputable def electionT2EqOriginalOptionalLeafKernelSum {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : V→Prop)
    (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (forest : ElectionT2EqParentForest permutation selected) : Int :=
  ((electionT2EqOriginalFixedSomeStrongListing (subtypeListing vertices (fun v => ¬selected v)) (electionT2EqActualForestRootAction permutation selected selectedAction forest.val)).elements.map (fun quotient =>
    ((predicateCandidates (electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements).map (fun chosen =>
      AlternatingSign ((electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements.length-
        selectionSize (electionT2ActualLeafOrbitListing vertices permutation selected selectedAction forest).elements chosen)*
      (electionT2EqFixedOptionalOrbitKernel vertices permutation selected selectedAction forest
        (electionT2LeafChoiceAllowedSources permutation selected selectedAction forest chosen) (quotient.val.val.val) quotient.property : Int))).sum)).sum
end
section

theorem election_t2_original_ENTIRE_proper_selected_FIXED_SOME_graph_population_IS_complete_actual_FOREST_quotient_LEAF_ORBIT_signed_PHYSICAL_kernel_CENSUS {V : Type} (vertices :
    FiniteListing V) (permutation : LabelIso V V) (selected : V→Prop) (selectedAction : ∀ v,selected v↔selected (permutation.forward v)) (proper : ∃ root,¬selected root) :
    (finiteCardinality ⟨electionT2EqOriginalFixedSelectedSomeStrongListing vertices permutation selected⟩ : Int)= ((electionT2EqActualParentForestListing vertices permutation
    selected proper).elements.map (fun forest => electionT2EqOriginalOptionalLeafKernelSum vertices permutation selected selectedAction forest)).sum := by sorry
end
section
variable {K : Type u} {J : Type w}
abbrev FiniteWeightedTable (K : Type u) := List (K × Int)
end
section

def electionT2SourceLexWordLE {A : Type} [DecidableEq A] (le : A→A→Bool) : List A→List A→Bool
  | [],_=>true
  | _::_,[]=>false
  | a::left,b::right=>if a=b then electionT2SourceLexWordLE le left right else le a b
end
section

def electionT2SourceGammaWordLE : List Nat→List Nat→Bool
  | [],_ => true
  | _::_,[] => false
  | a::first,b::second => if a<b then true else if b<a then false else electionT2SourceGammaWordLE first second
end
section

def electionT2SourcePayloadKeyLE (first second : Nat×List Nat) : Bool :=
  if first.fst<second.fst then true else if second.fst<first.fst then false else electionT2SourceGammaWordLE first.snd second.snd
end
section

def electionT2SourcePayloadWordLE : List (Nat×List Nat)→List (Nat×List Nat)→Bool :=
  electionT2SourceLexWordLE electionT2SourcePayloadKeyLE
end
section
variable {K : Type u} {J : Type w}
def weightedTableInsert [DecidableEq K] (added : K × Int) : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => [added]
  | entry :: rest =>
      if entry.fst = added.fst then (entry.fst, entry.snd + added.snd) :: rest
      else entry :: weightedTableInsert added rest
end
section
variable {K : Type u} {J : Type w}
def weightedTableCoalesce [DecidableEq K] : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => []
  | entry :: rest => weightedTableInsert entry (weightedTableCoalesce rest)
end
section
variable {K : Type u} {J : Type w}
def weightedTableRemoveZeros : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => []
  | entry :: rest =>
      if entry.snd = 0 then weightedTableRemoveZeros rest
      else entry :: weightedTableRemoveZeros rest
end
section
variable {K : Type u} {J : Type w}
def weightedTableCompact [DecidableEq K] (table : FiniteWeightedTable K) : FiniteWeightedTable K :=
  weightedTableRemoveZeros (weightedTableCoalesce table)
end
section

def electionT2EqSourceAssemblyFinish (raw : FiniteWeightedTable (List (Nat×List Nat))) :
    FiniteWeightedTable (List (Nat×List Nat)) :=
  (weightedTableCompact raw).mergeSort (fun first second=>electionT2SourcePayloadWordLE first.fst second.fst)
end
section

abbrev ElectionT2EqOrbitWord := List (Nat × List Nat)
end
section

def electionT2EqFixedMasses (orbits : ElectionT2EqOrbitWord) : List Nat :=
  sortedMassList (orbits.map (fun orbit => orbit.snd.length))
end
section
variable {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)
noncomputable abbrev N := (subtypeListing targets (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3
end
section

def electionT2EqSourceBlockExcludedSign (excluded : List (Nat×List Nat)) : Int :=
  AlternatingSign excluded.length
end
section

def electionT2EqSourceBlockPayloadLoop (rootPeriod : Nat) : List (Nat×List Nat)→List Nat→List Nat
  | [],payload => payload
  | node::rest,payload => electionT2EqSourceBlockPayloadLoop rootPeriod rest
      (payload++node.snd.map (fun gamma => (node.fst/rootPeriod)*gamma))
end
section

def electionT2EqSourceBlockReturnedOrbit (root : Nat×List Nat) (retained : List (Nat×List Nat)) : Nat×List Nat :=
  (root.fst,sortedMassList (electionT2EqSourceBlockPayloadLoop root.fst retained root.snd))
end
section

def electionT2EqSourceBlockReturns (retained : List (Nat×List Nat)) : Nat :=
  2^(retained.map (fun node => node.snd.length)).sum
end
section

def electionT2EqSourceRootPeriodReject (word : List (Nat×List Nat)) (root : Nat×List Nat) : Bool :=
  word.any (fun node=>node.fst%root.fst !=0)
end
section

def electionT2BareissSourceCopy (matrix : List (List Int)) : List (List Int) :=
  matrix.map (fun row => row.map id)
end
section

abbrev ElectionT2BareissSourceResult := Sum Int (List (List Int)×Int×Int)
end
section

def electionT2BareissSourceLowerRange (size pivot : Nat) : List Nat :=
  List.range' (pivot+1) (size-(pivot+1))
end
section

def electionT2BareissSourceRead (array : List (List Int)) (row column : Nat) : Option Int := do
  let values ← array[row]?
  values[column]?
end
section

def electionT2BareissSourceWrite (array : List (List Int)) (row column : Nat) (value : Int) : Option (List (List Int)) := do
  let values ← array[row]?
  if column<values.length then some (array.set row (values.set column value)) else none
end
section

def electionT2BareissSourceCell (pivot row column : Nat) (pivotValue previous : Int)
    (array : List (List Int)) : Option (List (List Int)) :=
  if previous=0 then none else do
    let entry ← electionT2BareissSourceRead array row column
    let anchor ← electionT2BareissSourceRead array row pivot
    let upper ← electionT2BareissSourceRead array pivot column
    let numerator:=pivotValue*entry-anchor*upper
    let written ← electionT2BareissSourceWrite array row column (numerator.fdiv previous)
    if numerator.fmod previous=0 then some written else none
end
section

def electionT2BareissSourceColumns (pivot row : Nat) (pivotValue previous : Int) :
    List Nat→List (List Int)→Option (List (List Int))
  | [],array => some array
  | column::columns,array => do
    let written ← electionT2BareissSourceCell pivot row column pivotValue previous array
    electionT2BareissSourceColumns pivot row pivotValue previous columns written
end
section

def electionT2BareissSourceRow (pivot row : Nat) (columns : List Nat) (pivotValue previous : Int)
    (array : List (List Int)) : Option (List (List Int)) := do
  let written ← electionT2BareissSourceColumns pivot row pivotValue previous columns array
  electionT2BareissSourceWrite written row pivot 0
end
section

def electionT2BareissSourceRows (pivot : Nat) (columns : List Nat) (pivotValue previous : Int) :
    List Nat→List (List Int)→Option (List (List Int))
  | [],array => some array
  | row::rows,array => do
    let written ← electionT2BareissSourceRow pivot row columns pivotValue previous array
    electionT2BareissSourceRows pivot columns pivotValue previous rows written
end
section

def electionT2BareissSourceFindPivot (pivot : Nat) : List Nat→List (List Int)→Option (Option Nat)
  | [],_ => some none
  | row::rows,array => do
    let value ← electionT2BareissSourceRead array row pivot
    if value=0 then electionT2BareissSourceFindPivot pivot rows array else some (some row)
end
section

def electionT2BareissSourceSwap (array : List (List Int)) (first second : Nat) : Option (List (List Int)) := do
  let firstRow ← array[first]?
  let secondRow ← array[second]?
  some ((array.set first secondRow).set second firstRow)
end
section

def electionT2BareissSourceSelect (size pivot : Nat) (array : List (List Int)) : Option (Option (List (List Int)×Int)) := do
  let diagonal ← electionT2BareissSourceRead array pivot pivot
  if diagonal=0 then
    let candidate ← electionT2BareissSourceFindPivot pivot (electionT2BareissSourceLowerRange size pivot) array
    match candidate with
    | none => some none
    | some row => do
      let selected ← electionT2BareissSourceSwap array pivot row
      some (some (selected,-1))
  else some (some (array,1))
end
section

def electionT2BareissSourceStage (size pivot : Nat) (array : List (List Int)) (previous sign : Int) : Option ElectionT2BareissSourceResult := do
  let choice ← electionT2BareissSourceSelect size pivot array
  match choice with
  | none => some (Sum.inl 0)
  | some (selected,delta) => do
    let pivotValue ← electionT2BareissSourceRead selected pivot pivot
    let after ← electionT2BareissSourceRows pivot (electionT2BareissSourceLowerRange size pivot) pivotValue previous
      (electionT2BareissSourceLowerRange size pivot) selected
    some (Sum.inr (after,pivotValue,sign*delta))
end
section

def electionT2BareissSourceLoop : (count start size : Nat)→List (List Int)→Int→Int→Option ElectionT2BareissSourceResult
  | 0,_,_,array,previous,sign => some (Sum.inr (array,previous,sign))
  | count+1,start,size,array,previous,sign => do
    let stage ← electionT2BareissSourceStage size start array previous sign
    match stage with
    | Sum.inl value => some (Sum.inl value)
    | Sum.inr (after,nextPrevious,nextSign) => electionT2BareissSourceLoop count (start+1) size after nextPrevious nextSign
end
section

def electionT2BareissSourceLast (array : List (List Int)) : Option Int := do
  let lastRow ← array[array.length-1]?
  lastRow[lastRow.length-1]?
end
section

def electionT2BareissSourceResultValue : ElectionT2BareissSourceResult→Option Int
  | Sum.inl value => some value
  | Sum.inr (array,_,sign) => do
    let last ← electionT2BareissSourceLast array
    some (sign*last)
end
section

def electionT2BareissSourceDeterminant (matrix : List (List Int)) : Option Int :=
  let array:=electionT2BareissSourceCopy matrix
  let size:=array.length
  if size=0 then some 1 else do
    let result ← electionT2BareissSourceLoop (size-1) 0 size array 1 1
    electionT2BareissSourceResultValue result
end
section

def electionT2EqMatrixArray {degree : Nat} (matrix : Fin degree→Fin degree→Int) : List (List Int) :=
  List.ofFn (fun row => List.ofFn (matrix row))
end
section

def electionT2EqNativeParentWeight (parent : Nat×List Nat) (childPeriod : Nat) : Nat :=
  if childPeriod%parent.fst != 0 then 0 else
    parent.fst*((1 <<< (parent.snd.map (fun part => Nat.gcd part (childPeriod/parent.fst))).sum)-1)
end
section

def electionT2EqTreeParentStep {degree : Nat} (nodes : Fin (degree+1)→Nat×List Nat)
    (child : Fin degree) (parent : Fin (degree+1)) (row : Fin degree→Int) : Fin degree→Int :=
  if parent.val=child.val+1 then row else
    if (nodes child.succ).fst%(nodes parent).fst != 0 then row else
      let weight:=(electionT2EqNativeParentWeight (nodes parent) (nodes child.succ).fst : Int)
      let diagonal:=fun column => if column=child then row column+weight else row column
      if parent.val=0 then diagonal else
        fun column => if column.val+1=parent.val then diagonal column-weight else diagonal column
end
section

def electionT2EqTreeParentLoop {degree : Nat} (nodes : Fin (degree+1)→Nat×List Nat) (child : Fin degree) :
    List (Fin (degree+1))→(Fin degree→Int)→(Fin degree→Int)
  | [],row => row
  | parent::parents,row => electionT2EqTreeParentLoop nodes child parents (electionT2EqTreeParentStep nodes child parent row)
end
section

def electionT2EqTreeChildLoop {degree : Nat} (nodes : Fin (degree+1)→Nat×List Nat) (parents : List (Fin (degree+1))) :
    List (Fin degree)→(Fin degree→Fin degree→Int)→(Fin degree→Fin degree→Int)
  | [],matrix => matrix
  | child::children,matrix =>
    let row:=electionT2EqTreeParentLoop nodes child parents (matrix child)
    electionT2EqTreeChildLoop nodes parents children (fun i => if i=child then row else matrix i)
end
section

def electionT2EqNativeTreeMatrix {degree : Nat} (nodes : Fin (degree+1)→Nat×List Nat)
    (parents : List (Fin (degree+1))) : Fin degree→Fin degree→Int :=
  electionT2EqTreeChildLoop nodes parents (List.finRange degree) (fun _ _ => 0)
end
section

def electionT2EqNativeTreeMatrixArray {degree : Nat} (nodes : Fin (degree+1)→Nat×List Nat)
    (parents : List (Fin (degree+1))) : List (List Int) :=
  electionT2EqMatrixArray (electionT2EqNativeTreeMatrix nodes parents)
end
section

def electionT2EqSourceTree {degree : Nat} (nodes : Fin (degree+1)→Nat×List Nat) (parents : List (Fin (degree+1))) : Option Int := do
  let value ← electionT2BareissSourceDeterminant (electionT2EqNativeTreeMatrixArray nodes parents)
  if 0≤value then some value else none
end
section

def electionT2EqSourceTreeTupleNodes (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) :
    Fin (retained.length+excluded.length+1)→Nat×List Nat :=
  fun i => (root::(retained++excluded))[i.val]'(by
    have bound:=i.isLt
    simp only [List.length_cons,List.length_append]
    omega)
end
section

def electionT2EqSourceTreeTuple (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) : Option Int :=
  electionT2EqSourceTree (electionT2EqSourceTreeTupleNodes root retained excluded)
    ((List.finRange (retained.length+excluded.length+1)).take (retained.length+1))
end
section

def electionT2PayloadSubsetCounterRows : List ((Nat×List Nat)×Nat)→List ((List (Nat×List Nat)×List (Nat×List Nat))×Nat)
  | [] => [(([],[]),1)]
  | (payload,available)::rest =>
    (List.finRange (available+1)).flatMap (fun selected =>
      (electionT2PayloadSubsetCounterRows rest).map (fun suffix =>
        ((List.replicate selected.val payload++suffix.fst.fst,
          List.replicate (available-selected.val) payload++suffix.fst.snd),
            Binomial available selected.val*suffix.snd)))
end
section

noncomputable def electionT2SourcePayloadCounterKeyListing {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) : FiniteListing (FiniteTagImage nodes) where
  elements:=(finiteTagImageListing vertices nodes).elements.mergeSort (fun a b => electionT2SourcePayloadKeyLE a.val b.val)
  nodup:=(List.mergeSort_perm (finiteTagImageListing vertices nodes).elements _).symm.nodup (finiteTagImageListing vertices nodes).nodup
  complete key:=(List.mergeSort_perm (finiteTagImageListing vertices nodes).elements _).mem_iff.mpr
    ((finiteTagImageListing vertices nodes).complete key)
end
section
variable {I : Type u} {C : Type w} {V : Type z}
noncomputable def remainingCycleListing (cycles : FiniteListing I) (anchor : I) :
    FiniteListing (RootComplement anchor) := subtypeListing cycles (fun i => i ≠ anchor)
end
section

noncomputable def electionT2EqSourceGenericBlockRawTable {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) : FiniteWeightedTable (Nat×List Nat) :=
  (electionT2SourcePayloadCounterKeyListing vertices nodes).elements.flatMap (fun key=>
    let root:=Classical.choose key.property
    let rest:=remainingCycleListing vertices root
    let values:=fun i : RootComplement root=>nodes i.val
    let classes:=electionT2SourcePayloadCounterKeyListing rest values
    if electionT2EqSourceRootPeriodReject (vertices.elements.map nodes) (nodes root) then [] else
      (electionT2PayloadSubsetCounterRows (classes.elements.map (fun payload=>
        (payload.val,(rest.elements.map values).count payload.val)))).flatMap (fun row=>
          let trees:=(electionT2EqSourceTreeTuple (nodes root) row.fst.fst row.fst.snd).getD 0
          if trees=0 then [] else
            [(electionT2EqSourceBlockReturnedOrbit (nodes root) row.fst.fst,
              ((vertices.elements.map nodes).count key.val : Int)*(row.snd : Int)*
                electionT2EqSourceBlockExcludedSign row.fst.snd*trees*
                  (electionT2EqSourceBlockReturns row.fst.fst : Int))]))
end
section

noncomputable def electionT2EqSourceGenericBlockOutputTable {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) : FiniteWeightedTable (Nat×List Nat) :=
  (weightedTableCompact (electionT2EqSourceGenericBlockRawTable vertices nodes)).mergeSort
    (fun first second=>electionT2SourcePayloadKeyLE first.fst second.fst)
end
section

def electionT2EqSourceUnitBlockGuard (word : List (Nat×List Nat)) : Bool :=
  word.all (fun key=>key.fst==1 && key.snd.all (fun part=>part==1))
end
section

def electionT2UnitPayloadNode (mass : Nat) : Nat×List Nat:=(1,List.replicate mass 1)
end
section

def standaloneValidHeaderSign (n : Nat) : Int := if n % 2 = 0 then 1 else -1
end
section

def uniqueMassValues : List Nat → List Nat
  | [] => []
  | w :: weights => if w ∈ uniqueMassValues weights then uniqueMassValues weights else w :: uniqueMassValues weights
end
section

def sortedMassValues (weights : List Nat) : List Nat := sortedMassList (uniqueMassValues weights)
end
section

def massCounterRows (weights : List Nat) : List (Nat × Nat) :=
  (sortedMassValues weights).map (fun w => (w, weights.count w))
end
section

def standaloneValidHeaderSubsRows : List (Nat × Nat) → List (List Nat × Nat)
  | [] => [([], 1)]
  | (mass, available) :: rows =>
    (List.range (available + 1)).flatMap (fun selected =>
      (standaloneValidHeaderSubsRows rows).map (fun rest =>
        (List.replicate selected mass ++ rest.fst,
          Binomial available selected * rest.snd)))
end
section

def standaloneValidHeaderSubs (weights : List Nat) : List (List Nat × Nat) :=
  standaloneValidHeaderSubsRows (massCounterRows weights)
end
section

def standaloneValidHeaderBlockTerms (weights : List Nat) : FiniteWeightedTable Nat :=
  (standaloneValidHeaderSubs weights).flatMap (fun choice =>
    let retained := choice.fst
    if retained = [] then [] else
      let mass := retained.sum
      let qsum := (retained.map (fun w => ((1 : Nat) <<< w) - 1)).sum
      let roots := (retained.map (fun w => (((1 : Nat) <<< w) - 1) <<< (mass - w))).sum
      [(mass, standaloneValidHeaderSign (weights.length - retained.length) * (choice.snd : Int) *
        (qsum ^ (weights.length - 2) : Nat) * (roots : Int))])
end
section
variable {K : Type} [DecidableEq K]
def standaloneCfgDictionaryRead (table : FiniteWeightedTable K) (key : K) : Int :=
  match table with
  | [] => 0
  | head :: tail => if head.fst = key then head.snd else standaloneCfgDictionaryRead tail key
end
section
variable {K : Type} [DecidableEq K]
def standaloneCfgDictionaryWrite (entry : K × Int) : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => [entry]
  | head :: tail => if head.fst = entry.fst then (head.fst, entry.snd) :: tail
      else head :: standaloneCfgDictionaryWrite entry tail
end
section
variable {K : Type} [DecidableEq K]
def standaloneValidHeaderCounterLoop (entries table : FiniteWeightedTable K) :
    FiniteWeightedTable K :=
  entries.foldl (fun out entry => standaloneCfgDictionaryWrite
    (entry.fst, standaloneCfgDictionaryRead out entry.fst + entry.snd) out) table
end
section
variable {K : Type} [DecidableEq K]
def standaloneValidHeaderCounterFinish (less : K → K → Bool)
    (entries : FiniteWeightedTable K) : FiniteWeightedTable K :=
  ((standaloneValidHeaderCounterLoop entries []).filter (fun entry => decide (entry.snd ≠ 0))).mergeSort
    (fun a b => less a.fst b.fst)
end
section

def standaloneValidHeaderBlockRow (weights : List Nat) : FiniteWeightedTable Nat :=
  if weights.length = 1 then [(weights.headD 0, 1)] else
    standaloneValidHeaderCounterFinish (fun a b => decide (a ≤ b))
      (standaloneValidHeaderBlockTerms weights)
end
section
variable {K : Type u} {J : Type w}
def weightedTablePushforward (mapping : K → J) (table : FiniteWeightedTable K) : FiniteWeightedTable J :=
  table.map (fun entry => (mapping entry.fst, entry.snd))
end
section

noncomputable def electionT2EqSourceBlockCounterRow (word : List (Nat×List Nat)) : FiniteWeightedTable (Nat×List Nat) :=
  if word.length=1 then [(word.headD (0,[]),1)] else
    if electionT2EqSourceUnitBlockGuard word then
      weightedTablePushforward electionT2UnitPayloadNode (standaloneValidHeaderBlockRow (electionT2EqFixedMasses word))
    else electionT2EqSourceGenericBlockOutputTable (finListing word.length) (fun i=>word[i.val]'i.isLt)
end
section

def electionT2EqSourceNormalizeAllFixedState (word : List (Nat×List Nat)) : List (Nat×List Nat) :=
  if word.all (fun key=>key.fst==1) then
    (word.map (fun key=>(1,List.replicate key.snd.length 1))).mergeSort electionT2SourcePayloadKeyLE
  else word
end
section

noncomputable def electionT2EqSourceAssemblyStep (root : Nat×List Nat)
    (row : (List (Nat×List Nat)×List (Nat×List Nat))×Nat)
    (suffix : FiniteWeightedTable (List (Nat×List Nat))) : FiniteWeightedTable (List (Nat×List Nat)) :=
  (electionT2EqSourceBlockCounterRow ((root::row.fst.fst).mergeSort electionT2SourcePayloadKeyLE)).flatMap
    (fun parent=>suffix.map (fun child=>
      (electionT2EqSourceNormalizeAllFixedState ((parent.fst::child.fst).mergeSort electionT2SourcePayloadKeyLE),
        (row.snd : Int)*parent.snd*child.snd)))
end
section

noncomputable def electionT2EqSourceTailCounterStock (word : List (Nat×List Nat)) : List ((Nat×List Nat)×Nat) :=
  let classes:=electionT2SourcePayloadCounterKeyListing (finListing word.length) (fun i=>word[i.val]'i.isLt)
  classes.elements.map (fun key=>(key.val,word.count key.val))
end
section

theorem election_t2_literal_ASSEMBLY_EVERY_actual_COUNTER_remainder_is_strictly_shorter (root : Nat×List Nat) (tail : List (Nat×List Nat)) (row : (List (Nat×List Nat)×List
    (Nat×List Nat))×Nat) (member : row∈electionT2PayloadSubsetCounterRows (electionT2EqSourceTailCounterStock tail)) : row.fst.fst.length+row.fst.snd.length=tail.length ∧
    row.fst.snd.length<(root::tail).length := by sorry
end
section

noncomputable def electionT2EqSourceAssemblyCounterRow : List (Nat×List Nat)→FiniteWeightedTable (List (Nat×List Nat))
  | []=>[([],1)]
  | root::tail=>
    electionT2EqSourceAssemblyFinish
      ((electionT2PayloadSubsetCounterRows (electionT2EqSourceTailCounterStock tail)).attach.flatMap
        (fun row=>electionT2EqSourceAssemblyStep root row.val
          (electionT2EqSourceAssemblyCounterRow row.val.fst.snd)))
termination_by word=>word.length
decreasing_by exact (election_t2_literal_ASSEMBLY_EVERY_actual_COUNTER_remainder_is_strictly_shorter _ _ _ row.property).2
end
section
variable {I : Type u} {V : Type w}
theorem cyclic_atlas_orbit_iff_index (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (a b : CyclicAtlasVertex sizes) : SamePermutationOrbit (cyclicAtlasPermutation sizes positive)
    a b ↔ a.fst = b.fst := by sorry
end
section
variable {V : Type u} {W : Type w} {I : Type z}
def cyclicAtlasOrbitIndexLabels (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (PermutationOrbit (cyclicAtlasPermutation sizes positive)) I where
  forward := Quotient.lift Sigma.fst (fun a b same => (cyclic_atlas_orbit_iff_index sizes positive a b).mp same)
  backward := fun i => permutationOrbitOf (cyclicAtlasPermutation sizes positive) (cyclicAtlasOrigin sizes positive i)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact Quotient.sound ((cyclic_atlas_orbit_iff_index sizes positive _ v).mpr rfl)
  right_inverse := fun _ => rfl
end
section

def electionT2DiagonalPairPredicate {R : Type} (action : LabelIso R R) : InvariantPredicate (action.product action) :=
  ⟨fun pair => pair.fst=pair.snd,fun _pair =>
    ⟨fun same => congrArg action.forward same,fun same => label_iso_injective action same⟩⟩
end
section

def electionT2RootedPairEdgePredicate {R : Type} (action : LabelIso R R)
    (graph : ElectionT2EqOriginalFixedSomeStrongGraph action) : InvariantPredicate (action.product action) :=
  ⟨fun pair => graph.val.val.val pair.fst pair.snd,fun pair => graph.property pair.fst pair.snd⟩
end
section

def electionT2RootedPairFirstOrbit {R : Type} (action : LabelIso R R) :
    PermutationOrbit (action.product action)→PermutationOrbit action :=
  equivariantOrbitMap (action.product action) action Prod.fst (fun _ => rfl)
end
section

noncomputable def electionT2RootedGammaCrossingOrbitFactor {R : Type} (vertices : FiniteListing R)
    (action : LabelIso R R) (gamma : PermutationOrbit action→List Nat)
    (graph : ElectionT2EqOriginalFixedSomeStrongGraph action) (orbit : PermutationOrbit (action.product action)) : Nat :=
  if (invariantPredicateOrbitLabels (action.product action)).forward (electionT2DiagonalPairPredicate action) orbit then 1
  else if (invariantPredicateOrbitLabels (action.product action)).forward (electionT2RootedPairEdgePredicate action graph) orbit then
    2^((gamma (electionT2RootedPairFirstOrbit action orbit)).map (fun g => Nat.gcd g
      (finiteOrbitPeriod (productListing vertices vertices) (action.product action) orbit/
        finiteOrbitPeriod vertices action (electionT2RootedPairFirstOrbit action orbit)))).sum-1
  else 1
end
section

noncomputable def electionT2RootedGammaCrossingKernel {R : Type} (vertices : FiniteListing R)
    (action : LabelIso R R) (gamma : PermutationOrbit action→List Nat)
    (graph : ElectionT2EqOriginalFixedSomeStrongGraph action) : Nat :=
  ((permutationOrbitListing (productListing vertices vertices) (action.product action)).elements.map
    (electionT2RootedGammaCrossingOrbitFactor vertices action gamma graph)).prod
end
section

noncomputable def electionT2RootedGammaSomeCensus {R : Type} (vertices : FiniteListing R)
    (action : LabelIso R R) (gamma : PermutationOrbit action→List Nat) : Int :=
  ((electionT2EqOriginalFixedSomeStrongListing vertices action).elements.map (fun graph =>
    (electionT2RootedGammaCrossingKernel vertices action gamma graph : Int))).sum
end
section

noncomputable def electionT2CycleProfileGammaSomeCensus {I : Type} (indices : FiniteListing I)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (gamma : I→List Nat) : Int :=
  electionT2RootedGammaSomeCensus (sigmaListing indices (fun i => finListing (sizes i)))
    (cyclicAtlasPermutation sizes positive)
    (fun orbit => gamma ((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit))
end
section

noncomputable def electionT2NumericReturnedGammaSomeCensus (word : List (Nat×List Nat)) : Int :=
  if positive:∀ i : Fin word.length,0<(word[i.val]).fst then
    electionT2CycleProfileGammaSomeCensus (finListing word.length)
      (fun i => (word[i.val]).fst) positive (fun i => (word[i.val]).snd)
  else 0
end
section

noncomputable def electionT2GammaInverseAssemblyValue (total : Nat) (word : List (Nat×List Nat)) : Int :=
  if word.length=total then 0 else
    AlternatingSign (total-word.length+1)*electionT2NumericReturnedGammaSomeCensus word
end
section

noncomputable def electionT2RootedGammaAllSelectedCensus {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (gamma : PermutationOrbit action→List Nat) : Int :=
  ((electionT2EqOriginalFixedSelectedSomeStrongListing vertices action (fun _=>True)).elements.map
    (fun graph=>(electionT2RootedGammaCrossingKernel vertices action gamma graph.val : Int))).sum
end
section
variable {K : Type u} {J : Type w}
def weightedTableObservation (table : FiniteWeightedTable K) (observe : K → Int) : Int :=
  (table.map (fun entry => entry.snd * observe entry.fst)).sum
end
section

theorem election_t2_original_ENTIRE_full_GAMMA_GRAPH_inverse_recurrence_HAS_actual_complete_UNFUELLED_recursive_NORMALIZED_ASSEMBLY_SOURCE
    {V : Type} (vertices : FiniteListing V) (base : V) (action : LabelIso V V)
    (large : 2≤vertices.elements.length) (gamma : PermutationOrbit action→List Nat)
    (canonicalGamma : ∀ orbit,(gamma orbit)≠[] ∧ (∀ part,part∈gamma orbit→0<part) ∧ sortedMassList (gamma orbit)=gamma orbit) :
    let word:=((permutationOrbitListing vertices action).elements.map
      (fun orbit=>(finiteOrbitPeriod vertices action orbit,gamma orbit))).mergeSort electionT2SourcePayloadKeyLE
    electionT2RootedGammaSomeCensus vertices action gamma=
      AlternatingSign ((permutationOrbitListing vertices action).elements.length+1)*electionT2RootedGammaAllSelectedCensus vertices action gamma+
        weightedTableObservation (electionT2EqSourceAssemblyCounterRow word)
          (electionT2GammaInverseAssemblyValue (permutationOrbitListing vertices action).elements.length) := by sorry
end
section
variable {K : Type u} {X : Type w}
def uniqueTermKeys [DecidableEq K] : List K → List K
  | [] => []
  | key :: keys => if key ∈ uniqueTermKeys keys then uniqueTermKeys keys else key :: uniqueTermKeys keys
end
section

def standaloneUnlabeledMsChoice (word selected : List Nat) : Nat :=
  ((uniqueTermKeys selected).map (fun length =>
    Binomial (word.count length) (selected.count length))).prod
end
section
variable {V : Type u} {C : Type w}
def expandMassHistogram (labels : List C) (mass : C → Nat) (counts : C → Nat) : List Nat :=
  labels.flatMap (fun c => List.replicate (counts c) (mass c))
end
section

def compactMassRemainder (weights selected : List Nat) : List Nat :=
  sortedMassList (expandMassHistogram (sortedMassValues weights) id
    (fun w => weights.count w - selected.count w))
end
section

def standaloneUnlabeledMsSub (word selected : List Nat) : List Nat :=
  compactMassRemainder word selected
end
section
variable {C : Type u}
def standaloneUnlabeledCounterSubsets : List (Nat × Nat) → List (List Nat)
  | [] => [[]]
  | (length, available) :: rows =>
      (standaloneUnlabeledCounterSubsets rows).flatMap (fun rest =>
        (List.finRange (available + 1)).map (fun selected =>
          List.replicate selected.val length ++ rest))
end
section
variable {C : Type u}
def standaloneUnlabeledMsSubs (word : List Nat) : List (List Nat) :=
  (standaloneUnlabeledCounterSubsets (massCounterRows word)).map sortedMassList
end
section

def unrestrictedCycleCross (left right : List Nat) : Nat :=
  (left.map (fun a => (right.map (fun b => Nat.gcd a b)).sum)).sum
end
section
variable {V : Type u}
def electionAssemblyDictionaryTerms (blocks assembly : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat) : FiniteWeightedTable (List Nat) :=
  (standaloneUnlabeledMsSubs word).flatMap (fun selected => if selected=[] then [] else
    let remainder := standaloneUnlabeledMsSub word selected
    let choice := standaloneUnlabeledMsChoice word selected
    (blocks selected).flatMap (fun left => (assembly remainder).map (fun right =>
      (sortedMassList (left.fst++right.fst),(choice : Int)*left.snd*right.snd*
        (2^unrestrictedCycleCross selected right.fst : Nat)))))
end
section
variable {V : Type u}
def electionAssemblyDictionaryRow (blocks assembly : List Nat → FiniteWeightedTable (List Nat))
    (word : List Nat) : FiniteWeightedTable (List Nat) :=
  if word=[] then [([],1)] else weightedTableRemoveZeros
    ((electionAssemblyDictionaryTerms blocks assembly word).foldl (fun out entry =>
      standaloneCfgDictionaryWrite (entry.fst,standaloneCfgDictionaryRead out entry.fst+entry.snd) out) [])
end
section

inductive ElectionSCCSourceMode where
  | every
  | some
end
section
variable {V W : Type}
def electionPhysicalModeSCCSourceMode : ElectionMode→ElectionSCCSourceMode
  | .every=>.every
  | .some=>.some
end
section
variable {V : Type u} {W : Type w}
def electionMixedSourceItemTerms (ordinary marked : Int) (choice period : Nat) (entry : List Nat × Int) :
    FiniteWeightedTable (List Nat) :=
  (if ordinary=0 then [] else [(sortedMassList (entry.fst++[period]),(choice : Int)*ordinary*entry.snd)]) ++
    (if marked=0 then [] else [(entry.fst,(choice : Int)*marked*entry.snd)])
end
section

def standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) : List Nat :=
  word.filter (fun length => decide (length % period = 0))
end
section

def standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) : List Nat :=
  sortedMassList (largest / period :: selected.map (fun length => length / period))
end
section
variable {V : Type u} {W : Type w}
def electionMixedSourceDictionaryTerms (ordinary : Nat → List Nat → Int) (sources : List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) : FiniteWeightedTable (List Nat) :=
  if word=[] then [] else
    let largest := word.getLast?.getD 0
    let previous := standaloneUnlabeledMsSub word [largest]
    (List.range' 1 largest).flatMap (fun period => if largest % period=0 then
      (standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).flatMap (fun selected =>
        let gamma := standaloneUnlabeledGamma period largest selected
        let unmarked := ordinary period gamma
        let marked := (period^(gamma.length-1) : Nat)*sources gamma-unmarked
        if unmarked=0 ∧ marked=0 then [] else
          (blocks (standaloneUnlabeledMsSub previous selected)).flatMap
            (electionMixedSourceItemTerms unmarked marked (standaloneUnlabeledMsChoice previous selected) period)) else [])
end
section
variable {V : Type u} {W : Type w}
def electionMixedSourceDictionaryRow (ordinary : Nat → List Nat → Int) (sources : List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) : FiniteWeightedTable (List Nat) :=
  if word=[] then [([],-1)] else weightedTableRemoveZeros
    ((electionMixedSourceDictionaryTerms ordinary sources blocks word).foldl (fun out entry =>
      standaloneCfgDictionaryWrite (entry.fst,standaloneCfgDictionaryRead out entry.fst-entry.snd) out) [])
end
section

def numericFixedHeaderEvaluate (profile : NumericCycleProfile) : Nat :=
  (numericTableEvaluate (.fixedHeader profile)).toNat
end
section

def standaloneUnlabeledHeaderWordEvaluate (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : Nat :=
  numericFixedHeaderEvaluate (standaloneUnlabeledWordProfile word positive)
end
section

theorem standalone_unlabeled_ms_sub_positive (word selected : List Nat) (positive : ∀ length, length ∈ word → 0 < length) : ∀ length, length ∈ standaloneUnlabeledMsSub word
    selected → 0 < length := by sorry
end
section

def standaloneUnlabeledContentNative (period : Nat) (gamma : List Nat)
    (positive : ∀ length, length ∈ gamma → 0 < length) : Int :=
  if gamma.count 1 = 0 then 0 else
    ((period ^ (gamma.length - 1) * gamma.count 1 : Nat) : Int) *
      (standaloneUnlabeledHeaderWordEvaluate (standaloneUnlabeledMsSub gamma [1])
        (standalone_unlabeled_ms_sub_positive gamma [1] positive) : Int)
end
section
variable {V : Type u} {W : Type w}
noncomputable def electionOrdinarySourceWordContent (period : Nat) (gamma : List Nat) : Int :=
  if positive : ∀ length,length ∈ gamma → 0<length then standaloneUnlabeledContentNative period gamma positive else 0
end
section
variable {V : Type u} {W : Type w}
noncomputable def electionAllValidSourceWordCount (word : List Nat) : Nat :=
  if positive : ∀ length,length ∈ word → 0<length then
    electionNumericAllValidStrongCount (standaloneUnlabeledWordProfile word positive) else 0
end
section

noncomputable def electionSomeSourceWordCount (word : List Nat) : Nat :=
  if positive:∀ length∈word,0<length then
    let profile:=standaloneUnlabeledWordProfile word positive
    (electionT2EqOriginalFixedSomeStrongListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)).elements.length
  else 0
end
section

noncomputable def electionSCCSourceWordCount : ElectionSCCSourceMode→List Nat→Nat
  | .every=>electionAllValidSourceWordCount
  | .some=>electionSomeSourceWordCount
end
section

noncomputable def electionSCCBlocksSourceDictionary (mode : ElectionSCCSourceMode) (word : List Nat) : FiniteWeightedTable (List Nat) :=
  electionMixedSourceDictionaryRow electionOrdinarySourceWordContent
    (fun gamma=>(electionSCCSourceWordCount mode gamma : Int))
    (fun child=>if _smaller:child.sum<word.sum then electionSCCBlocksSourceDictionary mode child else []) word
termination_by word.sum
end
section
variable {V W : Type}
noncomputable def electionModeNativeSourceDictionary (mode : ElectionMode) (word : List Nat) :
    FiniteWeightedTable (List Nat) :=
  electionSCCBlocksSourceDictionary (electionPhysicalModeSCCSourceMode mode) word
end
section
variable {V W : Type}
noncomputable def electionModeAssemblyDictionaryEvaluate (mode : ElectionMode) (word : List Nat) : FiniteWeightedTable (List Nat) :=
  electionAssemblyDictionaryRow (electionModeNativeSourceDictionary mode)
    (fun child => if _smaller : child.sum<word.sum then electionModeAssemblyDictionaryEvaluate mode child else []) word
termination_by word.sum
end
section
variable {V W : Type}
noncomputable def electionModeFixedDictionaryEvaluate (mode : ElectionMode) (word : List Nat) : Int :=
  ((electionModeAssemblyDictionaryEvaluate mode word).map Prod.snd).sum
end
section

noncomputable def electionModeNativeFixedProfileCount (mode : ElectionMode) (profile : NumericCycleProfile) : Nat :=
  (electionModeFixedDictionaryEvaluate mode (unrestrictedCycleProfileWord profile)).toNat
end
section

abbrev ElectionModeOriginalUnlabeledGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid (fun E : V→V→Prop => Loopless E ∧ ElectionModeValid mode E))
end
section

noncomputable def electionModeOriginalUnlabeledGraphListing (mode : ElectionMode) {V : Type} (vertices : FiniteListing V) :
    FiniteListing ((ElectionModeOriginalUnlabeledGraphs mode) V) :=
  quotientListing (electionGraphListing vertices mode) _
end
section

theorem election_BOTH_MODE_burnside_ENTIRE_actual_NATIVE_fixed_counts_SUM_original_plain_ORBITS (mode : ElectionMode) {V : Type} (vertices : FiniteListing V) : ((labelIsoListing
    vertices).elements.map (fun permutation => (electionModeNativeFixedProfileCount mode) (cyclePartitionNumericProfile vertices.elements.length (actualCyclePartition vertices
    permutation)))).sum= ((electionModeOriginalUnlabeledGraphListing mode) vertices).elements.length*Factorial vertices.elements.length := by sorry
end
section

theorem election_BOTH_MODE_loops_ENTIRE_original_PHYSICAL_looped_EVERY_fixed_graph_count_IS_full_core_count_times_binary_cycle_factor (mode : ElectionMode) {V : Type} (vertices :
    FiniteListing V) (permutation : LabelIso V V) : (rootedGraphInvariantListing vertices (ElectionModeValid mode) permutation).elements.length= finiteCardinality
    ⟨fixedElectionGraphListing vertices mode permutation⟩* 2^(unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)).length := by sorry
end
section

noncomputable def electionModeOriginalLoopedFixedProfileCount (mode : ElectionMode) (profile : NumericCycleProfile) : Nat :=
  (electionModeNativeFixedProfileCount mode) profile*2^(unrestrictedCycleProfileWord profile).length
end
section

abbrev ElectionModeOriginalUnlabeledLoopedGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid ((ElectionModeValid mode) : (V→V→Prop)→Prop))
end
section

abbrev ElectionModeOriginalLoopedGraph (mode : ElectionMode) (V : Type) := {E : V→V→Prop // (ElectionModeValid mode) E}
end
section
variable {V : Type u}
noncomputable def rootedGraphFamilyListing (vertices : FiniteListing V) (family : (V → V → Prop) → Prop) :
    FiniteListing {edges // family edges} :=
  subtypeListing (relationListing vertices.elements vertices.complete) family
end
section

noncomputable def electionModeOriginalLoopedGraphListing (mode : ElectionMode) {V : Type} (vertices : FiniteListing V) :
    FiniteListing ((ElectionModeOriginalLoopedGraph mode) V) := rootedGraphFamilyListing vertices (ElectionModeValid mode)
end
section

noncomputable def electionModeOriginalUnlabeledLoopedGraphListing (mode : ElectionMode) {V : Type} (vertices : FiniteListing V) :
    FiniteListing ((ElectionModeOriginalUnlabeledLoopedGraphs mode) V) :=
  quotientListing ((electionModeOriginalLoopedGraphListing mode) vertices) _
end
section

theorem election_BOTH_MODE_loops_ENTIRE_original_cycle_CLASS_sum_COUNTS_plain_looped_GRAPH_ORBITS_times_FACTORIAL (mode : ElectionMode) {V : Type} (vertices : FiniteListing V) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map (fun partition=> arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length
    partition)* (electionModeOriginalLoopedFixedProfileCount mode) (cyclePartitionNumericProfile vertices.elements.length partition))).sum=
    ((electionModeOriginalUnlabeledLoopedGraphListing mode) vertices).elements.length*Factorial vertices.elements.length := by sorry
end
end PublicationFinalElections

/-! Principal MarkedCore claims with all mathematical inputs exposed. -/
section PublicationFinalMarkedCore
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
section
variable {V : Type u} {W : Type w}
def GraphIso.deleted {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (x : V) :
    GraphIso (deleteVertex E x) (deleteVertex F (iso.forward x)) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    constructor
    · intro edge
      exact ⟨fun eq => edge.1 (iso_injective iso eq),
        fun eq => edge.2.1 (iso_injective iso eq), (iso.edge_iff a b).mp edge.2.2⟩
    · intro edge
      exact ⟨fun eq => edge.1 (congrArg iso.forward eq),
        fun eq => edge.2.1 (congrArg iso.forward eq), (iso.edge_iff a b).mpr edge.2.2⟩
end
section

def CoreSelfcoreShape (core : MarkedStrongState.{u}) : Prop :=
  ∀ T b, HierarchyDescent core.relation (fun _ => True) core.header T b →
    ¬ T core.header → (∀ q, T q → ¬ core.marks q) → ∃ q, T = fun r => r = q
end
section
variable {V : Type u}
noncomputable def physicalCoreDescriptorState (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (survivors : V → Prop) (headerIn : survivors h)
    (graph : StrongRootedGraph {a // survivors a} ⟨h, headerIn⟩) : MarkedStrongState where
  carrier := {a // survivors a}
  vertices := subtypeListing vertices survivors
  relation := graph.val
  header := ⟨h, headerIn⟩
  marks a := marks a.val
  strong := graph.property.1
  headerValid := graph.property.2.2
end
section
variable {V : Type u}
structure PhysicalCoreDescriptor (vertices : FiniteListing V) (h : V) (marks : V → Prop) where
  survivors : V → Prop
  headerIn : survivors h
  marksIn : ∀ a, marks a → survivors a
  graph : StrongRootedGraph {a // survivors a} ⟨h, headerIn⟩
  markedValid : ∀ a : {a // survivors a}, marks a.val → T1T2Collapse graph.val a
  shape : CoreSelfcoreShape (physicalCoreDescriptorState vertices h marks survivors headerIn graph)
end
section
variable {V : Type u}
noncomputable def PhysicalCoreDescriptor.state {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : MarkedStrongState :=
  physicalCoreDescriptorState vertices h marks core.survivors core.headerIn core.graph
end
section

def CanonicalInflatablePosition (core : MarkedStrongState.{u}) (q : core.carrier) : Prop :=
  q ≠ core.header ∧ ¬ core.marks q ∧
    HierarchyDescent core.relation (fun _ => True) core.header (fun r => r = q) q
end
section

structure CanonicalCoreInflationFrame (core : MarkedStrongState.{u}) (V : Type v) where
  vertices : FiniteListing V
  label : V → core.carrier
  entry : core.carrier → V
  entry_in : ∀ q, label (entry q) = q
  noninflatable_singleton : ∀ q, ¬ CanonicalInflatablePosition core q →
    ∀ a, label a = q → a = entry q
  core_loopless : ∀ q, ¬ core.relation q q
  core_shape : CoreSelfcoreShape core
end
section

theorem canonical_inflation_frame_header_singleton {core : MarkedStrongState.{u}} {V : Type v} (frame : CanonicalCoreInflationFrame core V) (a : V) (member : frame.label a =
    core.header) : a = frame.entry core.header := by sorry
end
section
variable {V : Type u} {Q : Type v}
theorem single_entry_inflation_reducible {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry) (vertices : FiniteListing V)
    (entryIn : ∀ q, label (entry q) = q) (loopless : ∀ q, ¬ outer q q) (strong : Strong outer) (root : V) (singleton : ∀ w, label w = label root → w = root) (valid : T1T2Collapse
    outer (label root)) : T1T2Collapse (singleEntryInflationRelation data) root := by sorry
end
section

noncomputable def CanonicalCoreInflationFrame.inflated {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V)
    (data : SingleEntryInflationData core.relation frame.label frame.entry) : MarkedStrongState.{v} where
  carrier := V
  vertices := frame.vertices
  relation := singleEntryInflationRelation data
  header := frame.entry core.header
  marks := fun a => core.marks (frame.label a)
  strong := single_entry_inflation_strong data frame.entry_in frame.core_loopless core.strong
  headerValid := by
    apply single_entry_inflation_reducible data frame.vertices frame.entry_in frame.core_loopless core.strong
    · intro a member
      have labelEq : frame.label a = core.header := member.trans (frame.entry_in core.header)
      exact canonical_inflation_frame_header_singleton frame a labelEq
    · simpa only [frame.entry_in core.header] using core.headerValid
end
section
variable {V : Type u}
noncomputable def flatStrongGraphListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (FlatStrongGraph V h) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _
end
section
variable {V : Type u}
noncomputable def FlatStrongNumber : Nat → Nat
  | 0 => 0
  | n + 1 => finiteCardinality ⟨flatStrongGraphListing (optionVertexListing (finListing n)) none⟩
end
section

abbrev StandaloneValidHeaderFMMMarkedKey := Nat × Nat × Nat × Nat
end
section

abbrev StandaloneValidHeaderFMMMarkedTable := FiniteWeightedTable StandaloneValidHeaderFMMMarkedKey
end
section

abbrev StandaloneEverywhereDAGTable := FiniteWeightedTable (Nat × Nat)
end
section

abbrev StandaloneValidHeaderFMMSharedCache (Other : Type u) :=
  List ((String × Nat) × Sum StandaloneEverywhereDAGTable Other)
end
section

abbrev StandaloneValidHeaderFMMMarkedSharedCache (Other : Type u) :=
  StandaloneValidHeaderFMMSharedCache (Sum StandaloneValidHeaderFMMMarkedTable Other)
end
section

abbrev StandaloneValidHeaderFMMSingleSourceMarkedKey := Nat × Nat × Nat × Bool × Nat × Bool
end
section

abbrev StandaloneValidHeaderFMMSingleSourceMarkedTable := FiniteWeightedTable StandaloneValidHeaderFMMSingleSourceMarkedKey
end
section

abbrev StandaloneValidHeaderFMMSMSharedCache (Other : Type) :=
  StandaloneValidHeaderFMMMarkedSharedCache (Sum StandaloneValidHeaderFMMSingleSourceMarkedTable Other)
end
section
variable {V : Type u}
def flatMarkedLabelGroups (kg : List (Nat × Nat)) (c : Nat) : List Nat :=
  match kg with
  | [] => [c - 1]
  | (k, g) :: rest => [k, g] ++ rest.flatMap (fun pair => [1, pair.1, pair.2]) ++ [c - 1]
end
section
variable {V : Type u}
def flatMarkedConeNative (n : Nat) : Int :=
  IntPrefixSum (n + 1) (fun d => IntPrefixSum (n + 1) (fun t =>
    singleSourceSinkTable n d t * (2 ^ (n - t) : Nat)))
end
section
variable {V : Type u} {P : Type w}
def flatMarkedLimboNative (gamma pool : Nat) : Nat :=
  NatPrefixSum (gamma + 1) (fun s => NatPrefixSum (gamma + 1) (fun t =>
    (dagSourceSinkTable gamma s t).toNat * 2 ^ (gamma - t) *
      (2 ^ pool - 1) ^ s * 2 ^ (pool * (gamma - s))))
end
section

noncomputable def flatMarkedManuscriptShellFactorWord (c : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (k,g)::rest =>
      let pool := c + (rest.map Prod.snd).sum
      ((flatMarkedConeNative (1+k)).toNat * flatMarkedLimboNative g pool *
        (2^pool - (if g=0 then 1 else 0))) :: flatMarkedManuscriptShellFactorWord c rest
end
section
variable {V : Type u}
def FlatMarkedLiteralShape (n : Nat) (kg : List (Nat × Nat)) (c : Nat) : Prop :=
  kg ≠ [] ∧ 0 < c ∧ n = c + (kg.map (fun pair => 1 + pair.1 + pair.2)).sum
end
section
variable {V : Type u}
abbrev FlatMarkedLiteralShapeKey (n : Nat) :=
  {shape : List (Nat × Nat) × Nat // FlatMarkedLiteralShape n shape.1 shape.2}
end
section
variable {V : Type u}
structure FlatMarkedRootAllocation (vertices : FiniteListing V) (h : V) (groups : List Nat) where
  tag : V → Option Nat
  entry : ∀ v, tag v = none ↔ v = h
  population : ∀ n, selectionSize vertices.elements (fun v => tag v = some n) = groups[n]?.getD 0
end
section
variable {V : Type u}
abbrev FlatMarkedAllocationCone (tag : V → Option Nat) := {v : V // tag v = some 0 ∨ tag v = some 1}
end
section
variable {V : Type u}
abbrev FlatMarkedAllocationLimbo (tag : V → Option Nat) := {v : V // tag v = some 2}
end
section
variable {C L P : Type u}
abbrev FlatMarkedCorePool {entry : P} (core : FlatStrongGraph P entry) (focus : P) :=
  {p : P // p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p}
end
section

structure FlatMarkedFrameInterpreter (V : Type u) (h : V) where
  Code : Type u
  mark : V
  assemble : Code → FlatStrongGraph V h
  valid : ∀ code, T1T2Collapse (assemble code).val mark
  injective : ∀ first second, assemble first = assemble second → first = second
end
section
variable {V : Type u}
abbrev FlatMarkedAllocationCore (tag : V → Option Nat) := {v : V // tag v = none ∨ ∃ n, tag v = some (n + 3)}
end
section
variable {V : Type u}
def CoverPredicate (required : V → Prop) := {chosen : V → Prop // ∀ v, required v → chosen v}
end
section
variable {V : Type u}
abbrev FlatMarkedConeData (V : Type u) (portal : V) :=
  Sigma (fun dag : {dag : DAGraph V // ∀ a, Source dag.val a ↔ a = portal} =>
    CoverPredicate (Sink dag.val.val))
end
section
variable {V : Type u} {P : Type w}
abbrev FlatMarkedLimboData (V : Type u) (P : Type w) :=
  Sigma (fun dag : DAGraph V => CoverPredicate (Sink dag.val) × RequiredColumns P V (Source dag.val))
end
section
variable {C L P : Type u}
structure FlatMarkedShellData (C L P : Type u) (portal : C) (entry focus : P) where
  cone : FlatMarkedConeData C portal
  limbo : FlatMarkedLimboData L P
  core : FlatStrongGraph P entry
  nextValid : T1T2Collapse core.val focus
  portalHits : P → Prop
  portalSupported : ∀ p, portalHits p → p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p
  limboSupported : ∀ p l, limbo.snd.snd.val p l → p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p
  portalCovered : (∀ _l : L, False) → ∃ p, portalHits p
end
section
variable {V : Type u}
abbrev flatMarkedFrameEntry {vertices : FiniteListing V} {h : V} {k g : Nat} {groups : List Nat}
    (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)) : FlatMarkedAllocationCore allocation.tag :=
  ⟨h, Or.inl ((allocation.entry h).mpr rfl)⟩
end
section
variable {V : Type u}
abbrev flatMarkedFramePortal {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) : FlatMarkedAllocationCone allocation.tag :=
  ⟨x, Or.inl ((firstPortal x).mpr rfl)⟩
end
section
variable {V : Type u}
abbrev FlatMarkedPhysicalFrameShell {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (focus : FlatMarkedAllocationCore allocation.tag) :=
  FlatMarkedShellData (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
    (FlatMarkedAllocationCore allocation.tag) (flatMarkedFramePortal allocation firstPortal)
    (flatMarkedFrameEntry allocation) focus
end
section
variable {C L P : Type u}
abbrev FlatMarkedPortalBits (L P : Type u) :=
  {chosen : P → Prop // (∀ _l : L, False) → ∃ p, chosen p}
end
section
variable {C L P : Type u}
abbrev FlatMarkedShellFactorCode (C L P : Type u) (portal : C) :=
  FlatMarkedConeData C portal × (FlatMarkedLimboData L P × FlatMarkedPortalBits L P)
end
section
variable {C : Type u}
def liftRegion (P : C → Prop) : Option C → Prop
  | none => False
  | some a => P a
end
section
variable {C : Type u}
theorem firstChild (root : C) (returned : SelfcoreTowerReturnGraph C root) (t : C) : ChildRegion returned.graph.val (fun _ => True) (some root) (some t)= liftRegion (ChildRegion
    (fun a b => returned.graph.val (some a) (some b)) (fun _ => True) root t) := by sorry
end
section
variable {C L P : Type u}
abbrev FlatMarkedFixedCoreShell (C L P : Type u) (portal : C) (entry focus : P)
    (core : FlatStrongGraph P entry) :=
  {shell : FlatMarkedShellData C L P portal entry focus // shell.core = core}
end
section
variable {C L P : Type u}
def flatMarkedFactorToFixedShell {portal : C} {entry focus : P}
    (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus)
    (code : FlatMarkedShellFactorCode C L (FlatMarkedCorePool core focus) portal) :
    FlatMarkedFixedCoreShell C L P portal entry focus core := by
  let limbo : FlatMarkedLimboData L P := ⟨code.2.1.fst, code.2.1.snd.fst,
    ⟨fun p l => ∃ w : FlatMarkedCorePool core focus, w.val = p ∧ code.2.1.snd.snd.val w l, by
      intro l source
      obtain ⟨w, edge⟩ := code.2.1.snd.snd.property l source
      exact ⟨w.val, w, rfl, edge⟩⟩⟩
  refine ⟨{ cone := code.1
            limbo := limbo
            core := core
            nextValid := valid
            portalHits := fun p => ∃ w : FlatMarkedCorePool core focus, w.val = p ∧ code.2.2.val w
            portalSupported := ?_
            limboSupported := ?_
            portalCovered := ?_ }, rfl⟩
  · rintro p ⟨w, rfl, _⟩; exact w.property
  · rintro p l ⟨w, rfl, _⟩; exact w.property
  · intro empty
    obtain ⟨w, hit⟩ := code.2.2.property empty
    exact ⟨w.val, w, rfl, hit⟩
end
section
variable {C L P : Type u}
def flatMarkedFixedShellToFactor {portal : C} {entry focus : P}
    (core : FlatStrongGraph P entry)
    (shell : FlatMarkedFixedCoreShell C L P portal entry focus core) :
    FlatMarkedShellFactorCode C L (FlatMarkedCorePool core focus) portal := by
  have portalSupport : ∀ p, shell.val.portalHits p →
      p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p := by
    intro p hit
    have support := shell.val.portalSupported p hit
    rw [shell.property] at support
    exact support
  have limboSupport : ∀ p l, shell.val.limbo.snd.snd.val p l →
      p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p := by
    intro p l hit
    have support := shell.val.limboSupported p l hit
    rw [shell.property] at support
    exact support
  refine ⟨shell.val.cone, ⟨⟨shell.val.limbo.fst, shell.val.limbo.snd.fst, ?_⟩, ?_⟩⟩
  · refine ⟨fun w l => shell.val.limbo.snd.snd.val w.val l, ?_⟩
    intro l source
    obtain ⟨p, edge⟩ := shell.val.limbo.snd.snd.property l source
    exact ⟨⟨p, limboSupport p l edge⟩, edge⟩
  · refine ⟨fun w => shell.val.portalHits w.val, ?_⟩
    intro empty
    obtain ⟨p, hit⟩ := shell.val.portalCovered empty
    exact ⟨⟨p, portalSupport p hit⟩, hit⟩
end
section
variable {A : Type u} {B : Type w}
theorem bijection_listing_length (first : FiniteListing A) (second : FiniteListing B) (f : A → B) (g : B → A) (left : ∀ a, g (f a) = a) (right : ∀ b, f (g b) = b) :
    first.elements.length = second.elements.length := by sorry
end
section
variable {V : Type u}
def flatMarkedAllocationCoreTag (tag : V → Option Nat) : FlatMarkedAllocationCore tag → Option Nat :=
  fun p => (tag p.val).map (fun n => n - 3)
end
section
variable {V : Type u}
noncomputable def flatMarkedAllocationCoreFiberLabels (tag : V → Option Nat) (n : Nat) :
    LabelIso {p : FlatMarkedAllocationCore tag // flatMarkedAllocationCoreTag tag p = some n}
      {v : V // tag v = some (n + 3)} := by
  let forward := fun p : {p : FlatMarkedAllocationCore tag // flatMarkedAllocationCoreTag tag p = some n} =>
    (⟨p.val.val, by
      rcases p.val.property with empty | ⟨i, high⟩
      · have hit := p.property
        simp [flatMarkedAllocationCoreTag, empty] at hit
      · have hit := p.property
        simp only [flatMarkedAllocationCoreTag, high, Option.map_some, Nat.add_sub_cancel, Option.some.injEq] at hit
        exact hit ▸ high⟩ : {v : V // tag v = some (n + 3)})
  let backward := fun v : {v : V // tag v = some (n + 3)} =>
    (⟨⟨v.val, Or.inr ⟨n, v.property⟩⟩, by
      simp [flatMarkedAllocationCoreTag, v.property]⟩ :
      {p : FlatMarkedAllocationCore tag // flatMarkedAllocationCoreTag tag p = some n})
  refine ⟨forward, backward, ?_, ?_⟩
  · intro p; apply Subtype.ext; apply Subtype.ext; rfl
  · intro v; apply Subtype.ext; rfl
end
section
variable {V : Type u}
noncomputable def flatMarkedIndependentFrameTailAllocation (vertices : FiniteListing V) (h : V)
    (k g : Nat) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)) :
    FlatMarkedRootAllocation (subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3)))
      ⟨h, Or.inl ((allocation.entry h).mpr rfl)⟩ groups := by
  refine ⟨flatMarkedAllocationCoreTag allocation.tag, ?_, ?_⟩
  · intro p
    have rootEq : p = (⟨h, Or.inl ((allocation.entry h).mpr rfl)⟩ : FlatMarkedAllocationCore allocation.tag) ↔ p.val = h :=
      ⟨fun same => congrArg Subtype.val same, fun same => Subtype.ext same⟩
    rw [rootEq]
    change (allocation.tag p.val).map (fun n => n - 3) = none ↔ p.val = h
    rw [Option.map_eq_none_iff, allocation.entry]
  · intro n
    let labels := flatMarkedAllocationCoreFiberLabels allocation.tag n
    have size := bijection_listing_length
      (subtypeListing (subtypeListing vertices
        (fun v => allocation.tag v = none ∨ ∃ j, allocation.tag v = some (j + 3)))
        (fun p => flatMarkedAllocationCoreTag allocation.tag p = some n))
      (subtypeListing vertices (fun v => allocation.tag v = some (n + 3)))
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    rw [selection_size_listing, selection_size_listing, allocation.population] at size
    simpa only [List.getElem?_cons_succ] using size
end
section
variable {V : Type u}
noncomputable def flatMarkedAllocationShellLabels (tag : V → Option Nat) :
    LabelIso (Sum (FlatMarkedAllocationCone tag)
      (Sum (FlatMarkedAllocationLimbo tag) (FlatMarkedAllocationCore tag))) V := by
  let forward : Sum (FlatMarkedAllocationCone tag)
      (Sum (FlatMarkedAllocationLimbo tag) (FlatMarkedAllocationCore tag)) → V :=
    fun part => match part with | .inl c => c.val | .inr (.inl l) => l.val | .inr (.inr p) => p.val
  let backward := fun v : V => match hit : tag v with
    | none => Sum.inr (Sum.inr (⟨v, Or.inl hit⟩ : FlatMarkedAllocationCore tag))
    | some 0 => Sum.inl (⟨v, Or.inl hit⟩ : FlatMarkedAllocationCone tag)
    | some 1 => Sum.inl (⟨v, Or.inr hit⟩ : FlatMarkedAllocationCone tag)
    | some 2 => Sum.inr (Sum.inl (⟨v, hit⟩ : FlatMarkedAllocationLimbo tag))
    | some (n + 3) => Sum.inr (Sum.inr (⟨v, Or.inr ⟨n, hit⟩⟩ : FlatMarkedAllocationCore tag))
  refine ⟨forward, backward, ?_, ?_⟩
  · intro part
    rcases part with c | (l | p)
    · rcases c.property with zero | one
      · dsimp only [forward, backward]; split <;> simp_all
      · dsimp only [forward, backward]; split <;> simp_all
    · have member := l.property
      dsimp only [forward, backward]; split <;> simp_all
    · rcases p.property with empty | ⟨n, high⟩
      · dsimp only [forward, backward]; split <;> simp_all
      · dsimp only [forward, backward]; split <;> simp_all
  · intro v
    dsimp [backward]
    split <;> rfl
end
section
variable {C L P : Type u}
def flatMarkedShellRelation {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) : Sum C (Sum L P) → Sum C (Sum L P) → Prop
  | .inl a, .inl b => data.cone.fst.val.val a b
  | .inl _a, .inr (.inl _) => False
  | .inl a, .inr (.inr b) => b = focus ∧ data.cone.snd.val a
  | .inr (.inl a), .inl b => b = portal ∧ data.limbo.snd.fst.val a
  | .inr (.inl a), .inr (.inl b) => data.limbo.fst.val a b
  | .inr (.inl _), .inr (.inr _) => False
  | .inr (.inr a), .inl b => b = portal ∧ data.portalHits a
  | .inr (.inr a), .inr (.inl b) => data.limbo.snd.snd.val a b
  | .inr (.inr a), .inr (.inr b) => data.core.val a b
end
section
variable {V : Type u}
def flatMarkedPhysicalFrameRelation {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) : V → V → Prop :=
  transportedRelation (flatMarkedAllocationShellLabels allocation.tag) (flatMarkedShellRelation data)
end
section
variable {V : Type u}
noncomputable def flatMarkedPhysicalFrameGraphIso {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    GraphIso (flatMarkedShellRelation data) (flatMarkedPhysicalFrameRelation data) :=
  transportedRelationIso (flatMarkedAllocationShellLabels allocation.tag) (flatMarkedShellRelation data)
end
section
variable {C L P : Type u}
theorem flat_marked_shell_assembly_flat {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) : Acyclic (deleteVertex (flatMarkedShellRelation data)
    (.inr (.inr entry))) := by sorry
end
section
variable {C L P : Type u}
theorem flat_marked_shell_assembly_loopless {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) : Loopless (flatMarkedShellRelation data) := by
    sorry
end
section
variable {C L P : Type u}
theorem flat_marked_shell_assembly_strong (cones : FiniteListing C) (limbos : FiniteListing L) {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    : Strong (flatMarkedShellRelation data) := by sorry
end
section
variable {V : Type u} {W : Type w}
theorem graph_iso_acyclic {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) (acyclic : Acyclic E) : Acyclic F := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedPhysicalFrameGraph (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) : FlatStrongGraph V h := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let iso := flatMarkedPhysicalFrameGraphIso data
  have root : iso.forward (.inr (.inr (flatMarkedFrameEntry allocation))) = h := rfl
  refine ⟨flatMarkedPhysicalFrameRelation data, graph_iso_strong iso (flat_marked_shell_assembly_strong cones limbos data), ?_, ?_⟩
  · have flat := graph_iso_acyclic (iso.deleted (.inr (.inr (flatMarkedFrameEntry allocation))))
      (flat_marked_shell_assembly_flat data)
    rw [root] at flat
    exact flat
  · intro v edge
    have original := (iso.symm.edge_iff v v).mp edge
    exact flat_marked_shell_assembly_loopless data (iso.backward v) original
end
section
variable {V : Type u}
def flatMarkedRootLabelGroups (kg : List (Nat × Nat)) (c : Nat) : List Nat :=
  kg.flatMap (fun pair => [1, pair.1, pair.2]) ++ [c - 1]
end
section
variable {C L P : Type u}
theorem flat_marked_factor_fixed_shell_factor {portal : C} {entry focus : P} (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus) (code :
    FlatMarkedShellFactorCode C L (FlatMarkedCorePool core focus) portal) : flatMarkedFixedShellToFactor core (flatMarkedFactorToFixedShell core valid code) = code := by sorry
end
section
variable {V : Type u}
theorem flat_marked_independent_allocation_singleton_portal (vertices : FiniteListing V) (h : V) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 ::
    groups)) : ∃ x : V, x ≠ h ∧ allocation.tag x = some 0 ∧ ∀ v, allocation.tag v = some 0 ↔ v = x := by sorry
end
section
variable {V : Type u}
theorem flat_marked_physical_frame_portal_valid (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat} {allocation : FlatMarkedRootAllocation vertices h (1 :: k ::
    g :: groups)} {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag} (data : FlatMarkedPhysicalFrameShell allocation
    firstPortal focus) : T1T2Collapse (flatMarkedPhysicalFrameGraph vertices data).val x := by sorry
end
section
variable {V : Type u}
theorem flat_marked_physical_frame_shell_injective {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat} {allocation : FlatMarkedRootAllocation vertices h (1 :: k
    :: g :: groups)} {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag} (first second : FlatMarkedPhysicalFrameShell
    allocation firstPortal focus) (same : flatMarkedPhysicalFrameRelation first = flatMarkedPhysicalFrameRelation second) : first = second := by sorry
end
section

noncomputable def flatMarkedRecursiveFrameInterpreter (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) :
    FlatMarkedFrameInterpreter V h := by
  cases kg with
  | nil =>
    exact { Code := FlatStrongGraph V h
            mark := h
            assemble := fun graph => graph
            valid := fun graph => (finite_collapse_iff_hu vertices.elements vertices.complete
              (graph.property.1 h)).mpr (flat_root_hu graph.property.2.1)
            injective := fun _ _ same => same }
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    change FlatMarkedRootAllocation vertices h (1 :: k :: g :: remaining) at allocation
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x : V := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    let shell : Code → FlatMarkedPhysicalFrameShell allocation firstPortal child.mark := fun code =>
      (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val
    let assemble := fun code : Code => flatMarkedPhysicalFrameGraph vertices (shell code)
    refine { Code := Code
             mark := x
             assemble := assemble
             valid := fun code => flat_marked_physical_frame_portal_valid vertices (shell code)
             injective := ?_ }
    intro first second same
    have physicalSame : flatMarkedPhysicalFrameRelation (shell first) = flatMarkedPhysicalFrameRelation (shell second) :=
      congrArg Subtype.val same
    have shellSame := flat_marked_physical_frame_shell_injective (shell first) (shell second) physicalSame
    have coreSame : child.assemble first.1 = child.assemble second.1 := congrArg FlatMarkedShellData.core shellSame
    have childSame := child.injective first.1 second.1 coreSame
    rcases first with ⟨firstChild, firstFactor⟩
    rcases second with ⟨secondChild, secondFactor⟩
    change firstChild = secondChild at childSame
    cases childSame
    have fixedSame : flatMarkedFactorToFixedShell (child.assemble firstChild) (child.valid firstChild) firstFactor =
        flatMarkedFactorToFixedShell (child.assemble firstChild) (child.valid firstChild) secondFactor :=
      Subtype.ext shellSame
    have factorSame := congrArg (flatMarkedFixedShellToFactor (child.assemble firstChild)) fixedSame
    rw [flat_marked_factor_fixed_shell_factor, flat_marked_factor_fixed_shell_factor] at factorSame
    cases factorSame
    rfl
termination_by kg.length
end
section
variable {V : Type u}
abbrev FlatMarkedWholeFrameCode (vertices : FiniteListing V) (h : V) (kg : List (Nat × Nat)) (c : Nat) :=
  (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) ×
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeFrameMark {vertices : FiniteListing V} {h : V} {kg : List (Nat × Nat)} {c : Nat}
    (code : FlatMarkedWholeFrameCode vertices h kg c) : V :=
  (flatMarkedRecursiveFrameInterpreter kg c vertices h code.1).mark
end
section
variable {V : Type u}
abbrev FlatMarkedWholeMarkedCode (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) :=
  {code : FlatMarkedWholeFrameCode vertices h kg c // flatMarkedWholeFrameMark code = x}
end
section

abbrev FlatMarkedManuscriptWholeShellCodes {V : Type u} (vertices : FiniteListing V) (h x : V) :=
  (shape : FlatMarkedLiteralShapeKey vertices.elements.length) ×
    FlatMarkedWholeMarkedCode vertices h x shape.val.1 shape.val.2
end
section

def flatMarkedShapeTails (n : Nat) : List (List (Nat × Nat) × Nat) :=
  match n with
  | 0 => []
  | rem + 1 => ([], rem + 1) :: ((List.range rem).flatMap (fun k =>
      (List.range (rem - k)).flatMap (fun g =>
        (flatMarkedShapeTails (rem - k - g)).map (fun shape => ((k, g) :: shape.1, shape.2)))))
termination_by n
end
section

def flatMarkedShapes (n : Nat) : List (List (Nat × Nat) × Nat) :=
  (flatMarkedShapeTails n).filter (fun shape => !shape.1.isEmpty)
end
section

theorem flat_marked_shapes_mem_iff (n : Nat) (kg : List (Nat × Nat)) (c : Nat) : (kg, c) ∈ flatMarkedShapes n ↔ FlatMarkedLiteralShape n kg c := by sorry
end
section

theorem flat_marked_shapes_nodup (n : Nat) : (flatMarkedShapes n).Nodup := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedLiteralShapeListing (n : Nat) : FiniteListing (FlatMarkedLiteralShapeKey n) where
  elements := (flatMarkedShapes n).attach.map (fun shape =>
    ⟨shape.val, (flat_marked_shapes_mem_iff n shape.val.1 shape.val.2).mp shape.property⟩)
  nodup := by
    have mapped : (((flatMarkedShapes n).attach.map (fun shape =>
        (⟨shape.val, (flat_marked_shapes_mem_iff n shape.val.1 shape.val.2).mp shape.property⟩ : FlatMarkedLiteralShapeKey n))).map Subtype.val).Nodup := by
      simp only [List.map_map, Function.comp_def]
      change ((flatMarkedShapes n).attach.map Subtype.val).Nodup
      rw [List.attach_map_subtype_val]
      exact flat_marked_shapes_nodup n
    exact List.Pairwise.of_map Subtype.val (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete shape := List.mem_map.mpr
    ⟨⟨shape.val, (flat_marked_shapes_mem_iff n shape.val.1 shape.val.2).mpr shape.property⟩, List.mem_attach _ _, rfl⟩
end
section
variable {V : Type u}
abbrev FlatMarkedPortalAllocation (vertices : FiniteListing V) (h x : V) (groups : List Nat) :=
  {allocation : FlatMarkedRootAllocation vertices h (1 :: groups) // ∀ v, allocation.tag v = some 0 ↔ v = x}
end
section
variable {V : Type u}
abbrev SelfcoreChainOrdinary (h m : V) := {v : V // v ≠ h ∧ v ≠ m}
end
section
variable {V : Type u}
noncomputable def selfcoreChainOrdinaryListing (vertices : FiniteListing V) (h m : V) :
    FiniteListing (SelfcoreChainOrdinary h m) := subtypeListing vertices _
end
section
variable {V : Type u}
structure FlatMarkedLabelFrame (vertices : FiniteListing V) (h m : V) (groups : List Nat) where
  owner : V → Sum Bool (Fin groups.length)
  entry : ∀ v, owner v = .inl false ↔ v = h
  portal : ∀ v, owner v = .inl true ↔ v = m
  population : ∀ i : Fin groups.length,
    (subtypeListing (selfcoreChainOrdinaryListing vertices h m) (fun a => owner a.val = .inr i)).elements.length = groups[i.val]
end
section
variable {V : Type u}
abbrev FlatMarkedLabelCode (vertices : FiniteListing V) (h m : V) (groups : List Nat) :=
  {tag : SelfcoreChainOrdinary h m → Fin groups.length // ∀ i,
    (tagFiberListing (selfcoreChainOrdinaryListing vertices h m) tag i).elements.length = groups[i.val]}
end
section
variable {V : Type u}
noncomputable def flatMarkedLabelCodeListing (vertices : FiniteListing V) (h m : V) (groups : List Nat) :
    FiniteListing (FlatMarkedLabelCode vertices h m groups) :=
  subtypeListing (generalPiListing (selfcoreChainOrdinaryListing vertices h m) (fun _ => finListing groups.length)) _
end
section
variable {V : Type u}
noncomputable def flatMarkedLabelCodeToFrame (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) (code : FlatMarkedLabelCode vertices h m groups) :
    FlatMarkedLabelFrame vertices h m groups := by
  let owner : V → Sum Bool (Fin groups.length) := fun v =>
    if root : v = h then .inl false else if mark : v = m then .inl true else .inr (code.val ⟨v, root, mark⟩)
  have ordinary : ∀ a : SelfcoreChainOrdinary h m, owner a.val = .inr (code.val a) := by
    intro a
    simp only [owner, dite_eq_right a.property.1, dite_eq_right a.property.2]
  refine ⟨owner, ?_, ?_, ?_⟩
  · intro v
    by_cases root : v = h
    · simp [owner, root]
    · by_cases mark : v = m <;> simp [owner, root, mark]
  · intro v
    by_cases root : v = h
    · simp [owner, root, Ne.symm different]
    · by_cases mark : v = m <;> simp [owner, root, mark, different]
  · intro i
    have predicates : (fun a : SelfcoreChainOrdinary h m => owner a.val = Sum.inr i) = (fun a => code.val a = i) := by
      funext a
      rw [ordinary a]
      exact propext ⟨Sum.inr.inj, congrArg Sum.inr⟩
    rw [predicates]
    exact code.property i
end
section
variable {V : Type u}
noncomputable def flatMarkedLabelFrameTag (vertices : FiniteListing V) {h m : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h m groups) (a : SelfcoreChainOrdinary h m) : Fin groups.length :=
  Classical.choose (show ∃ i, frame.owner a.val = Sum.inr i from by
    cases hit : frame.owner a.val with
    | inl flag =>
      cases flag
      · exact False.elim (a.property.1 ((frame.entry a.val).mp hit))
      · exact False.elim (a.property.2 ((frame.portal a.val).mp hit))
    | inr i => exact ⟨i, rfl⟩)
end
section
variable {V : Type u}
theorem flat_marked_label_frame_ordinary_owner (vertices : FiniteListing V) {h m : V} {groups : List Nat} (frame : FlatMarkedLabelFrame vertices h m groups) (a :
    SelfcoreChainOrdinary h m) : frame.owner a.val = .inr (flatMarkedLabelFrameTag vertices frame a) := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedLabelFrameToCode (vertices : FiniteListing V) {h m : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h m groups) : FlatMarkedLabelCode vertices h m groups := by
  let tag := flatMarkedLabelFrameTag vertices frame
  refine ⟨tag, ?_⟩
  intro i
  have predicates : (fun a : SelfcoreChainOrdinary h m => tag a = i) = (fun a => frame.owner a.val = .inr i) := by
    funext a
    have owner := flat_marked_label_frame_ordinary_owner vertices frame a
    rw [owner]
    exact propext ⟨congrArg Sum.inr, Sum.inr.inj⟩
  change (subtypeListing (selfcoreChainOrdinaryListing vertices h m) (fun a => tag a = i)).elements.length = _
  rw [predicates]
  exact frame.population i
end
section
variable {V : Type u}
theorem flat_marked_label_code_frame_code (vertices : FiniteListing V) {h m : V} (different : m ≠ h) (groups : List Nat) (code : FlatMarkedLabelCode vertices h m groups) :
    flatMarkedLabelFrameToCode vertices (flatMarkedLabelCodeToFrame vertices different groups code) = code := by sorry
end
section
variable {V : Type u}
theorem flat_marked_label_frame_code_frame (vertices : FiniteListing V) {h m : V} (different : m ≠ h) (groups : List Nat) (frame : FlatMarkedLabelFrame vertices h m groups) :
    flatMarkedLabelCodeToFrame vertices different groups (flatMarkedLabelFrameToCode vertices frame) = frame := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedLabelFrameCodeLabels (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) :
    LabelIso (FlatMarkedLabelFrame vertices h m groups) (FlatMarkedLabelCode vertices h m groups) where
  forward := flatMarkedLabelFrameToCode vertices
  backward := flatMarkedLabelCodeToFrame vertices different groups
  left_inverse := flat_marked_label_frame_code_frame vertices different groups
  right_inverse := flat_marked_label_code_frame_code vertices different groups
end
section
variable {V : Type u}
noncomputable def flatMarkedLabelFrameListing (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (groups : List Nat) : FiniteListing (FlatMarkedLabelFrame vertices h m groups) :=
  listingViaLabels (flatMarkedLabelFrameCodeLabels vertices different groups)
    (flatMarkedLabelCodeListing vertices h m groups)
end
section
variable {V : Type u}
def flatMarkedFrameRootTag {vertices : FiniteListing V} {h x : V} {groups : List Nat}
    (frame : FlatMarkedLabelFrame vertices h x groups) : V → Option Nat := fun v =>
  match frame.owner v with
  | .inl false => none
  | .inl true => some 0
  | .inr i => some (i.val + 1)
end
section
variable {V : Type u}
theorem flat_marked_frame_root_tag_entry {vertices : FiniteListing V} {h x : V} {groups : List Nat} (frame : FlatMarkedLabelFrame vertices h x groups) (v : V) :
    flatMarkedFrameRootTag frame v = none ↔ v = h := by sorry
end
section
variable {V : Type u}
theorem flat_marked_frame_root_tag_portal {vertices : FiniteListing V} {h x : V} {groups : List Nat} (frame : FlatMarkedLabelFrame vertices h x groups) (v : V) :
    flatMarkedFrameRootTag frame v = some 0 ↔ v = x := by sorry
end
section
variable {C : Type u} {F : Type w} {V : Type q}
theorem selection_size_at_point (vertices : FiniteListing V) (point : V) (test : V → Prop) : selectionSize vertices.elements (fun v => v = point ∧ test v) = bitValue (decide (test
    point)) := by sorry
end
section
variable {V : Type u}
theorem selection_size_zero_iff_absent (vertices : FiniteListing V) (chosen : V → Prop) : selectionSize vertices.elements chosen = 0 ↔ ∀ v, ¬ chosen v := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedFrameToPortalAllocation (vertices : FiniteListing V) (h x : V) (groups : List Nat)
    (frame : FlatMarkedLabelFrame vertices h x groups) : FlatMarkedPortalAllocation vertices h x groups := by
  refine ⟨⟨flatMarkedFrameRootTag frame, flat_marked_frame_root_tag_entry frame, ?_⟩,
    flat_marked_frame_root_tag_portal frame⟩
  intro n
  cases n with
  | zero =>
    have predicates : (fun v => flatMarkedFrameRootTag frame v = some 0) = (fun v => v = x ∧ True) := by
      funext v
      exact propext ((flat_marked_frame_root_tag_portal frame v).trans (by simp))
    rw [predicates, selection_size_at_point]
    simp [bitValue]
  | succ n =>
    by_cases bounded : n < groups.length
    · let i : Fin groups.length := ⟨n, bounded⟩
      have predicates : (fun v => flatMarkedFrameRootTag frame v = some (n + 1)) = (fun v => frame.owner v = .inr i) := by
        funext v
        cases hit : frame.owner v with
        | inl flag => cases flag <;> simp [flatMarkedFrameRootTag, hit]
        | inr j =>
          simp only [flatMarkedFrameRootTag, hit, Option.some.injEq, Sum.inr.injEq]
          apply propext
          constructor
          · intro same
            apply Fin.ext
            dsimp only [i]
            omega
          · intro same
            exact congrArg (fun j : Fin groups.length => j.val + 1) same
      rw [predicates, List.getElem?_cons_succ]
      let ordinary := selfcoreChainOrdinaryListing vertices h x
      let source := subtypeListing ordinary (fun a => frame.owner a.val = .inr i)
      let target := subtypeListing vertices (fun v => frame.owner v = .inr i)
      have ordinaryPoint : ∀ v : {v : V // frame.owner v = .inr i}, v.val ≠ h ∧ v.val ≠ x := by
        intro v
        constructor
        · intro same
          have owner := (frame.entry v.val).mpr same
          rw [v.property] at owner
          cases owner
        · intro same
          have owner := (frame.portal v.val).mpr same
          rw [v.property] at owner
          cases owner
      let forward := fun a : {a : SelfcoreChainOrdinary h x // frame.owner a.val = .inr i} =>
        (⟨a.val.val, a.property⟩ : {v : V // frame.owner v = .inr i})
      let backward := fun v : {v : V // frame.owner v = .inr i} =>
        (⟨⟨v.val, ordinaryPoint v⟩, v.property⟩ : {a : SelfcoreChainOrdinary h x // frame.owner a.val = .inr i})
      have size := bijection_listing_length source target forward backward
        (fun a => by apply Subtype.ext; apply Subtype.ext; rfl) (fun v => by apply Subtype.ext; rfl)
      have actual := frame.population i
      change source.elements.length = groups[n] at actual
      change source.elements.length = (subtypeListing vertices (fun v => frame.owner v = .inr i)).elements.length at size
      rw [selection_size_listing vertices (fun v => frame.owner v = .inr i)] at size
      rw [← size, actual]
      simp [bounded]
    · have absent : ∀ v, ¬ flatMarkedFrameRootTag frame v = some (n + 1) := by
        intro v
        cases hit : frame.owner v with
        | inl flag => cases flag <;> simp [flatMarkedFrameRootTag, hit]
        | inr i =>
          simp only [flatMarkedFrameRootTag, hit, Option.some.injEq]
          intro same
          have inside := i.isLt
          omega
      have zero := (selection_size_zero_iff_absent vertices (fun v => flatMarkedFrameRootTag frame v = some (n + 1))).mpr absent
      rw [zero, List.getElem?_cons_succ, List.getElem?_eq_none (by omega)]
      rfl
end
section
variable {V : Type u}
theorem flat_marked_allocation_ordinary_slot (vertices : FiniteListing V) (h x : V) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (a : SelfcoreChainOrdinary h x) : ∃ i : Fin groups.length, allocation.tag a.val = some (i.val + 1) := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedAllocationOrdinaryTag (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    SelfcoreChainOrdinary h x → Fin groups.length :=
  fun a => Classical.choose (flat_marked_allocation_ordinary_slot vertices h x groups allocation firstPortal a)
end
section
variable {V : Type u}
theorem flat_marked_allocation_ordinary_tag_spec (vertices : FiniteListing V) (h x : V) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (a : SelfcoreChainOrdinary h x) : allocation.tag a.val = some ((flatMarkedAllocationOrdinaryTag vertices h x groups
    allocation firstPortal a).val + 1) := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedAllocationOrdinaryFiberLabels (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (i : Fin groups.length) :
    LabelIso (TagFiber (flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal) i)
      {v : V // allocation.tag v = some (i.val + 1)} := by
  let tag := flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal
  have spec := flat_marked_allocation_ordinary_tag_spec vertices h x groups allocation firstPortal
  have ordinary : ∀ v : {v : V // allocation.tag v = some (i.val + 1)}, v.val ≠ h ∧ v.val ≠ x := by
    intro v
    constructor
    · intro same
      have empty := (allocation.entry v.val).mpr same
      rw [v.property] at empty
      cases empty
    · intro same
      have zero := (firstPortal v.val).mpr same
      rw [v.property] at zero
      have impossible := Option.some.inj zero
      omega
  let forward := fun a : TagFiber tag i =>
    (⟨a.val.val, by
      have selected := spec a.val
      change allocation.tag a.val.val = some ((tag a.val).val + 1) at selected
      rw [a.property] at selected
      exact selected⟩ : {v : V // allocation.tag v = some (i.val + 1)})
  let backward := fun v : {v : V // allocation.tag v = some (i.val + 1)} =>
    (⟨⟨v.val, ordinary v⟩, by
      apply Fin.ext
      have same := Option.some.inj ((spec ⟨v.val, ordinary v⟩).symm.trans v.property)
      change (tag ⟨v.val, ordinary v⟩).val + 1 = i.val + 1 at same
      omega⟩ : TagFiber tag i)
  refine ⟨forward, backward, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro v
    apply Subtype.ext
    rfl
end
section
variable {V : Type u}
noncomputable def flatMarkedRootAllocationToLabelCode (vertices : FiniteListing V) (h x : V)
    (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    FlatMarkedLabelCode vertices h x groups := by
  let tag := flatMarkedAllocationOrdinaryTag vertices h x groups allocation firstPortal
  refine ⟨tag, ?_⟩
  intro i
  let labels := flatMarkedAllocationOrdinaryFiberLabels vertices h x groups allocation firstPortal i
  have size := bijection_listing_length (tagFiberListing (selfcoreChainOrdinaryListing vertices h x) tag i)
    (subtypeListing vertices (fun v => allocation.tag v = some (i.val + 1)))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [selection_size_listing, allocation.population, List.getElem?_cons_succ] at size
  simpa [i.isLt] using size
end
section
variable {V : Type u}
noncomputable def flatMarkedRootAllocationToFrame (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedRootAllocation vertices h (1 :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) :
    FlatMarkedLabelFrame vertices h x groups :=
  flatMarkedLabelCodeToFrame vertices different groups
    (flatMarkedRootAllocationToLabelCode vertices h x groups allocation firstPortal)
end
section
variable {V : Type u}
noncomputable def flatMarkedPortalAllocationToFrame (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedPortalAllocation vertices h x groups) :
    FlatMarkedLabelFrame vertices h x groups :=
  flatMarkedRootAllocationToFrame vertices different groups allocation.val allocation.property
end
section
variable {V : Type u}
theorem flat_marked_frame_allocation_frame (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (groups : List Nat) (frame : FlatMarkedLabelFrame vertices h x groups) :
    flatMarkedPortalAllocationToFrame vertices different groups (flatMarkedFrameToPortalAllocation vertices h x groups frame) = frame := by sorry
end
section
variable {V : Type u}
theorem flat_marked_portal_allocation_frame_allocation (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (groups : List Nat) (allocation : FlatMarkedPortalAllocation
    vertices h x groups) : flatMarkedFrameToPortalAllocation vertices h x groups (flatMarkedPortalAllocationToFrame vertices different groups allocation) = allocation := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedPortalAllocationFrameLabels (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) :
    LabelIso (FlatMarkedPortalAllocation vertices h x groups) (FlatMarkedLabelFrame vertices h x groups) where
  forward := flatMarkedPortalAllocationToFrame vertices different groups
  backward := flatMarkedFrameToPortalAllocation vertices h x groups
  left_inverse := flat_marked_portal_allocation_frame_allocation vertices different groups
  right_inverse := flat_marked_frame_allocation_frame vertices different groups
end
section
variable {V : Type u}
noncomputable def flatMarkedPortalAllocationListing (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (groups : List Nat) : FiniteListing (FlatMarkedPortalAllocation vertices h x groups) :=
  listingViaLabels (flatMarkedPortalAllocationFrameLabels vertices different groups)
    (flatMarkedLabelFrameListing vertices different groups)
end
section
variable {V : Type u}
noncomputable def coverPredicateListing (vertices : FiniteListing V) (required : V → Prop) :
    FiniteListing (CoverPredicate required) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _
end
section
variable {V : Type u}
noncomputable def dagraphListing (vertices : FiniteListing V) : FiniteListing (DAGraph V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _
end
section
variable {C L P : Type u}
noncomputable def flatMarkedConeListing (cones : FiniteListing C) (portal : C) :
    FiniteListing (FlatMarkedConeData C portal) :=
  sigmaListing (subtypeListing (dagraphListing cones) (fun dag => ∀ c, Source dag.val c ↔ c = portal))
    (fun dag => coverPredicateListing cones (Sink dag.val.val))
end
section
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}
noncomputable def matrixListing (rows : FiniteListing R) (targets : FiniteListing T) :
    FiniteListing (R → T → Prop) :=
  functionListing rows (predicateListing targets.elements targets.complete) (fun _ => False)
end
section
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}
noncomputable def requiredColumnsListing (rows : FiniteListing R) (targets : FiniteListing T)
    (required : T → Prop) : FiniteListing (RequiredColumns R T required) :=
  subtypeListing (matrixListing rows targets) _
end
section
variable {V : Type u} {P : Type w}
noncomputable def flatMarkedLimboListing (vertices : FiniteListing V) (pool : FiniteListing P) :
    FiniteListing (FlatMarkedLimboData V P) :=
  sigmaListing (dagraphListing vertices) (fun dag => productListing
    (coverPredicateListing vertices (Sink dag.val))
    (requiredColumnsListing pool vertices (Source dag.val)))
end
section
variable {C L P : Type u}
noncomputable def flatMarkedPortalBitsListing (pool : FiniteListing P) :
    FiniteListing (FlatMarkedPortalBits L P) :=
  subtypeListing (predicateListing pool.elements pool.complete) _
end
section
variable {C L P : Type u}
noncomputable def flatMarkedShellFactorListing (cones : FiniteListing C)
    (limbos : FiniteListing L) (pool : FiniteListing P) (portal : C) :
    FiniteListing (FlatMarkedShellFactorCode C L P portal) :=
  productListing (flatMarkedConeListing cones portal)
    (productListing (flatMarkedLimboListing limbos pool) (flatMarkedPortalBitsListing pool))
end
section
variable {V : Type u} {W : Type w}
noncomputable def flatMarkedRecursiveCodeListing (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) :
    FiniteListing (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code := by
  cases kg with
  | nil =>
    rw [flatMarkedRecursiveFrameInterpreter.eq_def [] c vertices h allocation]
    exact flatStrongGraphListing vertices h
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
    let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let childListing := flatMarkedRecursiveCodeListing rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
    exact sigmaListing childListing (fun code => flatMarkedShellFactorListing cones limbos
      (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex (child.assemble code).val entry) child.mark p)) portal)
termination_by kg.length
end
section
variable {V : Type u}
theorem flat_marked_recursive_frame_first_portal (vertices : FiniteListing V) (h : V) (k g c : Nat) (rest : List (Nat × Nat)) (allocation : FlatMarkedRootAllocation vertices h
    (flatMarkedRootLabelGroups ((k, g) :: rest) c)) : ∀ v, allocation.tag v = some 0 ↔ v = (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).mark := by
    sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeMarkedPortalCodeLabels (vertices : FiniteListing V) (h x : V)
    (k g c : Nat) (rest : List (Nat × Nat)) :
    LabelIso (FlatMarkedWholeMarkedCode vertices h x ((k, g) :: rest) c)
      ((allocation : FlatMarkedPortalAllocation vertices h x (flatMarkedLabelGroups ((k, g) :: rest) c)) ×
        (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).Code) where
  forward := fun code => ⟨⟨code.val.1, fun v => by
    have portal := flat_marked_recursive_frame_first_portal vertices h k g c rest code.val.1 v
    have mark := code.property
    change (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h code.val.1).mark = x at mark
    rw [mark] at portal
    exact portal⟩, code.val.2⟩
  backward := fun code => ⟨⟨code.1.val, code.2⟩, by
    have portal := flat_marked_recursive_frame_first_portal vertices h k g c rest code.1.val
    exact (code.1.property _).mp ((portal _).mpr rfl)⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
end
section

noncomputable def flatMarkedManuscriptProfileShellCodeListing {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h)
    (shape : FlatMarkedLiteralShapeKey vertices.elements.length) :
    FiniteListing (FlatMarkedWholeMarkedCode vertices h x shape.val.1 shape.val.2) := by
  rcases shape with ⟨⟨kg,c⟩,legal⟩
  cases kg with
  | nil => exact False.elim (legal.1 rfl)
  | cons pair rest =>
    rcases pair with ⟨k,g⟩
    exact listingViaLabels (flatMarkedWholeMarkedPortalCodeLabels vertices h x k g c rest)
      (sigmaListing (flatMarkedPortalAllocationListing vertices different
        (flatMarkedLabelGroups ((k,g)::rest) c))
        (fun allocation => flatMarkedRecursiveCodeListing ((k,g)::rest) c vertices h allocation.val))
end
section

noncomputable def flatMarkedManuscriptWholeShellCodeListing {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    FiniteListing (FlatMarkedManuscriptWholeShellCodes vertices h x) :=
  sigmaListing (flatMarkedLiteralShapeListing vertices.elements.length)
    (flatMarkedManuscriptProfileShellCodeListing vertices different)
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeValidGraphListing (vertices : FiniteListing V) (h x : V) :
    FiniteListing (FlatMarkedWholeValidGraph V h x) :=
  subtypeListing (flatStrongGraphListing vertices h) (fun graph => T1T2Collapse graph.val x)
end
section
variable {I : Type u}
def numericSequentialMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first :: rest =>
      Binomial total first * numericSequentialMultinomial (total - first) rest
end
section

def standaloneValidHeaderFMMCacheEncode {Other : Type u} (tag : String)
    (view : List (Nat × StandaloneEverywhereDAGTable)) : StandaloneValidHeaderFMMSharedCache Other :=
  view.map (fun entry => ((tag, entry.1), Sum.inl entry.2))
end
section

def standaloneValidHeaderFMMCacheAssemble {Other : Type u}
    (dag ssd : List (Nat × StandaloneEverywhereDAGTable))
    (foreign : StandaloneValidHeaderFMMSharedCache Other) : StandaloneValidHeaderFMMSharedCache Other :=
  standaloneValidHeaderFMMCacheEncode "d" dag ++ standaloneValidHeaderFMMCacheEncode "s" ssd ++ foreign
end
section

def standaloneValidHeaderFMMCacheForeign {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other) : StandaloneValidHeaderFMMSharedCache Other :=
  cache.filter (fun entry => entry.1.1 != "d" && entry.1.1 != "s")
end
section

abbrev StandaloneEverywhereDAGState := List ((String × Nat) × StandaloneEverywhereDAGTable)
end
section

structure StandaloneValidHeaderFMMSSDState where
  dag : StandaloneEverywhereDAGState
  ssd : List (Nat × StandaloneEverywhereDAGTable)
end
section
variable {V : Type u}
def flatMarkedLabelsLoop : Nat → List Nat → Nat → Option Nat
  | remaining, [], product => if remaining = 0 then some product else none
  | remaining, first :: rest, product =>
      if first ≤ remaining then flatMarkedLabelsLoop (remaining - first) rest (product * Binomial remaining first)
      else none
end
section
variable {V : Type u}
def flatMarkedLabelsNative (total : Nat) (groups : List Nat) : Option Nat :=
  flatMarkedLabelsLoop total groups 1
end
section

def standaloneEverywhereShoot (p m r : Nat) : Int :=
  ((List.range (m + 1)).map (fun v =>
    (-1 : Int) ^ (m - v) * (Binomial m v : Int) * (((1 : Nat) <<< (v + r) : Int) - 1) ^ p)).sum
end
section

def standaloneEverywhereDAGItem (n k i : Nat) (table : StandaloneEverywhereDAGTable)
    (entry : (Nat × Nat) × Int) : StandaloneEverywhereDAGTable :=
  let weight := standaloneEverywhereShoot (k - i) entry.1.1 (n - k - entry.1.1)
  if weight = 0 then table else
    weightedTableInsert ((k, entry.1.2 + i),
      (Binomial n k : Int) * (Binomial k i : Int) * entry.2 * weight) table
end
section

def standaloneEverywhereDAGRows (n k i : Nat) (child table : StandaloneEverywhereDAGTable) :
    StandaloneEverywhereDAGTable :=
  child.foldl (standaloneEverywhereDAGItem n k i) table
end
section

abbrev standaloneEverywhereDAGSkip (n k i : Nat) : Prop :=
  (k < n ∧ i = k) ∨ (k = n ∧ i ≠ k)
end
section

def standaloneEverywhereDAGLayer
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (n k : Nat) : List Nat → StandaloneEverywhereDAGTable → StandaloneEverywhereDAGState →
      StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState
  | [], table, state => (table, state)
  | i :: indices, table, state =>
    if standaloneEverywhereDAGSkip n k i then standaloneEverywhereDAGLayer query n k indices table state else
      let child := query (n - k) state
      let next := standaloneEverywhereDAGRows n k i child.1 table
      standaloneEverywhereDAGLayer query n k indices next child.2
end
section

def standaloneEverywhereDAGLayers
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (n : Nat) : List Nat → StandaloneEverywhereDAGTable → StandaloneEverywhereDAGState →
      StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState
  | [], table, state => (table, state)
  | k :: sizes, table, state =>
    let layer := standaloneEverywhereDAGLayer query n k (List.range (k + 1)) table state
    standaloneEverywhereDAGLayers query n sizes layer.1 layer.2
end
section

def standaloneEverywhereDAGFresh
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (n : Nat) (state : StandaloneEverywhereDAGState) : StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState :=
  if n = 0 then ([((0, 0), 1)], state) else
    standaloneEverywhereDAGLayers query n (List.range' 1 n) [] state
end
section

def standaloneEverywhereDAGStore (n : Nat) (table : StandaloneEverywhereDAGTable)
    (state : StandaloneEverywhereDAGState) : StandaloneEverywhereDAGState :=
  (("d", n), table) :: state.filter (fun entry => entry.1 != ("d", n))
end
section

def standaloneEverywhereDAGQuery : Nat → Nat → StandaloneEverywhereDAGState →
    StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState
  | 0, n, state => ((state.lookup ("d", n)).getD [], state)
  | fuel + 1, n, state =>
    match state.lookup ("d", n) with
    | some table => (table, state)
    | none =>
      let fresh := standaloneEverywhereDAGFresh (standaloneEverywhereDAGQuery fuel) n state
      (fresh.1, standaloneEverywhereDAGStore n fresh.1 fresh.2)
end
section

def standaloneEverywhereDAGSourceQuery (n : Nat) (state : StandaloneEverywhereDAGState) :
    StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState := standaloneEverywhereDAGQuery (n + 1) n state
end
section

def standaloneEverywhereFlatStrongQuery (n : Nat) (state : StandaloneEverywhereDAGState) :
    Int × StandaloneEverywhereDAGState :=
  if n = 1 then (1, state) else
    let d := n - 1
    let dag := standaloneEverywhereDAGSourceQuery d state
    ((dag.1.map (fun entry => entry.2 * ((1 : Nat) <<< (d - entry.1.1) : Int) *
      ((1 : Nat) <<< (d - entry.1.2) : Int))).sum, dag.2)
end
section

def standaloneValidHeaderFMMSSDItem (n : Nat) (entry : (Nat × Nat) × Int)
    (table : StandaloneEverywhereDAGTable) (d : Nat) : StandaloneEverywhereDAGTable :=
  let w := Binomial (n - 1 - entry.1.1) (d - entry.1.1)
  if w = 0 then table else weightedTableInsert ((d, entry.1.2), entry.2 * (w : Int)) table
end
section

def standaloneValidHeaderFMMSSDDegrees (n : Nat) (entry : (Nat × Nat) × Int)
    (degrees : List Nat) (table : StandaloneEverywhereDAGTable) : StandaloneEverywhereDAGTable :=
  degrees.foldl (standaloneValidHeaderFMMSSDItem n entry) table
end
section

def standaloneValidHeaderFMMSSDRows (n : Nat) (child table : StandaloneEverywhereDAGTable) :
    StandaloneEverywhereDAGTable :=
  child.foldl (fun current entry => standaloneValidHeaderFMMSSDDegrees n entry
    ((List.range (n - entry.1.1)).map (fun i => entry.1.1 + i)) current) table
end
section

def standaloneValidHeaderFMMSSDFresh (n : Nat) (state : StandaloneEverywhereDAGState) :
    StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState :=
  if n = 1 then ([((0, 1), 1)], state) else
    let child := standaloneEverywhereDAGSourceQuery (n - 1) state
    (standaloneValidHeaderFMMSSDRows n child.1 [], child.2)
end
section

def standaloneValidHeaderFMMSSDStore (n : Nat) (table : StandaloneEverywhereDAGTable)
    (state : StandaloneValidHeaderFMMSSDState) : StandaloneValidHeaderFMMSSDState :=
  ⟨state.dag, (n, table) :: state.ssd.filter (fun entry => entry.1 != n)⟩
end
section

def standaloneValidHeaderFMMSSDQuery (n : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMSSDState :=
  match state.ssd.lookup n with
  | some table => (table, state)
  | none =>
    let fresh := standaloneValidHeaderFMMSSDFresh n state.dag
    (fresh.1, standaloneValidHeaderFMMSSDStore n fresh.1 ⟨fresh.2, state.ssd⟩)
end
section

def standaloneValidHeaderFMMConeQuery (m : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Int × StandaloneValidHeaderFMMSSDState :=
  let ssd := standaloneValidHeaderFMMSSDQuery m state
  ((ssd.1.map (fun entry => entry.2 * ((1 : Nat) <<< (m - entry.1.2) : Int))).sum, ssd.2)
end
section

def standaloneValidHeaderFMMYQuery (gamma pool : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Int × StandaloneValidHeaderFMMSSDState :=
  if gamma = 0 then (1, state) else
    let dag := standaloneEverywhereDAGSourceQuery gamma state.dag
    ((dag.1.map (fun entry => entry.2 * ((1 : Nat) <<< (gamma - entry.1.2) : Int) *
      ((((1 : Nat) <<< pool) - 1) ^ entry.1.1 : Nat) *
      ((1 : Nat) <<< (pool * (gamma - entry.1.1)) : Int))).sum, ⟨dag.2, state.ssd⟩)
end
section

def standaloneValidHeaderFMMShellFactorQuery (c : Nat) (delta : Int) (skipcone0 : Bool)
    (sufg : Nat) (cell : (Nat × Nat) × Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Nat × StandaloneValidHeaderFMMSSDState :=
  let p := (c : Int) + (sufg : Int) + delta
  if p < 0 then (0, state) else
    let cone := if skipcone0 = true ∧ cell.2 = 0 then (1, state) else
      standaloneValidHeaderFMMConeQuery (1 + cell.1.1) state
    let y := standaloneValidHeaderFMMYQuery cell.1.2 p.toNat cone.2
    (cone.1.toNat * y.1.toNat * (((1 : Nat) <<< p.toNat) - (if cell.1.2 = 0 then 1 else 0)), y.2)
end
section

def standaloneValidHeaderFMMShellLoopQuery : List ((Nat × Nat) × Nat) → Nat → Int → Bool →
    Nat → Nat → StandaloneValidHeaderFMMSSDState → Nat × StandaloneValidHeaderFMMSSDState
  | [], _, _, _, _, w, state => (w, state)
  | cell :: rest, c, delta, skipcone0, sufg, w, state =>
      let p := (c : Int) + (sufg : Int) + delta
      if p < 0 then (0, state) else
        let factor := standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state
        let next := w * factor.1
        if next = 0 then (0, factor.2) else
          standaloneValidHeaderFMMShellLoopQuery rest c delta skipcone0 (sufg + cell.1.2) next factor.2
end
section

def standaloneValidHeaderFMMShellQuery (kg : List (Nat × Nat)) (c : Nat) (delta : Int)
    (skipcone0 : Bool) (state : StandaloneValidHeaderFMMSSDState) :
    Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMShellLoopQuery kg.zipIdx.reverse c delta skipcone0 0 1 state
end
section

def standaloneValidHeaderFMMMarkedRowQuery (n : Nat) (shape : List (Nat × Nat) × Nat)
    (state : StandaloneValidHeaderFMMSSDState) : Nat × StandaloneValidHeaderFMMSSDState :=
  let labels := (flatMarkedLabelsNative (n - 2) (flatMarkedLabelGroups shape.1 shape.2)).getD 0
  let core := standaloneEverywhereFlatStrongQuery shape.2 state.dag
  let shells := standaloneValidHeaderFMMShellQuery shape.1 shape.2 0 false ⟨core.2, state.ssd⟩
  (labels * core.1.toNat * shells.1, shells.2)
end
section

def standaloneValidHeaderFMMMarkedRowsQuery (n : Nat) : List (List (Nat × Nat) × Nat) → Nat →
    StandaloneValidHeaderFMMSSDState → Nat × StandaloneValidHeaderFMMSSDState
  | [], total, state => (total, state)
  | shape :: rest, total, state =>
      let row := standaloneValidHeaderFMMMarkedRowQuery n shape state
      standaloneValidHeaderFMMMarkedRowsQuery n rest (total + row.1) row.2
end
section

def standaloneValidHeaderFMMMarkedQuery (n : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMMarkedRowsQuery n (flatMarkedShapes n) 0 state
end
section

def standaloneValidHeaderFMMCacheView {Other : Type u} (tag : String) :
    StandaloneValidHeaderFMMSharedCache Other → List (Nat × StandaloneEverywhereDAGTable)
  | [] => []
  | (key, payload) :: rest =>
      match payload with
      | .inl table => if key.1 = tag then (key.2, table) :: standaloneValidHeaderFMMCacheView tag rest
        else standaloneValidHeaderFMMCacheView tag rest
      | .inr _ => standaloneValidHeaderFMMCacheView tag rest
end
section

def standaloneValidHeaderFMMSharedProject {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other) : StandaloneValidHeaderFMMSSDState :=
  ⟨(standaloneValidHeaderFMMCacheView "d" cache).map (fun entry => (("d", entry.1), entry.2)),
    standaloneValidHeaderFMMCacheView "s" cache⟩
end
section

def standaloneValidHeaderFMMSharedMarkedQuery {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) : Nat × StandaloneValidHeaderFMMSharedCache Other :=
  let result := standaloneValidHeaderFMMMarkedQuery n (standaloneValidHeaderFMMSharedProject cache)
  (result.1, standaloneValidHeaderFMMCacheAssemble
    (result.2.dag.map (fun entry => (entry.1.2, entry.2))) result.2.ssd
      (standaloneValidHeaderFMMCacheForeign cache))
end
section

theorem flat_marked_manuscript_ENTIRE_FL1_master_formula_and_actual_cold_source {Other V : Type}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    let master := ((flatMarkedShapes vertices.elements.length).map (fun shape =>
      numericSequentialMultinomial (vertices.elements.length-2)
        (flatMarkedLabelGroups shape.1 shape.2) * FlatStrongNumber shape.2 *
          (flatMarkedManuscriptShellFactorWord shape.2 shape.1).prod)).sum
    finiteCardinality ⟨flatMarkedWholeValidGraphListing vertices h x⟩ = master ∧
    finiteCardinality ⟨flatMarkedManuscriptWholeShellCodeListing vertices different⟩ = master ∧
    (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length
      ([] : StandaloneValidHeaderFMMSMSharedCache Other)).1 = master := by sorry
end
section

def StandaloneValidHeaderFMMCacheTagTyped {Other : Type u} (tag : String)
    (cache : StandaloneValidHeaderFMMSharedCache Other) : Prop :=
  ∀ entry ∈ cache, entry.1.1 = tag → ∃ table, entry.2 = Sum.inl table
end
section

def StandaloneEverywhereDAGStored (n : Nat) (table : StandaloneEverywhereDAGTable) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ entry ∈ table,
    0 < entry.2 ∧ entry.1.1 ≤ n ∧ entry.1.2 ≤ n
end
section

def StandaloneEverywhereDAGCacheStored (state : StandaloneEverywhereDAGState) : Prop :=
  (state.map Prod.fst).Nodup ∧ ∀ entry ∈ state,
    entry.1.1 = "d" ∧ StandaloneEverywhereDAGStored entry.1.2 entry.2
end
section

def standaloneEverywhereDAGCountObservation (n : Nat) (observe : Nat × Nat → Int) : Int :=
  IntPrefixSum (n + 1) (fun k => IntPrefixSum (n + 1) (fun l =>
    dagSourceSinkTable n k l * observe (k, l)))
end
section

def StandaloneEverywhereDAGCountModels (n : Nat) (table : StandaloneEverywhereDAGTable) : Prop :=
  ∀ observe, weightedTableObservation table observe = standaloneEverywhereDAGCountObservation n observe
end
section

def StandaloneEverywhereDAGCacheModels (state : StandaloneEverywhereDAGState) : Prop :=
  StandaloneEverywhereDAGCacheStored state ∧ ∀ entry ∈ state,
    StandaloneEverywhereDAGCountModels entry.1.2 entry.2
end
section

def standaloneValidHeaderFMMSSDDegreeObservation (n : Nat) (key : Nat × Nat)
    (observe : Nat × Nat → Int) : Int :=
  (((List.range (n - key.1)).map (fun i => key.1 + i)).map (fun d =>
    (Binomial (n - 1 - key.1) (d - key.1) : Int) * observe (d, key.2))).sum
end
section

def standaloneValidHeaderFMMSSDCountObservation (n : Nat) (observe : Nat × Nat → Int) : Int :=
  if n = 1 then observe (0, 1) else
    standaloneEverywhereDAGCountObservation (n - 1)
      (fun key => standaloneValidHeaderFMMSSDDegreeObservation n key observe)
end
section

def StandaloneValidHeaderFMMSSDCacheModels (state : StandaloneValidHeaderFMMSSDState) : Prop :=
  StandaloneEverywhereDAGCacheModels state.dag ∧ (state.ssd.map Prod.fst).Nodup ∧
    ∀ entry ∈ state.ssd, 0 < entry.1 ∧ StandaloneEverywhereDAGStored entry.1 entry.2 ∧
      ∀ observe, weightedTableObservation entry.2 observe = standaloneValidHeaderFMMSSDCountObservation entry.1 observe
end
section

def StandaloneValidHeaderFMMSharedCacheModels {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMSharedProject cache) ∧
    StandaloneValidHeaderFMMCacheTagTyped "d" cache ∧ StandaloneValidHeaderFMMCacheTagTyped "s" cache
end
section

def standaloneValidHeaderFMMMarkedCountObservation (n : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) : Int :=
  IntPrefixSum (n + 1) (fun m => IntPrefixSum (n + 1) (fun l =>
    IntPrefixSum (n + 1) (fun d => IntPrefixSum (n + 1) (fun o =>
      markedDAGSourceSinkTable n m l d o * observe (m, l, d, o)))))
end
section

def StandaloneValidHeaderFMMMarkedCountModels (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) : Prop :=
  (∀ observe, weightedTableObservation table observe =
    standaloneValidHeaderFMMMarkedCountObservation n observe) ∧
  ∀ entry ∈ table, 0 < markedDAGSourceSinkTable n entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2
end
section

structure StandaloneValidHeaderFMMMarkedState where
  dag : StandaloneEverywhereDAGState
  marked : List (Nat × StandaloneValidHeaderFMMMarkedTable)
end
section

def StandaloneValidHeaderFMMMarkedStored (table : StandaloneValidHeaderFMMMarkedTable) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ entry ∈ table, 0 < entry.2
end
section

def StandaloneValidHeaderFMMMarkedCacheModels (state : StandaloneValidHeaderFMMMarkedState) : Prop :=
  StandaloneEverywhereDAGCacheModels state.dag ∧ (state.marked.map Prod.fst).Nodup ∧
    ∀ entry ∈ state.marked, StandaloneValidHeaderFMMMarkedStored entry.2 ∧
      StandaloneValidHeaderFMMMarkedCountModels entry.1 entry.2
end
section

def StandaloneValidHeaderFMMMarkedCacheTagTyped {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : Prop :=
  ∀ entry ∈ cache, entry.1.1 = "m3" → ∃ table, entry.2 = Sum.inr (Sum.inl table)
end
section

def standaloneValidHeaderFMMMarkedCacheView {Other : Type u} :
    StandaloneValidHeaderFMMMarkedSharedCache Other → List (Nat × StandaloneValidHeaderFMMMarkedTable)
  | [] => []
  | (key, payload) :: rest =>
    match payload with
    | .inr (.inl table) => if key.1 = "m3" then (key.2, table) :: standaloneValidHeaderFMMMarkedCacheView rest
      else standaloneValidHeaderFMMMarkedCacheView rest
    | _ => standaloneValidHeaderFMMMarkedCacheView rest
end
section

def standaloneValidHeaderFMMMarkedSharedProject {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : StandaloneValidHeaderFMMMarkedState :=
  ⟨(standaloneValidHeaderFMMCacheView "d" cache).map (fun entry => (("d", entry.1), entry.2)),
    standaloneValidHeaderFMMMarkedCacheView cache⟩
end
section

def StandaloneValidHeaderFMMSharedM3Models {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMMarkedCacheModels (standaloneValidHeaderFMMMarkedSharedProject cache) ∧
    StandaloneValidHeaderFMMCacheTagTyped "d" cache ∧ StandaloneValidHeaderFMMMarkedCacheTagTyped cache
end
section

def StandaloneValidHeaderFMMJointCacheModels {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMSharedCacheModels cache ∧ StandaloneValidHeaderFMMSharedM3Models cache
end
section
variable {A : Type u} {B : Type w}
abbrev AcyclicGraph (V : Type u) := {E : V → V → Prop // Acyclic E}
end
section
variable {A : Type u} {B : Type w}
noncomputable def acyclicGraphListing {V : Type u} (vertices : FiniteListing V) :
    FiniteListing (AcyclicGraph V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _
end
section
variable {V : Type u}
noncomputable def fixedSingleSourceDAGListing (vertices : FiniteListing V) : FiniteListing (FixedSingleSourceDAG V) :=
  subtypeListing (acyclicGraphListing (sumListing unitListing vertices)) _
end
section
variable {V : Type u}
noncomputable def fixedSourceMarkedSinkDAGListing (vertices : FiniteListing V) (r : V) :
    FiniteListing (FixedSourceMarkedSinkDAG V r) :=
  subtypeListing (fixedSingleSourceDAGListing vertices) _
end
section
variable {V : Type u}
noncomputable def MarkedSingleSourceCount (vertices : FiniteListing V) (r : V)
    (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) : Nat :=
  finiteCardinality ⟨subtypeListing (fixedSourceMarkedSinkDAGListing vertices r)
    (markedSingleSourceKey vertices r d l e s o q)⟩
end
section
variable {V : Type u}
noncomputable def MarkedSingleSourceNumber : Nat → Nat → Nat → Nat → Bool → Nat → Bool → Nat
  | 0, _, _, _, _, _, _ => 0
  | 1, _, _, _, _, _, _ => 0
  | n + 2, d, l, e, s, o, q => MarkedSingleSourceCount (optionListing (finListing n)) none d l e s o q
end
section

def standaloneValidHeaderFMMSingleSourceMarkedCountObservation (n : Nat)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) : Int :=
  IntPrefixSum n (fun d => IntPrefixSum n (fun l => IntPrefixSum n (fun e => IntPrefixSum n (fun o =>
    ([false,true].map (fun hit => ([false,true].map (fun only =>
      markedSingleSourceTable n d l e hit o only * observe (d,l,e,hit,o,only))).sum)).sum))))
end
section

def StandaloneValidHeaderFMMSMTableModels (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) : Prop :=
  (table.map Prod.fst).Nodup ∧
    (∀ observe, weightedTableObservation table observe = standaloneValidHeaderFMMSingleSourceMarkedCountObservation n observe) ∧
    ∀ d l e o hit only, standaloneCfgDictionaryRead table (d,l,e,hit,o,only) =
      (MarkedSingleSourceNumber n d l e hit o only : Int)
end
section

def StandaloneValidHeaderFMMSMCacheModels {Other : Type} (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMJointCacheModels cache ∧
    ∀ n payload, cache.lookup ("sm3",n) = some payload → ∃ table,
      payload = Sum.inr (Sum.inr (Sum.inl table)) ∧ StandaloneValidHeaderFMMSMTableModels n table
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeFrameGraph {vertices : FiniteListing V} {h : V} {kg : List (Nat × Nat)} {c : Nat}
    (code : FlatMarkedWholeFrameCode vertices h kg c) : FlatStrongGraph V h :=
  (flatMarkedRecursiveFrameInterpreter kg c vertices h code.1).assemble code.2
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeIsGraphListing (vertices : FiniteListing V) (h x r : V) :
    FiniteListing (FlatMarkedWholeIsGraph V h x r) :=
  subtypeListing (flatMarkedWholeValidGraphListing vertices h x)
    (fun graph => FlatMarkedPhysicalReturnClauses h r graph.val)
end
section

def standaloneValidHeaderFMMAMerge (base : Nat) (child table : FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  child.foldl (fun current entry => weightedTableInsert (entry.1, (base : Int) * entry.2) current) table
end
section

def standaloneValidHeaderFMMConeDegreeItem (m : Nat) (table : FiniteWeightedTable Nat)
    (entry : (Nat × Nat) × Int) : FiniteWeightedTable Nat :=
  let w := entry.2 * ((1 : Nat) <<< (m - entry.1.2 - 1) : Int)
  weightedTableInsert (entry.1.1 + 1, w) (weightedTableInsert (entry.1.1, w) table)
end
section

def standaloneValidHeaderFMMConeDegreeRows (m : Nat) (child : StandaloneEverywhereDAGTable)
    (table : FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  child.foldl (standaloneValidHeaderFMMConeDegreeItem m) table
end
section

def standaloneValidHeaderFMMConeDegreeQuery (m : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState :=
  if m = 1 then ([(1, 1)], state) else
    let ssd := standaloneValidHeaderFMMSSDQuery m state
    (standaloneValidHeaderFMMConeDegreeRows m ssd.1 [], ssd.2)
end
section

def standaloneValidHeaderFMMARowQuery (n : Nat) (shape : List (Nat × Nat) × Nat)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState :=
  match shape.1 with
  | [] => (table, state)
  | (k, _g) :: _rest =>
      let labels := (flatMarkedLabelsNative (n - 2) (flatMarkedLabelGroups shape.1 shape.2)).getD 0
      let core := standaloneEverywhereFlatStrongQuery shape.2 state.dag
      let shells := standaloneValidHeaderFMMShellQuery shape.1 shape.2 0 true ⟨core.2, state.ssd⟩
      let base := labels * core.1.toNat * shells.1
      let cone := standaloneValidHeaderFMMConeDegreeQuery (1 + k) shells.2
      (standaloneValidHeaderFMMAMerge base cone.1 table, cone.2)
end
section

def standaloneValidHeaderFMMARowsQuery (n : Nat) : List (List (Nat × Nat) × Nat) →
    FiniteWeightedTable Nat → StandaloneValidHeaderFMMSSDState →
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState
  | [], table, state => (table, state)
  | shape :: rest, table, state =>
      let row := standaloneValidHeaderFMMARowQuery n shape table state
      standaloneValidHeaderFMMARowsQuery n rest row.1 row.2
end
section

def standaloneValidHeaderFMMAQuery (s : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMARowsQuery (s + 2) (flatMarkedShapes (s + 2)) [] state
end
section

def standaloneValidHeaderFMMASharedQuery {Other : Type u} (s : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSharedCache Other :=
  let result := standaloneValidHeaderFMMAQuery s (standaloneValidHeaderFMMSharedProject cache)
  (result.1, standaloneValidHeaderFMMCacheAssemble
    (result.2.dag.map (fun entry => (entry.1.2, entry.2))) result.2.ssd (standaloneValidHeaderFMMCacheForeign cache))
end
section

def flatMarkedCoreReturnLabelGroups (kg : List (Nat × Nat)) (c : Nat) : List Nat :=
  match kg with
  | [] => [c - 2]
  | (k, g) :: rest => [k, g] ++ rest.flatMap (fun pair => [1, pair.1, pair.2]) ++ [c - 2]
end
section

def standaloneValidHeaderFMMIsCoreAdd (q : Nat) (weight : Int) (table : FiniteWeightedTable Nat) :
    FiniteWeightedTable Nat :=
  if weight = 0 then table else weightedTableInsert (q, weight) table
end
section

def standaloneValidHeaderFMMReturnCompletionTermQuery (kg : List (Nat × Nat)) (c ro j : Nat)
    (skip : Bool) (state : StandaloneValidHeaderFMMSSDState) : Int × StandaloneValidHeaderFMMSSDState :=
  let first := standaloneValidHeaderFMMShellQuery kg c (-1 - (j : Int)) skip state
  let correction := if c = 2 then
    let second := standaloneValidHeaderFMMShellQuery kg c (-2 - (j : Int)) skip first.2
    ((second.1 : Int), second.2)
    else ((0 : Int), first.2)
  (AlternatingSign j * (Binomial ro j : Int) * (2 ^ (ro - j) : Nat) *
    ((first.1 : Int) - correction.1), correction.2)
end
section

def standaloneValidHeaderFMMReturnCompletionLoop (kg : List (Nat × Nat)) (c ro : Nat)
    (skip : Bool) : List Nat → Int → StandaloneValidHeaderFMMSSDState → Int × StandaloneValidHeaderFMMSSDState
  | [], w, state => (w, state)
  | j :: rest, w, state =>
    let term := standaloneValidHeaderFMMReturnCompletionTermQuery kg c ro j skip state
    standaloneValidHeaderFMMReturnCompletionLoop kg c ro skip rest (w + term.1) term.2
end
section

def standaloneValidHeaderFMMReturnCompletionQuery (kg : List (Nat × Nat)) (c ro : Nat)
    (skip : Bool) (state : StandaloneValidHeaderFMMSSDState) : Int × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMReturnCompletionLoop kg c ro skip (List.range (ro + 1)) 0 state
end
section

def standaloneValidHeaderFMMIsCoreItemQuery (kg : List (Nat × Nat)) (c mult : Nat)
    (entry : (Nat × Nat) × Int) (table : FiniteWeightedTable Nat)
    (state : StandaloneValidHeaderFMMSSDState) : FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState :=
  let completed := standaloneValidHeaderFMMReturnCompletionQuery kg c entry.1.2 false state
  (standaloneValidHeaderFMMIsCoreAdd entry.1.1 ((mult : Int) * entry.2 * completed.1) table, completed.2)
end
section

def standaloneValidHeaderFMMIsCoreRowsQuery (kg : List (Nat × Nat)) (c mult : Nat) :
    FiniteWeightedTable (Nat × Nat) → FiniteWeightedTable Nat → StandaloneValidHeaderFMMSSDState →
      FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState
  | [], table, state => (table, state)
  | entry :: rest, table, state =>
    let next := standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state
    standaloneValidHeaderFMMIsCoreRowsQuery kg c mult rest next.1 next.2
end
section

def standaloneValidHeaderFMMReturnCoreAdd (key : Nat × Nat) (weight : Int)
    (table : StandaloneEverywhereDAGTable) : StandaloneEverywhereDAGTable :=
  if weight = 0 then table else weightedTableInsert (key, weight) table
end
section

def standaloneValidHeaderFMMReturnCoreItem (c : Nat) (table : StandaloneEverywhereDAGTable)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) : StandaloneEverywhereDAGTable :=
  let d := c - 1
  let base := entry.2 * ((1 : Nat) <<< (d - entry.1.2.1 - entry.1.2.2.2) : Int)
  if entry.1.2.2.1 = 0 then
    standaloneValidHeaderFMMReturnCoreAdd (1, entry.1.2.2.2)
      (base * ((1 : Nat) <<< (d - entry.1.1) : Int)) table
  else
    let weight := base * ((1 : Nat) <<< (d - entry.1.1 - 1) : Int)
    ([0, 1] : List Nat).foldl (fun current rS =>
      standaloneValidHeaderFMMReturnCoreAdd (entry.1.2.2.1 + rS, entry.1.2.2.2) weight current) table
end
section

def standaloneValidHeaderFMMReturnCoreRows (c : Nat) (child : StandaloneValidHeaderFMMMarkedTable)
    (table : StandaloneEverywhereDAGTable) : StandaloneEverywhereDAGTable :=
  child.foldl (standaloneValidHeaderFMMReturnCoreItem c) table
end
section

def standaloneValidHeaderFMMMarkedEncode {Other : Type u}
    (view : List (Nat × StandaloneValidHeaderFMMMarkedTable)) : StandaloneValidHeaderFMMMarkedSharedCache Other :=
  view.map (fun entry => (("m3", entry.1), Sum.inr (Sum.inl entry.2)))
end
section

def standaloneValidHeaderFMMMarkedAssemble {Other : Type u}
    (dag : List (Nat × StandaloneEverywhereDAGTable))
    (marked : List (Nat × StandaloneValidHeaderFMMMarkedTable))
    (foreign : StandaloneValidHeaderFMMMarkedSharedCache Other) : StandaloneValidHeaderFMMMarkedSharedCache Other :=
  standaloneValidHeaderFMMCacheEncode "d" dag ++ standaloneValidHeaderFMMMarkedEncode marked ++ foreign
end
section

def standaloneValidHeaderFMMMarkedForeign {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : StandaloneValidHeaderFMMMarkedSharedCache Other :=
  cache.filter (fun entry => entry.1.1 != "d" && entry.1.1 != "m3")
end
section

def standaloneValidHeaderFMMMarkedDagQuery (n : Nat) (state : StandaloneValidHeaderFMMMarkedState) :
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMMarkedState :=
  let child := standaloneEverywhereDAGSourceQuery n state.dag
  (child.1, ⟨child.2, state.marked⟩)
end
section

def standaloneValidHeaderFMMMarkedAdd (key : StandaloneValidHeaderFMMMarkedKey) (weight : Int)
    (table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  if weight = 0 then table else weightedTableInsert (key, weight) table
end
section

def standaloneValidHeaderFMMMarkedIsolatedItem (n k i : Nat) (table : StandaloneValidHeaderFMMMarkedTable)
    (entry : (Nat × Nat) × Int) : StandaloneValidHeaderFMMMarkedTable :=
  standaloneValidHeaderFMMMarkedAdd (k, entry.1.2 + i, 0, 0)
    ((Binomial (n - 1) (k - 1) : Int) * (Binomial (k - 1) (i - 1) : Int) * entry.2 *
      standaloneEverywhereShoot (k - i) entry.1.1 (n - k - entry.1.1)) table
end
section

def standaloneValidHeaderFMMMarkedIsolatedRows (n k i : Nat) (child : StandaloneEverywhereDAGTable)
    (table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  child.foldl (standaloneValidHeaderFMMMarkedIsolatedItem n k i) table
end
section

def standaloneValidHeaderFMMMarkedShoot (p mcov free dh ro : Nat) : Int :=
  (Binomial p dh : Int) * (Binomial dh ro : Int) *
    ((List.range (mcov + 1)).map (fun v => (-1 : Int) ^ (mcov - v) * (Binomial mcov v : Int) *
      (((1 : Nat) <<< (v + free) : Int) - 1) ^ (p - ro))).sum
end
section

def standaloneValidHeaderFMMMarkedRemainderTerm (n k i : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (dh ro : Nat) : Int :=
  let rsrc := entry.1.2.2.1 = 0
  let mcov := entry.1.1 - (if rsrc then 1 else 0)
  let free := n - k - entry.1.1 - (if rsrc then 0 else 1)
  (Binomial (n - 1) k : Int) * (Binomial k i : Int) * entry.2 *
    standaloneValidHeaderFMMMarkedShoot (k - i) mcov free dh ro
end
section

def standaloneValidHeaderFMMMarkedOnlyRows (n k i dh : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (indices : List Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  indices.foldl (fun current ro => standaloneValidHeaderFMMMarkedAdd
    (k, entry.1.2.1 + i, entry.1.2.2.1 + dh, entry.1.2.2.2 + ro)
    (standaloneValidHeaderFMMMarkedRemainderTerm n k i entry dh ro) current) table
end
section

def standaloneValidHeaderFMMMarkedHitUpdates (n k i : Nat)
    (entry : StandaloneValidHeaderFMMMarkedKey × Int) (indices : List Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  indices.foldl (fun current dh => standaloneValidHeaderFMMMarkedOnlyRows n k i dh entry (List.range (dh + 1)) current) table
end
section

def standaloneValidHeaderFMMMarkedRemainderItem (n k i : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (entry : StandaloneValidHeaderFMMMarkedKey × Int) :
    StandaloneValidHeaderFMMMarkedTable :=
  let lower := if entry.1.2.2.1 = 0 then 1 else 0
  standaloneValidHeaderFMMMarkedHitUpdates n k i entry
    ((List.range (k - i + 1 - lower)).map (fun index => lower + index)) table
end
section

def standaloneValidHeaderFMMMarkedRemainderRows (n k i : Nat)
    (child table : StandaloneValidHeaderFMMMarkedTable) : StandaloneValidHeaderFMMMarkedTable :=
  child.foldl (standaloneValidHeaderFMMMarkedRemainderItem n k i) table
end
section

def standaloneValidHeaderFMMMarkedSkip (n k i : Nat) : Prop :=
  (k < n ∧ i = k) ∨ (k = n ∧ i ≠ k)
end
section

def standaloneValidHeaderFMMMarkedStep {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k i : Nat) (current : StandaloneValidHeaderFMMMarkedTable × S) :
    StandaloneValidHeaderFMMMarkedTable × S :=
  if standaloneValidHeaderFMMMarkedSkip n k i then current else
    let isolated := if 1 ≤ i then
      let child := dag (n - k) current.2
      (standaloneValidHeaderFMMMarkedIsolatedRows n k i child.1 current.1, child.2)
      else current
    if k < n then
      let child := marked (n - k) isolated.2
      (standaloneValidHeaderFMMMarkedRemainderRows n k i child.1 isolated.1, child.2)
    else isolated
end
section

def standaloneValidHeaderFMMMarkedInner {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n k : Nat) (indices : List Nat) (current : StandaloneValidHeaderFMMMarkedTable × S) :
    StandaloneValidHeaderFMMMarkedTable × S :=
  indices.foldl (fun current i => standaloneValidHeaderFMMMarkedStep dag marked n k i current) current
end
section

def standaloneValidHeaderFMMMarkedTraversal {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n : Nat) (indices : List Nat) (current : StandaloneValidHeaderFMMMarkedTable × S) :
    StandaloneValidHeaderFMMMarkedTable × S :=
  indices.foldl (fun current k => standaloneValidHeaderFMMMarkedInner dag marked n k
    (List.range (k + 1)) current) current
end
section

def standaloneValidHeaderFMMMarkedFresh {S : Type}
    (dag : Nat → S → StandaloneEverywhereDAGTable × S)
    (marked : Nat → S → StandaloneValidHeaderFMMMarkedTable × S)
    (n : Nat) (state : S) : StandaloneValidHeaderFMMMarkedTable × S :=
  if n = 1 then ([((1, 1, 0, 0), 1)], state) else
    standaloneValidHeaderFMMMarkedTraversal dag marked n ((List.range n).map (fun k => k + 1)) ([], state)
end
section

def standaloneValidHeaderFMMMarkedStore (n : Nat) (table : StandaloneValidHeaderFMMMarkedTable)
    (state : StandaloneValidHeaderFMMMarkedState) : StandaloneValidHeaderFMMMarkedState :=
  ⟨state.dag, (n, table) :: state.marked.filter (fun entry => entry.1 != n)⟩
end
section

def standaloneValidHeaderFMMMarkedMemoQuery : Nat → Nat → StandaloneValidHeaderFMMMarkedState →
    StandaloneValidHeaderFMMMarkedTable × StandaloneValidHeaderFMMMarkedState
  | 0, n, state => ((state.marked.lookup n).getD [], state)
  | fuel + 1, n, state =>
    match state.marked.lookup n with
    | some table => (table, state)
    | none =>
      let fresh := standaloneValidHeaderFMMMarkedFresh standaloneValidHeaderFMMMarkedDagQuery
        (standaloneValidHeaderFMMMarkedMemoQuery fuel) n state
      (fresh.1, standaloneValidHeaderFMMMarkedStore n fresh.1 fresh.2)
end
section

def standaloneValidHeaderFMMMarkedSourceQuery (n : Nat) (state : StandaloneValidHeaderFMMMarkedState) :
    StandaloneValidHeaderFMMMarkedTable × StandaloneValidHeaderFMMMarkedState :=
  standaloneValidHeaderFMMMarkedMemoQuery (n + 1) n state
end
section

def standaloneValidHeaderFMMSharedM3Query {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    StandaloneValidHeaderFMMMarkedTable × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let query := standaloneValidHeaderFMMMarkedSourceQuery n (standaloneValidHeaderFMMMarkedSharedProject cache)
  (query.1, standaloneValidHeaderFMMMarkedAssemble (query.2.dag.map (fun entry => (entry.1.2, entry.2)))
    query.2.marked (standaloneValidHeaderFMMMarkedForeign cache))
end
section

def standaloneValidHeaderFMMReturnCoreQuery {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let child := standaloneValidHeaderFMMSharedM3Query (c - 1) cache
  (standaloneValidHeaderFMMReturnCoreRows c child.1 [], child.2)
end
section

def standaloneValidHeaderFMMSharedIsCoreQuery {Other : Type} (kg : List (Nat × Nat)) (c mult : Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let cores := standaloneValidHeaderFMMReturnCoreQuery c cache
  let rows := standaloneValidHeaderFMMIsCoreRowsQuery kg c mult cores.1 table
    (standaloneValidHeaderFMMSharedProject cores.2)
  (rows.1, standaloneValidHeaderFMMCacheAssemble
    (rows.2.dag.map (fun entry => (entry.1.2,entry.2))) rows.2.ssd
    (standaloneValidHeaderFMMCacheForeign cores.2))
end
section

def standaloneValidHeaderFMMIsCoreShapeQuery {Other : Type} (n : Nat)
    (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  if 2 ≤ shape.2 then
    standaloneValidHeaderFMMSharedIsCoreQuery shape.1 shape.2
      ((flatMarkedLabelsNative (n - 3) (flatMarkedCoreReturnLabelGroups shape.1 shape.2)).getD 0) table cache
  else (table, cache)
end
section

def flatMarkedLastConeLabelGroups (front : List (Nat × Nat)) (k g c : Nat) : List Nat :=
  flatMarkedLabelGroups (front ++ [(k - 1, g)]) c
end
section

def lastCoreQuery {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let state := standaloneValidHeaderFMMSharedProject cache
  let core := standaloneEverywhereFlatStrongQuery c state.dag
  (core.1.toNat,standaloneValidHeaderFMMCacheAssemble (core.2.map (fun entry => (entry.1.2,entry.2))) state.ssd
    (standaloneValidHeaderFMMCacheForeign cache))
end
section

def standaloneValidHeaderFMMP2Weight (m : Nat) (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) : Nat :=
  2 ^ (m - key.2.1 - key.2.2.2.2.1 - 1) * (if key.2.2.2.2.2 then 1 else 2)
end
section

def standaloneValidHeaderFMMP2Item (m : Nat) (table : FiniteWeightedTable Nat)
    (entry : StandaloneValidHeaderFMMSingleSourceMarkedKey × Int) : FiniteWeightedTable Nat :=
  weightedTableInsert (entry.1.2.2.1 + bitValue entry.1.2.2.2.1,
    entry.2 * (standaloneValidHeaderFMMP2Weight m entry.1 : Int)) table
end
section

def standaloneValidHeaderFMMP2Rows (m : Nat) (child : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (table : FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  child.foldl (standaloneValidHeaderFMMP2Item m) table
end
section

def standaloneValidHeaderFMMSMStore {Other : Type} (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : StandaloneValidHeaderFMMSMSharedCache Other :=
  (("sm3",n),Sum.inr (Sum.inr (Sum.inl table))) :: cache.filter (fun entry => entry.1 != ("sm3",n))
end
section

def standaloneValidHeaderFMMSingleSourceMarkedAdd (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) (weight : Int)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) : StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  if weight = 0 then table else weightedTableInsert (key,weight) table
end
section

def standaloneValidHeaderFMMSingleSourceMarkedDegree (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (sourceHit : Bool) (d : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  if entry.1.2.2.1 = 0 then
    standaloneValidHeaderFMMSingleSourceMarkedAdd
      (d,entry.1.2.1,0,true,entry.1.2.2.2,decide (d = 1))
      (entry.2 * (Binomial (n - 1 - entry.1.1) (d - entry.1.1) : Int)) table
  else
    standaloneValidHeaderFMMSingleSourceMarkedAdd
      (d,entry.1.2.1,entry.1.2.2.1,sourceHit,entry.1.2.2.2,false)
      (entry.2 * (Binomial (n - 2 - entry.1.1) (d - entry.1.1 - bitValue sourceHit) : Int)) table
end
section

def standaloneValidHeaderFMMSingleSourceMarkedDegrees (n : Nat) (entry : StandaloneValidHeaderFMMMarkedKey × Int)
    (sourceHit : Bool) (degrees : List Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  degrees.foldl (fun current d => standaloneValidHeaderFMMSingleSourceMarkedDegree n entry sourceHit d current) table
end
section

def standaloneValidHeaderFMMSingleSourceMarkedItem (n : Nat)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (entry : StandaloneValidHeaderFMMMarkedKey × Int) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  if entry.1.2.2.1 = 0 then
    standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry true
      ((List.range (n - entry.1.1)).map (fun i => entry.1.1 + i)) table
  else
    [false,true].foldl (fun current sourceHit =>
      standaloneValidHeaderFMMSingleSourceMarkedDegrees n entry sourceHit
        ((List.range (n - (entry.1.1 + bitValue sourceHit))).map (fun i => entry.1.1 + bitValue sourceHit + i)) current) table

-- The child is the original FOUR-coordinate m3 table, never a sm3 table.
end
section

def standaloneValidHeaderFMMSingleSourceMarkedProduce (n : Nat) (child : StandaloneValidHeaderFMMMarkedTable)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) : StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  child.foldl (standaloneValidHeaderFMMSingleSourceMarkedItem n) table
end
section

def standaloneValidHeaderFMMSingleSourceMarkedFromM3 {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let child := standaloneValidHeaderFMMSharedM3Query (n - 1) cache
  (standaloneValidHeaderFMMSingleSourceMarkedProduce n child.1 [], child.2)
end
section

def standaloneValidHeaderFMMSMQuery {Other : Type} (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable × StandaloneValidHeaderFMMSMSharedCache Other :=
  match cache.lookup ("sm3",n) with
  | some (Sum.inr (Sum.inr (Sum.inl table))) => (table,cache)
  | _ =>
    let fresh := standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache
    (fresh.1,standaloneValidHeaderFMMSMStore n fresh.1 fresh.2)
end
section

def standaloneValidHeaderFMMP2Query {Other : Type} (m : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let child := standaloneValidHeaderFMMSMQuery m cache
  (standaloneValidHeaderFMMP2Rows m child.1 [], child.2)
end
section

def standaloneValidHeaderFMMIsLastFactorQuery (c lastIndex sufg : Nat) (cell : (Nat × Nat) × Nat)
    (state : StandaloneValidHeaderFMMSSDState) : Nat × StandaloneValidHeaderFMMSSDState :=
  let y := standaloneValidHeaderFMMYQuery cell.1.2 (c + sufg) state
  let f := y.1.toNat * (((1 : Nat) <<< (c + sufg)) - (if cell.1.2 = 0 then 1 else 0))
  if cell.2 = lastIndex then (f,y.2) else
    let cone := standaloneValidHeaderFMMConeQuery (1 + cell.1.1) y.2
    (f * cone.1.toNat,cone.2)
end
section

def standaloneValidHeaderFMMIsLastLoopQuery : List ((Nat × Nat) × Nat) → Nat → Nat → Nat → Nat →
    StandaloneValidHeaderFMMSSDState → Nat × StandaloneValidHeaderFMMSSDState
  | [], _, _, _, w, state => (w,state)
  | cell :: rest, c, lastIndex, sufg, w, state =>
      let factor := standaloneValidHeaderFMMIsLastFactorQuery c lastIndex sufg cell state
      standaloneValidHeaderFMMIsLastLoopQuery rest c lastIndex (sufg + cell.1.2) (w * factor.1) factor.2
end
section

def standaloneValidHeaderFMMIsLastSourceQuery (kg : List (Nat × Nat)) (c : Nat)
    (state : StandaloneValidHeaderFMMSSDState) : Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMIsLastLoopQuery kg.zipIdx.reverse c (kg.length - 1) 0 1 state
end
section

def standaloneValidHeaderFMMSharedIsLastLoopQuery {Other : Type} (kg : List (Nat × Nat)) (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let loop := standaloneValidHeaderFMMIsLastSourceQuery kg c (standaloneValidHeaderFMMSharedProject cache)
  (loop.1,standaloneValidHeaderFMMCacheAssemble (loop.2.dag.map (fun entry => (entry.1.2,entry.2))) loop.2.ssd
    (standaloneValidHeaderFMMCacheForeign cache))
end
section

def standaloneValidHeaderFMMIsLastPreparedQuery {Other : Type} (kg : List (Nat × Nat)) (c lastConeSize : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    Nat × FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let loop := standaloneValidHeaderFMMSharedIsLastLoopQuery kg c cache
  let p2 := standaloneValidHeaderFMMP2Query lastConeSize loop.2
  (loop.1,p2.1,p2.2)
end
section

def standaloneValidHeaderFMMIsLastItem (mult w : Nat) (entry : Nat × Int) (table : FiniteWeightedTable Nat) :
    FiniteWeightedTable Nat :=
  standaloneValidHeaderFMMIsCoreAdd entry.1 ((mult : Int) * (w : Int) * entry.2) table
end
section

def standaloneValidHeaderFMMIsLastRows (mult w : Nat) : FiniteWeightedTable Nat → FiniteWeightedTable Nat → FiniteWeightedTable Nat
  | [], table => table
  | entry :: rest, table => standaloneValidHeaderFMMIsLastRows mult w rest (standaloneValidHeaderFMMIsLastItem mult w entry table)
end
section

def standaloneValidHeaderFMMIsLastRowsQuery {Other : Type} (kg : List (Nat × Nat)) (c lastConeSize mult : Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let prepared := standaloneValidHeaderFMMIsLastPreparedQuery kg c lastConeSize cache
  (standaloneValidHeaderFMMIsLastRows mult prepared.1 prepared.2.1 table,prepared.2.2)
end
section

def standaloneValidHeaderFMMIsLastShapeQuery {Other : Type} (n : Nat)
    (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  match shape.1.reverse with
  | [] => (table,cache)
  | (k,g) :: reversedFront =>
    if 1 ≤ k then
      let core := lastCoreQuery shape.2 cache
      standaloneValidHeaderFMMIsLastRowsQuery shape.1 shape.2 (1+k)
        ((flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups reversedFront.reverse k g shape.2)).getD 0 * core.1) table core.2
    else (table,cache)
end
section

def standaloneValidHeaderFMMIsShapeQuery {Other : Type} (n : Nat)
    (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let core := standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache
  standaloneValidHeaderFMMIsLastShapeQuery n shape core.1 core.2
end
section

def standaloneValidHeaderFMMIsShapesQuery {Other : Type} (n : Nat) :
    List (List (Nat × Nat) × Nat) → FiniteWeightedTable Nat → StandaloneValidHeaderFMMSMSharedCache Other →
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other
  | [], table, cache => (table,cache)
  | shape :: rest, table, cache =>
    let next := standaloneValidHeaderFMMIsShapeQuery n shape table cache
    standaloneValidHeaderFMMIsShapesQuery n rest next.1 next.2
end
section

def standaloneValidHeaderFMMIsBranchesQuery {Other : Type} (s : Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  standaloneValidHeaderFMMIsShapesQuery (s+2) (flatMarkedShapes (s+2)) table cache
end
section

def flatMarkedMFullToSourceKey (key : StandaloneValidHeaderFMMP2bMKey) : StandaloneValidHeaderFMMP2bMKey :=
  standaloneValidHeaderFMMMSinglePermute (flatMarkedP2bMReduceFullKey key)
end
section

noncomputable def standaloneValidHeaderFMMMFullRead
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (key : StandaloneValidHeaderFMMP2bMKey) : Int :=
  if key.2.1≤key.1 ∧ key.2.1≤key.2.2 then
    (table.lookup (flatMarkedMFullToSourceKey key)).getD 0 else 0
end
section

def flatMarkedShapeSourceRec (n : Nat) (prefixKg : List (Nat × Nat)) : List (List (Nat × Nat) × Nat) :=
  match n with
  | 0 => []
  | rem + 1 => (if prefixKg.isEmpty then [] else [(prefixKg, rem + 1)]) ++
      ((List.range rem).flatMap (fun k => (List.range (rem - k)).flatMap (fun g =>
        flatMarkedShapeSourceRec (rem - k - g) (prefixKg ++ [(k, g)]))))
termination_by n
end
section

def standaloneValidHeaderFMMMLastCoreCoefficientQuery {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let state := standaloneValidHeaderFMMSharedProject cache
  let core := standaloneEverywhereFlatStrongQuery c state.dag
  (core.1.toNat,standaloneValidHeaderFMMCacheAssemble
    (core.2.map (fun entry => (entry.1.2,entry.2))) state.ssd (standaloneValidHeaderFMMCacheForeign cache))
end
section

def standaloneValidHeaderFMMMLastFactorQuery (c lastIndex sufg : Nat) (cell : (Nat × Nat) × Nat)
    (state : StandaloneValidHeaderFMMSSDState) : Nat × StandaloneValidHeaderFMMSSDState :=
  let y := standaloneValidHeaderFMMYQuery cell.1.2 (c + sufg) state
  let f := y.1.toNat * (((1 : Nat) <<< (c + sufg)) - (if cell.1.2 = 0 then 1 else 0))
  if cell.2 = lastIndex ∨ cell.2 = 0 then (f,y.2) else
    let cone := standaloneValidHeaderFMMConeQuery (1 + cell.1.1) y.2
    (f * cone.1.toNat,cone.2)
end
section

def standaloneValidHeaderFMMMLastLoopQuery : List ((Nat × Nat) × Nat) → Nat → Nat → Nat → Nat →
    StandaloneValidHeaderFMMSSDState → Nat × StandaloneValidHeaderFMMSSDState
  | [], _, _, _, w, state => (w,state)
  | cell :: rest, c, lastIndex, sufg, w, state =>
      let factor := standaloneValidHeaderFMMMLastFactorQuery c lastIndex sufg cell state
      standaloneValidHeaderFMMMLastLoopQuery rest c lastIndex (sufg + cell.1.2) (w * factor.1) factor.2
end
section

def standaloneValidHeaderFMMMLastSourceQuery (kg : List (Nat × Nat)) (c : Nat)
    (state : StandaloneValidHeaderFMMSSDState) : Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMMLastLoopQuery kg.zipIdx.reverse c (kg.length - 1) 0 1 state
end
section

def standaloneValidHeaderFMMSharedMLastLoopQuery {Other : Type} (kg : List (Nat × Nat)) (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let loop := standaloneValidHeaderFMMMLastSourceQuery kg c (standaloneValidHeaderFMMSharedProject cache)
  (loop.1,standaloneValidHeaderFMMCacheAssemble (loop.2.dag.map (fun entry => (entry.1.2,entry.2))) loop.2.ssd
    (standaloneValidHeaderFMMCacheForeign cache))
end
section

def standaloneValidHeaderFMMMLastPreparedQuery {Other : Type} (kg : List (Nat × Nat)) (c lastConeSize : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    Nat × FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let loop := standaloneValidHeaderFMMSharedMLastLoopQuery kg c cache
  let p2 := standaloneValidHeaderFMMP2Query lastConeSize loop.2
  (loop.1,p2.1,p2.2)
end
section

def standaloneValidHeaderFMMMAdd (key : StandaloneValidHeaderFMMP2bMKey) (weight : Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey :=
  if weight=0 then table else weightedTableInsert (key,weight) table
end
section

def standaloneValidHeaderFMMMCoreDegreeRows (q : Nat) (weight : Int) :
    FiniteWeightedTable Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
      FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey
  | [], table => table
  | entry::rest, table => standaloneValidHeaderFMMMCoreDegreeRows q weight rest
      (standaloneValidHeaderFMMMAdd (q,0,entry.1) (weight*entry.2) table)
end
section

def standaloneValidHeaderFMMMLastRows (mult w : Nat) (cone : FiniteWeightedTable Nat) :
    FiniteWeightedTable Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
      FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey
  | [], table => table
  | entry::rest, table => standaloneValidHeaderFMMMLastRows mult w cone rest
      (standaloneValidHeaderFMMMCoreDegreeRows entry.1 ((mult:Int)*(w:Int)*entry.2) cone table)
end
section

def standaloneValidHeaderFMMMLastRowsQuery {Other : Type} (kg : List (Nat × Nat)) (c lastConeSize mult : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let prepared := standaloneValidHeaderFMMMLastPreparedQuery kg c lastConeSize cache
  (standaloneValidHeaderFMMMLastRows mult prepared.1 cone prepared.2.1 table,prepared.2.2)
end
section

def standaloneValidHeaderFMMMLastSharedRowsQuery {Other : Type} (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let core := standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache
  let mult := (flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups ((a,b)::rest) k g c)).getD 0 * core.1
  standaloneValidHeaderFMMMLastRowsQuery ((a,b)::(rest++[(k,g)])) c (1+k) mult cone table core.2
end
section

def standaloneValidHeaderFMMMLastSharedShapeQuery {Other : Type} (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  if 1≤k then standaloneValidHeaderFMMMLastSharedRowsQuery n a b rest k g c cone table cache else (table,cache)
end
section

def standaloneValidHeaderFMMMCoreItemQuery (kg : List (Nat × Nat)) (c mult : Nat)
    (cone : FiniteWeightedTable Nat) (entry : (Nat × Nat) × Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSSDState :=
  let completed := standaloneValidHeaderFMMReturnCompletionQuery kg c entry.1.2 true state
  (standaloneValidHeaderFMMMCoreDegreeRows entry.1.1 ((mult:Int)*entry.2*completed.1) cone table,completed.2)
end
section

def standaloneValidHeaderFMMMCoreRowsQuery (kg : List (Nat × Nat)) (c mult : Nat) (cone : FiniteWeightedTable Nat) :
    FiniteWeightedTable (Nat × Nat) → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
      StandaloneValidHeaderFMMSSDState →
        FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSSDState
  | [], table, state => (table,state)
  | entry::rest, table, state =>
    let next := standaloneValidHeaderFMMMCoreItemQuery kg c mult cone entry table state
    standaloneValidHeaderFMMMCoreRowsQuery kg c mult cone rest next.1 next.2
end
section

def standaloneValidHeaderFMMMShapePreparedQuery {Other : Type} (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) (standaloneValidHeaderFMMSharedProject cache)
  let prepared := standaloneValidHeaderFMMCacheAssemble
    (coned.2.dag.map (fun entry => (entry.1.2,entry.2))) coned.2.ssd (standaloneValidHeaderFMMCacheForeign cache)
  if 2≤c then
    let cores := standaloneValidHeaderFMMReturnCoreQuery c prepared
    let rows := standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c
      ((flatMarkedLabelsNative (n-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) coned.1 cores.1 table
      (standaloneValidHeaderFMMSharedProject cores.2)
    (coned.1,rows.1,standaloneValidHeaderFMMCacheAssemble
      (rows.2.dag.map (fun entry => (entry.1.2,entry.2))) rows.2.ssd (standaloneValidHeaderFMMCacheForeign cores.2))
  else (coned.1,table,prepared)
end
section

def standaloneValidHeaderFMMMSingleCoefficientQuery {Other : Type} (g c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let state := standaloneValidHeaderFMMSharedProject cache
  let core := standaloneEverywhereFlatStrongQuery c state.dag
  let y := standaloneValidHeaderFMMYQuery g c ⟨core.2,state.ssd⟩
  (core.1.toNat * (y.1.toNat * (((1:Nat) <<< c) - (if g=0 then 1 else 0))),
    standaloneValidHeaderFMMCacheAssemble (y.2.dag.map (fun entry => (entry.1.2,entry.2))) y.2.ssd
      (standaloneValidHeaderFMMCacheForeign cache))
end
section

def standaloneValidHeaderFMMP2bMBase (m : Nat) (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) : Nat :=
  2 ^ (m-key.2.1-key.2.2.2.2.1-1)
end
section

def standaloneValidHeaderFMMP2bMShots (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) : List Bool :=
  if key.2.2.2.2.2 then [true] else [false,true]
end
section

def standaloneValidHeaderFMMP2bMSourceKey (key : StandaloneValidHeaderFMMSingleSourceMarkedKey)
    (shot : Bool) : StandaloneValidHeaderFMMP2bMKey :=
  (key.1-bitValue key.2.2.2.1+bitValue shot,bitValue key.2.2.2.1,key.2.2.1)
end
section

def standaloneValidHeaderFMMP2bMItem (m : Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entry : StandaloneValidHeaderFMMSingleSourceMarkedKey × Int) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey :=
  (standaloneValidHeaderFMMP2bMShots entry.1).foldl (fun out shot =>
    weightedTableInsert (standaloneValidHeaderFMMP2bMSourceKey entry.1 shot,
      entry.2 * (standaloneValidHeaderFMMP2bMBase m entry.1 : Int)) out) table
end
section

def standaloneValidHeaderFMMP2bMRows (m : Nat) (child : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey :=
  child.foldl (standaloneValidHeaderFMMP2bMItem m) table
end
section

def standaloneValidHeaderFMMP2bMQuery {Other : Type} (m : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let child := standaloneValidHeaderFMMSMQuery m cache
  (standaloneValidHeaderFMMP2bMRows m child.1 [],child.2)
end
section

def standaloneValidHeaderFMMMSinglePreparedQuery {Other : Type} (k g c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    Nat × FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let coefficient := standaloneValidHeaderFMMMSingleCoefficientQuery g c cache
  let p2 := standaloneValidHeaderFMMP2bMQuery (1+k) coefficient.2
  (coefficient.1,p2.1,p2.2)
end
section

def standaloneValidHeaderFMMMSingleRows (mult rest : Nat) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey
  | [], table => table
  | entry :: tail, table => standaloneValidHeaderFMMMSingleRows mult rest tail
      (standaloneValidHeaderFMMMAdd (standaloneValidHeaderFMMMSinglePermute entry.1) ((mult:Int)*(rest:Int)*entry.2) table)
end
section

def standaloneValidHeaderFMMMSingleRowsQuery {Other : Type} (n k g c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let mult := (flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups [] k g c)).getD 0
  let prepared := standaloneValidHeaderFMMMSinglePreparedQuery k g c cache
  (standaloneValidHeaderFMMMSingleRows mult prepared.1 prepared.2.1 table,prepared.2.2)
end
section

def standaloneValidHeaderFMMMShapeQuery {Other : Type} (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let prepared := standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache
  match rest.reverse with
  | [] => if 1≤k then standaloneValidHeaderFMMMSingleRowsQuery n k g c prepared.2.1 prepared.2.2 else prepared.2
  | (lastK,lastG)::reversedFront => standaloneValidHeaderFMMMLastSharedShapeQuery n k g reversedFront.reverse lastK lastG c
      prepared.1 prepared.2.1 prepared.2.2
end
section

def standaloneValidHeaderFMMMShapeItemQuery {Other : Type} (n : Nat) (shape : List (Nat × Nat) × Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  match shape.1 with
  | [] => (table,cache)
  | (k,g)::rest => standaloneValidHeaderFMMMShapeQuery n k g rest shape.2 table cache
end
section

def standaloneValidHeaderFMMMShapesQuery {Other : Type} (n : Nat) :
    List (List (Nat × Nat) × Nat) → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
      StandaloneValidHeaderFMMSMSharedCache Other →
        FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other
  | [], table, cache => (table,cache)
  | shape::rest, table, cache =>
    let next := standaloneValidHeaderFMMMShapeItemQuery n shape table cache
    standaloneValidHeaderFMMMShapesQuery n rest next.1 next.2
end
section

def standaloneValidHeaderFMMMQuery {Other : Type} (s : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  standaloneValidHeaderFMMMShapesQuery (s+3) (flatMarkedShapeSourceRec (s+3) []) [] cache
end
section

theorem standalone_valid_header_fmm_ENTIRE_cold_alphabet_original_census {Other V : Type}
    (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+3)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r) (observe : Nat → Int) :
    let fl := standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length
      ([] : StandaloneValidHeaderFMMSMSharedCache Other)
    let aa := standaloneValidHeaderFMMASharedQuery (s+1) fl.2
    let ii := standaloneValidHeaderFMMIsBranchesQuery (s+1) [] aa.2
    let mm := standaloneValidHeaderFMMMQuery s ii.2
    fl.1 = finiteCardinality ⟨flatMarkedManuscriptWholeShellCodeListing vertices hx⟩ ∧
    weightedTableObservation aa.1 observe =
      ((flatMarkedManuscriptWholeShellCodeListing vertices hx).elements.map
        (fun code => observe (selectionSize vertices.elements
          (fun v => (flatMarkedWholeFrameGraph code.2.val).val x v)))).sum ∧
    (∀ q, (ii.1.lookup q).getD 0 =
      (selectionSize (flatMarkedWholeIsGraphListing vertices h x r).elements
        (fun graph => graphInDegree vertices graph.val.val.val r = q) : Int)) ∧
    (∀ key, standaloneValidHeaderFMMMFullRead mm.1 key =
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => if flatMarkedSingleMGraphFullKey vertices graph.val.val.val x r = key
          then (1 : Int) else 0)).sum) ∧
    StandaloneValidHeaderFMMSMCacheModels mm.2 := by sorry
end
section
variable {V : Type u}
noncomputable def FocusNext (E : V → V → Prop) (h x : V) : Option V := by
  classical
  exact if available : ∃ e, ConeFocus E h x e then some (Classical.choose available) else none
end
section
variable {V : Type u}
noncomputable def FocusIterate (E : V → V → Prop) (h : V) : Nat → V → Option V
  | 0, x => some x
  | n + 1, x => (FocusIterate E h n x).bind (FocusNext E h)
end
section
variable {V : Type u}
def StrictReach (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ ¬ Reach E b a
end
section
variable {V : Type u}
def FlatMarkedLimboRegion (E : V → V → Prop) (h x v : V) : Prop :=
  ¬ DominatorCone E h x v ∧ ¬ DeletedSCC E x h v
end
section
variable {V : Type u}
theorem cone_focus_root_scc {E : V → V → Prop} {h x e : V} (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e) : DeletedSCC E x h e := by sorry
end
section
variable {V : Type u}
mutual
theorem scc_dominating_header_entry {E : V → V → Prop} {root k u v : V} (hk : k ≠ root) (hv : v ≠ root) (insideSCC : SameSCC (deleteVertex E root) k v) (outside : ¬ SameSCC
    (deleteVertex E root) k u) (reachable : Reach E root u) (edge : E u v) (header : Dominates E root k v) : v = k := by sorry
theorem deleted_reach_endpoint_ne {E : V → V → Prop} {root a b : V} (h : Reach (deleteVertex E root) a b) (ha : a ≠ root) : b ≠ root := by sorry
theorem reach_inside_scc {E : V → V → Prop} {t a b : V} (path : Reach E a b) (ta : Reach E t a) (bt : Reach E b t) : Reach (inside E (SameSCC E t)) a b := by sorry
theorem deleted_scc_strong {E : V → V → Prop} {root t a b : V} (ha : DeletedSCC E root t a) (hb : DeletedSCC E root t b) : Reach (inside E (DeletedSCC E root t)) a b := by sorry
theorem hu_deleted_scc_unique_entry {E : V → V → Prop} {root t : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) (hu : HUreducible E root) (ht : t ≠
    root) : ∃ k, DeletedSCC E root t k ∧ (∀ w, DeletedSCC E root t w → Dominates E root k w) ∧ (∀ u v, ¬ DeletedSCC E root t u → DeletedSCC E root t v → E u v → v = k) := by sorry
theorem hu_deleted_scc_unique_entry_edges {E : V → V → Prop} {root t : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) (edgeReach : ∀ u v, E u v → Reach E root u) (hu :
    HUreducible E root) (ht : t ≠ root) : ∃ k, DeletedSCC E root t k ∧ (∀ w, DeletedSCC E root t w → Dominates E root k w) ∧ (∀ u v, ¬ DeletedSCC E root t u → DeletedSCC E root t v
    → E u v → v = k) := by sorry
theorem path_to_common_entry {E : V → V → Prop} {root k : V} {S : V → Prop} (entry : ∀ u v, ¬ S u → S v → E u v → v = k) (outsideRoot : ¬ S root) (flow : Reach E root k) : ∃ xs,
    Path E root xs k ∧ ∀ w, w ∈ xs → ¬ S w := by sorry
theorem all_root_hu_implies_sem {E : V → V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) (valid : ∀ root, HUreducible E root) :
    SingleEntryAfterDeletion E := by sorry
end
end
section
variable {V : Type u}
theorem reach_induced_iff {E : V → V → Prop} {S : V → Prop} (a b : {v : V // S v}) : Reach (inducedRelation E S) a b ↔ Reach (inside E S) a.val b.val := by sorry
end
section
variable {V : Type u}
theorem sameSCC_refl (E : V → V → Prop) (a : V) : SameSCC E a a := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedFocusCore {E : V → V → Prop} {h x : V}
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E) (different : x ≠ h) :
    FlatStrongGraph {v // DeletedSCC E x h v} ⟨h, Ne.symm different, sameSCC_refl _ h⟩ := by
  let root : {v // DeletedSCC E x h v} := ⟨h, Ne.symm different, sameSCC_refl _ h⟩
  refine ⟨inducedRelation E (DeletedSCC E x h), ?_, ?_, ?_⟩
  · intro a b
    exact (reach_induced_iff a b).mpr (deleted_scc_strong a.property b.property)
  · intro a b edge back
    have first : a.val ≠ h := fun same => edge.1 (Subtype.ext same)
    have second : b.val ≠ h := fun same => edge.2.1 (Subtype.ext same)
    have project : ∀ a b : {v // DeletedSCC E x h v},
        deleteVertex (inducedRelation E (DeletedSCC E x h)) root a b →
        deleteVertex E h a.val b.val := by
      intro a b edge
      exact ⟨fun same => edge.1 (Subtype.ext same), fun same => edge.2.1 (Subtype.ext same), edge.2.2⟩
    exact flat a.val b.val ⟨first, second, edge.2.2⟩ (reach_map Subtype.val project back)
  · intro a edge
    exact loopless a.val edge
end
section
variable {V : Type u}
inductive FlatMarkedActualShellProfile : (V : Type u) → FiniteListing V →
    (h : V) → FlatStrongGraph V h → V → Nat → List (Nat × Nat) → Prop where
  | terminal {V : Type u} (vertices : FiniteListing V) (h : V) (graph : FlatStrongGraph V h) :
      FlatMarkedActualShellProfile V vertices h graph h vertices.elements.length []
  | step {V : Type u} (vertices : FiniteListing V) {h x e : V} (graph : FlatStrongGraph V h)
      (focus : ConeFocus graph.val h x e) (valid : T1T2Collapse graph.val e)
      {finalSize : Nat} {kg : List (Nat × Nat)}
      (rest : FlatMarkedActualShellProfile {v // DeletedSCC graph.val x h v}
        (subtypeListing vertices (DeletedSCC graph.val x h))
        ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩
        (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 focus.1)
        ⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ finalSize kg) :
      FlatMarkedActualShellProfile V vertices h graph x finalSize
        (((subtypeListing vertices (DominatorCone graph.val h x)).elements.length - 1,
          (subtypeListing vertices (FlatMarkedLimboRegion graph.val h x)).elements.length) :: kg)
end
section
variable {V : Type u}
abbrev FlatMarkedWholeProfileGraph (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) :=
  {graph : FlatStrongGraph V h // FlatMarkedActualShellProfile V vertices h graph x c kg}
end
section
variable {V : Type u}
theorem flat_marked_recursive_code_actual_profile (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c) {V : Type u} (vertices : FiniteListing V) (h : V) (allocation :
    FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    FlatMarkedActualShellProfile V vertices h ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code) (flatMarkedRecursiveFrameInterpreter kg c vertices h
    allocation).mark c kg := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeCodeToGraph (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (positive : 0 < c) (code : FlatMarkedWholeMarkedCode vertices h x kg c) :
    FlatMarkedWholeProfileGraph vertices h x kg c := by
  refine ⟨flatMarkedWholeFrameGraph code.val, ?_⟩
  have profile := flat_marked_recursive_code_actual_profile kg c positive vertices h code.val.1 code.val.2
  change FlatMarkedActualShellProfile V vertices h (flatMarkedWholeFrameGraph code.val)
    (flatMarkedWholeFrameMark code.val) c kg at profile
  rw [code.property] at profile
  exact profile
end
section
variable {V : Type u}
theorem flat_marked_whole_original_profile_code {vertices : FiniteListing V} {h x : V} {graph : FlatStrongGraph V h} {c : Nat} {kg : List (Nat × Nat)} (profile :
    FlatMarkedActualShellProfile V vertices h graph x c kg) : ∃ allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c), ∃ code :
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code, (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark = x ∧
    (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code = graph := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeGraphToCode (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (graph : FlatMarkedWholeProfileGraph vertices h x kg c) : FlatMarkedWholeMarkedCode vertices h x kg c :=
  Classical.choose (show ∃ code : FlatMarkedWholeMarkedCode vertices h x kg c, flatMarkedWholeFrameGraph code.val = graph.val from by
    obtain ⟨allocation, code, mark, same⟩ := flat_marked_whole_original_profile_code graph.property
    exact ⟨⟨⟨allocation, code⟩, mark⟩, same⟩)
end
section
variable {V : Type u}
theorem flat_marked_whole_code_graph_code (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c) (code : FlatMarkedWholeMarkedCode vertices h x
    kg c) : flatMarkedWholeGraphToCode vertices h x kg c (flatMarkedWholeCodeToGraph vertices h x kg c positive code) = code := by sorry
end
section
variable {V : Type u}
theorem flat_marked_whole_graph_code_graph (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c) (graph : FlatMarkedWholeProfileGraph vertices
    h x kg c) : flatMarkedWholeCodeToGraph vertices h x kg c positive (flatMarkedWholeGraphToCode vertices h x kg c graph) = graph := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeProfileCodeLabels (vertices : FiniteListing V) (h x : V) (kg : List (Nat × Nat))
    (c : Nat) (positive : 0 < c) :
    LabelIso (FlatMarkedWholeProfileGraph vertices h x kg c) (FlatMarkedWholeMarkedCode vertices h x kg c) where
  forward := flatMarkedWholeGraphToCode vertices h x kg c
  backward := flatMarkedWholeCodeToGraph vertices h x kg c positive
  left_inverse := flat_marked_whole_graph_code_graph vertices h x kg c positive
  right_inverse := flat_marked_whole_code_graph_code vertices h x kg c positive
end
section
variable {V : Type u}
abbrev FlatMarkedWholeShapeGraphs (vertices : FiniteListing V) (h x : V) :=
  (shape : FlatMarkedLiteralShapeKey vertices.elements.length) ×
    FlatMarkedWholeProfileGraph vertices h x shape.val.1 shape.val.2
end
section
variable {V : Type u}
theorem flat_marked_actual_profile_current_valid {vertices : FiniteListing V} {h x : V} {graph : FlatStrongGraph V h} {c : Nat} {kg : List (Nat × Nat)} (profile :
    FlatMarkedActualShellProfile V vertices h graph x c kg) : T1T2Collapse graph.val x := by sorry
end
section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2))
  (frames : List (List Nat × Nat)) (length : frames.length=remaining.length) (targets : Nat)
include length
theorem parts : remaining.length+1=frames.length+1 := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedShapesToWholeGraph (vertices : FiniteListing V) (h x : V)
    (parts : FlatMarkedWholeShapeGraphs vertices h x) : FlatMarkedWholeValidGraph V h x :=
  ⟨parts.2.val, flat_marked_actual_profile_current_valid parts.2.property⟩
end
section
variable {V : Type u} {W : Type w}
noncomputable def flatMarkedPermittedPoolSize (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) : Nat :=
  (subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex E h) x p)).elements.length
end
section
variable {V : Type u}
theorem flat_marked_actual_complete_literal_shape (vertices : FiniteListing V) {h x : V} (graph : FlatStrongGraph V h) (different : x ≠ h) (valid : T1T2Collapse graph.val x) : ∃ c
    kg, FlatMarkedActualShellProfile V vertices h graph x c kg ∧ FlatMarkedLiteralShape vertices.elements.length kg c ∧ flatMarkedPermittedPoolSize vertices graph.val h x = c +
    (kg.map Prod.snd).sum := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeGraphToShapes (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (graph : FlatMarkedWholeValidGraph V h x) : FlatMarkedWholeShapeGraphs vertices h x :=
  Classical.choose (show ∃ parts : FlatMarkedWholeShapeGraphs vertices h x, parts.2.val = graph.val from by
    obtain ⟨c, kg, profile, shape, _⟩ := flat_marked_actual_complete_literal_shape vertices graph.val different graph.property
    exact ⟨⟨⟨(kg, c), shape⟩, ⟨graph.val, profile⟩⟩, rfl⟩)
end
section
variable {V : Type u}
theorem flat_marked_whole_graph_shapes_graph (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (graph : FlatMarkedWholeValidGraph V h x) : flatMarkedShapesToWholeGraph
    vertices h x (flatMarkedWholeGraphToShapes vertices different graph) = graph := by sorry
end
section
variable {V : Type u}
theorem flat_marked_whole_shapes_graph_shapes (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (parts : FlatMarkedWholeShapeGraphs vertices h x) :
    flatMarkedWholeGraphToShapes vertices different (flatMarkedShapesToWholeGraph vertices h x parts) = parts := by sorry
end
section
variable {V : Type u}
noncomputable def flatMarkedWholeShapeGraphLabels (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    LabelIso (FlatMarkedWholeValidGraph V h x) (FlatMarkedWholeShapeGraphs vertices h x) where
  forward := flatMarkedWholeGraphToShapes vertices different
  backward := flatMarkedShapesToWholeGraph vertices h x
  left_inverse := flat_marked_whole_graph_shapes_graph vertices different
  right_inverse := flat_marked_whole_shapes_graph_shapes vertices different
end
section
variable {I : Type u} {J : Type w} {V : Type u}
def sigmaFiberwiseLabels {A : Type u} (first second : A → Type z)
    (labels : ∀ a, LabelIso (first a) (second a)) : LabelIso (Sigma first) (Sigma second) where
  forward data := ⟨data.fst, (labels data.fst).forward data.snd⟩
  backward data := ⟨data.fst, (labels data.fst).backward data.snd⟩
  left_inverse := by
    intro ⟨a, data⟩
    exact Sigma.ext rfl (heq_of_eq ((labels a).left_inverse data))
  right_inverse := by
    intro ⟨a, data⟩
    exact Sigma.ext rfl (heq_of_eq ((labels a).right_inverse data))
end
section

noncomputable def flatMarkedManuscriptWholeShellLabels {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    LabelIso (FlatMarkedWholeValidGraph V h x) (FlatMarkedManuscriptWholeShellCodes vertices h x) :=
  (flatMarkedWholeShapeGraphLabels vertices different).trans
    (sigmaFiberwiseLabels _ _ (fun shape => flatMarkedWholeProfileCodeLabels vertices h x
      shape.val.1 shape.val.2 shape.property.2.1))
end
section

theorem flat_marked_manuscript_ENTIRE_original_graph_canonical_shell_focus_word {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h)
    (graph : FlatMarkedWholeValidGraph V h x) :
    let code := (flatMarkedManuscriptWholeShellLabels vertices different).forward graph
    ∃ portals : List V, portals.length = code.1.val.1.length+1 ∧
      (∀ n, portals[n]? = FocusIterate graph.val.val h n x) ∧
      portals[code.1.val.1.length]? = some h ∧
      ∀ n a b, portals[n]? = some a → portals[n+1]? = some b →
        ConeFocus graph.val.val h a b ∧
          (b = h ∨ StrictReach (deleteVertex graph.val.val h) a b) := by sorry
end
section

theorem flat_marked_manuscript_ENTIRE_actual_core_original_focus_schedule {V : Type u} (vertices : FiniteListing V) {h x e : V} (graph : FlatStrongGraph V h) (focus : ConeFocus
    graph.val h x e) (valid : T1T2Collapse graph.val e) (n : Nat) : FocusIterate graph.val h (n+1) x = Option.map Subtype.val (FocusIterate (flatMarkedFocusCore graph.property.2.1
    graph.property.2.2 focus.1).val ⟨h,Ne.symm focus.1,sameSCC_refl _ h⟩ n ⟨e,cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩) := by sorry
end
section
variable {V : Type u}
theorem standalone_valid_header_fmm_Is_WHOLE_original_graph_native_models {Other V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+2) (h x r :
    V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r) (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels
    cache) (observe : Nat → Int) : weightedTableObservation (standaloneValidHeaderFMMIsBranchesQuery s table cache).1 observe = weightedTableObservation table observe +
    ((flatMarkedWholeIsGraphListing vertices h x r).elements.map (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum ∧ StandaloneValidHeaderFMMSMCacheModels
    (standaloneValidHeaderFMMIsBranchesQuery s table cache).2 := by sorry
end
section

theorem standalone_valid_header_fmm_M_WHOLE_original_graph_ALL_source_key_models {V Other : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+3) (h x
    r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) (key :
    StandaloneValidHeaderFMMP2bMKey) : ((standaloneValidHeaderFMMMQuery s cache).1.lookup key).getD 0 = ((flatMarkedWholeIsGraphListing vertices h x r).elements.map (fun graph =>
    if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum ∧ StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMQuery s cache).2
    := by sorry
end
section

def flatMarkedMSourceToFullKey (key : StandaloneValidHeaderFMMP2bMKey) : StandaloneValidHeaderFMMP2bMKey :=
  (key.2.2+key.2.1,key.2.1,key.1+key.2.1)
end
section

theorem flat_marked_physical_M_source_FULL_lossless {V : Type} (vertices : FiniteListing V) (E : V → V → Prop) (x r : V) : flatMarkedMSourceToFullKey (flatMarkedPhysicalMSourceKey
    vertices E x r)= flatMarkedSingleMGraphFullKey vertices E x r := by sorry
end
section

theorem flat_marked_M_source_FULL_source_roundtrip (key : StandaloneValidHeaderFMMP2bMKey) : flatMarkedMFullToSourceKey (flatMarkedMSourceToFullKey key)=key := by sorry
end
section

theorem flat_marked_M_FULL_source_FULL_roundtrip (key : StandaloneValidHeaderFMMP2bMKey) (outBound : key.2.1≤key.1) (inBound : key.2.1≤key.2.2) : flatMarkedMSourceToFullKey
    (flatMarkedMFullToSourceKey key)=key := by sorry
end
section
variable {V : Type u}
def MarkedCleanHierarchyRegion (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier) : Prop :=
  HierarchyDescent state.relation (fun _ => True) state.header S entry ∧
    ¬ S state.header ∧ ∀ v, S v → ¬ state.marks v
end
section
variable {V : Type u}
def MaximalMarkedCleanHierarchyRegion (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (entry : state.carrier) : Prop :=
  MarkedCleanHierarchyRegion state S entry ∧
    ∀ T b, MarkedCleanHierarchyRegion state T b → (∀ v, S v → T v) → S = T
end
section

def CanonicalCleanRegion (state : MarkedStrongState.{u}) :=
  {candidate : (state.carrier → Prop) × state.carrier //
    MaximalMarkedCleanHierarchyRegion state candidate.1 candidate.2}
end
section

def CanonicalCoreVisible (state : MarkedStrongState.{u}) (v : state.carrier) : Prop :=
  ∀ region : CanonicalCleanRegion state, region.val.1 v → v = region.val.2
end
section

def canonicalCleanSameFiber (state : MarkedStrongState.{u}) (a b : state.carrier) : Prop :=
  a = b ∨ ∃ S e, MaximalMarkedCleanHierarchyRegion state S e ∧ S a ∧ S b
end
section
variable {V : Type u}
theorem marked_maximal_clean_regions_eq_or_disjoint (state : MarkedStrongState.{u}) (S T : state.carrier → Prop) (e f : state.carrier) (first : MaximalMarkedCleanHierarchyRegion
    state S e) (second : MaximalMarkedCleanHierarchyRegion state T f) : S = T ∨ ∀ v, S v → T v → False := by sorry
end
section

def canonicalCleanSetoid (state : MarkedStrongState.{u}) : Setoid state.carrier where
  r := canonicalCleanSameFiber state
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · intro a b same
      rcases same with eq | ⟨S, e, maximal, ha, hb⟩
      · exact Or.inl eq.symm
      · exact Or.inr ⟨S, e, maximal, hb, ha⟩
    · intro a b c first second
      rcases first with eq | ⟨S, e, maximal, ha, hb⟩
      · exact eq ▸ second
      · rcases second with eq | ⟨T, f, other, htb, hc⟩
        · exact eq ▸ Or.inr ⟨S, e, maximal, ha, hb⟩
        · have same : S = T := by
            rcases marked_maximal_clean_regions_eq_or_disjoint state S T e f maximal other
              with eq | disjoint
            · exact eq
            · exact False.elim (disjoint b hb htb)
          exact Or.inr ⟨S, e, maximal, ha, same ▸ hc⟩
end
section

def CanonicalMarkedCoreVertex (state : MarkedStrongState.{u}) :=
  Quotient (canonicalCleanSetoid state)
end
section

noncomputable def canonicalCoreRepresentative (state : MarkedStrongState.{u})
    (v : state.carrier) : state.carrier := by
  classical
  exact if member : ∃ region : CanonicalCleanRegion state, region.val.1 v then
    (Classical.choose member).val.2 else v
end
section

def canonicalMarkedCoreVertex (state : MarkedStrongState.{u}) (v : state.carrier) :
    CanonicalMarkedCoreVertex state := Quotient.mk (canonicalCleanSetoid state) v
end
section

theorem canonical_core_representative_fixes_visible (state : MarkedStrongState.{u}) (v : state.carrier) (visible : CanonicalCoreVisible state v) : canonicalCoreRepresentative state
    v = v := by sorry
end
section

theorem canonical_core_representative_projection (state : MarkedStrongState.{u}) (v : state.carrier) : canonicalMarkedCoreVertex state (canonicalCoreRepresentative state v) =
    canonicalMarkedCoreVertex state v := by sorry
end
section

theorem canonical_core_representative_visible (state : MarkedStrongState.{u}) (v : state.carrier) : CanonicalCoreVisible state (canonicalCoreRepresentative state v) := by sorry
end
section

theorem canonical_core_visible_vertex_injective (state : MarkedStrongState.{u}) (a b : state.carrier) (first : CanonicalCoreVisible state a) (second : CanonicalCoreVisible state b)
    (same : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b) : a = b := by sorry
end
section

noncomputable def canonicalCoreEntryLabels (state : MarkedStrongState.{u}) :
    LabelIso (CanonicalMarkedCoreVertex state) {v // CanonicalCoreVisible state v} where
  forward := Quotient.lift (fun v =>
    (⟨canonicalCoreRepresentative state v, canonical_core_representative_visible state v⟩ :
      {v // CanonicalCoreVisible state v})) (by
      intro a b same
      apply Subtype.ext
      apply canonical_core_visible_vertex_injective state
        (canonicalCoreRepresentative state a) (canonicalCoreRepresentative state b)
        (canonical_core_representative_visible state a) (canonical_core_representative_visible state b)
      exact (canonical_core_representative_projection state a).trans
        ((Quotient.sound same).trans (canonical_core_representative_projection state b).symm))
  backward v := canonicalMarkedCoreVertex state v.val
  left_inverse := by
    intro q
    induction q using Quotient.inductionOn with
    | h v => exact canonical_core_representative_projection state v
  right_inverse := by
    intro v
    exact Subtype.ext (canonical_core_representative_fixes_visible state v.val v.property)
end
section

def canonicalMarkedCoreRelation (state : MarkedStrongState.{u}) :=
  quotientRelation state.relation (canonicalMarkedCoreVertex state)
end
section

def canonicalEntryCoreRelation (state : MarkedStrongState.{u})
    (a b : {v // CanonicalCoreVisible state v}) : Prop :=
  canonicalMarkedCoreRelation state (canonicalMarkedCoreVertex state a.val)
    (canonicalMarkedCoreVertex state b.val)
end
section

noncomputable def canonicalEntryCoreGraphIso (state : MarkedStrongState.{u}) :
    GraphIso (canonicalMarkedCoreRelation state) (canonicalEntryCoreRelation state) where
  forward := (canonicalCoreEntryLabels state).forward
  backward := (canonicalCoreEntryLabels state).backward
  left_inverse := (canonicalCoreEntryLabels state).left_inverse
  right_inverse := (canonicalCoreEntryLabels state).right_inverse
  edge_iff := by
    intro a b
    change canonicalMarkedCoreRelation state a b ↔
      canonicalMarkedCoreRelation state
        ((canonicalCoreEntryLabels state).backward ((canonicalCoreEntryLabels state).forward a))
        ((canonicalCoreEntryLabels state).backward ((canonicalCoreEntryLabels state).forward b))
    rw [(canonicalCoreEntryLabels state).left_inverse, (canonicalCoreEntryLabels state).left_inverse]
end
section

theorem canonical_core_header_visible (state : MarkedStrongState.{u}) : CanonicalCoreVisible state state.header := by sorry
end
section

theorem canonical_entry_core_header_image (state : MarkedStrongState.{u}) : (canonicalEntryCoreGraphIso state).forward (canonicalMarkedCoreVertex state state.header) =
    ⟨state.header, canonical_core_header_visible state⟩ := by sorry
end
section

theorem canonical_marked_core_header_valid (state : MarkedStrongState.{u}) : T1T2Collapse (canonicalMarkedCoreRelation state) (canonicalMarkedCoreVertex state state.header) := by
    sorry
end
section

theorem canonical_marked_core_strong (state : MarkedStrongState.{u}) : Strong (canonicalMarkedCoreRelation state) := by sorry
end
section

noncomputable def canonicalPhysicalEntryCore (state : MarkedStrongState.{u}) : MarkedStrongState.{u} where
  carrier := {v // CanonicalCoreVisible state v}
  vertices := subtypeListing state.vertices _
  relation := canonicalEntryCoreRelation state
  header := ⟨state.header, canonical_core_header_visible state⟩
  marks v := state.marks v.val
  strong := graph_iso_strong (canonicalEntryCoreGraphIso state) (canonical_marked_core_strong state)
  headerValid := by
    have strong := graph_iso_strong (canonicalEntryCoreGraphIso state) (canonical_marked_core_strong state)
    have hu := iso_hu (canonicalEntryCoreGraphIso state) (collapse_hu (canonical_marked_core_header_valid state))
    rw [canonical_entry_core_header_image state] at hu
    let listing := subtypeListing state.vertices (CanonicalCoreVisible state)
    exact (finite_collapse_iff_hu listing.elements listing.complete (strong _)).mpr hu
end
section

noncomputable def canonicalMarkedCleanCore (state : MarkedStrongState.{u}) :
    MarkedStrongState.{u} where
  carrier := CanonicalMarkedCoreVertex state
  vertices := quotientListing state.vertices (canonicalCleanSetoid state)
  relation := canonicalMarkedCoreRelation state
  header := canonicalMarkedCoreVertex state state.header
  marks := fun q => ∃ v, state.marks v ∧ canonicalMarkedCoreVertex state v = q
  strong := canonical_marked_core_strong state
  headerValid := canonical_marked_core_header_valid state
end
section

theorem canonical_core_selfcore_shape (state : MarkedStrongState.{u}) : CoreSelfcoreShape (canonicalMarkedCleanCore state) := by sorry
end
section

theorem canonical_marked_core_collapses_to_entry (state : MarkedStrongState.{u}) (S : state.carrier → Prop) (e v : state.carrier) (maximal : MaximalMarkedCleanHierarchyRegion state
    S e) (member : S v) : canonicalMarkedCoreVertex state v = canonicalMarkedCoreVertex state e := by sorry
end
section

theorem canonical_marked_core_retained_fiber (state : MarkedStrongState.{u}) (a b : state.carrier) (outside : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e → ¬ S a) :
    canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b ↔ a = b := by sorry
end
section

theorem canonical_maximum_entry_inflatable (state : MarkedStrongState.{u}) (region : CanonicalCleanRegion state) : CanonicalInflatablePosition (canonicalMarkedCleanCore state)
    (canonicalMarkedCoreVertex state region.val.2) := by sorry
end
section

noncomputable def canonicalOriginalInflationFrame (state : MarkedStrongState.{u}) :
    CanonicalCoreInflationFrame (canonicalMarkedCleanCore state) state.carrier where
  vertices := state.vertices
  label := canonicalMarkedCoreVertex state
  entry q := ((canonicalCoreEntryLabels state).forward q).val
  entry_in q := (canonicalCoreEntryLabels state).left_inverse q
  noninflatable_singleton := by
    intro q absent a aq
    have outside : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e → ¬ S a := by
      intro S e maximal member
      have same := canonical_marked_core_collapses_to_entry state S e a maximal member
      have image : canonicalMarkedCoreVertex state e = q := same.symm.trans aq
      exact absent (image ▸ canonical_maximum_entry_inflatable state ⟨(S, e), maximal⟩)
    have entryImage : canonicalMarkedCoreVertex state ((canonicalCoreEntryLabels state).forward q).val = q :=
      (canonicalCoreEntryLabels state).left_inverse q
    exact (canonical_marked_core_retained_fiber state a
      ((canonicalCoreEntryLabels state).forward q).val outside).mp (aq.trans entryImage.symm)
  core_loopless q := fun edge => edge.1 rfl
  core_shape := canonical_core_selfcore_shape state
end
section

theorem canonical_physical_entry_core_position (state : MarkedStrongState.{u}) (q : {v // CanonicalCoreVisible state v}) (position : CanonicalInflatablePosition
    (canonicalMarkedCleanCore state) (canonicalMarkedCoreVertex state q.val)) : CanonicalInflatablePosition (canonicalPhysicalEntryCore state) q := by sorry
end
section

theorem canonical_physical_entry_core_shape (state : MarkedStrongState.{u}) : CoreSelfcoreShape (canonicalPhysicalEntryCore state) := by sorry
end
section

noncomputable def canonicalPhysicalInflationFrame (state : MarkedStrongState.{u}) :
    CanonicalCoreInflationFrame (canonicalPhysicalEntryCore state) state.carrier where
  vertices := state.vertices
  label a := (canonicalCoreEntryLabels state).forward (canonicalMarkedCoreVertex state a)
  entry := Subtype.val
  entry_in q := (canonicalCoreEntryLabels state).right_inverse q
  noninflatable_singleton := by
    intro q absent a member
    have oldAbsent : ¬ CanonicalInflatablePosition (canonicalMarkedCleanCore state)
        (canonicalMarkedCoreVertex state q.val) :=
      fun position => absent (canonical_physical_entry_core_position state q position)
    have projected := congrArg (canonicalCoreEntryLabels state).backward member
    have same : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state q.val := by
      exact ((canonicalCoreEntryLabels state).left_inverse (canonicalMarkedCoreVertex state a)).symm.trans projected
    have singleton := (canonicalOriginalInflationFrame state).noninflatable_singleton
      (canonicalMarkedCoreVertex state q.val) oldAbsent a same
    have entryEq : (canonicalOriginalInflationFrame state).entry (canonicalMarkedCoreVertex state q.val) = q.val :=
      congrArg Subtype.val ((canonicalCoreEntryLabels state).right_inverse q)
    exact singleton.trans entryEq
  core_loopless q := fun edge => edge.1 rfl
  core_shape := canonical_physical_entry_core_shape state
end
section

theorem canonical_core_mark_visible (state : MarkedStrongState.{u}) (v : state.carrier) (marked : state.marks v) : CanonicalCoreVisible state v := by sorry
end
section

theorem original_core_reduction_ENTIRE_physical_validity (state : MarkedStrongState.{u}) : quotientRelation state.relation (canonicalPhysicalInflationFrame state).label =
    (canonicalPhysicalEntryCore state).relation ∧ ((canonicalPhysicalInflationFrame state).label state.header).val = state.header ∧ (∀ region : CanonicalCleanRegion state, ∀ a,
    ((canonicalPhysicalInflationFrame state).label a).val = region.val.2 ↔ region.val.1 a) ∧ (T1T2Collapse state.relation state.header ↔ T1T2Collapse (canonicalPhysicalEntryCore
    state).relation ⟨state.header,canonical_core_header_visible state⟩) ∧ (∀ a, ∀ marked : state.marks a, ((canonicalPhysicalInflationFrame state).label a).val = a ∧ (T1T2Collapse
    state.relation a ↔ T1T2Collapse (canonicalPhysicalEntryCore state).relation ⟨a,canonical_core_mark_visible state a marked⟩)) ∧ (state.AllMarksValid ↔
    (canonicalPhysicalEntryCore state).AllMarksValid) := by sorry
end
section

theorem original_core_physical_EACH_mark_validity_iff (state : MarkedStrongState.{u}) (a : state.carrier) (marked : state.marks a) : T1T2Collapse state.relation a ↔ T1T2Collapse
    (canonicalPhysicalEntryCore state).relation ⟨a,canonical_core_mark_visible state a marked⟩ := by sorry
end
section

theorem original_core_physical_MAXIMAL_region_exact_entry_fiber (state : MarkedStrongState.{u}) (region : CanonicalCleanRegion state) (a : state.carrier) :
    ((canonicalPhysicalInflationFrame state).label a).val = region.val.2 ↔ region.val.1 a := by sorry
end
section
variable {V : Type u}
def OriginalMarkedStrongGraph (V : Type u) (h : V) (marks : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h ∧
    ∀ a, marks a → T1T2Collapse E a}
end
section

theorem canonical_physical_entry_core_joint_validity (state : MarkedStrongState.{u}) : state.AllMarksValid ↔ (canonicalPhysicalEntryCore state).AllMarksValid := by sorry
end
section
variable {V : Type u}
noncomputable def originalMarkedStrongState (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) : MarkedStrongState where
  carrier := V
  vertices := vertices
  relation := graph.val
  header := h
  marks := marks
  strong := graph.property.1
  headerValid := graph.property.2.2.1
end
section
variable {V : Type u}
noncomputable def originalPhysicalCoreDescriptor (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) :
    PhysicalCoreDescriptor vertices h marks := by
  let original := originalMarkedStrongState vertices h marks graph
  let core := canonicalPhysicalEntryCore original
  refine ⟨CanonicalCoreVisible original, canonical_core_header_visible original,
    (fun a marked => canonical_core_mark_visible original a marked),
    ⟨core.relation, core.strong, ?_, core.headerValid⟩, ?_, ?_⟩
  · intro a edge
    exact edge.1 rfl
  · have valid : original.AllMarksValid := graph.property.2.2.2
    exact (canonical_physical_entry_core_joint_validity original).mp valid
  · exact canonical_physical_entry_core_shape original
end
section
variable {V : Type u}
def OriginalMarkedStrongCoreFiber {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :=
  {graph : OriginalMarkedStrongGraph V h marks // originalPhysicalCoreDescriptor vertices h marks graph=core}
end
section
variable {V : Type u}
def PhysicalCoreOwner {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :=
  {owner : V → {a // core.survivors a} //
    (∀ q, owner q.val = q) ∧
    ∀ q, ¬ CanonicalInflatablePosition core.state q → ∀ a, owner a = q → a = q.val}
end
section
variable {V : Type u}
noncomputable def physicalCoreOwnerFrame {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) :
    CanonicalCoreInflationFrame core.state V where
  vertices := vertices
  label := owner.val
  entry := Subtype.val
  entry_in := owner.property.1
  noninflatable_singleton := owner.property.2
  core_loopless := core.graph.property.2.1
  core_shape := core.shape
end
section
variable {V : Type u}
def PhysicalCoreFiberCode {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :=
  Sigma (fun owner : PhysicalCoreOwner core =>
    SingleEntryInflationData core.state.relation (physicalCoreOwnerFrame core owner).label
      (physicalCoreOwnerFrame core owner).entry)
end
section

noncomputable def inflationProfileCellSize (core : MarkedStrongState.{u})
    {A : Type v} (extras : FiniteListing A)
    (counts : ColorPopulationVector extras {q // CanonicalInflatablePosition core q})
    (q : core.carrier) : Nat := by
  classical
  exact if position : CanonicalInflatablePosition core q then 1 + (counts ⟨q, position⟩).val else 1
end
section

noncomputable def canonicalInflationProfileWeight (core : MarkedStrongState.{u})
    {A : Type v} (extras : FiniteListing A)
    (counts : ColorPopulationVector extras {q // CanonicalInflatablePosition core q}) : Nat :=
  (core.vertices.elements.map (fun q =>
    StrongRootNumber (inflationProfileCellSize core extras counts q) *
    (2 ^ inflationProfileCellSize core extras counts q - 1) ^
      graphOutDegree core.vertices core.relation q)).prod
end
section

noncomputable def inflationPositionListing (core : MarkedStrongState.{u}) :
    FiniteListing {q // CanonicalInflatablePosition core q} :=
  subtypeListing core.vertices _
end
section
variable {V : Type u}
def PhysicalCorePresentationCode (vertices : FiniteListing V) (h : V) (marks : V → Prop) :=
  Sigma (fun core : PhysicalCoreDescriptor vertices h marks =>
    Sigma (fun owner : PhysicalCoreOwner core =>
      SingleEntryInflationData core.state.relation (physicalCoreOwnerFrame core owner).label
        (physicalCoreOwnerFrame core owner).entry))
end
section
variable {V : Type u}
structure PhysicalCoreFamilyPresentation (vertices : FiniteListing V) (h : V) (marks : V → Prop) where
  core : PhysicalCoreDescriptor vertices h marks
  frame : CanonicalCoreInflationFrame core.state V
  verticesEq : frame.vertices = vertices
  entryEq : frame.entry = Subtype.val
  cells : SingleEntryInflationData core.state.relation frame.label frame.entry
end
section
variable {V : Type u} {Q : Type v}
def SingleEntryInflationGraph (outer : Q → Q → Prop) (label : V → Q) (entry : Q → V) :=
  {E : V → V → Prop // (∀ a, ¬ E a a) ∧ StrongFibers E label ∧
    (∀ q, HUreducible (inside E (fun a => label a = q)) (entry q)) ∧
    (∀ a b, E a b → label a ≠ label b → b = entry (label b)) ∧
    quotientRelation E label = outer}
end
section

theorem canonical_marked_core_strong_fibers (state : MarkedStrongState.{u}) : StrongFibers state.relation (canonicalMarkedCoreVertex state) := by sorry
end
section

theorem canonical_original_cross_entry (state : MarkedStrongState.{u}) (a b : state.carrier) (edge : state.relation a b) (different : canonicalMarkedCoreVertex state a ≠
    canonicalMarkedCoreVertex state b) : b = (canonicalOriginalInflationFrame state).entry (canonicalMarkedCoreVertex state b) := by sorry
end
section

theorem canonical_original_fiber_hu (state : MarkedStrongState.{u}) (q : CanonicalMarkedCoreVertex state) : HUreducible (inside state.relation (fun a => canonicalMarkedCoreVertex
    state a = q)) ((canonicalOriginalInflationFrame state).entry q) := by sorry
end
section

theorem canonical_physical_inflation_fiber_iff (state : MarkedStrongState.{u}) (a : state.carrier) (q : {v // CanonicalCoreVisible state v}) : canonicalMarkedCoreVertex state a =
    canonicalMarkedCoreVertex state q.val ↔ (canonicalPhysicalInflationFrame state).label a = q := by sorry
end
section

theorem canonical_physical_inflation_quotient (state : MarkedStrongState.{u}) : quotientRelation state.relation (canonicalPhysicalInflationFrame state).label =
    (canonicalPhysicalEntryCore state).relation := by sorry
end
section

noncomputable def canonicalPhysicalOriginalInflationGraph (state : MarkedStrongState.{u})
    (loopless : ∀ a, ¬ state.relation a a) :
    SingleEntryInflationGraph (canonicalPhysicalEntryCore state).relation
      (canonicalPhysicalInflationFrame state).label (canonicalPhysicalInflationFrame state).entry := by
  let frame := canonicalPhysicalInflationFrame state
  refine ⟨state.relation, loopless, ?_, ?_, ?_, canonical_physical_inflation_quotient state⟩
  · intro a b same
    change (canonicalCoreEntryLabels state).forward (canonicalMarkedCoreVertex state a) =
      (canonicalCoreEntryLabels state).forward (canonicalMarkedCoreVertex state b) at same
    have oldSame := label_iso_injective (canonicalCoreEntryLabels state) same
    apply reach_mono (h := canonical_marked_core_strong_fibers state a b oldSame)
    intro x y edge
    exact ⟨congrArg (canonicalCoreEntryLabels state).forward edge.1,
      congrArg (canonicalCoreEntryLabels state).forward edge.2.1, edge.2.2⟩
  · intro q
    have localHU := canonical_original_fiber_hu state (canonicalMarkedCoreVertex state q.val)
    have predicateEq : (fun a => canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state q.val) =
        (fun a => frame.label a = q) := by
      funext a
      apply propext
      exact canonical_physical_inflation_fiber_iff state a q
    have entryEq : (canonicalOriginalInflationFrame state).entry (canonicalMarkedCoreVertex state q.val) = q.val :=
      congrArg Subtype.val ((canonicalCoreEntryLabels state).right_inverse q)
    rw [predicateEq, entryEq] at localHU
    exact localHU
  · intro a b edge different
    have separated : canonicalMarkedCoreVertex state a ≠ canonicalMarkedCoreVertex state b :=
      fun eq => different (congrArg (canonicalCoreEntryLabels state).forward eq)
    exact canonical_original_cross_entry state a b edge separated
end
section
variable {V : Type u} {Q : Type v}
theorem single_entry_inflation_internal_fiber_eq {E : V → V → Prop} (label : V → Q) (q : Q) : inside (fun a b => label a = label b ∧ E a b) (fun a => label a = q) = inside E (fun a
    => label a = q) := by sorry
end
section
variable {V : Type u} {Q : Type v}
noncomputable def singleEntryInflationGraphToData {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (entryIn : ∀ q, label (entry q) = q)
    (graph : SingleEntryInflationGraph outer label entry) : SingleEntryInflationData outer label entry where
  internal := fun a b => label a = label b ∧ graph.val a b
  internal_supported := fun _ _ edge => edge.1
  internal_loopless := fun a edge => graph.property.1 a edge.2
  internal_strong := by
    intro a b same
    apply reach_mono (h := graph.property.2.1 a b same)
    intro x y edge
    exact ⟨edge.1, edge.2.1, edge.1.trans edge.2.1.symm, edge.2.2⟩
  internal_hu := by
    intro q
    rw [single_entry_inflation_internal_fiber_eq]
    exact graph.property.2.2.1 q
  outgoing := fun a q => label a ≠ q ∧ graph.val a (entry q)
  outgoing_supported := by
    intro a q ⟨different, edge⟩
    rw [← graph.property.2.2.2.2]
    exact ⟨different, a, entry q, rfl, entryIn q, edge⟩
  outgoing_covered := by
    intro q r edge
    rw [← graph.property.2.2.2.2] at edge
    obtain ⟨different, a, b, aq, br, original⟩ := edge
    have separated : label a ≠ label b := fun same => different (aq.symm.trans (same.trans br))
    have target := (graph.property.2.2.2.1 a b original separated).trans (congrArg entry br)
    exact ⟨a, aq, fun eq => different (aq.symm.trans eq), target ▸ original⟩
end
section

noncomputable def canonicalPhysicalOriginalInflationData (state : MarkedStrongState.{u})
    (loopless : ∀ a, ¬ state.relation a a) :
    SingleEntryInflationData (canonicalPhysicalEntryCore state).relation
      (canonicalPhysicalInflationFrame state).label (canonicalPhysicalInflationFrame state).entry :=
  singleEntryInflationGraphToData (canonicalPhysicalInflationFrame state).entry_in
    (canonicalPhysicalOriginalInflationGraph state loopless)
end
section
variable {V : Type u}
noncomputable def originalPhysicalCorePresentation (vertices : FiniteListing V) (h : V)
    (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) :
    PhysicalCoreFamilyPresentation vertices h marks := by
  let original := originalMarkedStrongState vertices h marks graph
  exact ⟨originalPhysicalCoreDescriptor vertices h marks graph,
    canonicalPhysicalInflationFrame original, rfl, rfl,
    canonicalPhysicalOriginalInflationData original graph.property.2.1⟩
end
section

theorem canonical_inflation_frame_joint_validity_iff {core : MarkedStrongState.{u}} {V : Type v} (frame : CanonicalCoreInflationFrame core V) (data : SingleEntryInflationData
    core.relation frame.label frame.entry) : core.AllMarksValid ↔ (frame.inflated data).AllMarksValid := by sorry
end
section
variable {V : Type u}
theorem physical_core_presentation_marks_iff {vertices : FiniteListing V} {h : V} {marks : V → Prop} (presentation : PhysicalCoreFamilyPresentation vertices h marks) (a : V) :
    presentation.core.state.marks (presentation.frame.label a) ↔ marks a := by sorry
end
section
variable {V : Type u}
noncomputable def physicalCorePresentationGraph {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) : OriginalMarkedStrongGraph V h marks := by
  let inflated := presentation.frame.inflated presentation.cells
  have rootEq : inflated.header = h := by
    change presentation.frame.entry presentation.core.state.header = h
    rw [presentation.entryEq]
    rfl
  have markedCore : presentation.core.state.AllMarksValid := presentation.core.markedValid
  have valid := (canonical_inflation_frame_joint_validity_iff presentation.frame presentation.cells).mp markedCore
  refine ⟨inflated.relation, inflated.strong,
    single_entry_inflation_loopless presentation.cells, rootEq ▸ inflated.headerValid, ?_⟩
  intro a marked
  exact valid a ((physical_core_presentation_marks_iff presentation a).mpr marked)
end
section
variable {V : Type u}
theorem original_physical_core_presentation_graph_roundtrip (vertices : FiniteListing V) (h : V) (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) :
    physicalCorePresentationGraph (originalPhysicalCorePresentation vertices h marks graph) = graph := by sorry
end
section
variable {V : Type u}
noncomputable def physicalCorePresentationFromCode {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (code : PhysicalCorePresentationCode vertices h marks) : PhysicalCoreFamilyPresentation vertices h marks :=
  ⟨code.fst, physicalCoreOwnerFrame code.fst code.snd.fst, rfl, rfl, code.snd.snd⟩
end
section
variable {V : Type u}
def physicalCoreFrameOwner {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) : PhysicalCoreOwner presentation.core :=
  ⟨presentation.frame.label, (by
    intro q
    have sectionEq := presentation.frame.entry_in q
    rw [presentation.entryEq] at sectionEq
    exact sectionEq), (by
    intro q absent a same
    have singleton := presentation.frame.noninflatable_singleton q absent a same
    rw [presentation.entryEq] at singleton
    exact singleton)⟩
end
section
variable {V : Type u}
theorem physical_core_owner_frame_reconstructs {vertices : FiniteListing V} {h : V} {marks : V → Prop} (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    physicalCoreOwnerFrame presentation.core (physicalCoreFrameOwner presentation) = presentation.frame := by sorry
end
section
variable {V : Type u}
noncomputable def physicalCorePresentationToCode {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (presentation : PhysicalCoreFamilyPresentation vertices h marks) : PhysicalCorePresentationCode vertices h marks := by
  refine ⟨presentation.core, physicalCoreFrameOwner presentation, ?_⟩
  rw [physical_core_owner_frame_reconstructs]
  exact presentation.cells
end
section
variable {V : Type u}
theorem physical_core_family_presentation_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop} (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    originalPhysicalCorePresentation vertices h marks (physicalCorePresentationGraph presentation) = presentation := by sorry
end
section
variable {V : Type u}
theorem physical_core_presentation_code_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop} (presentation : PhysicalCoreFamilyPresentation vertices h marks) :
    physicalCorePresentationFromCode (physicalCorePresentationToCode presentation) = presentation := by sorry
end
section
variable {V : Type u}
theorem physical_core_presentation_from_code_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop} (code : PhysicalCorePresentationCode vertices h marks) :
    physicalCorePresentationToCode (physicalCorePresentationFromCode code) = code := by sorry
end
section
variable {V : Type u}
noncomputable def originalMarkedStrongCoreCodeLabels (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    LabelIso (OriginalMarkedStrongGraph V h marks) (PhysicalCorePresentationCode vertices h marks) where
  forward graph := physicalCorePresentationToCode (originalPhysicalCorePresentation vertices h marks graph)
  backward code := physicalCorePresentationGraph (physicalCorePresentationFromCode code)
  left_inverse := by
    intro graph
    rw [physical_core_presentation_code_roundtrip,original_physical_core_presentation_graph_roundtrip]
  right_inverse := by
    intro code
    rw [physical_core_family_presentation_roundtrip,physical_core_presentation_from_code_roundtrip]
end
section
variable {V : Type u}
noncomputable def originalMarkedStrongCoreFiberCodeLabels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    LabelIso (OriginalMarkedStrongCoreFiber core)
      {code : PhysicalCorePresentationCode vertices h marks // code.fst=core} where
  forward graph := ⟨(originalMarkedStrongCoreCodeLabels vertices h marks).forward graph.val,graph.property⟩
  backward code := ⟨(originalMarkedStrongCoreCodeLabels vertices h marks).backward code.val,by
    have same := congrArg Sigma.fst ((originalMarkedStrongCoreCodeLabels vertices h marks).right_inverse code.val)
    exact same.trans code.property⟩
  left_inverse := by intro graph; apply Subtype.ext; exact (originalMarkedStrongCoreCodeLabels vertices h marks).left_inverse graph.val
  right_inverse := by intro code; apply Subtype.ext; exact (originalMarkedStrongCoreCodeLabels vertices h marks).right_inverse code.val
end
section
variable {V : Type u}
def physicalCoreFiberCodeLabels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    LabelIso {code : PhysicalCorePresentationCode vertices h marks // code.fst=core} (PhysicalCoreFiberCode core) where
  forward := fun code => code.property ▸ code.val.snd
  backward := fun cells => ⟨⟨core,cells⟩,rfl⟩
  left_inverse := by rintro ⟨⟨other,cells⟩,same⟩; cases same; rfl
  right_inverse := by intro cells; rfl
end
section
variable {V : Type u}
noncomputable def originalMarkedStrongCoreFiberLabels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    LabelIso (OriginalMarkedStrongCoreFiber core) (PhysicalCoreFiberCode core) :=
  (originalMarkedStrongCoreFiberCodeLabels core).trans (physicalCoreFiberCodeLabels core)
end
section
variable {V : Type u}
noncomputable def originalMarkedStrongGraphListing (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    FiniteListing (OriginalMarkedStrongGraph V h marks) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _
end
section
variable {V : Type u}
noncomputable def originalMarkedStrongCoreFiberListing {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : FiniteListing (OriginalMarkedStrongCoreFiber core) :=
  subtypeListing (originalMarkedStrongGraphListing vertices h marks) _
end
section
variable {V : Type u}
noncomputable def physicalCoreAddedLabelListing {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : FiniteListing {a // ¬ core.survivors a} :=
  subtypeListing vertices _
end
section
variable {V : Type u}
noncomputable def physicalCoreNumericCellSlots {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : List (Option Nat × Nat) := by
  classical
  letI : BEq {q // CanonicalInflatablePosition core.state q} := instBEqOfDecidableEq
  exact core.state.vertices.elements.map (fun q =>
    (if position : CanonicalInflatablePosition core.state q then
      some ((inflationPositionListing core.state).elements.idxOf ⟨q,position⟩) else none,
      graphOutDegree core.state.vertices core.state.relation q))
end
section

def numericWeakCompositions : Nat → Nat → List (List Nat)
  | 0, total => if total = 0 then [[]] else []
  | 1, total => [[total]]
  | arity + 2, total => (List.range (total + 1)).flatMap (fun first =>
      (numericWeakCompositions (arity + 1) (total - first)).map (fun rest => first :: rest))
end
section
variable {V : Type u}
def physicalCoreInflationNativeCoefficient (added : Nat) (counts : List Nat) : Nat :=
  if counts.sum = added then Factorial added / (counts.map Factorial).prod else 0
end
section
variable {V : Type u}
def physicalCoreInflationNativeWord (W : List Int) (coordinates : List (Nat × Nat)) : Int :=
  (coordinates.map (fun coordinate =>
    W.getD (coordinate.1 - 1) 0 * ((2 ^ coordinate.1 - 1 : Nat) : Int) ^ coordinate.2)).prod
end
section
variable {V : Type u}
def physicalCoreInflationNativeTerm (W : List Int) (added : Nat)
    (counts : List Nat) (coordinates : List (Nat × Nat)) : Int :=
  (physicalCoreInflationNativeCoefficient added counts : Int) * physicalCoreInflationNativeWord W coordinates
end
section
variable {V : Type u}
def physicalCoreNumericCellCoordinates (row : List Nat) (slots : List (Option Nat × Nat)) : List (Nat × Nat) :=
  slots.map (fun cell => (match cell.1 with | none => 1 | some i => 1+row.getD i 0,cell.2))
end
section

abbrev StandaloneCfgValues := LabeledTableAddress → Int
end
section

def standaloneCfgCoreRow (v : Nat) : List LabeledTableAddress :=
  (if v < 2 then [] else
    (List.range v).flatMap (fun marked => (List.range v).map (fun blocks =>
      .markedReachable 1 (v - 1 - marked) marked blocks)) ++ [.strong v]) ++
    (List.range v).flatMap (fun i => [.blocks v (i + 1), .acyclic v (i + 1)])
end
section

def standaloneCfgCoreCells (bound : Nat) : List LabeledTableAddress :=
  (List.range bound).flatMap (fun i => standaloneCfgCoreRow (i + 1))
end
section

def standaloneCfgAcyclicExpression (v k : Nat) : LabeledTableExpr :=
  cachedPrefixSum k (fun j => cachedPrefixSum (v - (j + 1) + 1) (fun i =>
    .mul (.mul (.mul (.mul (.literal (AlternatingSign (j + 2)))
      (.literal (Binomial v (j + 1 + i)))) (.read (.blocks (j + 1 + i) (j + 1))))
      (.literal (2 ^ ((j + 1 + i) * (k - (j + 1))) : Nat)))
      (.read (.acyclic (v - (j + 1 + i)) (k - (j + 1))))))
end
section

def standaloneCfgContent (m : Nat) : LabeledTableExpr :=
  if m = 1 then .literal 1 else .mul (.literal m) (.read (.strong m))
end
section

def standaloneCfgBlockExpression (v k : Nat) : LabeledTableExpr :=
  cachedPrefixSum (v - k + 1) (fun i =>
    .mul (.mul (.literal (Binomial (v - 1) i)) (standaloneCfgContent (i + 1)))
      (.read (.blocks (v - (i + 1)) (k - 1))))
end
section

def standaloneCfgMarkedExpression (vu vm blocks : Nat) : LabeledTableExpr :=
  cachedPrefixSum (blocks + 1) (fun ku =>
    .mul (.mul (.mul (.literal (AlternatingSign (blocks - ku)))
      (.read (.acyclic vu ku))) (.read (.blocks vm (blocks - ku))))
      (.literal (2 ^ (vu * (blocks - ku)) : Nat)))
end
section

def standaloneCfgMarkedReachableExpression (vu vm blocks : Nat) : LabeledTableExpr :=
  if blocks = 0 then .literal (if vu = 0 ∧ vm = 0 then 1 else 0) else
    .sub (.mul (standaloneCfgMarkedExpression vu vm blocks) (.literal (2 ^ blocks : Nat)))
      (cachedPrefixSum blocks (fun keptBlocks => cachedPrefixSum (vu + 1) (fun keptUnmarked =>
        cachedPrefixSum (vm + 1) (fun keptMarked =>
          .mul (.mul (.mul (.mul (.literal (Binomial vu keptUnmarked))
            (.literal (Binomial vm keptMarked)))
            (.read (.markedReachable 1 keptUnmarked keptMarked keptBlocks)))
            (standaloneCfgMarkedExpression (vu - keptUnmarked) (vm - keptMarked) (blocks - keptBlocks)))
            (.literal (2 ^ ((vu - keptUnmarked) * keptBlocks) : Nat))))))
end
section

def standaloneCfgReachableExpression (vu capacity blocks : Nat) : LabeledTableExpr :=
  if vu = 0 then .literal (if blocks = 0 then 1 else 0) else
  if blocks = 0 then .literal 0 else
    .sub (.mul (.read (.acyclic vu blocks)) (.literal (2 ^ (capacity * blocks) : Nat)))
      (cachedPrefixSum blocks (fun keptBlocks => cachedPrefixSum (vu + 1) (fun keptVertices =>
        .mul (.mul (.mul (.literal (Binomial vu keptVertices))
          (.read (.reachable capacity keptVertices keptBlocks)))
          (.read (.acyclic (vu - keptVertices) (blocks - keptBlocks))))
          (.literal (2 ^ ((vu - keptVertices) * keptBlocks) : Nat)))))
end
section

def standaloneCfgRootedExpression (n : Nat) : LabeledTableExpr :=
  cachedPrefixSum n (fun i =>
    .mul (.mul (.literal (Binomial (n - 1) i)) (.read (.strong (i + 1))))
      (cachedPrefixSum (n - (i + 1) + 1) (fun blocks =>
        .read (.reachable (i + 1) (n - (i + 1)) blocks))))
end
section

def standaloneCfgSourceExpression (n : Nat) : LabeledTableExpr :=
  if n = 1 then .literal 1 else
    cachedPrefixSum n (fun blocks => .read (.reachable 1 (n - 1) blocks))
end
section

def standaloneCfgStrongExpression (v : Nat) : LabeledTableExpr :=
  cachedPrefixSum v (fun markedVertices =>
    .mul (.mul (.literal (Binomial (v - 1) markedVertices))
      (.literal (2 ^ (v - 1 - markedVertices) : Nat)))
      (cachedPrefixSum v (fun blocks =>
        .read (.markedReachable 1 (v - 1 - markedVertices) markedVertices blocks))))
end
section

def standaloneCfgExpression : LabeledTableAddress → LabeledTableExpr
  | .strong v => standaloneCfgStrongExpression v
  | .blocks v k => standaloneCfgBlockExpression v k
  | .acyclic v k => standaloneCfgAcyclicExpression v k
  | .reachable capacity vu blocks => standaloneCfgReachableExpression vu capacity blocks
  | .markedReachable 1 vu vm blocks => standaloneCfgMarkedReachableExpression vu vm blocks
  | .source n => standaloneCfgSourceExpression n
  | .rooted n => standaloneCfgRootedExpression n
  | _ => .literal 0
end
section

def standaloneCfgInitial : StandaloneCfgValues
  | .strong 1 => 1
  | .blocks 0 0 => 1
  | .acyclic 0 0 => 1
  | .markedReachable 1 0 0 0 => 1
  | _ => 0
end
section

def standaloneCfgOutputRow (n : Nat) : List LabeledTableAddress :=
  (List.range n).flatMap (fun i =>
    (List.range (n - (i + 1) + 1)).map (fun blocks =>
      .reachable (i + 1) (n - (i + 1)) blocks)) ++ [.source n, .rooted n]
end
section

def standaloneCfgOutputCells (bound : Nat) : List LabeledTableAddress :=
  (List.range bound).flatMap (fun i => standaloneCfgOutputRow (i + 1))
end
section

def standaloneCfgProgramState (bound : Nat) : StandaloneCfgValues :=
  executeCachedExpressions standaloneCfgExpression
    (standaloneCfgCoreCells bound ++ standaloneCfgOutputCells bound) standaloneCfgInitial
end
section

def standaloneCfgPrimaryProgram (bound : Nat) : List Int × (List Int × List Int) :=
  let state := standaloneCfgProgramState bound
  ((List.range bound).map (fun i => state (.rooted (i + 1))),
    ((List.range bound).map (fun i => state (.source (i + 1))),
      (List.range bound).map (fun i => state (.strong (i + 1)))))
end
section

abbrev StandaloneCfgBlockDictionary := FiniteWeightedTable Nat
end
section

abbrev StandaloneCfgG2Storage := Nat → Option StandaloneCfgBlockDictionary
end
section

abbrev StandaloneCfgG3Storage := Nat → StandaloneCfgG2Storage
end
section

def standaloneCfgG2Reachable (bound vertices blocks capacity : Nat) : Int :=
  standaloneCfgProgramState bound (.reachable capacity vertices blocks)
end
section

def standaloneCfgG3Seed (bound capacity vertices : Nat) : StandaloneCfgBlockDictionary :=
  (List.range' 1 vertices).foldl (fun out blocks =>
    let value := standaloneCfgG2Reachable bound vertices blocks capacity
    if value = 0 then out else standaloneCfgDictionaryWrite (blocks, value) out) []
end
section

def standaloneCfgG3Row (bound capacity vertices : Nat)
    (prior : Nat → StandaloneCfgBlockDictionary) : StandaloneCfgBlockDictionary :=
  (List.range' 1 (vertices - 1)).foldl (fun out s => (prior s).foldl (fun cells co =>
    if co.snd = 0 then cells else (List.range' 1 (vertices - s)).foldl (fun stored blocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - s) blocks (capacity + s)
      if rest = 0 then stored else
        let key := co.fst + blocks
        standaloneCfgDictionaryWrite (key, standaloneCfgDictionaryRead stored key -
          (Binomial (vertices - 1) (s - 1) : Int) * co.snd * rest) stored) cells) out)
    (standaloneCfgG3Seed bound capacity vertices)
end
section

def standaloneCfgG3StoreStep (bound capacity : Nat) (stored : StandaloneCfgG2Storage) (vertices : Nat) : StandaloneCfgG2Storage :=
  let out := standaloneCfgG3Row bound capacity vertices (fun row => (stored row).getD [])
  fun row => if row = vertices then some out else stored row
end
section

def standaloneCfgG3CapacityStep (bound : Nat) (stored : StandaloneCfgG3Storage) (capacity : Nat) : StandaloneCfgG3Storage :=
  let zeroed := fun row => if row = 0 then some [] else stored capacity row
  let out := (List.range' 1 (bound - capacity)).foldl (standaloneCfgG3StoreStep bound capacity) zeroed
  fun actual => if actual = capacity then out else stored actual
end
section

def standaloneCfgG3OuterCache (bound steps : Nat) : StandaloneCfgG3Storage :=
  (List.range' 1 steps).foldl (standaloneCfgG3CapacityStep bound) (fun _ _ => none)
end
section

def standaloneCfgG3Program (bound : Nat) : StandaloneCfgG3Storage := standaloneCfgG3OuterCache bound (bound - 1)
end
section

def standaloneCfgG3SourceDictionary (bound : Nat) (key : Nat × Nat) : Option StandaloneCfgBlockDictionary :=
  standaloneCfgG3Program bound key.snd key.fst
end
section

def standaloneCfgR2Source (bound : Nat) : List Int :=
  if bound = 0 then [] else [1] ++ (List.range' 2 (bound - 1)).map (fun n =>
    standaloneCfgProgramState bound (.strong n) +
      ((List.range' 1 (n - 1)).map (fun capacity =>
        (Binomial (n - 2) (capacity - 1) : Int) * standaloneCfgProgramState bound (.strong capacity) *
          (((standaloneCfgG3SourceDictionary bound (n - capacity, capacity)).getD []).map Prod.snd).sum)).sum)
end
section

def standaloneCfgG2Initial : StandaloneCfgG2Storage :=
  fun row => if row = 0 then some [(0, 1)] else none
end
section

def standaloneCfgG2Seed (bound vertices : Nat) : StandaloneCfgBlockDictionary :=
  (List.range' 1 vertices).foldl (fun out blocks =>
    let value := standaloneCfgG2Reachable bound vertices blocks 1
    if value = 0 then out else standaloneCfgDictionaryWrite (blocks, value <<< vertices) out) []
end
section

def standaloneCfgG2Row (bound vertices : Nat) (prior : Nat → StandaloneCfgBlockDictionary) : StandaloneCfgBlockDictionary :=
  (List.range vertices).foldl (fun out coVertices => (prior coVertices).foldl (fun cells co =>
    if co.snd = 0 then cells else (List.range' 1 (vertices - coVertices)).foldl (fun stored restBlocks =>
      let rest := standaloneCfgG2Reachable bound (vertices - coVertices) restBlocks (1 + coVertices)
      if rest = 0 then stored else
        let key := co.fst + restBlocks
        standaloneCfgDictionaryWrite (key, standaloneCfgDictionaryRead stored key -
          (Binomial vertices coVertices : Int) * co.snd * rest) stored) cells) out) (standaloneCfgG2Seed bound vertices)
end
section

def standaloneCfgG2StoreStep (bound : Nat) (stored : StandaloneCfgG2Storage) (vertices : Nat) : StandaloneCfgG2Storage :=
  let out := standaloneCfgG2Row bound vertices (fun row => (stored row).getD [])
  fun row => if row = vertices then some out else stored row
end
section

def standaloneCfgG2Program (bound : Nat) : StandaloneCfgG2Storage :=
  (List.range' 1 (bound - 2)).foldl (standaloneCfgG2StoreStep bound) standaloneCfgG2Initial
end
section

def standaloneCfgS2Source (bound : Nat) : List Int :=
  if bound = 0 then [] else if bound = 1 then [1] else [1, 1] ++
    (List.range' 3 (bound - 2)).map (fun n =>
      2 * (((standaloneCfgG2Program bound (n - 2)).getD []).map Prod.snd).sum)
end
section

def standaloneCfgAfterOutputSize (bound size : Nat) : StandaloneCfgValues :=
  executeCachedExpressions standaloneCfgExpression (standaloneCfgOutputCells size)
    (executeCachedExpressions standaloneCfgExpression (standaloneCfgCoreCells bound) standaloneCfgInitial)
end
section

def standaloneCfgTSource (bound : Nat) : List Int :=
  (List.range bound).map (fun i => ((List.range' 1 (i + 1)).map (fun blocks =>
    standaloneCfgAfterOutputSize bound (i + 1) (.acyclic (i + 1) blocks))).sum)
end
section

def standaloneCfgSixSource (bound : Nat) : List (List Int) :=
  let primary := standaloneCfgPrimaryProgram bound
  [primary.1, primary.2.1, primary.2.2, standaloneCfgTSource bound,
    standaloneCfgR2Source bound, standaloneCfgS2Source bound]
end
section

def standaloneValidHeaderElectionW (bound : Nat) : List Int :=
  (standaloneCfgSixSource bound).getD 2 []
end
section
variable {V : Type u}
def physicalCoreNumericFiberEvaluate (bound added arity : Nat) (slots : List (Option Nat × Nat)) : Int :=
  ((numericWeakCompositions arity added).map (fun row =>
    physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW bound) added row
      (physicalCoreNumericCellCoordinates row slots))).sum
end
section
variable {V : Type u}
noncomputable def physicalCoreOwnerListing {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : FiniteListing (PhysicalCoreOwner core) :=
  subtypeListing (generalPiListing vertices (fun _ => subtypeListing vertices core.survivors)) _
end
section

def InflationPhysicalCell {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (q : core.carrier) := {a : V // frame.label a = q}
end
section

noncomputable def inflationPhysicalCellListing
    {core : MarkedStrongState.{u}} {V : Type v}
    (frame : CanonicalCoreInflationFrame core V) (q : core.carrier) :
    FiniteListing (InflationPhysicalCell frame q) := subtypeListing frame.vertices _
end
section
variable {V : Type u}
noncomputable def physicalCoreOwnerWeight {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) : Nat :=
  (core.state.vertices.elements.map (fun q =>
    StrongRootNumber (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length *
    (2 ^ (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length - 1) ^
      graphOutDegree core.state.vertices core.state.relation q)).prod
end
section

structure OriginalCoreReductionCertificate {V : Type u} (vertices : FiniteListing V)
    (h : V) (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) : Prop where
  quotient : quotientRelation graph.val
      (canonicalPhysicalInflationFrame (originalMarkedStrongState vertices h marks graph)).label =
    (canonicalPhysicalEntryCore (originalMarkedStrongState vertices h marks graph)).relation
  exactMaximal : ∀ region : CanonicalCleanRegion (originalMarkedStrongState vertices h marks graph), ∀ a,
    ((canonicalPhysicalInflationFrame (originalMarkedStrongState vertices h marks graph)).label a).val =
      region.val.2 ↔ region.val.1 a
  headerFixed : ((canonicalPhysicalInflationFrame (originalMarkedStrongState vertices h marks graph)).label h).val = h
  headerValidity : T1T2Collapse graph.val h ↔
    T1T2Collapse (canonicalPhysicalEntryCore (originalMarkedStrongState vertices h marks graph)).relation
      ⟨h,canonical_core_header_visible (originalMarkedStrongState vertices h marks graph)⟩
  eachMark : ∀ a, ∀ marked : marks a,
    ((canonicalPhysicalInflationFrame (originalMarkedStrongState vertices h marks graph)).label a).val = a ∧
    (T1T2Collapse graph.val a ↔
      T1T2Collapse (canonicalPhysicalEntryCore (originalMarkedStrongState vertices h marks graph)).relation
        ⟨a,canonical_core_mark_visible (originalMarkedStrongState vertices h marks graph) a marked⟩)
  graphInverse : ∀ g : OriginalMarkedStrongCoreFiber (originalPhysicalCoreDescriptor vertices h marks graph),
    (originalMarkedStrongCoreFiberLabels _).backward ((originalMarkedStrongCoreFiberLabels _).forward g) = g
  codeInverse : ∀ code : PhysicalCoreFiberCode (originalPhysicalCoreDescriptor vertices h marks graph),
    (originalMarkedStrongCoreFiberLabels _).forward ((originalMarkedStrongCoreFiberLabels _).backward code) = code
  independentCellCount : finiteCardinality ⟨originalMarkedStrongCoreFiberListing (originalPhysicalCoreDescriptor vertices h marks graph)⟩ =
    ((physicalCoreOwnerListing (originalPhysicalCoreDescriptor vertices h marks graph)).elements.map
      (physicalCoreOwnerWeight (originalPhysicalCoreDescriptor vertices h marks graph))).sum
  multinomialCount : let core := originalPhysicalCoreDescriptor vertices h marks graph
    (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int) =
      ((colorPopulationVectorListing (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)).elements.map
        (fun counts => (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core)
          (inflationPositionListing core.state) counts : Int) *
          (canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core) counts : Int))).sum
  entireNumericLoop : let core := originalPhysicalCoreDescriptor vertices h marks graph
    physicalCoreNumericFiberEvaluate vertices.elements.length (physicalCoreAddedLabelListing core).elements.length
      (inflationPositionListing core.state).elements.length (physicalCoreNumericCellSlots core) =
      (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int)
end
section

theorem original_core_reduction_ENTIRE_graph_fiber_certificate {V : Type u} (vertices : FiniteListing V) (h : V) (marks : V → Prop) (graph : OriginalMarkedStrongGraph V h marks) :
    OriginalCoreReductionCertificate vertices h marks graph := by sorry
end
section

theorem original_marked_strong_FIXED_core_fiber_EXACT_position_multinomial {V : Type u} {vertices : FiniteListing V} {h : V} {marks : V → Prop} (core : PhysicalCoreDescriptor
    vertices h marks) : (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int) = ((colorPopulationVectorListing (physicalCoreAddedLabelListing core)
    (inflationPositionListing core.state)).elements.map (fun counts => (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)
    counts : Int) * ((((inflationPositionListing core.state).elements.map (fun q => StrongRootNumber (1+(counts q).val) * (2^(1+(counts q).val)-1)^ graphOutDegree
    core.state.vertices core.state.relation q.val)).prod : Nat) : Int))).sum := by sorry
end
section
variable {V : Type u}
theorem original_marked_strong_FIXED_core_fiber_ENTIRE_numeric_loop {vertices : FiniteListing V} {h : V} {marks : V → Prop} (core : PhysicalCoreDescriptor vertices h marks) :
    physicalCoreNumericFiberEvaluate vertices.elements.length (physicalCoreAddedLabelListing core).elements.length (inflationPositionListing core.state).elements.length
    (physicalCoreNumericCellSlots core)= (finiteCardinality ⟨originalMarkedStrongCoreFiberListing core⟩ : Int) := by sorry
end
end PublicationFinalMarkedCore

end PublicationInitialUniverses
end ReducibleFlow.Formal
end
