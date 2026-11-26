module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart01
import all TowerOriginalIndependentPhysicalGraftPart01

@[expose] public section


/-! Arbitrary-return recursive native source census with literal inherited physical profiles. -/

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

section FiniteReturnedSourceFibers
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
section WholeReturnedProfileCensus
variable (header : C) (root : frame.entry frame.root=header)

variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)

noncomputable def markedTowerFiniteReturnedFULLKeyScalarLiftSum : Int :=
  ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.map (fun outer =>
    ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
      (frame.vertices.elements.map (markedTowerFiniteReturnedCellScalarSum fuel vertices frame marks ret outer.val children.val)).prod)).sum)).sum

include root in
theorem marked_tower_finite_returned_ENTIRE_recursive_FULL_key_profile_scalar_census :
    ((markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks ret indexing key).elements.length : Int)=
      markedTowerFiniteReturnedFULLKeyScalarLiftSum fuel vertices frame marks ret indexing key := by
  let labels := markedTowerFiniteReturnedFULLKeyLiftContentsLabels fuel vertices frame marks ret header root indexing key
  let target := markedTowerFiniteReturnedFULLKeyLiftContentsListing fuel vertices frame marks ret indexing key
  let outers := markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key
  let children := markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks
  have counted := cardinality_bijection
    ⟨markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks ret indexing key⟩
    ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing] at counted
  have outerCount : finiteCardinality ⟨target⟩=
      (outers.elements.map (fun outer => finiteCardinality
        ⟨sigmaListing children (fun child => markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer.val child.val)⟩)).sum :=
    cardinality_sigma outers
      (fun outer => ⟨sigmaListing children (fun child => markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer.val child.val)⟩) ⟨target⟩
  rw [counted,outerCount,← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  have childCount := cardinality_sigma children
    (fun child => ⟨markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer.val child.val⟩)
    ⟨sigmaListing children (fun child => markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer.val child.val)⟩
  rw [childCount,← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact marked_tower_finite_returned_ENTIRE_ALL_source_profile_scalar_product fuel vertices frame marks ret outer.val child.val




noncomputable def markedTowerFiniteReturnedFULLKeyProfileListing
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :=
  subtypeListing (predicateListing
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).complete)
    (fun inherited => (∃ a,inherited a) ↔
      (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2=true)

noncomputable def markedTowerFiniteReturnedFULLKeyProfileScalar
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (profile : {inherited : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Prop //
      (∃ a,inherited a) ↔
        (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2=true}) : Int :=
  standaloneSelfcoreLift
    ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).1.val -
      bitValue ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2))
    (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) profile.val).elements.length
    (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (fun a => ¬ profile.val a)).elements.length

noncomputable def markedTowerFiniteReturnedFULLKeyCellScalarSum
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    ((markedTowerFiniteReturnedFULLKeyProfileListing fuel vertices frame marks indexing key children q fat).elements.map
      (markedTowerFiniteReturnedFULLKeyProfileScalar fuel vertices frame marks indexing key children q fat)).sum
  else 1

noncomputable def markedTowerFiniteReturnedFULLKeyChildScalarSum : Int :=
  ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
    (frame.vertices.elements.map (markedTowerFiniteReturnedFULLKeyCellScalarSum fuel vertices frame marks indexing key children.val)).prod)).sum

noncomputable def markedTowerFiniteReturnedFULLKeyNativeCoefficient : Nat :=
  levelRefinedNativeNamedChildCoefficient (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) (ret.map frame.owner).isSome key.1 key.2.val

theorem marked_tower_finite_returned_ENTIRE_FULL_key_cell_shot
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    levelActualReturnShot outer.val.val (ret.map frame.owner) q=
      (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2 := by
  let labels := markedTowerPhysicalNativeFatChildIndexLabels frame indexing
  let i := labels.backward ⟨q,fat⟩
  have coordinate := congrArg (fun r : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} => r.val)
    (labels.right_inverse ⟨q,fat⟩)
  change (indexing.forward i).val=q at coordinate
  have selected := (level_actual_named_child_input_key_selection frame.vertices indexing outer.val key).mp outer.property
  have shot := congrArg (fun value : Nat × Bool => value.2) (selected.1 i)
  change levelActualReturnShot outer.val.val (ret.map frame.owner) (indexing.forward i).val=(key.1 i).2 at shot
  rw [coordinate] at shot
  exact shot

theorem marked_tower_finite_returned_ENTIRE_FULL_key_cell_degree
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    levelActualNonReturnDegree frame.vertices outer.val.val (ret.map frame.owner) q=
      (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).1.val -
        bitValue ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2) := by
  let labels := markedTowerPhysicalNativeFatChildIndexLabels frame indexing
  let i := labels.backward ⟨q,fat⟩
  have coordinate := congrArg (fun r : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} => r.val)
    (labels.right_inverse ⟨q,fat⟩)
  change (indexing.forward i).val=q at coordinate
  have selected := (level_actual_named_child_input_key_selection frame.vertices indexing outer.val key).mp outer.property
  have degree := congrArg (fun value : Nat × Bool => value.1) (selected.1 i)
  change bipartiteOutDegree frame.vertices outer.val.val (indexing.forward i).val=(key.1 i).1.val at degree
  rw [coordinate] at degree
  have split := level_actual_out_degree_split frame.vertices outer.val.val (ret.map frame.owner) q
  rw [degree,marked_tower_finite_returned_ENTIRE_FULL_key_cell_shot frame marks ret indexing key outer q fat] at split
  change (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).1.val=
    levelActualNonReturnDegree frame.vertices outer.val.val (ret.map frame.owner) q +
      bitValue ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2) at split
  omega

theorem marked_tower_finite_returned_ENTIRE_FULL_key_profile_scalar_independence
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) :
    markedTowerFiniteReturnedCellScalarSum fuel vertices frame marks ret outer.val children q=
      markedTowerFiniteReturnedFULLKeyCellScalarSum fuel vertices frame marks indexing key children q := by
  unfold markedTowerFiniteReturnedCellScalarSum markedTowerFiniteReturnedFULLKeyCellScalarSum
  split
  · rename_i fat
    let scalar := fun (shot : Bool) (degree : Nat) =>
      ((subtypeListing (predicateListing
          (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements
          (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).complete)
          (fun inherited => (∃ a,inherited a) ↔ shot=true)).elements.map (fun profile =>
        standaloneSelfcoreLift degree
          (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) profile.val).elements.length
          (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (fun a => ¬ profile.val a)).elements.length)).sum
    change scalar (levelActualReturnShot outer.val.val (ret.map frame.owner) q)
      (levelActualNonReturnDegree frame.vertices outer.val.val (ret.map frame.owner) q)=
      scalar (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2
        ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).1.val -
          bitValue ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2))
    rw [marked_tower_finite_returned_ENTIRE_FULL_key_cell_shot frame marks ret indexing key outer q fat,
      marked_tower_finite_returned_ENTIRE_FULL_key_cell_degree frame marks ret indexing key outer q fat]
  · rfl

variable (colors : LevelSlotColorSpec frame.root
  (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) (ret.map frame.owner))

include colors in
theorem marked_tower_finite_returned_ENTIRE_FULL_key_native_outer_count :
    finiteCardinality ⟨markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key⟩=
      markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key :=
  level_named_input_key_native_count frame.vertices colors indexing key

include colors in
theorem marked_tower_finite_returned_ENTIRE_FULL_key_native_profile_scalar_factorization :
    markedTowerFiniteReturnedFULLKeyScalarLiftSum fuel vertices frame marks ret indexing key=
      (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int) *
        markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key := by
  unfold markedTowerFiniteReturnedFULLKeyScalarLiftSum
  have same :
      ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.map (fun outer =>
        ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
          (frame.vertices.elements.map (markedTowerFiniteReturnedCellScalarSum fuel vertices frame marks ret outer.val children.val)).prod)).sum)).sum=
      ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.map (fun _ =>
        markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro outer _
    apply congrArg List.sum
    apply List.map_congr_left
    intro children _
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    exact marked_tower_finite_returned_ENTIRE_FULL_key_profile_scalar_independence fuel vertices frame marks ret indexing key outer children.val q
  rw [same]
  have constant : ∀ (items : List {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key}) (value : Int),
      (items.map (fun _ => value)).sum=(items.length : Int)*value := by
    intro items value
    induction items with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
      exact Int.add_comm _ _
  exact (constant (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements
    (markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key)).trans
      (congrArg (fun count : Nat => (count : Int)*
          markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key)
        ((cardinality_from_listing
          ⟨markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key⟩
          (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key)).symm.trans
          (marked_tower_finite_returned_ENTIRE_FULL_key_native_outer_count frame marks ret indexing key colors)))

include root colors in
theorem marked_tower_finite_returned_ENTIRE_recursive_FULL_key_native_profile_scalar_census :
    ((markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks ret indexing key).elements.length : Int)=
      (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int) *
        markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key :=
  (marked_tower_finite_returned_ENTIRE_recursive_FULL_key_profile_scalar_census fuel vertices frame marks ret header root indexing key).trans
    (marked_tower_finite_returned_ENTIRE_FULL_key_native_profile_scalar_factorization fuel vertices frame marks ret indexing key colors)


include root in
theorem marked_tower_finite_returned_ENTIRE_physical_inherited_profile_actual_graph
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
    (fresh : C) (returned : ret=some fresh) :
    let contents := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node
    ∀ q (a : SelfcoreTowerCell frame.owner q),
      (∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret contents.fst q,
        ret.map frame.owner=some r.val ∧ (contents.snd.snd q).val a r) ↔
        markedTowerPhysicalTreeRelation
          (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
            (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val)) a.val fresh := by
  dsimp only
  intro q a
  let outer := node.val.fst
  let sources := node.val.snd.1
  let children := node.val.snd.2
  let actual := markedTowerPhysicalNativeContentsFrame frame marks (ret.map frame.owner) outer
  have mapped : ret.map frame.owner=some (frame.owner fresh) := by rw [returned]; rfl
  have proper := outer.property.properReturn (frame.owner fresh) mapped
  have singleton : ∀ b,frame.owner b=frame.owner fresh → b=fresh := by
    intro b same
    apply Classical.byContradiction
    intro different
    exact proper.2 (Or.inr ⟨Ne.symm proper.1,⟨b,fresh,same,rfl,different⟩⟩)
  have graph := marked_tower_physical_ENTIRE_singleton_target_source_column actual sources
    (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children) fresh singleton a.val
  have coordinate :
      (∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,
        ret.map frame.owner=some r.val ∧ (sources ⟨(q,r.val),r.property⟩).val a) ↔
      (∃ arc : SelfcoreTowerArc outer.val,∃ ha : frame.owner a.val=arc.val.1,
        arc.val.2=frame.owner fresh ∧ (sources arc).val ⟨a.val,ha⟩) := by
    constructor
    · rintro ⟨r,same,hit⟩
      exact ⟨⟨(q,r.val),r.property⟩,a.property,Option.some.inj (same.symm.trans mapped),hit⟩
    · rintro ⟨⟨⟨s,t⟩,edge⟩,ha,target,hit⟩
      have same : s=q := ha.symm.trans a.property
      subst s
      exact ⟨⟨t,edge⟩,mapped.trans (congrArg some target.symm),hit⟩
  exact coordinate.trans graph.symm

include root in
theorem marked_tower_finite_returned_ENTIRE_inherited_profile_actual_graph
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
    (fresh : C) (returned : ret=some fresh) :
    let contents := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node
    ∀ q (fat : MarkedTowerPhysicalCellFat frame q)
      (a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks contents.snd.fst.val q fat),
      ((markedTowerFiniteReturnedFatCellProfileLabels fuel vertices frame marks ret contents.fst contents.snd.fst.val q fat).forward
        (contents.snd.snd q)).fst.val a ↔
        markedTowerPhysicalTreeRelation
          (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
            (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val)) a.val.val fresh := by
  dsimp only
  intro q fat a
  exact marked_tower_finite_returned_ENTIRE_physical_inherited_profile_actual_graph
    fuel vertices frame marks ret header root node fresh returned q a.val


include root in
theorem marked_tower_finite_returned_ENTIRE_profile_actual_graph_populations
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
    (fresh : C) (returned : ret=some fresh) :
    let contents := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node
    let graph := markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))
    ∀ q (fat : MarkedTowerPhysicalCellFat frame q),
      let profile := ((markedTowerFiniteReturnedFatCellProfileLabels fuel vertices frame marks ret contents.fst contents.snd.fst.val q fat).forward
        (contents.snd.snd q)).fst
      (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks contents.snd.fst.val q fat) profile.val).elements.length=
        selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements (fun a => graph a.val fresh) ∧
      (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks contents.snd.fst.val q fat) (fun a => ¬ profile.val a)).elements.length=
        selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements
          (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks contents.snd.fst.val q fat) (some a) none ∧ ¬ graph a.val fresh) := by
  dsimp only
  intro q fat
  let contents := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node
  let graph := markedTowerPhysicalTreeRelation
    (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))
  have same : markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret contents.fst contents.snd.fst.val q (contents.snd.snd q)=
      (fun a => graph a.val fresh) := by
    funext a
    exact propext (marked_tower_finite_returned_ENTIRE_physical_inherited_profile_actual_graph
      fuel vertices frame marks ret header root node fresh returned q a)
  have counted := marked_tower_finite_returned_ENTIRE_profile_physical_populations
    fuel vertices frame marks ret contents.fst contents.snd.fst.val q fat (contents.snd.snd q)
  dsimp only at counted
  rw [same] at counted
  exact counted

include root in
theorem marked_tower_finite_returned_ENTIRE_profile_scalar_actual_graph_populations
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
    (fresh : C) (returned : ret=some fresh) :
    let contents := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node
    let graph := markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))
    ∀ q (fat : MarkedTowerPhysicalCellFat frame q),
      let profile := ((markedTowerFiniteReturnedFatCellProfileLabels fuel vertices frame marks ret contents.fst contents.snd.fst.val q fat).forward
        (contents.snd.snd q)).fst
      markedTowerFiniteReturnedCellProfileScalar fuel vertices frame marks ret contents.fst contents.snd.fst.val q fat profile=
        standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices contents.fst.val (ret.map frame.owner) q)
          (selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements (fun a => graph a.val fresh))
          (selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements
            (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks contents.snd.fst.val q fat) (some a) none ∧ ¬ graph a.val fresh)) := by
  dsimp only
  intro q fat
  have counted := marked_tower_finite_returned_ENTIRE_profile_actual_graph_populations
    fuel vertices frame marks ret header root node fresh returned q fat
  unfold markedTowerFiniteReturnedCellProfileScalar
  rw [counted.1,counted.2]

end WholeReturnedProfileCensus
end FiniteReturnedSourceFibers


theorem marked_tower_finite_native_ENTIRE_independent_recursive_returned_profile_scalar_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :
    finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks ret⟩=
      ((markedTowerFiniteNativeShapeListing vertices header marks ret).elements.map (fun shape =>
        let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
        (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
          (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
            ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
              ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int) *
                markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key).toNat)).sum)).sum) /
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))).sum := by
  rw [marked_tower_finite_native_ENTIRE_independent_FULL_key_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  apply congrArg (fun numerator => numerator / Factorial
    (selectionSize (markedTowerFiniteEntryShapeFrame vertices shape.val).vertices.elements
      (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices shape.val))))
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [marked_tower_finite_native_ENTIRE_FULL_key_recursive_population_count
    (markedTowerFiniteEntryShapeFrame vertices shape.val) marks fuel vertices header ret shape.property.2 key]
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  have counted := marked_tower_finite_returned_ENTIRE_recursive_FULL_key_native_profile_scalar_census
    fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val) marks ret header shape.property.1 indexing key shape.property.2
  exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat counted)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

/-! Finite recursive recovery for actual returned original states. -/
theorem marked_ENTIRE_original_joint_core_finite_returned_native_coverage
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (ret : Option state.carrier)
    (returns : MarkedLevelNativeReturnSpec state (ret.map (markedLevelLabel state))) :
    ∃ finite : MarkedTowerFiniteIndependentNativePopulation (2*state.vertices.elements.length+1)
        state.vertices state.header state.marks ret,
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode _ state.vertices finite.val)=state.relation := by
  let original := markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core state loopless accepted
  have native := marked_tower_physical_ENTIRE_actual_native_return_levels state.vertices state.relation state.header state.marks
    state.strong state.headerValid original spec.2.2.2.1 spec.2.2.1 spec.2.1 spec.1 accepted.1
      (marked_ENTIRE_original_joint_core_NORMALIZED_all_local_conditions state loopless accepted).2 ret returns
  have depth := marked_tower_physical_native_ENTIRE_depth_actual_size_bound original state.vertices state.marks ret native
  have bound : 2*state.vertices.elements.length+bitValue (!ret.isSome)≤2*state.vertices.elements.length+1 := by
    cases ret <;> simp [bitValue]
  have depth' := marked_tower_physical_ENTIRE_depth_monotone original _ _ depth bound
  obtain ⟨finite,graph,body,faithful,pins⟩ := marked_tower_physical_ENTIRE_finite_recursive_representation
    (2*state.vertices.elements.length+1) state.vertices original state.header state.marks depth' spec.2.2.2.1 spec.2.2.1 spec.2.1
  let physical := markedTowerFinitePhysicalCodesDecode (2*state.vertices.elements.length+1) state.vertices finite
  have same : markedTowerPhysicalTreeRelation physical=state.relation := graph.trans spec.1
  have joint : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation physical) state.header state.marks := by
    rw [same]
    exact accepted
  have conditions := (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions state.vertices physical state.header state.marks body faithful pins).mp joint
  have actual := marked_tower_physical_ENTIRE_actual_native_return_levels state.vertices state.relation state.header state.marks
    state.strong state.headerValid physical body faithful pins same accepted.1 conditions.2 ret returns
  exact ⟨⟨finite,actual,body,faithful,pins,conditions.2⟩,same⟩

abbrev MarkedTowerFiniteCompatibleRecursiveNodes (fuel : Nat) (vertices : FiniteListing C)
    (header : C) (marks : C → Prop) (ret : Option C) :=
  Sigma (fun shape : MarkedTowerFiniteNativeShape vertices header marks ret =>
    {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val) marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val) header marks ret node})

noncomputable def markedTowerFiniteCompatibleRecursiveNodeDecode
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (node : MarkedTowerFiniteCompatibleRecursiveNodes fuel vertices header marks ret) :=
  markedTowerFiniteNativePhysicalContentsDecode fuel vertices (markedTowerFiniteEntryShapeFrame vertices node.fst.val) marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices node.fst.val) marks ret node.snd.val)

noncomputable def markedTowerFinitePopulationToCompatibleRecursiveNode
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (population : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks ret) :
    MarkedTowerFiniteCompatibleRecursiveNodes fuel vertices header marks ret :=
  let contents := markedTowerFiniteNativePopulationToNodeContents fuel vertices header marks ret population
  ⟨contents.fst,markedTowerFiniteAcceptedNativeContentsToRecursiveNode fuel vertices
    (markedTowerFiniteEntryShapeFrame vertices contents.fst.val) header marks ret contents.snd⟩

theorem marked_tower_finite_population_ENTIRE_compatible_recursive_node_decode
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (population : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks ret) :
    markedTowerFiniteCompatibleRecursiveNodeDecode fuel vertices header marks ret
      (markedTowerFinitePopulationToCompatibleRecursiveNode fuel vertices header marks ret population)=
        markedTowerFinitePhysicalCodesDecode (fuel+1) vertices population.val := by
  rcases population with ⟨⟨level,sources,children⟩,spec⟩
  rfl

theorem marked_ENTIRE_original_joint_core_finite_returned_recursive_node_coverage
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (ret : Option state.carrier)
    (returns : MarkedLevelNativeReturnSpec state (ret.map (markedLevelLabel state))) :
    ∃ node : MarkedTowerFiniteCompatibleRecursiveNodes (2*state.vertices.elements.length)
        state.vertices state.header state.marks ret,
      markedTowerPhysicalTreeRelation (markedTowerFiniteCompatibleRecursiveNodeDecode _ state.vertices state.header state.marks ret node)=state.relation := by
  obtain ⟨population,same⟩ := marked_ENTIRE_original_joint_core_finite_returned_native_coverage state loopless accepted ret returns
  exact ⟨markedTowerFinitePopulationToCompatibleRecursiveNode _ state.vertices state.header state.marks ret population,
    (congrArg markedTowerPhysicalTreeRelation (marked_tower_finite_population_ENTIRE_compatible_recursive_node_decode
      _ state.vertices state.header state.marks ret population)).trans same⟩

theorem original_tower_ENTIRE_node_return_loopless (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (node : OriginalTowerReturnNode state) :
    Loopless (node.returnState state).relation := by
  intro a
  cases a with
  | none => exact id
  | some a => exact loopless a.val

theorem marked_tower_original_ENTIRE_ALL_returned_nodes_finite_recursive_native_coverage
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (node : OriginalTowerReturnNode state) :
    let parent := node.returnState state
    ∃ recovered : MarkedTowerFiniteCompatibleRecursiveNodes (2*parent.vertices.elements.length)
        parent.vertices parent.header parent.marks (some none),
      markedTowerPhysicalTreeRelation (markedTowerFiniteCompatibleRecursiveNodeDecode _ parent.vertices parent.header parent.marks (some none) recovered)=parent.relation := by
  let localLoopless := original_tower_ENTIRE_node_return_loopless state loopless node
  exact marked_ENTIRE_original_joint_core_finite_returned_recursive_node_coverage (node.returnState state) localLoopless
    ⟨original_tower_ENTIRE_node_ALL_marks_valid state accepted.1 node,
      marked_tower_original_node_ENTIRE_derived_return_core state node localLoopless accepted.2⟩
    (some none) (marked_tower_original_node_ENTIRE_actual_native_return_spec state node)


/-! Every counted returned-node cell recovers the entire original ancestor signature. -/
section FiniteOriginalAncestorProfiles
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)

noncomputable def markedTowerFiniteAncestorNodeChildSlot : frame.quotient :=
  frame.owner (some ⟨ancestor.representative d,(ancestor.proper d (by omega)).1⟩)

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_child_cell :
    ∀ v,towerAncestorReturnChild state d ancestor v ↔
      frame.owner v=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame := by
  have accepted := marked_tower_finite_native_ENTIRE_recursive_node_accepted fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val node.property
  let actual := markedTowerPhysicalNativeContentsFrame frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks ((some none).map frame.owner) node.val.fst
  exact marked_tower_ancestor_ENTIRE_derived_physical_cell state d ancestor positive actual node.val.snd.1
    (markedTowerFiniteNativeRecursiveNodeChildren fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val)
    accepted.2.1 accepted.2.2.2.1 graph

noncomputable def markedTowerFiniteAncestorNodeCellLabels :
    LabelIso {a // ancestor.region (d+1) a}
      (SelfcoreTowerCell frame.owner (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) where
  forward a := ⟨some (towerAncestorParentSource state d ancestor a),
    (marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph _).mp a.property⟩
  backward a := match value : a.val with
    | none => False.elim ((marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph none).mpr (value ▸ a.property))
    | some b => ⟨b.val,(marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph (some b)).mpr (value ▸ a.property)⟩
  left_inverse a := Subtype.ext rfl
  right_inverse a := by
    apply Subtype.ext
    cases a with
    | mk v member =>
      cases v with
      | none => exact False.elim ((marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph none).mpr member)
      | some b => rfl

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_cell_selection_count
    (P : {a // ancestor.region (d+1) a} → Prop)
    (R : SelfcoreTowerCell frame.owner (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) → Prop)
    (same : ∀ a,R ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a) ↔ P a) :
    selectionSize (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices (fun a => frame.owner a=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)).elements R=
      selectionSize (towerAncestorPhysicalChildren state d ancestor).elements P := by
  let labels := markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph
  have counted := retained_selection_size_relabel (towerAncestorPhysicalChildren state d ancestor)
    (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices (fun a => frame.owner a=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) labels P
  apply Eq.trans ?_ counted.symm
  apply congrArg (selectionSize (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices (fun a => frame.owner a=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)).elements)
  funext a
  apply propext
  have law := same (labels.backward a)
  rw [labels.right_inverse] at law
  exact law

noncomputable def markedTowerFiniteAncestorNodeLiftContents :=
  (markedTowerFiniteReturnedLiftContentsLabels fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header node.property.1).forward node

noncomputable def markedTowerFiniteAncestorNodeInheritedProfile :=
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  markedTowerFiniteReturnedInheritedPhysicalProfile fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
    (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)
    (contents.snd.snd (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_inherited_profile_actual_minimum
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node
      ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a) ↔
        ∃ i,towerPhysicalMinimumExit state ancestor a.val=some i ∧ i.val<d := by
  have actual := marked_tower_finite_returned_ENTIRE_physical_inherited_profile_actual_graph
    fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header node.property.1 node none rfl
    (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)
    ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a)
  change _ ↔ markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val)) (some (towerAncestorParentSource state d ancestor a)) none at actual
  have edge := Iff.of_eq (congrFun (congrFun graph (some (towerAncestorParentSource state d ancestor a))) none)
  exact (actual.trans edge).trans (tower_ancestor_return_free state d ancestor (markedTowerOriginalAncestorNode state d ancestor positive).entry
    (towerAncestorParentSource state d ancestor a)).symm

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_inherited_profile_histogram_prefix :
    selectionSize (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices (fun a => frame.owner a=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)).elements
      (markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node)=
        ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum := by
  exact (marked_tower_finite_ancestor_ENTIRE_cell_selection_count state d ancestor positive fuel frame node graph _ _
    (marked_tower_finite_ancestor_ENTIRE_inherited_profile_actual_minimum state d ancestor positive fuel frame node graph)).trans
      (tower_ancestor_histogram_prefix state d ancestor).symm

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_child_shooter_actual_minimum
    (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativeRecursiveNodeChildren fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat)
      (some ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a)) none ↔
        ∃ i,towerPhysicalMinimumExit state ancestor a.val=some i := by
  rw [node.property.2.2.1 _ fat]
  change (∃ target,¬(frame.owner target=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) ∧
    markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val)) (some (towerAncestorParentSource state d ancestor a)) target) ↔ _
  rw [graph]
  have cells := marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph
  have outside : (∃ target,¬(frame.owner target=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) ∧
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation (some (towerAncestorParentSource state d ancestor a)) target) ↔
      ∃ target,¬towerAncestorReturnChild state d ancestor target ∧ (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation (some (towerAncestorParentSource state d ancestor a)) target := by
    simp only [cells]
    rfl
  exact outside.trans ((tower_ancestor_return_exterior state d ancestor (markedTowerOriginalAncestorNode state d ancestor positive).entry
    (towerAncestorParentSource state d ancestor a)).trans
      ((tower_physical_minimum_prefix state ancestor a.val (d+1) (by omega)).symm.trans
        ⟨fun ⟨i,found,_⟩ => ⟨i,found⟩,fun ⟨i,found⟩ => ⟨i,found,i.isLt⟩⟩))

noncomputable def markedTowerFiniteAncestorNodeMinimum
    (a : SelfcoreTowerCell frame.owner (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) : Option (Fin (d+1)) :=
  towerPhysicalMinimumExit state ancestor ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).backward a).val

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_minimum_forward
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph
      ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a)=
        towerPhysicalMinimumExit state ancestor a.val := by
  unfold markedTowerFiniteAncestorNodeMinimum
  rw [LabelIso.left_inverse]

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_inherited_profile_ALL_individual_strata
    (i : Fin d) :
    selectionSize (subtypeListing
      (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices (fun a => frame.owner a=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
      (markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node)).elements
      (fun a => markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a.val=some i.castSucc)=
        towerAncestorHistogram state d ancestor i.castSucc := by
  have contained : ∀ a,markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a=some i.castSucc →
      markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node a := by
    intro a found
    let labels := markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph
    have law := marked_tower_finite_ancestor_ENTIRE_inherited_profile_actual_minimum state d ancestor positive fuel frame node graph (labels.backward a)
    rw [labels.right_inverse] at law
    exact law.mpr ⟨i.castSucc,found,i.isLt⟩
  exact (contained_selection_size
    (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices (fun a => frame.owner a=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) contained).trans
      (marked_tower_finite_ancestor_ENTIRE_cell_selection_count state d ancestor positive fuel frame node graph _ _
        (fun a => by rw [marked_tower_finite_ancestor_ENTIRE_minimum_forward]))


variable (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))

noncomputable def markedTowerFiniteAncestorNodeShooterPredicate
    (a : SelfcoreTowerCell frame.owner (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) : Prop :=
  markedTowerPhysicalTreeRelation
    (markedTowerFiniteNativeRecursiveNodeChildren fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) (some a) none

noncomputable def markedTowerFiniteAncestorNodeMandatoryProfile
    (a : SelfcoreTowerCell frame.owner (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) : Prop :=
  markedTowerFiniteAncestorNodeShooterPredicate state d ancestor positive fuel frame node fat a ∧
    ¬markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node a

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_mandatory_profile_actual_last_minimum
    (a : {v // ancestor.region (d+1) v}) :
    markedTowerFiniteAncestorNodeMandatoryProfile state d ancestor positive fuel frame node fat
      ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a) ↔
        towerPhysicalMinimumExit state ancestor a.val=some ⟨d,by omega⟩ := by
  have shot := marked_tower_finite_ancestor_ENTIRE_child_shooter_actual_minimum state d ancestor positive fuel frame node graph fat a
  have inherited := marked_tower_finite_ancestor_ENTIRE_inherited_profile_actual_minimum state d ancestor positive fuel frame node graph a
  apply (and_congr shot (not_congr inherited)).trans
  constructor
  · rintro ⟨⟨i,found⟩,noEarlier⟩
    have lower : d≤i.val := by
      apply Nat.le_of_not_gt
      intro before
      exact noEarlier ⟨i,found,before⟩
    have same : i=(⟨d,by omega⟩ : Fin (d+1)) := Fin.ext (show i.val=d from by have bounded := i.isLt; omega)
    exact found.trans (congrArg some same)
  · intro found
    refine ⟨⟨⟨d,by omega⟩,found⟩,?_⟩
    rintro ⟨i,other,before⟩
    have same := congrArg Fin.val (Option.some.inj (found.symm.trans other))
    change d=i.val at same
    omega

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_mandatory_profile_last_count :
    selectionSize (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices (fun a => frame.owner a=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)).elements
      (markedTowerFiniteAncestorNodeMandatoryProfile state d ancestor positive fuel frame node fat)=
        towerAncestorHistogram state d ancestor ⟨d,by omega⟩ := by
  exact marked_tower_finite_ancestor_ENTIRE_cell_selection_count state d ancestor positive fuel frame node graph _ _
    (marked_tower_finite_ancestor_ENTIRE_mandatory_profile_actual_last_minimum state d ancestor positive fuel frame node graph fat)

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_child_shooters_ALL_original_strata
    (i : Fin (d+1)) :
    selectionSize (markedTowerFiniteRootCellShootersListing fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat).elements
      (fun a => markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a.val=some i)=
        towerAncestorHistogram state d ancestor i := by
  have contained : ∀ a,markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a=some i →
      markedTowerFiniteAncestorNodeShooterPredicate state d ancestor positive fuel frame node fat a := by
    intro a found
    let labels := markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph
    have law := marked_tower_finite_ancestor_ENTIRE_child_shooter_actual_minimum state d ancestor positive fuel frame node graph fat (labels.backward a)
    rw [labels.right_inverse] at law
    exact law.mpr ⟨i,found⟩
  exact (contained_selection_size
    (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices (fun a => frame.owner a=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)) contained).trans
      (marked_tower_finite_ancestor_ENTIRE_cell_selection_count state d ancestor positive fuel frame node graph _ _
        (fun a => by rw [marked_tower_finite_ancestor_ENTIRE_minimum_forward]))

noncomputable def markedTowerFiniteAncestorNodeCountedProfile :=
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  ((markedTowerFiniteReturnedFatCellProfileLabels fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
    (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat).forward
      (contents.snd.snd (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))).fst

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_counted_profile_histogram_populations :
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let shooters := markedTowerFiniteRootCellShootersListing fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks contents.snd.fst.val
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat
    let profile := markedTowerFiniteAncestorNodeCountedProfile state d ancestor positive fuel frame node fat
    (subtypeListing shooters profile.val).elements.length=
      ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum ∧
    (subtypeListing shooters (fun a => ¬profile.val a)).elements.length=
      towerAncestorHistogram state d ancestor ⟨d,by omega⟩ := by
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  have counted := marked_tower_finite_returned_ENTIRE_profile_physical_populations
    fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
    (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat
    (contents.snd.snd (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
  exact ⟨counted.1.trans (marked_tower_finite_ancestor_ENTIRE_inherited_profile_histogram_prefix state d ancestor positive fuel frame node graph),
    counted.2.trans (marked_tower_finite_ancestor_ENTIRE_mandatory_profile_last_count state d ancestor positive fuel frame node graph fat)⟩

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_counted_profile_actual_histogram_scalar_lift :
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    markedTowerFiniteReturnedCellProfileScalar fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat
      (markedTowerFiniteAncestorNodeCountedProfile state d ancestor positive fuel frame node fat)=
        standaloneSelfcoreLift
          (levelActualNonReturnDegree frame.vertices contents.fst.val ((some none).map frame.owner)
            (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
          ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum
          (towerAncestorHistogram state d ancestor ⟨d,by omega⟩) := by
  dsimp only
  have counted := marked_tower_finite_ancestor_ENTIRE_counted_profile_histogram_populations state d ancestor positive fuel frame node graph fat
  unfold markedTowerFiniteReturnedCellProfileScalar
  rw [counted.1,counted.2]
  rfl

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_counted_profile_actual_histogram_return_bit :
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    levelActualReturnShot contents.fst.val ((some none).map frame.owner)
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)=true ↔
        0<((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum := by
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  let profile := markedTowerFiniteAncestorNodeCountedProfile state d ancestor positive fuel frame node fat
  have counted := marked_tower_finite_ancestor_ENTIRE_counted_profile_histogram_populations state d ancestor positive fuel frame node graph fat
  have present := profile.property
  have existsIff : (∃ a,profile.val a) ↔
      0<(subtypeListing (markedTowerFiniteRootCellShootersListing fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks contents.snd.fst.val
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) profile.val).elements.length := by
    constructor
    · rintro ⟨a,hit⟩
      exact finite_listing_positive _ ⟨a,hit⟩
    · intro lengthPositive
      have nonempty := List.length_pos_iff.mp lengthPositive
      cases found : (subtypeListing (markedTowerFiniteRootCellShootersListing fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks contents.snd.fst.val
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) profile.val).elements with
      | nil => exact False.elim (nonempty found)
      | cons a rest => exact ⟨a.val,a.property⟩
  exact present.symm.trans (existsIff.trans (Iff.of_eq (congrArg (fun n => 0<n) counted.1)))


theorem marked_tower_finite_ancestor_ENTIRE_lift_contents_outer :
    (markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node).fst=node.val.fst := by
  rfl

include fat in
theorem marked_tower_finite_ancestor_ENTIRE_actual_FULL_child_key_degree
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (selected : levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key) :
    levelActualNonReturnDegree frame.vertices
      (markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node).fst.val ((some none).map frame.owner)
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)=
      (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward
        ⟨markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame,fat⟩)).1.val-
      bitValue (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward
        ⟨markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame,fat⟩)).2 := by
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  have selectedContents : levelActualNamedChildInputKey frame.vertices indexing contents.fst=key :=
    (congrArg (levelActualNamedChildInputKey frame.vertices indexing)
      (marked_tower_finite_ancestor_ENTIRE_lift_contents_outer state d ancestor positive fuel frame node)).trans selected
  exact marked_tower_finite_returned_ENTIRE_FULL_key_cell_degree frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) indexing key
    ⟨contents.fst,selectedContents⟩ (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat

include fat in
theorem marked_tower_finite_ancestor_ENTIRE_actual_FULL_child_key_shot
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (selected : levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key) :
    levelActualReturnShot
      (markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node).fst.val ((some none).map frame.owner)
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)=
      (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward
        ⟨markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame,fat⟩)).2 := by
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  have selectedContents : levelActualNamedChildInputKey frame.vertices indexing contents.fst=key :=
    (congrArg (levelActualNamedChildInputKey frame.vertices indexing)
      (marked_tower_finite_ancestor_ENTIRE_lift_contents_outer state d ancestor positive fuel frame node)).trans selected
  exact marked_tower_finite_returned_ENTIRE_FULL_key_cell_shot frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) indexing key
    ⟨contents.fst,selectedContents⟩ (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_actual_FULL_child_key_histogram_lift
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (selected : levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key) :
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let i := (markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward
      ⟨markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame,fat⟩
    markedTowerFiniteReturnedCellProfileScalar fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat
      (markedTowerFiniteAncestorNodeCountedProfile state d ancestor positive fuel frame node fat)=
        standaloneSelfcoreLift ((key.1 i).1.val-bitValue (key.1 i).2)
          ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum
          (towerAncestorHistogram state d ancestor ⟨d,by omega⟩) ∧
    ((key.1 i).2=true ↔ 0<((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum) := by
  dsimp only
  have degree := marked_tower_finite_ancestor_ENTIRE_actual_FULL_child_key_degree state d ancestor positive fuel frame node fat indexing key selected
  have shot := marked_tower_finite_ancestor_ENTIRE_actual_FULL_child_key_shot state d ancestor positive fuel frame node fat indexing key selected
  constructor
  · have scalar := marked_tower_finite_ancestor_ENTIRE_counted_profile_actual_histogram_scalar_lift state d ancestor positive fuel frame node graph fat
    dsimp only at scalar
    rw [degree] at scalar
    exact scalar
  · have present := marked_tower_finite_ancestor_ENTIRE_counted_profile_actual_histogram_return_bit state d ancestor positive fuel frame node graph fat
    dsimp only at present
    rw [shot] at present
    exact present

end FiniteOriginalAncestorProfiles

/-! This recovery is derived from the original graph domain, at every actual node. -/
noncomputable def markedTowerOriginalAncestorFiniteRecursiveRecovery
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :=
  Classical.choose (marked_tower_original_ENTIRE_ALL_returned_nodes_finite_recursive_native_coverage
    state loopless accepted (markedTowerOriginalAncestorNode state d ancestor positive))

theorem marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    markedTowerPhysicalTreeRelation (markedTowerFiniteCompatibleRecursiveNodeDecode _ parent.vertices parent.header parent.marks (some none)
      (markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive))=parent.relation :=
  Classical.choose_spec (marked_tower_original_ENTIRE_ALL_returned_nodes_finite_recursive_native_coverage
    state loopless accepted (markedTowerOriginalAncestorNode state d ancestor positive))

theorem marked_tower_original_ancestor_ENTIRE_finite_recursive_actual_FULL_histogram_interface
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    selectionSize (subtypeListing parent.vertices (fun a => frame.owner a=q)).elements
      (markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node)=
        ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum ∧
    (∀ i : Fin d,selectionSize (subtypeListing (subtypeListing parent.vertices (fun a => frame.owner a=q))
        (markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node)).elements
        (fun a => markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node same a.val=some i.castSucc)=
          towerAncestorHistogram state d ancestor i.castSucc) ∧
    (∀ fat : MarkedTowerPhysicalCellFat frame q,
      (selectionSize (subtypeListing parent.vertices (fun a => frame.owner a=q)).elements
        (markedTowerFiniteAncestorNodeMandatoryProfile state d ancestor positive fuel frame node fat)=
          towerAncestorHistogram state d ancestor ⟨d,by omega⟩) ∧
      (∀ i : Fin (d+1),selectionSize (markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks node.val.snd.2 q fat).elements
        (fun a => markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node same a.val=some i)=
          towerAncestorHistogram state d ancestor i) ∧
      (∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
        let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
        let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
        let i := (markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩
        markedTowerFiniteReturnedCellProfileScalar fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val q fat
          (markedTowerFiniteAncestorNodeCountedProfile state d ancestor positive fuel frame node fat)=
            standaloneSelfcoreLift ((key.1 i).1.val-bitValue (key.1 i).2)
              ((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum
              (towerAncestorHistogram state d ancestor ⟨d,by omega⟩) ∧
        ((key.1 i).2=true ↔ 0<((finListing d).elements.map (fun i => towerAncestorHistogram state d ancestor i.castSucc)).sum))) := by
  dsimp only
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
  let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
  let node := recovered.snd
  let fuel := 2*parent.vertices.elements.length
  have same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
  refine ⟨marked_tower_finite_ancestor_ENTIRE_inherited_profile_histogram_prefix state d ancestor positive fuel frame node same,
    marked_tower_finite_ancestor_ENTIRE_inherited_profile_ALL_individual_strata state d ancestor positive fuel frame node same,?_⟩
  intro fat
  exact ⟨marked_tower_finite_ancestor_ENTIRE_mandatory_profile_last_count state d ancestor positive fuel frame node same fat,
    marked_tower_finite_ancestor_ENTIRE_child_shooters_ALL_original_strata state d ancestor positive fuel frame node same fat,
    fun indexing => marked_tower_finite_ancestor_ENTIRE_actual_FULL_child_key_histogram_lift state d ancestor positive fuel frame node same fat
      indexing (levelActualNamedChildInputKey frame.vertices indexing node.val.fst) rfl⟩

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-! Actual same-tree child transport, retaining physical header/marks/signatures. -/
noncomputable def markedTowerOriginalAncestorEndpointNode
    (state : MarkedStrongState.{u}) (d : Nat)
    (ancestor : TowerPhysicalAncestorFrame state (d+1)) : OriginalTowerReturnNode state := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have path := tower_ancestor_frame_node state ancestor (d+1) (by omega)
  refine ⟨ancestor.region (d+1),⟨ancestor.header (d+1),descent_header_in hierarchy path⟩,path,?_⟩
  intro member
  have first := tower_ancestor_frame_nested state ancestor 1 (d+1) (by omega) (by omega) state.header member
  rw [ancestor.nextRegion 0 (by omega)] at first
  exact first.2.1 ancestor.initialHeader.symm

theorem marked_tower_original_ancestor_endpoint_ENTIRE_joint_core
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) :
    ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state).AllMarksValid ∧
      CoreSelfcoreShape ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state) :=
  ⟨original_tower_ENTIRE_node_ALL_marks_valid state accepted.1 _,
    marked_tower_original_node_ENTIRE_derived_return_core state _
      (original_tower_ENTIRE_node_return_loopless state loopless _) accepted.2⟩

noncomputable def markedTowerOriginalAncestorEndpointNormalizedTree
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) :=
  markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree
    ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state)
    (original_tower_ENTIRE_node_return_loopless state loopless _)
    (marked_tower_original_ancestor_endpoint_ENTIRE_joint_core state loopless accepted d ancestor)

section FiniteOriginalAncestorProfiles
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_physical_entry :
    frame.entry (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)=
      some ⟨ancestor.header (d+1),tower_ancestor_frame_nested state ancestor d (d+1)
        (by omega) (by omega) _ (markedTowerOriginalAncestorEndpointNode state d ancestor).entry.property⟩ := by
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
  have accepted := marked_tower_finite_native_ENTIRE_recursive_node_accepted fuel parent.vertices frame parent.header parent.marks (some none) node.val node.property
  let actual := markedTowerPhysicalNativeContentsFrame frame parent.marks ((some none).map frame.owner) node.val.fst
  let children := markedTowerFiniteNativeRecursiveNodeChildren fuel parent.vertices frame parent.marks (some none) node.val
  let data := markedTowerPhysicalTreeInflationData parent.vertices actual node.val.snd.1 children accepted.2.1
  have same := (marked_tower_physical_tree_ENTIRE_independent_inflation parent.vertices actual node.val.snd.1 children accepted.2.1).trans graph
  have cell := marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph
  have rootOut : ¬towerAncestorReturnChild state d ancestor parent.header := by
    change ¬ancestor.region (d+1) (ancestor.header d)
    rw [ancestor.nextRegion d (by omega)]
    exact fun member => member.2.1 rfl
  have member : towerAncestorReturnChild state d ancestor (frame.entry q) := (cell _).mpr (frame.entryIn q)
  have first : ∀ a b,¬towerAncestorReturnChild state d ancestor a → towerAncestorReturnChild state d ancestor b → parent.relation a b → b=frame.entry q := by
    intro a b outside inside edge
    have different : actual.owner a≠actual.owner b := fun eq => outside ((cell a).mpr (eq.trans ((cell b).mp inside)))
    have hit := (Iff.of_eq (congrFun (congrFun same a) b)).mpr edge
    exact (single_entry_inflation_common_entry data a b different hit).trans (congrArg frame.entry ((cell b).mp inside))
  have ambient := entry_from_child (ancestor.nextHierarchy d (by omega))
  have second : ∀ a b,¬towerAncestorReturnChild state d ancestor a → towerAncestorReturnChild state d ancestor b → parent.relation a b →
      b=some ⟨ancestor.header (d+1),tower_ancestor_frame_nested state ancestor d (d+1)
        (by omega) (by omega) _ (markedTowerOriginalAncestorEndpointNode state d ancestor).entry.property⟩ := by
    intro a b outside inside edge
    cases b with
    | none => exact False.elim inside
    | some b =>
      cases a with
      | none =>
        have found : b=(markedTowerOriginalAncestorNode state d ancestor positive).entry := edge
        change ancestor.region (d+1) b.val at inside
        rw [ancestor.nextRegion d (by omega)] at inside
        exact False.elim (inside.2.1 (congrArg Subtype.val found))
      | some a =>
        apply congrArg some
        apply Subtype.ext
        apply ambient a.val b.val
        · rw [←ancestor.nextRegion d (by omega)]
          exact outside
        · rw [←ancestor.nextRegion d (by omega)]
          exact inside
        · exact edge
  exact common_entry_unique rootOut member (parent.strong parent.header _) first second

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_header_coordinate :
    (markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward
      (markedTowerOriginalAncestorEndpointNode state d ancestor).entry=
        ⟨frame.entry (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame),frame.entryIn _⟩ := by
  apply Subtype.ext
  exact (marked_tower_finite_ancestor_ENTIRE_chosen_child_physical_entry state d ancestor positive fuel frame node graph).symm

variable (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))

noncomputable def markedTowerFiniteAncestorChosenChildLabels :
    LabelIso ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state).carrier
      (Option (SelfcoreTowerCell frame.owner (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))) :=
  protectedOptionLabels (markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph)

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_ALL_edges
    (a b : ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state).carrier) :
    ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state).relation a b ↔
      markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativeRecursiveNodeChildren fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val
          (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat)
        ((markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph).forward a)
        ((markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph).forward b) := by
  let labels := markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph
  rw [node.property.2.2.1 _ fat]
  cases a with
  | none =>
    cases b with
    | none => exact Iff.rfl
    | some b =>
      change b=(markedTowerOriginalAncestorEndpointNode state d ancestor).entry ↔
        labels.forward b=⟨frame.entry (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame),frame.entryIn _⟩
      rw [←marked_tower_finite_ancestor_ENTIRE_chosen_child_header_coordinate state d ancestor positive fuel frame node graph]
      exact ⟨congrArg labels.forward,fun same => label_iso_injective labels same⟩
  | some a =>
    cases b with
    | some b =>
      change state.relation a.val b.val ↔ _
      exact (Iff.of_eq (congrFun (congrFun graph (some (towerAncestorParentSource state d ancestor a)))
        (some (towerAncestorParentSource state d ancestor b)))).symm
    | none =>
      change (∃ target,¬ancestor.region (d+1) target ∧ state.relation a.val target) ↔
        ∃ target,¬(frame.owner target=markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) ∧
          markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel
            (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
            (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none)
            (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel
              (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
              (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))
            (some (towerAncestorParentSource state d ancestor a)) target
      have cell := marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph
      have law := (tower_ancestor_return_exterior state d ancestor
        (markedTowerOriginalAncestorNode state d ancestor positive).entry (towerAncestorParentSource state d ancestor a)).symm
      change (∃ target,¬ancestor.region (d+1) target ∧ state.relation a.val target) ↔
        (∃ target,¬towerAncestorReturnChild state d ancestor target ∧
          (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation
            (some (towerAncestorParentSource state d ancestor a)) target) at law
      refine law.trans ⟨?_,?_⟩
      · rintro ⟨target,outside,edge⟩
        exact ⟨target,fun member => outside ((cell target).mpr member),
          (Iff.of_eq (congrFun (congrFun graph (some (towerAncestorParentSource state d ancestor a))) target)).mpr edge⟩
      · rintro ⟨target,outside,edge⟩
        exact ⟨target,fun member => outside ((cell target).mp member),
          (Iff.of_eq (congrFun (congrFun graph (some (towerAncestorParentSource state d ancestor a))) target)).mp edge⟩

noncomputable def markedTowerFiniteAncestorChosenChildGraphIso :
    GraphIso ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state).relation
      (markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativeRecursiveNodeChildren fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
          (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val
          (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat)) where
  forward := (markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph).forward
  backward := (markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph).backward
  left_inverse := (markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph).left_inverse
  right_inverse := (markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph).right_inverse
  edge_iff := marked_tower_finite_ancestor_ENTIRE_chosen_child_ALL_edges state d ancestor positive fuel frame node graph fat

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_header :
    (markedTowerFiniteAncestorChosenChildGraphIso state d ancestor positive fuel frame node graph fat).forward
      ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state).header=
        some ⟨frame.entry (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame),frame.entryIn _⟩ := by
  exact congrArg some (marked_tower_finite_ancestor_ENTIRE_chosen_child_header_coordinate state d ancestor positive fuel frame node graph)

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_fresh :
    (markedTowerFiniteAncestorChosenChildGraphIso state d ancestor positive fuel frame node graph fat).forward none=none := rfl

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_ALL_marks
    (a : ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state).carrier) :
    ((markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state).marks a ↔
      markedTowerFiniteNativeChildMarks frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame)
        ((markedTowerFiniteAncestorChosenChildGraphIso state d ancestor positive fuel frame node graph fat).forward a) := by
  cases a with
  | none => exact Iff.rfl
  | some a =>
    let labels := markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph
    have oldProper : towerAncestorParentSource state d ancestor a≠(markedTowerOriginalAncestorNode state d ancestor positive).entry := by
      intro same
      have member := a.property
      change ancestor.region (d+1) a.val at member
      rw [ancestor.nextRegion d (by omega)] at member
      exact member.2.1 (congrArg Subtype.val same)
    change (state.marks a.val ∧ a≠(markedTowerOriginalAncestorEndpointNode state d ancestor).entry) ↔
      ((state.marks a.val ∧ towerAncestorParentSource state d ancestor a≠(markedTowerOriginalAncestorNode state d ancestor positive).entry) ∧
        labels.forward a≠⟨frame.entry (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame),frame.entryIn _⟩)
    rw [←marked_tower_finite_ancestor_ENTIRE_chosen_child_header_coordinate state d ancestor positive fuel frame node graph]
    constructor
    · rintro ⟨mark,different⟩
      exact ⟨⟨mark,oldProper⟩,fun same => different (label_iso_injective labels same)⟩
    · rintro ⟨⟨mark,_⟩,different⟩
      exact ⟨mark,fun same => different (congrArg labels.forward same)⟩

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_ALL_original_vertices
    (a : {v // ancestor.region (d+1) v}) :
    (markedTowerFiniteAncestorChosenChildGraphIso state d ancestor positive fuel frame node graph fat).forward (some a)=
      some ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a) ∧
    (markedTowerFiniteAncestorChosenChildGraphIso state d ancestor positive fuel frame node graph fat).backward
      (some ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a))=some a := by
  exact ⟨rfl,congrArg some ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).left_inverse a)⟩

noncomputable def markedTowerFiniteAncestorChosenChildExitSignature : Fin (d+1) → Nat :=
  fun i => selectionSize
    (markedTowerFiniteRootCellShootersListing fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat).elements
    (fun a => markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a.val=some i)

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_FULL_exit_signature :
    markedTowerFiniteAncestorChosenChildExitSignature state d ancestor positive fuel frame node graph fat=
      towerAncestorHistogram state d ancestor := by
  funext i
  exact marked_tower_finite_ancestor_ENTIRE_child_shooters_ALL_original_strata state d ancestor positive fuel frame node graph fat i

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_ALL_signature_coordinates
    (a : {v // ancestor.region (d+1) v}) (i : Fin (d+1)) :
    markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph
      ((markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph).forward a)=some i ↔
        towerPhysicalMinimumExit state ancestor a.val=some i := by
  rw [marked_tower_finite_ancestor_ENTIRE_minimum_forward state d ancestor positive fuel frame node graph a]

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_FULL_key_signature_scalar
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
    let i := (markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward
      ⟨markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame,fat⟩
    let signature := markedTowerFiniteAncestorChosenChildExitSignature state d ancestor positive fuel frame node graph fat
    markedTowerFiniteReturnedCellProfileScalar fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) contents.fst contents.snd.fst.val
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat
      (markedTowerFiniteAncestorNodeCountedProfile state d ancestor positive fuel frame node fat)=
        standaloneSelfcoreLift ((key.1 i).1.val-bitValue (key.1 i).2)
          ((finListing d).elements.map (fun j => signature j.castSucc)).sum (signature ⟨d,by omega⟩) ∧
    ((key.1 i).2=true ↔ 0<((finListing d).elements.map (fun j => signature j.castSucc)).sum) := by
  dsimp only
  rw [marked_tower_finite_ancestor_ENTIRE_chosen_child_FULL_exit_signature state d ancestor positive fuel frame node graph fat]
  exact marked_tower_finite_ancestor_ENTIRE_actual_FULL_child_key_histogram_lift state d ancestor positive fuel frame node graph fat
    indexing (levelActualNamedChildInputKey frame.vertices indexing node.val.fst) rfl

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_recursive_forward_coordinates
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    MarkedTowerPhysicalTreeCodeCoordinates
      (markedTowerOriginalAncestorEndpointNormalizedTree state loopless accepted d ancestor)
      (markedTowerFiniteNativeRecursiveNodeChildren fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat)
      (markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph) := by
  let endpoint := markedTowerOriginalAncestorEndpointNode state d ancestor
  let returned := endpoint.returnState state
  let joint := marked_tower_original_ancestor_endpoint_ENTIRE_joint_core state loopless accepted d ancestor
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core returned
    (original_tower_ENTIRE_node_return_loopless state loopless endpoint) joint
  let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
  let chosen := node.val.snd.2 ⟨q,fat⟩
  apply marked_tower_physical_ENTIRE_recursive_code_unique returned.vertices
    (optionListing (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices
      (fun a => frame.owner a=q))) _ _ _ returned.header (some ⟨frame.entry q,frame.entryIn q⟩)
    returned.marks (markedTowerFiniteNativeChildMarks frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks q)
    spec.2.2.2.1 chosen.property.2.1 spec.2.2.1 chosen.property.2.2.1 spec.2.1 chosen.property.2.2.2.1
    (marked_tower_finite_ancestor_ENTIRE_chosen_child_header state d ancestor positive fuel frame node graph fat)
  intro a b
  exact (Iff.of_eq (congrFun (congrFun spec.1 a) b)).trans
    (marked_tower_finite_ancestor_ENTIRE_chosen_child_ALL_edges state d ancestor positive fuel frame node graph fat a b)

include graph fat in
theorem marked_tower_finite_ancestor_ENTIRE_chosen_child_recursive_backward_coordinates
    (loopless : Loopless state.relation) (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) :
    MarkedTowerPhysicalTreeCodeCoordinates
      (markedTowerFiniteNativeRecursiveNodeChildren fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat)
      (markedTowerOriginalAncestorEndpointNormalizedTree state loopless accepted d ancestor)
      (markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph).symm := by
  let endpoint := markedTowerOriginalAncestorEndpointNode state d ancestor
  let returned := endpoint.returnState state
  let joint := marked_tower_original_ancestor_endpoint_ENTIRE_joint_core state loopless accepted d ancestor
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core returned
    (original_tower_ENTIRE_node_return_loopless state loopless endpoint) joint
  let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
  let chosen := node.val.snd.2 ⟨q,fat⟩
  let labels := markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node graph
  have head := marked_tower_finite_ancestor_ENTIRE_chosen_child_header state d ancestor positive fuel frame node graph fat
  have backHead : labels.backward (some ⟨frame.entry q,frame.entryIn q⟩)=returned.header := by
    change labels.forward returned.header=some ⟨frame.entry q,frame.entryIn q⟩ at head
    exact (congrArg labels.backward head).symm.trans (labels.left_inverse _)
  apply marked_tower_physical_ENTIRE_recursive_code_unique
    (optionListing (subtypeListing (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices
      (fun a => frame.owner a=q))) returned.vertices _ _ labels.symm
    (some ⟨frame.entry q,frame.entryIn q⟩) returned.header
    (markedTowerFiniteNativeChildMarks frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks q) returned.marks
    chosen.property.2.1 spec.2.2.2.1 chosen.property.2.2.1 spec.2.2.1 chosen.property.2.2.2.1 spec.2.1 backHead
  intro a b
  have edges := marked_tower_finite_ancestor_ENTIRE_chosen_child_ALL_edges state d ancestor positive fuel frame node graph fat
    (labels.backward a) (labels.backward b)
  change returned.relation (labels.backward a) (labels.backward b) ↔ _ at edges
  have pairEq : (labels.forward (labels.backward a),labels.forward (labels.backward b))=(a,b) :=
    Prod.ext (labels.right_inverse a) (labels.right_inverse b)
  have points := congrArg
    (fun pair : Option (SelfcoreTowerCell frame.owner q) × Option (SelfcoreTowerCell frame.owner q) =>
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativeRecursiveNodeChildren fuel
        (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val q fat) pair.1 pair.2)
    pairEq
  exact (edges.trans (Iff.of_eq points)).symm.trans
    (Iff.of_eq (congrFun (congrFun spec.1 (labels.backward a)) (labels.backward b))).symm

end FiniteOriginalAncestorProfiles
/-! The actual recovered parent chooses this child once; every recursive source
coordinate and the complete histogram factor below belong to that same tree. -/
theorem marked_tower_original_ancestor_ENTIRE_same_tree_child_FULL_signature_interface
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    ∀ fat : MarkedTowerPhysicalCellFat frame q,
      let source := markedTowerOriginalAncestorEndpointNormalizedTree state loopless accepted d ancestor
      let target := markedTowerFiniteNativeRecursiveNodeChildren fuel parent.vertices frame parent.marks (some none) node.val q fat
      let labels := markedTowerFiniteAncestorChosenChildLabels state d ancestor positive fuel frame node same
      let returned := (markedTowerOriginalAncestorEndpointNode state d ancestor).returnState state
      MarkedTowerPhysicalTreeCodeCoordinates source target labels ∧
      MarkedTowerPhysicalTreeCodeCoordinates target source labels.symm ∧
      labels.forward returned.header=some ⟨frame.entry q,frame.entryIn q⟩ ∧
      (∀ a,returned.marks a ↔ markedTowerFiniteNativeChildMarks frame parent.marks q (labels.forward a)) ∧
      markedTowerFiniteAncestorChosenChildExitSignature state d ancestor positive fuel frame node same fat=
        towerAncestorHistogram state d ancestor ∧
      (∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
        let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
        let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
        let i := (markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩
        let signature := markedTowerFiniteAncestorChosenChildExitSignature state d ancestor positive fuel frame node same fat
        markedTowerFiniteReturnedCellProfileScalar fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val q fat
          (markedTowerFiniteAncestorNodeCountedProfile state d ancestor positive fuel frame node fat)=
            standaloneSelfcoreLift ((key.1 i).1.val-bitValue (key.1 i).2)
              ((finListing d).elements.map (fun j => signature j.castSucc)).sum (signature ⟨d,by omega⟩) ∧
        ((key.1 i).2=true ↔ 0<((finListing d).elements.map (fun j => signature j.castSucc)).sum)) := by
  dsimp only
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
  let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
  let node := recovered.snd
  let fuel := 2*parent.vertices.elements.length
  have same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
  intro fat
  exact ⟨marked_tower_finite_ancestor_ENTIRE_chosen_child_recursive_forward_coordinates state d ancestor positive fuel frame node same fat loopless accepted,
    marked_tower_finite_ancestor_ENTIRE_chosen_child_recursive_backward_coordinates state d ancestor positive fuel frame node same fat loopless accepted,
    marked_tower_finite_ancestor_ENTIRE_chosen_child_header state d ancestor positive fuel frame node same fat,
    marked_tower_finite_ancestor_ENTIRE_chosen_child_ALL_marks state d ancestor positive fuel frame node same fat,
    marked_tower_finite_ancestor_ENTIRE_chosen_child_FULL_exit_signature state d ancestor positive fuel frame node same fat,
    marked_tower_finite_ancestor_ENTIRE_chosen_child_FULL_key_signature_scalar state d ancestor positive fuel frame node same fat⟩

end ReducibleFlow.Formal

/-! Same-fuel finite population transport and actual physical label/entry grouping.
Compatible routed profile census and SOURCE/cache/PROGRAM joins remain open. -/

namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_recursive_coordinates_ENTIRE_native_transport
    {C D : Type u} (first : MarkedTowerPhysicalTreeCode C) (second : MarkedTowerPhysicalTreeCode D)
    (labels : LabelIso C D) (coords : MarkedTowerPhysicalTreeCodeCoordinates first second labels)
    (marks : C → Prop) (otherMarks : D → Prop) (ret : Option C)
    (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (native : MarkedTowerPhysicalTreeNativeLevels first marks ret) :
    MarkedTowerPhysicalTreeNativeLevels second otherMarks (ret.map labels.forward) := by
  induction first generalizing D with
  | node frame sources children ih =>
    cases second with
    | node other selected nested =>
      obtain ⟨matched,internal,shots,childCoords⟩ := coords
      have outer := marked_tower_physical_matched_ALL_outer_arcs frame sources children other selected nested matched shots
      have graph : transportedRelation matched.quotient frame.outer.val=other.outer.val := by
        funext a b
        apply propext
        have law := outer (matched.quotient.backward a) (matched.quotient.backward b)
        simpa only [transportedRelation,matched.quotient.right_inverse] using law
      have seeds : (fun q => matched.quotient.backward q≠frame.root ∧
          ((∃ a,marks a ∧ frame.owner a=matched.quotient.backward q) ∨
            MarkedTowerPhysicalCellFat frame (matched.quotient.backward q)))=
          (fun q => q≠other.root ∧ ((∃ a,otherMarks a ∧ other.owner a=q) ∨ MarkedTowerPhysicalCellFat other q)) := by
        funext q
        apply propext
        have proper : matched.quotient.backward q≠frame.root ↔ q≠other.root := by
          apply not_congr
          exact ⟨fun same => (matched.quotient.right_inverse q).symm.trans ((congrArg matched.quotient.forward same).trans matched.root),
            fun same => (congrArg matched.quotient.backward (same.trans matched.root.symm)).trans (matched.quotient.left_inverse _)⟩
        have mark : (∃ a,marks a ∧ frame.owner a=matched.quotient.backward q) ↔ ∃ a,otherMarks a ∧ other.owner a=q := by
          constructor
          · rintro ⟨a,mark,owner⟩
            exact ⟨labels.forward a,(marked a).mp mark,(matched.owner a).symm.trans
              ((congrArg matched.quotient.forward owner).trans (matched.quotient.right_inverse q))⟩
          · rintro ⟨a,mark,owner⟩
            refine ⟨labels.backward a,(marked (labels.backward a)).mpr ?_,?_⟩
            · exact (labels.right_inverse a).symm ▸ mark
            · apply label_iso_injective matched.quotient
              exact (matched.owner (labels.backward a)).trans
                ((congrArg other.owner (labels.right_inverse a)).trans (owner.trans (matched.quotient.right_inverse q).symm))
        have fat := marked_tower_physical_matched_ALL_fat_cells matched (matched.quotient.backward q)
        rw [matched.quotient.right_inverse] at fat
        exact and_congr proper (or_congr mark fat)
      have returns : (ret.map frame.owner).map matched.quotient.forward=(ret.map labels.forward).map other.owner := by
        cases ret with
        | none => rfl
        | some a => exact congrArg some (matched.owner a)
      have spec := level_marked_flat_spec_transport frame.vertices other.vertices matched.quotient frame.outer.val frame.root
        (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
        (ret.map frame.owner) native.1
      rw [graph,matched.root,seeds,returns] at spec
      refine ⟨spec,?_⟩
      intro r fat
      let q := matched.quotient.backward r
      have oldFat : MarkedTowerPhysicalCellFat frame q := by
        apply (marked_tower_physical_matched_ALL_fat_cells matched q).mpr
        exact (matched.quotient.right_inverse r).symm ▸ fat
      obtain ⟨otherFat,child⟩ := childCoords q oldFat
      have nestedNative := ih q oldFat (nested (matched.quotient.forward q) otherFat)
        (protectedOptionLabels (markedTowerPhysicalMatchedCellLabels matched q)) child
        (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
        (fun v => match v with | none => False | some a => otherMarks a.val ∧ a≠⟨other.entry (matched.quotient.forward q),other.entryIn _⟩)
        (some none) (by
          intro v
          cases v with
          | none => exact Iff.rfl
          | some a =>
            let cell := markedTowerPhysicalMatchedCellLabels matched q
            have point : cell.forward ⟨frame.entry q,frame.entryIn q⟩=
                ⟨other.entry (matched.quotient.forward q),other.entryIn _⟩ := Subtype.ext (matched.entry q).symm
            change (marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩) ↔
              (otherMarks (labels.forward a.val) ∧ cell.forward a≠⟨other.entry (matched.quotient.forward q),other.entryIn _⟩)
            rw [←point]
            exact and_congr (marked a.val) (not_congr ⟨congrArg cell.forward,label_iso_injective cell⟩)) (native.2 q oldFat)
      change MarkedTowerPhysicalTreeNativeLevels (nested (matched.quotient.forward q) otherFat)
        (fun v => match v with | none => False | some a => otherMarks a.val ∧ a≠⟨other.entry (matched.quotient.forward q),other.entryIn _⟩)
        (some none) at nestedNative
      have transfer (s t : other.quotient) (equal : s=t)
          (hs : MarkedTowerPhysicalCellFat other s) (ht : MarkedTowerPhysicalCellFat other t)
          (given : MarkedTowerPhysicalTreeNativeLevels (nested s hs)
            (fun v => match v with | none => False | some a => otherMarks a.val ∧ a≠⟨other.entry s,other.entryIn s⟩) (some none)) :
          MarkedTowerPhysicalTreeNativeLevels (nested t ht)
            (fun v => match v with | none => False | some a => otherMarks a.val ∧ a≠⟨other.entry t,other.entryIn t⟩) (some none) := by
        cases equal
        exact given
      apply transfer _ r (matched.quotient.right_inverse r) otherFat fat
      apply (marked_tower_physical_native_ENTIRE_mark_predicate_transport _ _ _ (some none) ?_).mp nestedNative
      intro v
      cases v <;> rfl


theorem marked_tower_finite_decoded_ENTIRE_actual_fuel_depth
    (fuel : Nat) {C : Type u} (vertices : FiniteListing C)
    (finite : MarkedTowerFinitePhysicalCodes fuel vertices) :
    MarkedTowerPhysicalTreeDepthAtMost (markedTowerFinitePhysicalCodesDecode fuel vertices finite) fuel := by
  induction fuel generalizing C with
  | zero => exact PEmpty.elim finite
  | succ fuel ih =>
    refine ⟨Nat.zero_lt_succ _,?_⟩
    intro q fat
    exact ih _ (finite.snd.2 ⟨q,fat⟩)

theorem marked_tower_physical_body_ENTIRE_strong_loopless_header
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop) (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (pins : markedTowerPhysicalTreePins code header marks) :
    Strong (markedTowerPhysicalTreeRelation code) ∧ Loopless (markedTowerPhysicalTreeRelation code) ∧
      T1T2Collapse (markedTowerPhysicalTreeRelation code) header := by
  cases code with
  | node frame sources children =>
    let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
    let state := selfcoreIndependentInflationState vertices frame.entryIn frame.root frame.outer data marks
    have graph : state.relation=markedTowerPhysicalTreeRelation (.node frame sources children) :=
      marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
    rw [←graph]
    exact ⟨state.strong,single_entry_inflation_loopless data,pins.1 ▸ state.headerValid⟩

theorem marked_tower_finite_native_ENTIRE_physical_relabel_exists
    (fuel : Nat) {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (ret : Option C) (otherRet : Option D)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : ret.map labels.forward=otherRet)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :
    ∃ other : MarkedTowerFiniteIndependentNativePopulation fuel target otherHeader otherMarks otherRet,
      ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val) a b ↔
        markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel target other.val) (labels.forward a) (labels.forward b) := by
  let code := markedTowerFinitePhysicalCodesDecode fuel vertices finite.val
  let shifted := markedTowerPhysicalTreeRelabel code labels
  have body := finite.property.2.1
  have faithful := finite.property.2.2.1
  have pins := finite.property.2.2.2.1
  have shiftedBody := marked_tower_physical_tree_relabel_ALL_body_admissibility code body labels target
  have shiftedFaithful := marked_tower_physical_tree_relabel_ALL_faithful_returns code faithful labels
  have shiftedPins : markedTowerPhysicalTreePins shifted otherHeader otherMarks := by
    rw [←roots]
    exact (marked_tower_physical_tree_relabel_ENTIRE_pins code labels header marks otherMarks (fun a => (marked a).symm)).mpr pins
  have depth := marked_tower_physical_ENTIRE_depth_relabel code labels fuel
    (marked_tower_finite_decoded_ENTIRE_actual_fuel_depth fuel vertices finite.val)
  obtain ⟨other,same,otherBody,otherFaithful,otherPins⟩ :=
    marked_tower_physical_ENTIRE_finite_recursive_representation fuel target shifted otherHeader otherMarks depth shiftedBody shiftedFaithful shiftedPins
  let decoded := markedTowerFinitePhysicalCodesDecode fuel target other
  have graph : ∀ a b,markedTowerPhysicalTreeRelation code a b ↔
      markedTowerPhysicalTreeRelation decoded (labels.forward a) (labels.forward b) := by
    intro a b
    exact (marked_tower_physical_tree_relabel_ENTIRE_relation code labels a b).symm.trans
      (Iff.of_eq (congrFun (congrFun same (labels.forward a)) (labels.forward b))).symm
  have coordinates := marked_tower_physical_ENTIRE_recursive_code_unique vertices target code decoded labels
    header otherHeader marks otherMarks body otherBody faithful otherFaithful pins otherPins roots graph
  have native : MarkedTowerPhysicalTreeNativeLevels decoded otherMarks otherRet := by
    rw [←returns]
    exact marked_tower_recursive_coordinates_ENTIRE_native_transport code decoded labels coordinates marks otherMarks ret marked finite.property.1
  have validity := marked_tower_physical_ENTIRE_native_levels_imply_local_validity code marks ret finite.property.1
  have joint := (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions vertices code header marks body faithful pins).mpr
    ⟨validity,finite.property.2.2.2.2⟩
  have conditions := marked_tower_physical_body_ENTIRE_strong_loopless_header vertices code header marks body pins
  let state : MarkedStrongState.{u} := ⟨C,vertices,markedTowerPhysicalTreeRelation code,header,marks,conditions.1,conditions.2.2⟩
  let iso : GraphIso state.relation (markedTowerPhysicalTreeRelation decoded) :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,graph⟩
  have otherJoint := tower_physical_joint_core_transport state joint target (markedTowerPhysicalTreeRelation decoded)
    otherHeader otherMarks iso roots marked
  have cells := (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions target decoded otherHeader otherMarks
    otherBody otherFaithful otherPins).mp otherJoint
  exact ⟨⟨other,native,otherBody,otherFaithful,otherPins,cells.2⟩,graph⟩


noncomputable def markedTowerFiniteNativePopulationTransport
    (fuel : Nat) {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (ret : Option C) (otherRet : Option D)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : ret.map labels.forward=otherRet)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :
    MarkedTowerFiniteIndependentNativePopulation fuel target otherHeader otherMarks otherRet :=
  Classical.choose (marked_tower_finite_native_ENTIRE_physical_relabel_exists fuel vertices target labels
    header otherHeader marks otherMarks ret otherRet roots marked returns finite)

theorem marked_tower_finite_native_population_transport_ENTIRE_graph
    (fuel : Nat) {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (ret : Option C) (otherRet : Option D)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : ret.map labels.forward=otherRet)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel target
        (markedTowerFiniteNativePopulationTransport fuel vertices target labels header otherHeader marks otherMarks
          ret otherRet roots marked returns finite).val) (labels.forward a) (labels.forward b) :=
  Classical.choose_spec (marked_tower_finite_native_ENTIRE_physical_relabel_exists fuel vertices target labels
    header otherHeader marks otherMarks ret otherRet roots marked returns finite)

theorem marked_tower_finite_native_population_ENTIRE_graph_injective
    (fuel : Nat) {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (first second : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret)
    (same : markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices first.val)=
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices second.val)) : first=second := by
  apply Subtype.ext
  exact marked_tower_finite_recursive_native_ENTIRE_graph_injective fuel vertices first.val second.val header marks
    first.property.2.1 second.property.2.1 first.property.2.2.1 second.property.2.2.1
    first.property.2.2.2.1 second.property.2.2.2.1 same

noncomputable def markedTowerFiniteNativePopulationRelabelLabels
    (fuel : Nat) {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (ret : Option C) (otherRet : Option D)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : ret.map labels.forward=otherRet) :
    LabelIso (MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret)
      (MarkedTowerFiniteIndependentNativePopulation fuel target otherHeader otherMarks otherRet) := by
  have reverseRoots : labels.symm.forward otherHeader=header := by
    change labels.backward otherHeader=header
    rw [←roots,labels.left_inverse]
  have reverseMarks : ∀ a,otherMarks a ↔ marks (labels.symm.forward a) := by
    intro a
    have law := (marked (labels.backward a)).symm
    simpa only [LabelIso.symm,labels.right_inverse] using law
  have reverseReturns : otherRet.map labels.symm.forward=ret := by
    change otherRet.map labels.backward=ret
    rw [←returns]
    cases ret with
    | none => rfl
    | some a => exact congrArg some (labels.left_inverse a)
  let forward := markedTowerFiniteNativePopulationTransport fuel vertices target labels header otherHeader marks otherMarks
    ret otherRet roots marked returns
  let backward := markedTowerFiniteNativePopulationTransport fuel target vertices labels.symm otherHeader header otherMarks marks
    otherRet ret reverseRoots reverseMarks reverseReturns
  refine ⟨forward,backward,?_,?_⟩
  · intro finite
    apply marked_tower_finite_native_population_ENTIRE_graph_injective fuel vertices header marks ret
    funext a b
    apply propext
    have first := marked_tower_finite_native_population_transport_ENTIRE_graph fuel vertices target labels header otherHeader marks otherMarks
      ret otherRet roots marked returns finite a b
    have second := marked_tower_finite_native_population_transport_ENTIRE_graph fuel target vertices labels.symm otherHeader header otherMarks marks
      otherRet ret reverseRoots reverseMarks reverseReturns (forward finite) (labels.forward a) (labels.forward b)
    change markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel target (forward finite).val)
      (labels.forward a) (labels.forward b) ↔
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices (backward (forward finite)).val)
        (labels.backward (labels.forward a)) (labels.backward (labels.forward b)) at second
    rw [labels.left_inverse,labels.left_inverse] at second
    exact second.symm.trans first.symm
  · intro finite
    apply marked_tower_finite_native_population_ENTIRE_graph_injective fuel target otherHeader otherMarks otherRet
    funext a b
    apply propext
    have first := marked_tower_finite_native_population_transport_ENTIRE_graph fuel target vertices labels.symm otherHeader header otherMarks marks
      otherRet ret reverseRoots reverseMarks reverseReturns finite a b
    have second := marked_tower_finite_native_population_transport_ENTIRE_graph fuel vertices target labels header otherHeader marks otherMarks
      ret otherRet roots marked returns (backward finite) (labels.backward a) (labels.backward b)
    change markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices (backward finite).val)
      (labels.backward a) (labels.backward b) ↔
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel target (forward (backward finite)).val)
        (labels.forward (labels.backward a)) (labels.forward (labels.backward b)) at second
    rw [labels.right_inverse,labels.right_inverse] at second
    exact second.symm.trans first.symm

theorem marked_tower_finite_native_population_relabel_labels_ENTIRE_graph
    (fuel : Nat) {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (ret : Option C) (otherRet : Option D)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : ret.map labels.forward=otherRet)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel target
        ((markedTowerFiniteNativePopulationRelabelLabels fuel vertices target labels header otherHeader marks otherMarks
          ret otherRet roots marked returns).forward finite).val) (labels.forward a) (labels.forward b) :=
  marked_tower_finite_native_population_transport_ENTIRE_graph fuel vertices target labels header otherHeader marks otherMarks
    ret otherRet roots marked returns finite

theorem marked_tower_finite_native_ENTIRE_physical_relabel_count
    (fuel : Nat) {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (ret : Option C) (otherRet : Option D)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : ret.map labels.forward=otherRet) :
    finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing fuel vertices header marks ret⟩=
      finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing fuel target otherHeader otherMarks otherRet⟩ := by
  let populations := markedTowerFiniteNativePopulationRelabelLabels fuel vertices target labels header otherHeader marks otherMarks
    ret otherRet roots marked returns
  exact bijection_listing_length _ _ populations.forward populations.backward populations.left_inverse populations.right_inverse


section ActualPhysicalAllocatedChildren
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)

noncomputable def markedTowerPhysicalAllocatedFiniteChildPopulationLabels (q : frame.quotient) :
    LabelIso
      (MarkedTowerFiniteIndependentNativePopulation fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
        (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some none))
      (MarkedTowerFiniteIndependentNativePopulation fuel
        (optionListing (subtypeListing vertices (fun a => allocation.owner a=q)))
        (some ⟨allocation.entry q,allocation.entryIn q⟩)
        (markedTowerFiniteNativeChildMarks (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks q) (some none)) := by
  let cell := (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val
  let labels := protectedOptionLabels cell
  have point : cell.forward ⟨frame.entry q,frame.entryIn q⟩=⟨allocation.entry q,allocation.entryIn q⟩ :=
    marked_tower_physical_ENTIRE_pointed_cell_entry vertices frame marks allocation q
  have marked : ∀ v,markedTowerFiniteNativeChildMarks frame marks q v ↔
      markedTowerFiniteNativeChildMarks (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks q (labels.forward v) := by
    intro v
    cases v with
    | none => exact Iff.rfl
    | some a =>
      have color := (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).property a
      have same : marks a.val ↔ marks (cell.forward a).val := by
        simpa only [decide_eq_true_eq] using (Iff.of_eq (congrArg (fun b : Bool => b=true) color)).symm
      change (marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩) ↔
        (marks (cell.forward a).val ∧ cell.forward a≠⟨allocation.entry q,allocation.entryIn q⟩)
      rw [←point]
      exact and_congr same (not_congr ⟨congrArg cell.forward,label_iso_injective cell⟩)
  exact markedTowerFiniteNativePopulationRelabelLabels fuel _ _ labels _ _ _ _ (some none) (some none)
    (congrArg some point) marked rfl

theorem marked_tower_physical_allocated_finite_child_ENTIRE_graph (q : frame.quotient)
    (child : MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
      (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some none)) :
    let labels := protectedOptionLabels (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val
    let allocated := (markedTowerPhysicalAllocatedFiniteChildPopulationLabels fuel vertices frame marks allocation q).forward child
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) child.val) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => allocation.owner a=q))) allocated.val)
        (labels.forward a) (labels.forward b) := by
  dsimp only
  unfold markedTowerPhysicalAllocatedFiniteChildPopulationLabels
  exact marked_tower_finite_native_population_relabel_labels_ENTIRE_graph fuel _ _ _ _ _ _ _ _ _ _ _ _ child

theorem marked_tower_physical_allocated_finite_child_ENTIRE_population_count (q : frame.quotient) :
    finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing fuel
      (optionListing (subtypeListing vertices (fun a => allocation.owner a=q)))
      (some ⟨allocation.entry q,allocation.entryIn q⟩)
      (markedTowerFiniteNativeChildMarks (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks q) (some none)⟩=
    finiteCardinality ⟨markedTowerFiniteIndependentNativePopulationListing fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
      (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some none)⟩ := by
  let labels := markedTowerPhysicalAllocatedFiniteChildPopulationLabels fuel vertices frame marks allocation q
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

theorem marked_tower_physical_allocated_finite_child_ALL_fresh_shooters (q : frame.quotient)
    (child : MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
      (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some none)) :
    let allocated := (markedTowerPhysicalAllocatedFiniteChildPopulationLabels fuel vertices frame marks allocation q).forward child
    ∀ a : SelfcoreTowerCell frame.owner q,
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) child.val) (some a) none ↔
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => allocation.owner a=q))) allocated.val)
        (some ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward a)) none := by
  dsimp only
  intro a
  exact marked_tower_physical_allocated_finite_child_ENTIRE_graph fuel vertices frame marks allocation q child (some a) none

theorem marked_tower_physical_allocated_finite_child_ENTIRE_inherited_mandatory_populations (q : frame.quotient)
    (child : MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
      (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some none))
    (inherited : SelfcoreTowerCell frame.owner q → Prop) (otherInherited : SelfcoreTowerCell allocation.owner q → Prop)
    (routed : ∀ a,inherited a ↔ otherInherited ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward a)) :
    let original := markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) child.val)
    let allocated := (markedTowerPhysicalAllocatedFiniteChildPopulationLabels fuel vertices frame marks allocation q).forward child
    let graph := markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => allocation.owner a=q))) allocated.val)
    selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements (fun a => original (some a) none ∧ inherited a)=
      selectionSize (subtypeListing vertices (fun a => allocation.owner a=q)).elements (fun a => graph (some a) none ∧ otherInherited a) ∧
    selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements (fun a => original (some a) none ∧ ¬ inherited a)=
      selectionSize (subtypeListing vertices (fun a => allocation.owner a=q)).elements (fun a => graph (some a) none ∧ ¬ otherInherited a) := by
  dsimp only
  have shooters := marked_tower_physical_allocated_finite_child_ALL_fresh_shooters fuel vertices frame marks allocation q child
  constructor
  · apply selection_size_marked_relabel _ _ (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val
    intro a
    exact and_congr (shooters a).symm (routed a).symm
  · apply selection_size_marked_relabel _ _ (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val
    intro a
    exact and_congr (shooters a).symm (not_congr (routed a).symm)

theorem marked_tower_physical_allocated_finite_child_ENTIRE_native_prefix_bit (q : frame.quotient)
    (child : MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
      (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some none))
    (inherited : SelfcoreTowerCell frame.owner q → Prop) (otherInherited : SelfcoreTowerCell allocation.owner q → Prop)
    (routed : ∀ a,inherited a ↔ otherInherited ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward a)) :
    let original := markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) child.val)
    let allocated := (markedTowerPhysicalAllocatedFiniteChildPopulationLabels fuel vertices frame marks allocation q).forward child
    let graph := markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => allocation.owner a=q))) allocated.val)
    (∃ a,original (some a) none ∧ inherited a) ↔ ∃ a,graph (some a) none ∧ otherInherited a := by
  dsimp only
  let cell := (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val
  have shooters := marked_tower_physical_allocated_finite_child_ALL_fresh_shooters fuel vertices frame marks allocation q child
  constructor
  · rintro ⟨a,shot,member⟩
    exact ⟨cell.forward a,(shooters a).mp shot,(routed a).mp member⟩
  · rintro ⟨a,shot,member⟩
    refine ⟨cell.backward a,(shooters (cell.backward a)).mpr ?_,(routed (cell.backward a)).mpr ?_⟩
    · exact (cell.right_inverse a).symm ▸ shot
    · exact (cell.right_inverse a).symm ▸ member

theorem marked_tower_physical_allocated_finite_child_ENTIRE_FULL_key_scalar (q : frame.quotient)
    (child : MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
      (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some none))
    (inherited : SelfcoreTowerCell frame.owner q → Prop) (otherInherited : SelfcoreTowerCell allocation.owner q → Prop)
    (routed : ∀ a,inherited a ↔ otherInherited ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward a))
    (degree : Nat) (flag : Bool) :
    let original := markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) child.val)
    let allocated := (markedTowerPhysicalAllocatedFiniteChildPopulationLabels fuel vertices frame marks allocation q).forward child
    let graph := markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => allocation.owner a=q))) allocated.val)
    standaloneSelfcoreLift (degree-bitValue flag)
      (selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements (fun a => original (some a) none ∧ inherited a))
      (selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements (fun a => original (some a) none ∧ ¬ inherited a))=
    standaloneSelfcoreLift (degree-bitValue flag)
      (selectionSize (subtypeListing vertices (fun a => allocation.owner a=q)).elements (fun a => graph (some a) none ∧ otherInherited a))
      (selectionSize (subtypeListing vertices (fun a => allocation.owner a=q)).elements (fun a => graph (some a) none ∧ ¬ otherInherited a)) := by
  dsimp only
  have populations := marked_tower_physical_allocated_finite_child_ENTIRE_inherited_mandatory_populations fuel vertices frame marks allocation q child inherited otherInherited routed
  dsimp only at populations
  rw [populations.1,populations.2]

noncomputable def markedTowerPhysicalAllocatedFiniteChildrenListing :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) (fun q =>
    markedTowerFiniteIndependentNativePopulationListing fuel
      (optionListing (subtypeListing vertices (fun a => allocation.owner a=q.val)))
      (some ⟨allocation.entry q.val,allocation.entryIn q.val⟩)
      (markedTowerFiniteNativeChildMarks (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks q.val) (some none))

noncomputable def markedTowerPhysicalAllocatedFiniteChildrenLabels :
    LabelIso (MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
      ((q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) →
        MarkedTowerFiniteIndependentNativePopulation fuel
          (optionListing (subtypeListing vertices (fun a => allocation.owner a=q.val)))
          (some ⟨allocation.entry q.val,allocation.entryIn q.val⟩)
          (markedTowerFiniteNativeChildMarks (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks q.val) (some none)) :=
  dependentPiFiberwiseLabels _ _ (fun q => markedTowerPhysicalAllocatedFiniteChildPopulationLabels fuel vertices frame marks allocation q.val)

theorem marked_tower_physical_allocated_ENTIRE_ALL_finite_child_population_count :
    finiteCardinality ⟨markedTowerPhysicalAllocatedFiniteChildrenListing fuel vertices frame marks allocation⟩=
      finiteCardinality ⟨markedTowerFiniteNativeRecursiveChildrenListing fuel vertices frame marks⟩ := by
  let labels := markedTowerPhysicalAllocatedFiniteChildrenLabels fuel vertices frame marks allocation
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

noncomputable def markedTowerPhysicalAllocatedFiniteActualChildrenLabels :
    LabelIso (MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
      (MarkedTowerFiniteNativeRecursiveChildren fuel vertices (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks) := by
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
  have fat : ∀ q,MarkedTowerPhysicalCellFat other q ↔ MarkedTowerPhysicalCellFat frame q := by
    intro q
    exact (marked_tower_physical_matched_ALL_fat_cells
      (markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation) q).symm
  let slots := markedSubtypeLabels (LabelIso.identity frame.quotient) (MarkedTowerPhysicalCellFat frame) (MarkedTowerPhysicalCellFat other) fat
  let reindex := dependentPiReindexLabels slots (fun q =>
    MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => allocation.owner a=q.val)))
      (some ⟨allocation.entry q.val,allocation.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks other marks q.val) (some none))
  exact (markedTowerPhysicalAllocatedFiniteChildrenLabels fuel vertices frame marks allocation).trans reindex.symm

theorem marked_tower_physical_allocated_ENTIRE_actual_recursive_child_population_count :
    finiteCardinality ⟨markedTowerFiniteNativeRecursiveChildrenListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks⟩=
      finiteCardinality ⟨markedTowerFiniteNativeRecursiveChildrenListing fuel vertices frame marks⟩ := by
  let labels := markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

end ActualPhysicalAllocatedChildren

noncomputable def markedTowerPhysicalAllocationFiniteChildrenListing
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :=
  sigmaListing (markedTowerPhysicalLabelAllocationListing vertices frame marks)
    (fun allocation => markedTowerFiniteNativeRecursiveChildrenListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks)

theorem marked_tower_physical_ENTIRE_label_entry_ALL_recursive_child_factor_count
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    finiteCardinality ⟨markedTowerPhysicalAllocationFiniteChildrenListing fuel vertices frame marks⟩=
      (boolListing.elements.map (fun color =>
        Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
          (frame.vertices.elements.map (fun q => Factorial
            (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
              (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
      ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
        selectionSize (subtypeListing vertices (fun a => frame.owner a=q.val)).elements
          (fun a => decide (marks a.val)=decide (marks (frame.entry q.val))))).prod *
      finiteCardinality ⟨markedTowerFiniteNativeRecursiveChildrenListing fuel vertices frame marks⟩ := by
  have total := cardinality_sigma (markedTowerPhysicalLabelAllocationListing vertices frame marks)
    (fun allocation => ⟨markedTowerFiniteNativeRecursiveChildrenListing fuel vertices (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks⟩)
    ⟨markedTowerPhysicalAllocationFiniteChildrenListing fuel vertices frame marks⟩
  rw [total]
  have same : ((markedTowerPhysicalLabelAllocationListing vertices frame marks).elements.map
      (fun allocation => finiteCardinality ⟨markedTowerFiniteNativeRecursiveChildrenListing fuel vertices (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks⟩)).sum=
      finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing vertices frame marks⟩ *
        finiteCardinality ⟨markedTowerFiniteNativeRecursiveChildrenListing fuel vertices frame marks⟩ := by
    simp only [marked_tower_physical_allocated_ENTIRE_actual_recursive_child_population_count]
    rw [cardinality_from_listing ⟨markedTowerPhysicalLabelAllocationListing vertices frame marks⟩
      (markedTowerPhysicalLabelAllocationListing vertices frame marks)]
    exact sum_map_constant _ _
  rw [same,marked_tower_physical_ENTIRE_label_allocation_cell_factor_count]

end ReducibleFlow.Formal

/-! Actual parent compatibility and compatible literal FULL-key profile census
through independent physical owner/entry allocations. Numeric profile grouping,
unframed naming division and whole SOURCE/cache/PROGRAM joins remain open. -/

namespace ReducibleFlow.Formal
open Classical
universe u v

def markedTowerRegionGraphIso {C : Type u} {D : Type v}
    {E : C → C → Prop} {F : D → D → Prop} (iso : GraphIso E F) (S : C → Prop) :
    GraphIso (inside E S) (inside F (fun a => S (iso.backward a))) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    simp only [inside,iso.left_inverse]
    exact and_congr Iff.rfl (and_congr Iff.rfl (iso.edge_iff a b))

theorem marked_tower_region_ENTIRE_child_relabel
    {C : Type u} {D : Type v} {E : C → C → Prop} {F : D → D → Prop}
    (iso : GraphIso E F) (S : C → Prop) (root t : C) :
    (fun a => ChildRegion E S root t (iso.backward a)) =
      ChildRegion F (fun a => S (iso.backward a)) (iso.forward root) (iso.forward t) := by
  funext a
  apply propext
  exact and_congr Iff.rfl
    (graph_iso_deleted_scc_backward (markedTowerRegionGraphIso iso S) root t a).symm

theorem marked_tower_region_ENTIRE_hierarchy_relabel
    {C : Type u} {D : Type v} {E : C → C → Prop} {F : D → D → Prop}
    (vertices : FiniteListing D) (iso : GraphIso E F) (S : C → Prop) (root : C)
    (flow : FlowOn E S root) (hierarchy : EntryHierarchy E S root) :
    EntryHierarchy F (fun a => S (iso.backward a)) (iso.forward root) := by
  apply hu_has_hierarchy_bounded vertices.elements vertices.complete
    vertices.elements.length vertices.elements (fun a => S (iso.backward a)) (iso.forward root)
    (Nat.le_refl _) (fun a _ => vertices.complete a)
  · simpa only [iso.left_inverse] using hierarchy_root_in hierarchy
  · intro a b outside member edge
    have same := entry_from_child hierarchy (iso.backward a) (iso.backward b)
      outside member ((iso.symm.edge_iff a b).mp edge)
    exact (iso.right_inverse b).symm.trans (congrArg iso.forward same)
  · intro a member
    have path := (iso_reach_iff (markedTowerRegionGraphIso iso S)).mp (flow (iso.backward a) member)
    simpa only [markedTowerRegionGraphIso,iso.right_inverse] using path
  · exact iso_hu (markedTowerRegionGraphIso iso S) (hierarchy_hu hierarchy)

theorem marked_tower_region_ENTIRE_descent_relabel
    {C : Type u} {D : Type v} {E : C → C → Prop} {F : D → D → Prop}
    (vertices : FiniteListing D) (iso : GraphIso E F) (S T : C → Prop) (root e : C)
    (descent : HierarchyDescent E S root T e) :
    HierarchyDescent F (fun a => S (iso.backward a)) (iso.forward root)
      (fun a => T (iso.backward a)) (iso.forward e) := by
  induction descent with
  | self => exact .self
  | @child P p t e parent member different entry certificate ih =>
    have region := marked_tower_region_ENTIRE_child_relabel iso P p t
    rw [region]
    refine .child ih ?_ (fun equal => different (iso_injective iso equal)) ?_ ?_
    · simpa only [iso.left_inverse] using member
    · rw [←region]
      simpa only [iso.left_inverse] using entry
    · rw [←region]
      exact marked_tower_region_ENTIRE_hierarchy_relabel vertices iso _ e
        (fun a ha => child_region_strong entry ha) certificate

theorem marked_tower_region_ENTIRE_clean_descents_relabel
    {C : Type u} {D : Type v} {E : C → C → Prop} {F : D → D → Prop}
    (vertices : FiniteListing C) (iso : GraphIso E F) (S : C → Prop) (root : C)
    (marks : C → Prop) (otherMarks : D → Prop)
    (marked : ∀ a,marks a ↔ otherMarks (iso.forward a))
    (clean : ∀ P e,HierarchyDescent E S root P e →
      (∀ a,P a → ¬ marks a) → ∃ a,P=fun b => b=a) :
    ∀ P e,HierarchyDescent F (fun a => S (iso.backward a)) (iso.forward root) P e →
      (∀ a,P a → ¬ otherMarks a) → ∃ a,P=fun b => b=a := by
  intro P e descent unmarked
  have old := marked_tower_region_ENTIRE_descent_relabel vertices iso.symm _ P _ e descent
  simp only [GraphIso.symm,iso.left_inverse] at old
  obtain ⟨a,singleton⟩ := clean _ _ old (fun b hb mark => unmarked (iso.forward b) hb ((marked b).mp mark))
  refine ⟨iso.forward a,?_⟩
  funext b
  apply propext
  have law := Iff.of_eq (congrFun singleton (iso.backward b))
  simpa only [iso.right_inverse] using law.trans
    (show iso.backward b=a ↔ b=iso.forward a from
      ⟨fun same => (iso.right_inverse b).symm.trans (congrArg iso.forward same),
       fun same => (congrArg iso.backward same).trans (iso.left_inverse a)⟩)

theorem marked_tower_cell_ENTIRE_body_relabel_iff
    {C : Type u} {D : Type v} (vertices : FiniteListing C) (target : FiniteListing D)
    {E : C → C → Prop} {F : D → D → Prop} (iso : GraphIso E F)
    (root : C) (otherRoot : D) (roots : iso.forward root=otherRoot) :
    (Strong E ∧ Loopless E ∧ T1T2Collapse E root) ↔
      (Strong F ∧ Loopless F ∧ T1T2Collapse F otherRoot) := by
  constructor
  · rintro ⟨strong,loopless,header⟩
    refine ⟨graph_iso_strong iso strong,?_,?_⟩
    · intro a edge
      exact loopless (iso.backward a) ((iso.symm.edge_iff a a).mp edge)
    · rw [←roots]
      exact (finite_graph_iso_collapse_iff vertices target iso root (strong root)).mp header
  · rintro ⟨strong,loopless,header⟩
    refine ⟨graph_iso_strong iso.symm strong,?_,?_⟩
    · intro a edge
      exact loopless (iso.forward a) ((iso.edge_iff a a).mp edge)
    · apply (finite_graph_iso_collapse_iff vertices target iso root
        ((graph_iso_strong iso.symm strong) root)).mpr
      exact roots.symm ▸ header

theorem marked_tower_cell_ENTIRE_fresh_row_relabel_iff
    {C : Type u} {D : Type v} (labels : LabelIso C D)
    (E : Option C → Option C → Prop) (F : Option D → Option D → Prop)
    (root : C) (otherRoot : D) (roots : labels.forward root=otherRoot)
    (graph : ∀ a b,E a b ↔ F ((protectedOptionLabels labels).forward a) ((protectedOptionLabels labels).forward b)) :
    (∀ a,E none (some a) ↔ a=root) ↔ (∀ a,F none (some a) ↔ a=otherRoot) := by
  constructor
  · intro row a
    have edges := (graph none (some (labels.backward a))).symm
    change F none (some (labels.forward (labels.backward a))) ↔ E none (some (labels.backward a)) at edges
    rw [labels.right_inverse] at edges
    apply (edges.trans (row (labels.backward a))).trans
    exact ⟨fun same => (labels.right_inverse a).symm.trans ((congrArg labels.forward same).trans roots),
      fun same => (congrArg labels.backward (same.trans roots.symm)).trans (labels.left_inverse root)⟩
  · intro row a
    exact (graph none (some a)).trans ((row (labels.forward a)).trans
      ⟨fun same => label_iso_injective labels (same.trans roots.symm),
       fun same => (congrArg labels.forward same).trans roots⟩)

section AllocatedCompatibility
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)

theorem marked_tower_physical_allocation_ENTIRE_cell_global_coordinate
    (q : frame.quotient) (a : SelfcoreTowerCell frame.owner q) :
    ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward a).val=
      (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a.val := by
  have switch (r : frame.quotient) (b : C) (owner : frame.owner b=r) :
      ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation r).val.forward ⟨b,owner⟩).val=
        (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward b := by
    cases owner
    rfl
  exact switch q a.val a.property

theorem marked_tower_physical_allocated_ENTIRE_ALL_child_graph
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (otherFat : MarkedTowerPhysicalCellFat (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) q) :
    let allocated := (markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation).forward children
    let labels := protectedOptionLabels (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks allocated q otherFat)
        (labels.forward a) (labels.forward b) := by
  dsimp only
  have law := marked_tower_physical_allocated_finite_child_ENTIRE_graph fuel vertices frame marks allocation q (children ⟨q,fat⟩)
  exact law

noncomputable def markedTowerPhysicalAllocatedFiniteInternalGraphIso
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :
    GraphIso (markedTowerPhysicalTreeInternal frame (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children))
      (markedTowerPhysicalTreeInternal (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation)
        (markedTowerFiniteRootDecodedChildren fuel vertices (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks
          ((markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation).forward children))) := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
  let allocated := (markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation).forward children
  have fatLaw := marked_tower_physical_matched_ALL_fat_cells (markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation)
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩
  intro a b
  constructor
  · rintro ⟨q,ha,hb,fat,edge⟩
    have otherFat : MarkedTowerPhysicalCellFat other q := (fatLaw q).mp fat
    let x := (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward ⟨a,ha⟩
    let y := (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward ⟨b,hb⟩
    have carried := (marked_tower_physical_allocated_ENTIRE_ALL_child_graph fuel vertices frame marks allocation children q fat otherFat (some ⟨a,ha⟩) (some ⟨b,hb⟩)).mp edge
    have internal := (marked_tower_physical_tree_internal_ALL_cell_edges other
      (markedTowerFiniteRootDecodedChildren fuel vertices other marks allocated) q otherFat x y).mpr carried
    rw [marked_tower_physical_allocation_ENTIRE_cell_global_coordinate vertices frame marks allocation q ⟨a,ha⟩,
      marked_tower_physical_allocation_ENTIRE_cell_global_coordinate vertices frame marks allocation q ⟨b,hb⟩] at internal
    exact internal
  · rintro ⟨q,ha,hb,otherFat,edge⟩
    have fat : MarkedTowerPhysicalCellFat frame q := (fatLaw q).mpr otherFat
    have oldA : frame.owner a=q := ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).property a).symm.trans ha
    have oldB : frame.owner b=q := ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).property b).symm.trans hb
    have law := marked_tower_physical_allocated_ENTIRE_ALL_child_graph fuel vertices frame marks allocation children q fat otherFat (some ⟨a,oldA⟩) (some ⟨b,oldB⟩)
    have coordinateA : (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward ⟨a,oldA⟩=⟨labels.forward a,ha⟩ :=
      Subtype.ext (marked_tower_physical_allocation_ENTIRE_cell_global_coordinate vertices frame marks allocation q ⟨a,oldA⟩)
    have coordinateB : (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward ⟨b,oldB⟩=⟨labels.forward b,hb⟩ :=
      Subtype.ext (marked_tower_physical_allocation_ENTIRE_cell_global_coordinate vertices frame marks allocation q ⟨b,oldB⟩)
    change _ ↔ markedTowerPhysicalTreeRelation
      (markedTowerFiniteRootDecodedChildren fuel vertices other marks allocated q otherFat)
      (some ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward ⟨a,oldA⟩))
      (some ((markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val.forward ⟨b,oldB⟩)) at law
    rw [coordinateA,coordinateB] at law
    exact ⟨q,oldA,oldB,fat,law.mpr edge⟩

theorem marked_tower_physical_allocated_ENTIRE_root_children_compatibility_iff
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :
    MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children ↔
      MarkedTowerFiniteRootChildrenSpec fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks
        ((markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation).forward children) := by
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
  let allocated := (markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation).forward children
  let decoded := markedTowerFiniteRootDecodedChildren fuel vertices frame marks children
  let nested := markedTowerFiniteRootDecodedChildren fuel vertices other marks allocated
  have fatLaw := marked_tower_physical_matched_ALL_fat_cells (markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation)
  have body (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (otherFat : MarkedTowerPhysicalCellFat other q) :
      (Strong (fun a b => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
        Loopless (fun a b => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
        T1T2Collapse (fun a b => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ⟨frame.entry q,frame.entryIn q⟩) ↔
      (Strong (fun a b => markedTowerPhysicalTreeRelation (nested q otherFat) (some a) (some b)) ∧
        Loopless (fun a b => markedTowerPhysicalTreeRelation (nested q otherFat) (some a) (some b)) ∧
        T1T2Collapse (fun a b => markedTowerPhysicalTreeRelation (nested q otherFat) (some a) (some b)) ⟨allocation.entry q,allocation.entryIn q⟩) := by
    let cell := (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val
    let iso : GraphIso (fun a b => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b))
        (fun a b => markedTowerPhysicalTreeRelation (nested q otherFat) (some a) (some b)) :=
      ⟨cell.forward,cell.backward,cell.left_inverse,cell.right_inverse,
        fun a b => marked_tower_physical_allocated_ENTIRE_ALL_child_graph fuel vertices frame marks allocation children q fat otherFat (some a) (some b)⟩
    exact marked_tower_cell_ENTIRE_body_relabel_iff (subtypeListing vertices (fun a => frame.owner a=q))
      (subtypeListing vertices (fun a => allocation.owner a=q)) iso _ _
      (marked_tower_physical_ENTIRE_pointed_cell_entry vertices frame marks allocation q)
  have fresh (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (otherFat : MarkedTowerPhysicalCellFat other q) :
      (∀ a,markedTowerPhysicalTreeRelation (decoded q fat) none (some a) ↔ a=⟨frame.entry q,frame.entryIn q⟩) ↔
      (∀ a,markedTowerPhysicalTreeRelation (nested q otherFat) none (some a) ↔ a=⟨allocation.entry q,allocation.entryIn q⟩) :=
    marked_tower_cell_ENTIRE_fresh_row_relabel_iff
      (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val
      (markedTowerPhysicalTreeRelation (decoded q fat)) (markedTowerPhysicalTreeRelation (nested q otherFat)) _ _
      (marked_tower_physical_ENTIRE_pointed_cell_entry vertices frame marks allocation q)
      (marked_tower_physical_allocated_ENTIRE_ALL_child_graph fuel vertices frame marks allocation children q fat otherFat)
  let iso := markedTowerPhysicalAllocatedFiniteInternalGraphIso fuel vertices frame marks allocation children
  have region (q : frame.quotient) : (fun a => frame.owner (iso.backward a)=q)=(fun a => other.owner a=q) := by
    funext a
    have owner := (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).property (iso.backward a)
    change allocation.owner (iso.forward (iso.backward a))=frame.owner (iso.backward a) at owner
    rw [iso.right_inverse] at owner
    exact congrArg (fun r => r=q) owner.symm
  have point (q : frame.quotient) : iso.forward (frame.entry q)=other.entry q :=
    marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation q
  have marked : ∀ a,marks a ↔ marks (iso.forward a) := fun a =>
    (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation a).symm
  have clean (q : frame.quotient) :
      (∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal frame decoded) (fun a => frame.owner a=q) (frame.entry q) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ↔
      (∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal other nested) (fun a => other.owner a=q) (other.entry q) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) := by
    constructor
    · intro condition
      have carried := marked_tower_region_ENTIRE_clean_descents_relabel vertices iso (fun a => frame.owner a=q)
        (frame.entry q) marks marks marked condition
      rw [region q,point q] at carried
      exact carried
    · intro condition
      have reverseRegion : (fun a => other.owner (iso.forward a)=q)=(fun a => frame.owner a=q) := by
        funext a
        exact congrArg (fun r => r=q) ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).property a)
      have reversePoint : iso.backward (other.entry q)=frame.entry q := by
        rw [←point q,iso.left_inverse]
      have reverseMarks : ∀ a,marks a ↔ marks (iso.backward a) := by
        intro a
        have law := (marked (iso.backward a)).symm
        simpa only [iso.right_inverse] using law
      have carried := marked_tower_region_ENTIRE_clean_descents_relabel vertices iso.symm (fun a => other.owner a=q)
        (other.entry q) marks marks reverseMarks condition
      change ∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal frame decoded)
        (fun a => other.owner (iso.forward a)=q) (iso.backward (other.entry q)) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a at carried
      rw [reverseRegion,reversePoint] at carried
      exact carried
  constructor
  · rintro ⟨bodies,rows,cores⟩
    refine ⟨fun q fat => (body q ((fatLaw q).mpr fat) fat).mp (bodies q _),
      fun q fat => (fresh q ((fatLaw q).mpr fat) fat).mp (rows q _),?_⟩
    intro q proper
    exact (clean q).mp (cores q proper)
  · rintro ⟨bodies,rows,cores⟩
    refine ⟨fun q fat => (body q fat ((fatLaw q).mp fat)).mpr (bodies q _),
      fun q fat => (fresh q fat ((fatLaw q).mp fat)).mpr (rows q _),?_⟩
    intro q proper
    exact (clean q).mpr (cores q proper)

noncomputable def markedTowerPhysicalAllocatedFiniteCompatibleChildrenLabels :
    LabelIso {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children}
      {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks children} :=
  markedSubtypeLabels (markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation)
    (MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks)
    (MarkedTowerFiniteRootChildrenSpec fuel vertices (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks)
    (fun children => (marked_tower_physical_allocated_ENTIRE_root_children_compatibility_iff fuel vertices frame marks allocation children).symm)

theorem marked_tower_physical_allocated_ENTIRE_compatible_child_population_count :
    finiteCardinality ⟨markedTowerFiniteRootIndependentChildrenListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks⟩=
    finiteCardinality ⟨markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks⟩ := by
  let labels := markedTowerPhysicalAllocatedFiniteCompatibleChildrenLabels fuel vertices frame marks allocation
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

end AllocatedCompatibility

noncomputable def markedTowerPhysicalAllocationFiniteCompatibleChildrenListing
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :=
  sigmaListing (markedTowerPhysicalLabelAllocationListing vertices frame marks)
    (fun allocation => markedTowerFiniteRootIndependentChildrenListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks)

theorem marked_tower_physical_ENTIRE_label_entry_compatible_child_factor_count
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    finiteCardinality ⟨markedTowerPhysicalAllocationFiniteCompatibleChildrenListing fuel vertices frame marks⟩=
      (boolListing.elements.map (fun color =>
        Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
          (frame.vertices.elements.map (fun q => Factorial
            (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
              (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
      ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
        selectionSize (subtypeListing vertices (fun a => frame.owner a=q.val)).elements
          (fun a => decide (marks a.val)=decide (marks (frame.entry q.val))))).prod *
      finiteCardinality ⟨markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks⟩ := by
  have total := cardinality_sigma (markedTowerPhysicalLabelAllocationListing vertices frame marks)
    (fun allocation => ⟨markedTowerFiniteRootIndependentChildrenListing fuel vertices (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks⟩)
    ⟨markedTowerPhysicalAllocationFiniteCompatibleChildrenListing fuel vertices frame marks⟩
  rw [total]
  have same : ((markedTowerPhysicalLabelAllocationListing vertices frame marks).elements.map
      (fun allocation => finiteCardinality ⟨markedTowerFiniteRootIndependentChildrenListing fuel vertices (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks⟩)).sum=
      finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing vertices frame marks⟩ *
        finiteCardinality ⟨markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks⟩ := by
    simp only [marked_tower_physical_allocated_ENTIRE_compatible_child_population_count]
    rw [cardinality_from_listing ⟨markedTowerPhysicalLabelAllocationListing vertices frame marks⟩
      (markedTowerPhysicalLabelAllocationListing vertices frame marks)]
    exact sum_map_constant _ _
  rw [same,marked_tower_physical_ENTIRE_label_allocation_cell_factor_count]
noncomputable def markedTowerInheritedProfileLabels
    {C : Type u} {D : Type v} (labels : LabelIso C D) (flag : Bool) :
    LabelIso {inherited : C → Prop // (∃ a,inherited a) ↔ flag=true}
      {inherited : D → Prop // (∃ a,inherited a) ↔ flag=true} := by
  apply markedSubtypeLabels (retainedPredicateLabels labels)
    (fun inherited => (∃ a,inherited a) ↔ flag=true)
    (fun inherited => (∃ a,inherited a) ↔ flag=true)
  intro inherited
  have inhabited : (∃ a,inherited (labels.backward a)) ↔ ∃ a,inherited a :=
    ⟨fun ⟨a,ha⟩ => ⟨labels.backward a,ha⟩,fun ⟨a,ha⟩ => ⟨labels.forward a,(labels.left_inverse a).symm ▸ ha⟩⟩
  exact iff_congr inhabited Iff.rfl

theorem marked_tower_ENTIRE_inherited_profile_scalar_sum_relabel
    {C : Type u} {D : Type v} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (degree : Nat) (flag : Bool) :
    ((subtypeListing (predicateListing vertices.elements vertices.complete)
      (fun inherited => (∃ a,inherited a) ↔ flag=true)).elements.map (fun profile =>
      standaloneSelfcoreLift (degree-bitValue flag)
        (subtypeListing vertices profile.val).elements.length
        (subtypeListing vertices (fun a => ¬ profile.val a)).elements.length)).sum=
    ((subtypeListing (predicateListing target.elements target.complete)
      (fun inherited => (∃ a,inherited a) ↔ flag=true)).elements.map (fun profile =>
      standaloneSelfcoreLift (degree-bitValue flag)
        (subtypeListing target profile.val).elements.length
        (subtypeListing target (fun a => ¬ profile.val a)).elements.length)).sum := by
  let profiles := markedTowerInheritedProfileLabels labels flag
  apply weighted_sum_relabel_integer _ _ profiles _ _
  intro profile
  have selected := retainedVertexLabels labels profile.val
  have first := bijection_listing_length (subtypeListing vertices profile.val)
    (subtypeListing target (transportRetainedPredicate labels profile.val))
    selected.forward selected.backward selected.left_inverse selected.right_inverse
  let complement := markedSubtypeLabels labels (fun a => ¬ profile.val a)
    (fun a => ¬ profile.val (labels.backward a)) (by intro a; rw [labels.left_inverse])
  have second := bijection_listing_length (subtypeListing vertices (fun a => ¬ profile.val a))
    (subtypeListing target (fun a => ¬ profile.val (labels.backward a)))
    complement.forward complement.backward complement.left_inverse complement.right_inverse
  change standaloneSelfcoreLift (degree-bitValue flag)
    (subtypeListing vertices profile.val).elements.length
    (subtypeListing vertices (fun a => ¬ profile.val a)).elements.length=
    standaloneSelfcoreLift (degree-bitValue flag)
    (subtypeListing target (transportRetainedPredicate labels profile.val)).elements.length
    (subtypeListing target (fun a => ¬ profile.val (labels.backward a))).elements.length
  rw [first,second]

noncomputable def markedTowerFiniteSignatureCellScalarSum
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (signature : frame.quotient → Nat × Bool)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    let shooters := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
    ((subtypeListing (predicateListing shooters.elements shooters.complete)
      (fun inherited => (∃ a,inherited a) ↔ (signature q).2=true)).elements.map (fun profile =>
      standaloneSelfcoreLift ((signature q).1-bitValue (signature q).2)
        (subtypeListing shooters profile.val).elements.length
        (subtypeListing shooters (fun a => ¬ profile.val a)).elements.length)).sum
  else 1

noncomputable def markedTowerFiniteCompatibleSignatureChildScalarSum
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (signature : frame.quotient → Nat × Bool) : Int :=
  ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
    (frame.vertices.elements.map (markedTowerFiniteSignatureCellScalarSum fuel vertices frame marks signature children.val)).prod)).sum

section AllocatedProfileCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)

noncomputable def markedTowerPhysicalAllocatedFiniteShooterLabels
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (otherFat : MarkedTowerPhysicalCellFat (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) q) :
    LabelIso (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat)
      (MarkedTowerFiniteReturnedShooters fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks
        ((markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation).forward children) q otherFat) :=
  markedSubtypeLabels (markedTowerPhysicalAllocationPointedCellLabels vertices frame marks allocation q).val _ _
    (fun a => (marked_tower_physical_allocated_ENTIRE_ALL_child_graph fuel vertices frame marks allocation children q fat otherFat (some a) none).symm)

theorem marked_tower_physical_allocated_ENTIRE_ALL_signature_cell_scalar_sum
    (signature : frame.quotient → Nat × Bool)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) :
    markedTowerFiniteSignatureCellScalarSum fuel vertices frame marks signature children q=
      markedTowerFiniteSignatureCellScalarSum fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks signature
        ((markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation).forward children) q := by
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
  let allocated := (markedTowerPhysicalAllocatedFiniteActualChildrenLabels fuel vertices frame marks allocation).forward children
  have fatLaw := marked_tower_physical_matched_ALL_fat_cells (markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation) q
  unfold markedTowerFiniteSignatureCellScalarSum
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · have otherFat : MarkedTowerPhysicalCellFat other q := fatLaw.mp fat
    rw [dite_eq_left fat,dite_eq_left otherFat]
    exact marked_tower_ENTIRE_inherited_profile_scalar_sum_relabel
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (markedTowerFiniteRootCellShootersListing fuel vertices other marks allocated q otherFat)
      (markedTowerPhysicalAllocatedFiniteShooterLabels fuel vertices frame marks allocation children q fat otherFat)
      (signature q).1 (signature q).2
  · have otherThin : ¬ MarkedTowerPhysicalCellFat other q := fun h => fat (fatLaw.mpr h)
    rw [dite_eq_right fat,dite_eq_right otherThin]

theorem marked_tower_physical_allocated_ENTIRE_compatible_signature_child_scalar_sum
    (signature : frame.quotient → Nat × Bool) :
    markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices frame marks signature=
      markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks signature := by
  unfold markedTowerFiniteCompatibleSignatureChildScalarSum
  let labels := markedTowerPhysicalAllocatedFiniteCompatibleChildrenLabels fuel vertices frame marks allocation
  apply weighted_sum_relabel_integer _ _ labels _ _
  intro children
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_physical_allocated_ENTIRE_ALL_signature_cell_scalar_sum fuel vertices frame marks allocation signature children.val q

end AllocatedProfileCensus

section LiteralFULLKeyAllocationCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)

noncomputable def markedTowerFiniteFULLKeyPhysicalSignature (q : frame.quotient) : Nat × Bool :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    let child := key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)
    (child.1.val,child.2)
  else (0,false)

theorem marked_tower_finite_ENTIRE_FULL_key_physical_signature_cell_scalar_sum
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) :
    markedTowerFiniteReturnedFULLKeyCellScalarSum fuel vertices frame marks indexing key children q=
      markedTowerFiniteSignatureCellScalarSum fuel vertices frame marks
        (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key) children q := by
  unfold markedTowerFiniteReturnedFULLKeyCellScalarSum markedTowerFiniteSignatureCellScalarSum
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · rw [dite_eq_left fat,dite_eq_left fat]
    unfold markedTowerFiniteFULLKeyPhysicalSignature
    rw [dite_eq_left fat]
    rfl
  · rw [dite_eq_right fat,dite_eq_right fat]

theorem marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum :
    markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key=
      markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices frame marks
        (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key) := by
  unfold markedTowerFiniteReturnedFULLKeyChildScalarSum markedTowerFiniteCompatibleSignatureChildScalarSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro children _
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_ENTIRE_FULL_key_physical_signature_cell_scalar_sum fuel vertices frame marks indexing key children.val q

theorem marked_tower_physical_allocated_ENTIRE_literal_FULL_key_compatible_profile_census
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key=
      markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks
        (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key) :=
  (marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum fuel vertices frame marks indexing key).trans
    (marked_tower_physical_allocated_ENTIRE_compatible_signature_child_scalar_sum fuel vertices frame marks allocation
      (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key))

theorem marked_tower_physical_ENTIRE_label_entry_literal_FULL_key_weighted_profile_factor_count :
    ((markedTowerPhysicalAllocationFiniteCompatibleChildrenListing fuel vertices frame marks).elements.map (fun stock =>
      ((markedTowerPhysicalAllocatedLevelFrame vertices frame marks stock.fst).vertices.elements.map
        (markedTowerFiniteSignatureCellScalarSum fuel vertices
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks stock.fst) marks
          (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key) stock.snd.val)).prod)).sum=
      (((boolListing.elements.map (fun color =>
        Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
          (frame.vertices.elements.map (fun q => Factorial
            (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
              (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
      ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
        selectionSize (subtypeListing vertices (fun a => frame.owner a=q.val)).elements
          (fun a => decide (marks a.val)=decide (marks (frame.entry q.val))))).prod : Nat) : Int) *
      markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key := by
  unfold markedTowerPhysicalAllocationFiniteCompatibleChildrenListing
  rw [weighted_sigma_sum_integer]
  change ((markedTowerPhysicalLabelAllocationListing vertices frame marks).elements.map (fun allocation =>
    markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks
      (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key))).sum=_
  have terms : (fun allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks =>
      markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks
        (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key))=
      (fun _ => markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key) := by
    funext allocation
    exact (marked_tower_physical_allocated_ENTIRE_literal_FULL_key_compatible_profile_census fuel vertices frame marks indexing key allocation).symm
  rw [terms,finite_listing_constant_integer,Int.mul_comm,
    marked_tower_physical_ENTIRE_label_allocation_cell_factor_count]

end LiteralFULLKeyAllocationCensus
end ReducibleFlow.Formal

/-! Actual numeric physical shape profiles, BOTH allocation/naming inverses,
exact unframed profile multiplicity and compatible literal FULL-key weights.
The varying whole profile census and SOURCE/cache/PROGRAM joins remain open. -/
namespace ReducibleFlow.Formal
open Classical
universe u v
variable {C : Type u}

/- A numeric cell profile retains the distinguished root, the entry color,
   and both actual non-header physical color populations. -/
noncomputable def markedTowerPhysicalOwnerEntryProfile {Q : Type u}
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (owner : C → Q) (entry : Q → C) (root : Q) (q : Q) : Bool × Bool × Nat × Nat :=
  (decide (q=root),decide (marks (entry q)),
    (tagFiberListing (subtypeListing vertices (fun a => a≠header ∧ decide (marks a)=false))
      (fun a => owner a.val) q).elements.length,
    (tagFiberListing (subtypeListing vertices (fun a => a≠header ∧ decide (marks a)=true))
      (fun a => owner a.val) q).elements.length)

noncomputable def markedTowerPhysicalSlotProfile
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :=
  markedTowerPhysicalOwnerEntryProfile vertices (frame.entry frame.root) marks frame.owner frame.entry frame.root

noncomputable def markedTowerFiniteEntryShapeSlotProfile
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (shape : MarkedTowerFiniteEntryShape C) :=
  markedTowerPhysicalOwnerEntryProfile vertices header marks
    (fun a => (⟨shape.fst.val a,shape.fst.property a⟩ : MarkedTowerFiniteEntrySlot shape.fst))
    Subtype.val shape.snd.val

/- This listing enumerates arbitrary inverse function pairs on the two actual
   finite carriers; it does not use an allocation or a chosen base bijection. -/
noncomputable def markedTowerFiniteBetweenLabelsListing {Q : Type u} {R : Type v}
    (source : FiniteListing Q) (target : FiniteListing R) : FiniteListing (LabelIso Q R) := by
  let pairs := subtypeListing
    (productListing (generalPiListing source (fun _ => target))
      (generalPiListing target (fun _ => source)))
    (fun pair => (∀ q,pair.2 (pair.1 q)=q) ∧ (∀ r,pair.1 (pair.2 r)=r))
  let forward := fun pair : {pair : (Q → R) × (R → Q) //
      (∀ q,pair.2 (pair.1 q)=q) ∧ (∀ r,pair.1 (pair.2 r)=r)} =>
    (⟨pair.val.1,pair.val.2,pair.property.1,pair.property.2⟩ : LabelIso Q R)
  exact listingFromCover (pairs.elements.map forward) (fun labels =>
    List.mem_map.mpr ⟨⟨(labels.forward,labels.backward),labels.left_inverse,labels.right_inverse⟩,
      pairs.complete _,by cases labels; rfl⟩)

section PhysicalShapeProfiles
variable (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

abbrev MarkedTowerPhysicalProfileNamedShape :=
  Sigma (fun shape : {shape : MarkedTowerFiniteEntryShape C // shape.snd.val.val=frame.entry frame.root} =>
    ColoredLabelIso (markedTowerPhysicalSlotProfile vertices frame marks)
      (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape.val))

noncomputable def markedTowerPhysicalProfileShapeNamesListing
    (shape : MarkedTowerFiniteEntryShape C) :=
  subtypeListing (markedTowerFiniteBetweenLabelsListing frame.vertices
    (subtypeListing vertices (fun a => shape.fst.val a=a)))
    (fun labels => ∀ q,markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape
      (labels.forward q)=markedTowerPhysicalSlotProfile vertices frame marks q)

noncomputable def markedTowerPhysicalProfileNamedShapeListing :
    FiniteListing (MarkedTowerPhysicalProfileNamedShape vertices frame marks) :=
  sigmaListing (subtypeListing (markedTowerFiniteEntryShapeListing vertices)
    (fun shape => shape.snd.val.val=frame.entry frame.root))
    (fun shape => markedTowerPhysicalProfileShapeNamesListing vertices frame marks shape.val)

noncomputable def markedTowerPhysicalAllocationEntryShape
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) : MarkedTowerFiniteEntryShape C :=
  markedTowerFiniteEntryLevelShape
    (markedTowerPhysicalFrameFiniteEntryLevel (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation))

noncomputable def markedTowerPhysicalAllocationEntryShapeLabels
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    LabelIso frame.quotient (MarkedTowerFiniteEntrySlot
      (markedTowerPhysicalAllocationEntryShape vertices frame marks allocation).fst) :=
  markedTowerPhysicalEntryPointLabels (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation)

public theorem allocation_entry_injective
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) {q r : frame.quotient}
    (same : allocation.entry q=allocation.entry r) : q=r :=
  (allocation.entryIn q).symm.trans ((congrArg allocation.owner same).trans (allocation.entryIn r))

public theorem allocation_shape_pool_count
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (color : Bool) (q : frame.quotient) :
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
      (fun a => (⟨(markedTowerPhysicalAllocationEntryShape vertices frame marks allocation).fst.val a.val,
        (markedTowerPhysicalAllocationEntryShape vertices frame marks allocation).fst.property a.val⟩ :
          MarkedTowerFiniteEntrySlot (markedTowerPhysicalAllocationEntryShape vertices frame marks allocation).fst))
      ((markedTowerPhysicalAllocationEntryShapeLabels vertices frame marks allocation).forward q)).elements.length=
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
      (fun a => allocation.owner a.val) q).elements.length := by
  let labels := markedSubtypeLabels
    (LabelIso.identity {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color})
    (fun a => allocation.owner a.val=q)
    (fun a => (⟨(markedTowerPhysicalAllocationEntryShape vertices frame marks allocation).fst.val a.val,
      (markedTowerPhysicalAllocationEntryShape vertices frame marks allocation).fst.property a.val⟩ :
        MarkedTowerFiniteEntrySlot (markedTowerPhysicalAllocationEntryShape vertices frame marks allocation).fst)=
      (markedTowerPhysicalAllocationEntryShapeLabels vertices frame marks allocation).forward q) (fun a => by
    change _ ↔ allocation.owner a.val=q
    constructor
    · intro same
      exact allocation_entry_injective vertices frame marks allocation (congrArg Subtype.val same)
    · intro same
      exact Subtype.ext (congrArg allocation.entry same))
  exact bijection_listing_length _ _ labels.backward labels.forward labels.right_inverse labels.left_inverse

theorem marked_tower_physical_allocation_ENTIRE_entry_shape_profile
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (q : frame.quotient) :
    markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks
      (markedTowerPhysicalAllocationEntryShape vertices frame marks allocation)
      ((markedTowerPhysicalAllocationEntryShapeLabels vertices frame marks allocation).forward q)=
    markedTowerPhysicalSlotProfile vertices frame marks q := by
  have root : (markedTowerPhysicalAllocationEntryShapeLabels vertices frame marks allocation).forward q=
      (markedTowerPhysicalAllocationEntryShape vertices frame marks allocation).snd.val ↔ q=frame.root :=
    ⟨fun same => label_iso_injective (markedTowerPhysicalAllocationEntryShapeLabels vertices frame marks allocation) same,
      fun same => congrArg (markedTowerPhysicalAllocationEntryShapeLabels vertices frame marks allocation).forward same⟩
  have entry : decide (marks (allocation.entry q))=decide (marks (frame.entry q)) := by
    by_cases proper : q≠frame.root
    · exact allocation.entryColor q proper
    · have same : q=frame.root := Classical.not_not.mp proper
      rw [same,allocation.headerEntry]
  apply Prod.ext
  · exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (propext root)
  · apply Prod.ext
    · exact entry
    · apply Prod.ext
      · exact (allocation_shape_pool_count vertices frame marks allocation false q).trans (allocation.populations false q).symm
      · exact (allocation_shape_pool_count vertices frame marks allocation true q).trans (allocation.populations true q).symm

noncomputable def markedTowerPhysicalAllocationToProfileShape
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    MarkedTowerPhysicalProfileNamedShape vertices frame marks :=
  ⟨⟨markedTowerPhysicalAllocationEntryShape vertices frame marks allocation,allocation.headerEntry⟩,
    markedTowerPhysicalAllocationEntryShapeLabels vertices frame marks allocation,
    marked_tower_physical_allocation_ENTIRE_entry_shape_profile vertices frame marks allocation⟩

public theorem profile_shape_root
    (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks) :
    shape.snd.val.forward frame.root=shape.fst.val.snd.val := by
  have same := congrArg Prod.fst (shape.snd.property frame.root)
  simpa only [markedTowerPhysicalOwnerEntryProfile,markedTowerPhysicalSlotProfile,
    markedTowerFiniteEntryShapeSlotProfile,decide_true,decide_eq_true_eq] using same

public theorem profile_shape_count (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks)
    (color : Bool) (q : frame.quotient) :
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
      (fun a => (⟨shape.fst.val.fst.val a.val,shape.fst.val.fst.property a.val⟩ :
        MarkedTowerFiniteEntrySlot shape.fst.val.fst)) (shape.snd.val.forward q)).elements.length=
    (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
      (fun a => frame.owner a.val) q).elements.length := by
  cases color with
  | false => exact congrArg (fun x => x.2.2.1) (shape.snd.property q)
  | true => exact congrArg (fun x => x.2.2.2) (shape.snd.property q)

noncomputable def markedTowerPhysicalProfileShapeToAllocation
    (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks) :
    MarkedTowerPhysicalLabelAllocation vertices frame marks where
  owner a := shape.snd.val.backward ⟨shape.fst.val.fst.val a,shape.fst.val.fst.property a⟩
  entry q := (shape.snd.val.forward q).val
  headerOwner := by
    have same : (⟨shape.fst.val.fst.val (frame.entry frame.root),shape.fst.val.fst.property _⟩ :
        MarkedTowerFiniteEntrySlot shape.fst.val.fst)=shape.fst.val.snd.val := by
      apply Subtype.ext
      exact (congrArg shape.fst.val.fst.val shape.fst.property.symm).trans shape.fst.val.snd.val.property
    rw [same,← profile_shape_root vertices frame marks shape,shape.snd.val.left_inverse]
  headerEntry := (congrArg Subtype.val (profile_shape_root vertices frame marks shape)).trans shape.fst.property
  entryIn q := by
    have same : (⟨shape.fst.val.fst.val (shape.snd.val.forward q).val,shape.fst.val.fst.property _⟩ :
        MarkedTowerFiniteEntrySlot shape.fst.val.fst)=shape.snd.val.forward q :=
      Subtype.ext (shape.snd.val.forward q).property
    rw [same,shape.snd.val.left_inverse]
  entryColor q _ := congrArg (fun x => x.2.1) (shape.snd.property q)
  populations color q := by
    let labels := markedSubtypeLabels (LabelIso.identity {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color})
      (fun a => (⟨shape.fst.val.fst.val a.val,shape.fst.val.fst.property a.val⟩ : MarkedTowerFiniteEntrySlot shape.fst.val.fst)=shape.snd.val.forward q)
      (fun a => shape.snd.val.backward ⟨shape.fst.val.fst.val a.val,shape.fst.val.fst.property a.val⟩=q) (fun a => by
      change shape.snd.val.backward ⟨shape.fst.val.fst.val a.val,shape.fst.val.fst.property a.val⟩=q ↔ _
      exact ⟨fun same => (shape.snd.val.right_inverse _).symm.trans (congrArg shape.snd.val.forward same),
        fun same => (congrArg shape.snd.val.backward same).trans (shape.snd.val.left_inverse q)⟩)
    have count := bijection_listing_length
      (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
        (fun a => (⟨shape.fst.val.fst.val a.val,shape.fst.val.fst.property a.val⟩ : MarkedTowerFiniteEntrySlot shape.fst.val.fst)) (shape.snd.val.forward q))
      (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
        (fun a => shape.snd.val.backward ⟨shape.fst.val.fst.val a.val,shape.fst.val.fst.property a.val⟩) q)
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    exact (profile_shape_count vertices frame marks shape color q).symm.trans count

theorem marked_tower_physical_ENTIRE_allocation_profile_shape_inverse
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    markedTowerPhysicalProfileShapeToAllocation vertices frame marks
      (markedTowerPhysicalAllocationToProfileShape vertices frame marks allocation)=allocation := by
  apply marked_tower_physical_label_allocation_ENTIRE_ext vertices frame marks
  · funext a
    exact allocation.entryIn (allocation.owner a)
  · rfl

theorem marked_tower_physical_ENTIRE_profile_named_shape_ext
    (first second : MarkedTowerPhysicalProfileNamedShape vertices frame marks)
    (owners : first.fst.val.fst.val=second.fst.val.fst.val)
    (entries : ∀ q,(first.snd.val.forward q).val=(second.snd.val.forward q).val) : first=second := by
  rcases first with ⟨⟨⟨firstOwner,firstRoot⟩,firstHeader⟩,firstNames⟩
  rcases second with ⟨⟨⟨secondOwner,secondRoot⟩,secondHeader⟩,secondNames⟩
  have own : firstOwner=secondOwner := Subtype.ext owners
  cases own
  have roots : firstRoot=secondRoot := Subtype.ext (Subtype.ext (firstHeader.trans secondHeader.symm))
  cases roots
  have names : firstNames=secondNames := by
    apply Subtype.ext
    apply label_iso_ext
    intro q
    exact Subtype.ext (entries q)
  cases names
  rfl

theorem marked_tower_physical_ENTIRE_profile_shape_allocation_inverse
    (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks) :
    markedTowerPhysicalAllocationToProfileShape vertices frame marks
      (markedTowerPhysicalProfileShapeToAllocation vertices frame marks shape)=shape := by
  apply marked_tower_physical_ENTIRE_profile_named_shape_ext vertices frame marks
  · funext a
    exact congrArg Subtype.val (shape.snd.val.right_inverse _)
  · intro q
    rfl

noncomputable def markedTowerPhysicalAllocationProfileShapeLabels :
    LabelIso (MarkedTowerPhysicalLabelAllocation vertices frame marks)
      (MarkedTowerPhysicalProfileNamedShape vertices frame marks) where
  forward := markedTowerPhysicalAllocationToProfileShape vertices frame marks
  backward := markedTowerPhysicalProfileShapeToAllocation vertices frame marks
  left_inverse := marked_tower_physical_ENTIRE_allocation_profile_shape_inverse vertices frame marks
  right_inverse := marked_tower_physical_ENTIRE_profile_shape_allocation_inverse vertices frame marks

end PhysicalShapeProfiles
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}
section PhysicalShapeCensus
variable (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

noncomputable def markedTowerPhysicalSlotAllocationFactor : Nat :=
  (boolListing.elements.map (fun color =>
    Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
      (frame.vertices.elements.map (fun q => Factorial
        (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
          (fun a => frame.owner a.val) q).elements.length)).prod)).prod *
  ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map (fun q =>
    selectionSize (subtypeListing vertices (fun a => frame.owner a=q.val)).elements
      (fun a => decide (marks a.val)=decide (marks (frame.entry q.val))))).prod

theorem marked_tower_physical_ENTIRE_profile_named_shape_count :
    (markedTowerPhysicalProfileNamedShapeListing vertices frame marks).elements.length=
      markedTowerPhysicalSlotAllocationFactor vertices frame marks := by
  let labels := markedTowerPhysicalAllocationProfileShapeLabels vertices frame marks
  have same := bijection_listing_length (markedTowerPhysicalLabelAllocationListing vertices frame marks)
    (markedTowerPhysicalProfileNamedShapeListing vertices frame marks)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have counted := marked_tower_physical_ENTIRE_label_allocation_cell_factor_count vertices frame marks
  rw [cardinality_from_listing _ (markedTowerPhysicalLabelAllocationListing vertices frame marks)] at counted
  exact same.symm.trans counted

abbrev MarkedTowerPhysicalProfileShape :=
  {shape : {shape : MarkedTowerFiniteEntryShape C // shape.snd.val.val=frame.entry frame.root} //
    Nonempty (ColoredLabelIso (markedTowerPhysicalSlotProfile vertices frame marks)
      (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape.val))}

theorem marked_tower_physical_ENTIRE_profile_shape_iff_numeric_histograms
    (shape : {shape : MarkedTowerFiniteEntryShape C // shape.snd.val.val=frame.entry frame.root}) :
    Nonempty (ColoredLabelIso (markedTowerPhysicalSlotProfile vertices frame marks)
      (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape.val)) ↔
    ∀ profile : Bool × Bool × Nat × Nat,
      (tagFiberListing frame.vertices (markedTowerPhysicalSlotProfile vertices frame marks) profile).elements.length=
        (tagFiberListing (subtypeListing vertices (fun a => shape.val.fst.val a=a))
          (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape.val) profile).elements.length :=
  colored_labels_exist_iff_sizes frame.vertices
    (subtypeListing vertices (fun a => shape.val.fst.val a=a)) _ _

noncomputable def markedTowerPhysicalProfileShapeListing :
    FiniteListing (MarkedTowerPhysicalProfileShape vertices frame marks) :=
  subtypeListing (subtypeListing (markedTowerFiniteEntryShapeListing vertices)
    (fun shape => shape.snd.val.val=frame.entry frame.root)) _

def markedTowerPhysicalProfileShapeNameSplitLabels :
    LabelIso (MarkedTowerPhysicalProfileNamedShape vertices frame marks)
      (Sigma (fun shape : MarkedTowerPhysicalProfileShape vertices frame marks =>
        ColoredLabelIso (markedTowerPhysicalSlotProfile vertices frame marks)
          (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape.val.val))) where
  forward shape := ⟨⟨shape.fst,⟨shape.snd⟩⟩,shape.snd⟩
  backward shape := ⟨shape.fst.val,shape.snd⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def markedTowerPhysicalProfileSlotImageTag :=
  finiteTagImageTag (markedTowerPhysicalSlotProfile vertices frame marks)

noncomputable def markedTowerPhysicalProfileSlotImageListing :=
  finiteTagImageListing frame.vertices (markedTowerPhysicalSlotProfile vertices frame marks)

def markedTowerPhysicalProfilePermutationImageLabels :
    LabelIso (ColoredPermutation (markedTowerPhysicalSlotProfile vertices frame marks))
      (ColoredPermutation (markedTowerPhysicalProfileSlotImageTag vertices frame marks)) where
  forward labels := ⟨labels.val,fun q => Subtype.ext (labels.property q)⟩
  backward labels := ⟨labels.val,fun q => congrArg Subtype.val (labels.property q)⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def markedTowerPhysicalProfileNamingFactor : Nat :=
  ((markedTowerPhysicalProfileSlotImageListing vertices frame marks).elements.map (fun profile =>
    Factorial (tagFiberListing frame.vertices
      (markedTowerPhysicalProfileSlotImageTag vertices frame marks) profile).elements.length)).prod

theorem marked_tower_physical_ENTIRE_profile_permutation_factor :
    (coloredPermutationListing frame.vertices (markedTowerPhysicalSlotProfile vertices frame marks)).elements.length=
      markedTowerPhysicalProfileNamingFactor vertices frame marks := by
  let labels := markedTowerPhysicalProfilePermutationImageLabels vertices frame marks
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (colored_permutation_factorial_product frame.vertices
      (markedTowerPhysicalProfileSlotImageListing vertices frame marks)
      (markedTowerPhysicalProfileSlotImageTag vertices frame marks))

theorem marked_tower_physical_ENTIRE_profile_naming_fiber_count
    (shape : MarkedTowerPhysicalProfileShape vertices frame marks) :
    (markedTowerPhysicalProfileShapeNamesListing vertices frame marks shape.val.val).elements.length=
      markedTowerPhysicalProfileNamingFactor vertices frame marks := by
  let base := Classical.choice shape.property
  let labels := coloredLabelIsoBaseLabels (markedTowerPhysicalSlotProfile vertices frame marks)
    (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape.val.val) base
  exact (bijection_listing_length
    (coloredPermutationListing frame.vertices (markedTowerPhysicalSlotProfile vertices frame marks))
    (markedTowerPhysicalProfileShapeNamesListing vertices frame marks shape.val.val)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).symm.trans
      (marked_tower_physical_ENTIRE_profile_permutation_factor vertices frame marks)

theorem marked_tower_physical_ENTIRE_profile_naming_factor_positive :
    0<markedTowerPhysicalProfileNamingFactor vertices frame marks := by
  rw [← marked_tower_physical_ENTIRE_profile_permutation_factor vertices frame marks]
  exact finite_listing_positive _ ⟨LabelIso.identity _,fun _ => rfl⟩

theorem marked_tower_physical_ENTIRE_profile_shape_naming_product :
    (markedTowerPhysicalProfileShapeListing vertices frame marks).elements.length *
      markedTowerPhysicalProfileNamingFactor vertices frame marks=
        markedTowerPhysicalSlotAllocationFactor vertices frame marks := by
  let stock := sigmaListing (markedTowerPhysicalProfileShapeListing vertices frame marks)
    (fun shape => markedTowerPhysicalProfileShapeNamesListing vertices frame marks shape.val.val)
  let labels := markedTowerPhysicalProfileShapeNameSplitLabels vertices frame marks
  have same := bijection_listing_length (markedTowerPhysicalProfileNamedShapeListing vertices frame marks)
    stock labels.forward labels.backward labels.left_inverse labels.right_inverse
  have count := cardinality_sigma (markedTowerPhysicalProfileShapeListing vertices frame marks)
    (fun shape => ⟨markedTowerPhysicalProfileShapeNamesListing vertices frame marks shape.val.val⟩) ⟨stock⟩
  rw [cardinality_from_listing _ stock] at count
  have fibers : ∀ shape : MarkedTowerPhysicalProfileShape vertices frame marks,
      finiteCardinality ⟨markedTowerPhysicalProfileShapeNamesListing vertices frame marks shape.val.val⟩=
        markedTowerPhysicalProfileNamingFactor vertices frame marks := by
    intro shape
    exact (cardinality_from_listing _ (markedTowerPhysicalProfileShapeNamesListing vertices frame marks shape.val.val)).trans
      (marked_tower_physical_ENTIRE_profile_naming_fiber_count vertices frame marks shape)
  simp only [fibers] at count
  rw [sum_map_constant] at count
  exact count.symm.trans (same.symm.trans
    (marked_tower_physical_ENTIRE_profile_named_shape_count vertices frame marks))

theorem marked_tower_physical_ENTIRE_unframed_profile_shape_multinomial_count :
    (markedTowerPhysicalProfileShapeListing vertices frame marks).elements.length=
      markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        markedTowerPhysicalProfileNamingFactor vertices frame marks := by
  rw [← marked_tower_physical_ENTIRE_profile_shape_naming_product vertices frame marks]
  exact (Nat.mul_div_cancel _ (marked_tower_physical_ENTIRE_profile_naming_factor_positive vertices frame marks)).symm

abbrev MarkedTowerFiniteRootNativeProfileShape :=
  {shape : MarkedTowerFiniteNativeShape vertices (frame.entry frame.root) marks none //
    Nonempty (ColoredLabelIso (markedTowerPhysicalSlotProfile vertices frame marks)
      (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape.val))}

noncomputable def markedTowerFiniteRootNativeProfileShapeListing :
    FiniteListing (MarkedTowerFiniteRootNativeProfileShape vertices frame marks) :=
  subtypeListing (markedTowerFiniteNativeShapeListing vertices (frame.entry frame.root) marks none) _

def markedTowerFiniteRootNativeProfileShapeLabels :
    LabelIso (MarkedTowerFiniteRootNativeProfileShape vertices frame marks)
      (MarkedTowerPhysicalProfileShape vertices frame marks) where
  forward shape := ⟨⟨shape.val.val,shape.val.property.1⟩,shape.property⟩
  backward shape := ⟨⟨shape.val.val,shape.val.property,
    marked_tower_physical_ENTIRE_no_return_slot_colors (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks⟩,
      shape.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem marked_tower_physical_ENTIRE_original_root_native_profile_shape_multinomial_count :
    (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.length=
      markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        markedTowerPhysicalProfileNamingFactor vertices frame marks := by
  let labels := markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks
  exact (bijection_listing_length
    (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks)
    (markedTowerPhysicalProfileShapeListing vertices frame marks)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (marked_tower_physical_ENTIRE_unframed_profile_shape_multinomial_count vertices frame marks)

/- The named frame is assembled from the independent shape and its naming;
   no graph extraction/source inverse is used to define it. -/
noncomputable def markedTowerPhysicalProfileNamedShapeFrame
    (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks) : MarkedTowerPhysicalLevelFrame C :=
  markedTowerPhysicalAllocatedLevelFrame vertices frame marks
    (markedTowerPhysicalProfileShapeToAllocation vertices frame marks shape)

noncomputable def markedTowerPhysicalProfileNamedShapeCoordinates
    (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks) :
    MarkedTowerPhysicalFrameCoordinates (LabelIso.identity C)
      (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape)
      (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) where
  quotient := shape.snd.val
  root := by
    change shape.snd.val.forward frame.root=shape.fst.val.snd.val
    have same := congrArg Prod.fst (shape.snd.property frame.root)
    simpa only [markedTowerPhysicalOwnerEntryProfile,markedTowerPhysicalSlotProfile,
      markedTowerFiniteEntryShapeSlotProfile,decide_true,decide_eq_true_eq] using same
  owner a := shape.snd.val.right_inverse _
  entry _ := rfl

noncomputable def markedTowerPhysicalProfileNamedCompatibleChildrenListing (fuel : Nat) :=
  sigmaListing (markedTowerPhysicalProfileNamedShapeListing vertices frame marks) (fun shape =>
    markedTowerFiniteRootIndependentChildrenListing fuel vertices
      (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape) marks)

/- ALL actual compatible children remain in each physical shape's weighted
   stock; the FULL-key profile is placed on the independently named slots. -/
theorem marked_tower_physical_ENTIRE_profile_shapes_literal_FULL_key_weighted_census
    (fuel : Nat) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) :
    ((markedTowerPhysicalProfileNamedCompatibleChildrenListing vertices frame marks fuel).elements.map (fun stock =>
      ((markedTowerPhysicalProfileNamedShapeFrame vertices frame marks stock.fst).vertices.elements.map
        (markedTowerFiniteSignatureCellScalarSum fuel vertices
          (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks stock.fst) marks
          (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key) stock.snd.val)).prod)).sum=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int) *
        markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key := by
  unfold markedTowerPhysicalProfileNamedCompatibleChildrenListing
  rw [weighted_sigma_sum_integer]
  let labels := markedTowerPhysicalAllocationProfileShapeLabels vertices frame marks
  have same := weighted_sum_relabel_integer
    (markedTowerPhysicalLabelAllocationListing vertices frame marks)
    (markedTowerPhysicalProfileNamedShapeListing vertices frame marks) labels
    (fun allocation => markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks
      (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key))
    (fun shape => markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices
      (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape) marks
      (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key)) (by
        intro allocation
        unfold markedTowerPhysicalProfileNamedShapeFrame
        change _ = markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks
            (markedTowerPhysicalProfileShapeToAllocation vertices frame marks
              (markedTowerPhysicalAllocationToProfileShape vertices frame marks allocation))) marks _
        rw [marked_tower_physical_ENTIRE_allocation_profile_shape_inverse])
  change ((markedTowerPhysicalProfileNamedShapeListing vertices frame marks).elements.map
    (fun shape => markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices
      (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape) marks
      (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key))).sum=_
  rw [← same]
  have original := marked_tower_physical_ENTIRE_label_entry_literal_FULL_key_weighted_profile_factor_count
    fuel vertices frame marks indexing key
  unfold markedTowerPhysicalAllocationFiniteCompatibleChildrenListing at original
  rw [weighted_sigma_sum_integer] at original
  exact original

end PhysicalShapeCensus
end ReducibleFlow.Formal

/-! FR464: Actual entry-point normalization of the ENTIRE compatible
recursive population, ALL literal FULL keys/indexings and BOTH profile/child
naming divisions, including the actual original root graph profile census.
Numeric profile aggregation/routed recurrence and SOURCE/cache/PROGRAM remain open. -/

namespace ReducibleFlow.Formal
open Classical
universe u

section IdentityPhysicalFrameTransport
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (first second : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (coords : MarkedTowerPhysicalFrameCoordinates (LabelIso.identity C) first second)

theorem marked_tower_physical_identity_frame_ENTIRE_cell_entry (q : first.quotient) :
    (markedTowerPhysicalMatchedCellLabels coords q).forward ⟨first.entry q,first.entryIn q⟩=
      ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩ :=
  Subtype.ext (coords.entry q).symm

noncomputable def markedTowerPhysicalIdentityFrameFiniteChildLabels (q : first.quotient) :
    LabelIso
      (MarkedTowerFiniteIndependentNativePopulation fuel
        (optionListing (subtypeListing vertices (fun a => first.owner a=q)))
        (some ⟨first.entry q,first.entryIn q⟩) (markedTowerFiniteNativeChildMarks first marks q) (some none))
      (MarkedTowerFiniteIndependentNativePopulation fuel
        (optionListing (subtypeListing vertices (fun a => second.owner a=coords.quotient.forward q)))
        (some ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩)
        (markedTowerFiniteNativeChildMarks second marks (coords.quotient.forward q)) (some none)) := by
  let cell := markedTowerPhysicalMatchedCellLabels coords q
  let labels := protectedOptionLabels cell
  have point := marked_tower_physical_identity_frame_ENTIRE_cell_entry first second coords q
  have marked : ∀ v,markedTowerFiniteNativeChildMarks first marks q v ↔
      markedTowerFiniteNativeChildMarks second marks (coords.quotient.forward q) (labels.forward v) := by
    intro v
    cases v with
    | none => exact Iff.rfl
    | some a =>
      change (marks a.val ∧ a≠⟨first.entry q,first.entryIn q⟩) ↔
        (marks (cell.forward a).val ∧ cell.forward a≠⟨second.entry (coords.quotient.forward q),second.entryIn _⟩)
      rw [←point]
      exact and_congr Iff.rfl (not_congr ⟨congrArg cell.forward,label_iso_injective cell⟩)
  exact markedTowerFiniteNativePopulationRelabelLabels fuel _ _ labels _ _ _ _ (some none) (some none)
    (congrArg some point) marked rfl

theorem marked_tower_physical_identity_frame_finite_child_ENTIRE_graph (q : first.quotient)
    (child : MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => first.owner a=q)))
      (some ⟨first.entry q,first.entryIn q⟩) (markedTowerFiniteNativeChildMarks first marks q) (some none)) :
    let labels := protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q)
    let carried := (markedTowerPhysicalIdentityFrameFiniteChildLabels fuel vertices first second marks coords q).forward child
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
      (optionListing (subtypeListing vertices (fun a => first.owner a=q))) child.val) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => second.owner a=coords.quotient.forward q))) carried.val)
        (labels.forward a) (labels.forward b) := by
  dsimp only
  unfold markedTowerPhysicalIdentityFrameFiniteChildLabels
  exact marked_tower_finite_native_population_relabel_labels_ENTIRE_graph fuel _ _ _ _ _ _ _ _ _ _ _ _ child

noncomputable def markedTowerPhysicalIdentityFrameFatLabels :
    LabelIso {q : first.quotient // MarkedTowerPhysicalCellFat first q}
      {q : second.quotient // MarkedTowerPhysicalCellFat second q} :=
  markedSubtypeLabels coords.quotient (MarkedTowerPhysicalCellFat first) (MarkedTowerPhysicalCellFat second)
    (fun q => (marked_tower_physical_matched_ALL_fat_cells coords q).symm)

noncomputable def markedTowerPhysicalIdentityFrameFiniteChildrenLabels :
    LabelIso (MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks)
      (MarkedTowerFiniteNativeRecursiveChildren fuel vertices second marks) := by
  let slots := markedTowerPhysicalIdentityFrameFatLabels first second coords
  let fiber := fun q : {q : second.quotient // MarkedTowerPhysicalCellFat second q} =>
    MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => second.owner a=q.val)))
      (some ⟨second.entry q.val,second.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks second marks q.val) (some none)
  let fibers := dependentPiFiberwiseLabels _ _ (fun q : {q : first.quotient // MarkedTowerPhysicalCellFat first q} =>
    markedTowerPhysicalIdentityFrameFiniteChildLabels fuel vertices first second marks coords q.val)
  exact fibers.trans (dependentPiReindexLabels slots fiber).symm

theorem marked_tower_physical_identity_frame_ENTIRE_ALL_child_graph
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks)
    (q : first.quotient) (fat : MarkedTowerPhysicalCellFat first q)
    (otherFat : MarkedTowerPhysicalCellFat second (coords.quotient.forward q)) :
    let carried := (markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children
    let labels := protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q)
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices first marks children q fat) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices second marks carried
        (coords.quotient.forward q) otherFat) (labels.forward a) (labels.forward b) := by
  dsimp only
  have law := marked_tower_physical_identity_frame_finite_child_ENTIRE_graph fuel vertices first second marks coords q (children ⟨q,fat⟩)
  have selected : ((markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children)
      ⟨coords.quotient.forward q,otherFat⟩=
      (markedTowerPhysicalIdentityFrameFiniteChildLabels fuel vertices first second marks coords q).forward (children ⟨q,fat⟩) := by
    have same := congrArg (fun f => f ⟨q,fat⟩)
      ((dependentPiReindexLabels (markedTowerPhysicalIdentityFrameFatLabels first second coords)
        (fun r => MarkedTowerFiniteIndependentNativePopulation fuel
          (optionListing (subtypeListing vertices (fun a => second.owner a=r.val)))
          (some ⟨second.entry r.val,second.entryIn r.val⟩) (markedTowerFiniteNativeChildMarks second marks r.val) (some none))).right_inverse
        ((dependentPiFiberwiseLabels _ _ (fun r : {q : first.quotient // MarkedTowerPhysicalCellFat first q} =>
          markedTowerPhysicalIdentityFrameFiniteChildLabels fuel vertices first second marks coords r.val)).forward children))
    exact same
  unfold markedTowerFiniteRootDecodedChildren
  rw [selected]
  exact law


noncomputable def markedTowerPhysicalIdentityFrameFiniteInternalGraphIso
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks) :
    GraphIso (markedTowerPhysicalTreeInternal first (markedTowerFiniteRootDecodedChildren fuel vertices first marks children))
      (markedTowerPhysicalTreeInternal second (markedTowerFiniteRootDecodedChildren fuel vertices second marks
        ((markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children))) := by
  let carried := (markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children
  let decoded := markedTowerFiniteRootDecodedChildren fuel vertices first marks children
  let nested := markedTowerFiniteRootDecodedChildren fuel vertices second marks carried
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_⟩
  intro a b
  constructor
  · rintro ⟨q,ha,hb,fat,edge⟩
    have otherFat := (marked_tower_physical_matched_ALL_fat_cells coords q).mp fat
    have law := marked_tower_physical_identity_frame_ENTIRE_ALL_child_graph fuel vertices first second marks coords children
      q fat otherFat (some ⟨a,ha⟩) (some ⟨b,hb⟩)
    exact (marked_tower_physical_tree_internal_ALL_cell_edges second nested (coords.quotient.forward q) otherFat
      ((markedTowerPhysicalMatchedCellLabels coords q).forward ⟨a,ha⟩)
      ((markedTowerPhysicalMatchedCellLabels coords q).forward ⟨b,hb⟩)).mpr (law.mp edge)
  · intro edge
    obtain ⟨r,ha,hb,otherFat,arc⟩ := edge
    let q := coords.quotient.backward r
    have oldA : first.owner a=q := by
      apply label_iso_injective coords.quotient
      exact (coords.owner a).trans (ha.trans (coords.quotient.right_inverse r).symm)
    have oldB : first.owner b=q := by
      apply label_iso_injective coords.quotient
      exact (coords.owner b).trans (hb.trans (coords.quotient.right_inverse r).symm)
    have matchedFat : MarkedTowerPhysicalCellFat second (coords.quotient.forward q) := by
      change MarkedTowerPhysicalCellFat second (coords.quotient.forward (coords.quotient.backward r))
      rw [coords.quotient.right_inverse]
      exact otherFat
    have fat := (marked_tower_physical_matched_ALL_fat_cells coords q).mpr matchedFat
    have internal := (marked_tower_physical_tree_internal_ALL_cell_edges second nested (coords.quotient.forward q) matchedFat
      ((markedTowerPhysicalMatchedCellLabels coords q).forward ⟨a,oldA⟩)
      ((markedTowerPhysicalMatchedCellLabels coords q).forward ⟨b,oldB⟩)).mp ⟨r,ha,hb,otherFat,arc⟩
    exact ⟨q,oldA,oldB,fat,
      (marked_tower_physical_identity_frame_ENTIRE_ALL_child_graph fuel vertices first second marks coords children
        q fat matchedFat (some ⟨a,oldA⟩) (some ⟨b,oldB⟩)).mpr internal⟩

theorem marked_tower_physical_identity_frame_ENTIRE_root_children_compatibility_iff
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks) :
    MarkedTowerFiniteRootChildrenSpec fuel vertices first marks children ↔
      MarkedTowerFiniteRootChildrenSpec fuel vertices second marks
        ((markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children) := by
  let carried := (markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children
  let decoded := markedTowerFiniteRootDecodedChildren fuel vertices first marks children
  let nested := markedTowerFiniteRootDecodedChildren fuel vertices second marks carried
  have fatLaw := marked_tower_physical_matched_ALL_fat_cells coords
  have body (q : first.quotient) (fat : MarkedTowerPhysicalCellFat first q)
      (otherFat : MarkedTowerPhysicalCellFat second (coords.quotient.forward q)) :
      (Strong (fun a b => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
        Loopless (fun a b => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ∧
        T1T2Collapse (fun a b => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b)) ⟨first.entry q,first.entryIn q⟩) ↔
      (Strong (fun a b => markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat) (some a) (some b)) ∧
        Loopless (fun a b => markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat) (some a) (some b)) ∧
        T1T2Collapse (fun a b => markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat) (some a) (some b))
          ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩) := by
    let cell := markedTowerPhysicalMatchedCellLabels coords q
    let iso : GraphIso (fun a b => markedTowerPhysicalTreeRelation (decoded q fat) (some a) (some b))
        (fun a b => markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat) (some a) (some b)) :=
      ⟨cell.forward,cell.backward,cell.left_inverse,cell.right_inverse,
        fun a b => marked_tower_physical_identity_frame_ENTIRE_ALL_child_graph fuel vertices first second marks coords children q fat otherFat (some a) (some b)⟩
    exact marked_tower_cell_ENTIRE_body_relabel_iff (subtypeListing vertices (fun a => first.owner a=q))
      (subtypeListing vertices (fun a => second.owner a=coords.quotient.forward q)) iso _ _
      (marked_tower_physical_identity_frame_ENTIRE_cell_entry first second coords q)
  have fresh (q : first.quotient) (fat : MarkedTowerPhysicalCellFat first q)
      (otherFat : MarkedTowerPhysicalCellFat second (coords.quotient.forward q)) :
      (∀ a,markedTowerPhysicalTreeRelation (decoded q fat) none (some a) ↔ a=⟨first.entry q,first.entryIn q⟩) ↔
      (∀ a,markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat) none (some a) ↔
        a=⟨second.entry (coords.quotient.forward q),second.entryIn _⟩) :=
    marked_tower_cell_ENTIRE_fresh_row_relabel_iff (markedTowerPhysicalMatchedCellLabels coords q)
      (markedTowerPhysicalTreeRelation (decoded q fat)) (markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat)) _ _
      (marked_tower_physical_identity_frame_ENTIRE_cell_entry first second coords q)
      (marked_tower_physical_identity_frame_ENTIRE_ALL_child_graph fuel vertices first second marks coords children q fat otherFat)
  let iso := markedTowerPhysicalIdentityFrameFiniteInternalGraphIso fuel vertices first second marks coords children
  have region (q : first.quotient) : (fun a => first.owner (iso.backward a)=q)=
      (fun a => second.owner a=coords.quotient.forward q) := by
    funext a
    apply propext
    exact ⟨fun same => (coords.owner a).symm.trans (congrArg coords.quotient.forward same),
      fun same => label_iso_injective coords.quotient ((coords.owner a).trans same)⟩
  have point (q : first.quotient) : iso.forward (first.entry q)=second.entry (coords.quotient.forward q) :=
    (coords.entry q).symm
  have clean (q : first.quotient) :
      (∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal first decoded) (fun a => first.owner a=q) (first.entry q) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ↔
      (∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal second nested)
        (fun a => second.owner a=coords.quotient.forward q) (second.entry (coords.quotient.forward q)) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) := by
    constructor
    · intro condition
      have law := marked_tower_region_ENTIRE_clean_descents_relabel vertices iso (fun a => first.owner a=q)
        (first.entry q) marks marks (fun _ => Iff.rfl) condition
      rw [region q,point q] at law
      exact law
    · intro condition
      have reverseRegion : (fun a => second.owner (iso.forward a)=coords.quotient.forward q)=
          (fun a => first.owner a=q) := (region q).symm
      have reversePoint : iso.backward (second.entry (coords.quotient.forward q))=first.entry q := by
        rw [←point q,iso.left_inverse]
      have law := marked_tower_region_ENTIRE_clean_descents_relabel vertices iso.symm
        (fun a => second.owner a=coords.quotient.forward q) (second.entry (coords.quotient.forward q))
        marks marks (fun _ => Iff.rfl) condition
      change ∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal first decoded)
        (fun a => second.owner (iso.forward a)=coords.quotient.forward q)
        (iso.backward (second.entry (coords.quotient.forward q))) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a at law
      rw [reverseRegion,reversePoint] at law
      exact law
  constructor
  · rintro ⟨bodies,rows,cores⟩
    have mappedBodies : ∀ q fat,
        Strong (fun a b => markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) fat) (some a) (some b)) ∧
        Loopless (fun a b => markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) fat) (some a) (some b)) ∧
        T1T2Collapse (fun a b => markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) fat) (some a) (some b))
          ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩ :=
      fun q fat => (body q ((fatLaw q).mpr fat) fat).mp (bodies q _)
    have mappedRows := fun q fat => (fresh q ((fatLaw q).mpr fat) fat).mp (rows q _)
    have mappedCores : ∀ q,coords.quotient.forward q≠second.root →
        ∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal second nested)
          (fun a => second.owner a=coords.quotient.forward q) (second.entry (coords.quotient.forward q)) S e →
          (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a := by
      intro q proper
      exact (clean q).mp (cores q (fun same => proper ((congrArg coords.quotient.forward same).trans coords.root)))
    refine ⟨?_,?_,?_⟩
    · intro r fat
      have law := mappedBodies (coords.quotient.backward r)
      rw [coords.quotient.right_inverse] at law
      exact law fat
    · intro r fat
      have law := mappedRows (coords.quotient.backward r)
      rw [coords.quotient.right_inverse] at law
      exact law fat
    · intro r proper
      have law := mappedCores (coords.quotient.backward r)
      rw [coords.quotient.right_inverse] at law
      exact law proper
  · rintro ⟨bodies,rows,cores⟩
    refine ⟨fun q fat => (body q fat ((fatLaw q).mp fat)).mpr (bodies _ _),
      fun q fat => (fresh q fat ((fatLaw q).mp fat)).mpr (rows _ _),?_⟩
    intro q proper
    exact (clean q).mpr (cores _ (fun same => proper (label_iso_injective coords.quotient (same.trans coords.root.symm))))

noncomputable def markedTowerPhysicalIdentityFrameFiniteCompatibleChildrenLabels :
    LabelIso {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices first marks children}
      {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices second marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices second marks children} :=
  markedSubtypeLabels (markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords)
    (MarkedTowerFiniteRootChildrenSpec fuel vertices first marks) (MarkedTowerFiniteRootChildrenSpec fuel vertices second marks)
    (fun children => (marked_tower_physical_identity_frame_ENTIRE_root_children_compatibility_iff
      fuel vertices first second marks coords children).symm)


noncomputable def markedTowerPhysicalIdentityFrameFiniteShooterLabels
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks)
    (q : first.quotient) (fat : MarkedTowerPhysicalCellFat first q)
    (otherFat : MarkedTowerPhysicalCellFat second (coords.quotient.forward q)) :
    LabelIso (MarkedTowerFiniteReturnedShooters fuel vertices first marks children q fat)
      (MarkedTowerFiniteReturnedShooters fuel vertices second marks
        ((markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children)
        (coords.quotient.forward q) otherFat) :=
  markedSubtypeLabels (markedTowerPhysicalMatchedCellLabels coords q) _ _
    (fun a => (marked_tower_physical_identity_frame_ENTIRE_ALL_child_graph fuel vertices first second marks coords children
      q fat otherFat (some a) none).symm)

theorem marked_tower_physical_identity_frame_ENTIRE_ALL_signature_cell_scalar_sum
    (signature : first.quotient → Nat × Bool)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks) (q : first.quotient) :
    markedTowerFiniteSignatureCellScalarSum fuel vertices first marks signature children q=
      markedTowerFiniteSignatureCellScalarSum fuel vertices second marks
        (fun r => signature (coords.quotient.backward r))
        ((markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children)
        (coords.quotient.forward q) := by
  let carried := (markedTowerPhysicalIdentityFrameFiniteChildrenLabels fuel vertices first second marks coords).forward children
  have fatLaw := marked_tower_physical_matched_ALL_fat_cells coords q
  unfold markedTowerFiniteSignatureCellScalarSum
  by_cases fat : MarkedTowerPhysicalCellFat first q
  · have otherFat := fatLaw.mp fat
    rw [dite_eq_left fat,dite_eq_left otherFat]
    dsimp only
    rw [coords.quotient.left_inverse]
    exact marked_tower_ENTIRE_inherited_profile_scalar_sum_relabel
      (markedTowerFiniteRootCellShootersListing fuel vertices first marks children q fat)
      (markedTowerFiniteRootCellShootersListing fuel vertices second marks carried (coords.quotient.forward q) otherFat)
      (markedTowerPhysicalIdentityFrameFiniteShooterLabels fuel vertices first second marks coords children q fat otherFat)
      (signature q).1 (signature q).2
  · have otherThin : ¬ MarkedTowerPhysicalCellFat second (coords.quotient.forward q) := fun h => fat (fatLaw.mpr h)
    rw [dite_eq_right fat,dite_eq_right otherThin]

theorem marked_tower_physical_identity_frame_ENTIRE_compatible_signature_child_scalar_sum
    (signature : first.quotient → Nat × Bool) :
    markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices first marks signature=
      markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices second marks
        (fun r => signature (coords.quotient.backward r)) := by
  unfold markedTowerFiniteCompatibleSignatureChildScalarSum
  let labels := markedTowerPhysicalIdentityFrameFiniteCompatibleChildrenLabels fuel vertices first second marks coords
  apply weighted_sum_relabel_integer _ _ labels _ _
  intro children
  apply weighted_product_relabel_integer first.vertices second.vertices coords.quotient _ _
  intro q
  exact marked_tower_physical_identity_frame_ENTIRE_ALL_signature_cell_scalar_sum fuel vertices first second marks coords
    signature children.val q

end IdentityPhysicalFrameTransport

section NamedEntryShapeWeightedCensus
variable {C : Type u} (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

noncomputable def markedTowerPhysicalProfileNamedEntryCompatibleChildrenListing (fuel : Nat) :=
  sigmaListing (markedTowerPhysicalProfileNamedShapeListing vertices frame marks) (fun shape =>
    markedTowerFiniteRootIndependentChildrenListing fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) marks)

noncomputable def markedTowerPhysicalProfileNamedEntryCompatibleChildrenLabels (fuel : Nat) :
    LabelIso
      (Sigma fun shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks =>
        {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices
            (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape) marks //
          MarkedTowerFiniteRootChildrenSpec fuel vertices
            (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape) marks children})
      (Sigma fun shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks =>
        {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) marks //
          MarkedTowerFiniteRootChildrenSpec fuel vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) marks children}) :=
  sigmaFiberwiseLabels _ _ (fun shape => markedTowerPhysicalIdentityFrameFiniteCompatibleChildrenLabels fuel vertices
    (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape) (markedTowerFiniteEntryShapeFrame vertices shape.fst.val)
    marks (markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks shape))

theorem marked_tower_physical_ENTIRE_profile_named_entry_ALL_child_weighted_transport
    (fuel : Nat) (signature : frame.quotient → Nat × Bool) :
    ((markedTowerPhysicalProfileNamedCompatibleChildrenListing vertices frame marks fuel).elements.map (fun stock =>
      ((markedTowerPhysicalProfileNamedShapeFrame vertices frame marks stock.fst).vertices.elements.map
        (markedTowerFiniteSignatureCellScalarSum fuel vertices
          (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks stock.fst) marks signature stock.snd.val)).prod)).sum=
    ((markedTowerPhysicalProfileNamedEntryCompatibleChildrenListing vertices frame marks fuel).elements.map (fun stock =>
      ((markedTowerFiniteEntryShapeFrame vertices stock.fst.fst.val).vertices.elements.map
        (markedTowerFiniteSignatureCellScalarSum fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices stock.fst.fst.val) marks
          (fun r => signature (stock.fst.snd.val.backward r)) stock.snd.val)).prod)).sum := by
  apply weighted_sum_relabel_integer _ _ (markedTowerPhysicalProfileNamedEntryCompatibleChildrenLabels vertices frame marks fuel) _ _
  intro stock
  apply weighted_product_relabel_integer _ _ stock.fst.snd.val _ _
  intro q
  exact marked_tower_physical_identity_frame_ENTIRE_ALL_signature_cell_scalar_sum fuel vertices
    (markedTowerPhysicalProfileNamedShapeFrame vertices frame marks stock.fst) (markedTowerFiniteEntryShapeFrame vertices stock.fst.fst.val)
    marks (markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks stock.fst) signature stock.snd.val q

theorem marked_tower_physical_ENTIRE_actual_entry_shapes_literal_FULL_key_weighted_census
    (fuel : Nat) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) :
    ((markedTowerPhysicalProfileNamedEntryCompatibleChildrenListing vertices frame marks fuel).elements.map (fun stock =>
      ((markedTowerFiniteEntryShapeFrame vertices stock.fst.fst.val).vertices.elements.map
        (markedTowerFiniteSignatureCellScalarSum fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices stock.fst.fst.val) marks
          (fun r => markedTowerFiniteFULLKeyPhysicalSignature frame indexing key (stock.fst.snd.val.backward r)) stock.snd.val)).prod)).sum=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int) *
        markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key := by
  rw [← marked_tower_physical_ENTIRE_profile_named_entry_ALL_child_weighted_transport vertices frame marks fuel
    (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key)]
  exact marked_tower_physical_ENTIRE_profile_shapes_literal_FULL_key_weighted_census vertices frame marks fuel indexing key

end NamedEntryShapeWeightedCensus
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

/- Numeric FULL keys retain the literal ordered child word and q coordinate. -/
def markedTowerNumericFullKeyEqualLabels {n m j k : Nat} (size : n=m) (children : j=k) :
    LabelIso (LevelChildDegreeWord n j × Fin (n+1)) (LevelChildDegreeWord m k × Fin (m+1)) := by
  cases size
  cases children
  exact LabelIso.identity _

theorem marked_tower_numeric_FULL_key_equal_ENTIRE_child_coordinates
    {n m j k : Nat} (size : n=m) (children : j=k)
    (key : LevelChildDegreeWord n j × Fin (n+1)) (i : Fin j) :
    let other := (markedTowerNumericFullKeyEqualLabels size children).forward key
    ((other.1 ((finLabelIso children).forward i)).1.val,(other.1 ((finLabelIso children).forward i)).2)=
      ((key.1 i).1.val,(key.1 i).2) := by
  cases size
  cases children
  rfl

theorem marked_tower_numeric_FULL_key_equal_ENTIRE_native_coefficient
    {n m s t j k : Nat} (size : n=m) (singletons : s=t) (children : j=k)
    (key : LevelChildDegreeWord n j × Fin (n+1)) (returned : Bool) :
    levelRefinedNativeNamedChildCoefficient n s j returned key.1 key.2.val=
      levelRefinedNativeNamedChildCoefficient m t k returned
        ((markedTowerNumericFullKeyEqualLabels size children).forward key).1
        ((markedTowerNumericFullKeyEqualLabels size children).forward key).2.val := by
  cases size
  cases singletons
  cases children
  rfl

section WholePhysicalFrameKeyNormalization
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (first second : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable {labels : LabelIso C C}
variable (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marked : ∀ a,marks a ↔ marks (labels.forward a))

include marked in
theorem marked_tower_physical_frame_ENTIRE_slot_populations (q : first.quotient) :
    (q≠first.root ↔ coords.quotient.forward q≠second.root) ∧
    ((∃ a,marks a ∧ first.owner a=q) ↔ ∃ a,marks a ∧ second.owner a=coords.quotient.forward q) := by
  refine ⟨not_congr ?_,?_⟩
  · exact ⟨fun same => (congrArg coords.quotient.forward same).trans coords.root,
      fun same => label_iso_injective coords.quotient (same.trans coords.root.symm)⟩
  · constructor
    · rintro ⟨a,ha,owned⟩
      exact ⟨labels.forward a,(marked a).mp ha,(coords.owner a).symm.trans (congrArg coords.quotient.forward owned)⟩
    · rintro ⟨a,ha,owned⟩
      have color : marks (labels.backward a) := by
        apply (marked (labels.backward a)).mpr
        simpa only [labels.right_inverse] using ha
      have owner : first.owner (labels.backward a)=q := by
        apply label_iso_injective coords.quotient
        exact (coords.owner (labels.backward a)).trans ((congrArg second.owner (labels.right_inverse a)).trans owned)
      exact ⟨labels.backward a,color,owner⟩

noncomputable def markedTowerPhysicalFrameNativeChildSlotsLabels :
    LabelIso {q : first.quotient // markedTowerPhysicalChildSlots first q}
      {q : second.quotient // markedTowerPhysicalChildSlots second q} :=
  markedSubtypeLabels coords.quotient _ _ (fun q =>
    (and_congr (marked_tower_physical_frame_ENTIRE_slot_populations first second marks coords marked q).1
      (marked_tower_physical_matched_ALL_fat_cells coords q)).symm)

include coords marked in
theorem marked_tower_physical_frame_ENTIRE_native_shape_counts :
    first.vertices.elements.length=second.vertices.elements.length ∧
    selectionSize first.vertices.elements (markedTowerPhysicalSingletonSlots first marks)=
      selectionSize second.vertices.elements (markedTowerPhysicalSingletonSlots second marks) ∧
    selectionSize first.vertices.elements (markedTowerPhysicalChildSlots first)=
      selectionSize second.vertices.elements (markedTowerPhysicalChildSlots second) := by
  have total := bijection_listing_length first.vertices second.vertices coords.quotient.forward coords.quotient.backward
    coords.quotient.left_inverse coords.quotient.right_inverse
  let singletonLabels := markedSubtypeLabels coords.quotient (markedTowerPhysicalSingletonSlots first marks)
    (markedTowerPhysicalSingletonSlots second marks) (fun q =>
      (and_congr (marked_tower_physical_frame_ENTIRE_slot_populations first second marks coords marked q).1
        (and_congr (marked_tower_physical_frame_ENTIRE_slot_populations first second marks coords marked q).2
          (not_congr (marked_tower_physical_matched_ALL_fat_cells coords q)))).symm)
  have singletons := bijection_listing_length (subtypeListing first.vertices (markedTowerPhysicalSingletonSlots first marks))
    (subtypeListing second.vertices (markedTowerPhysicalSingletonSlots second marks))
    singletonLabels.forward singletonLabels.backward singletonLabels.left_inverse singletonLabels.right_inverse
  let childLabels := markedTowerPhysicalFrameNativeChildSlotsLabels first second marks coords marked
  have children := bijection_listing_length (subtypeListing first.vertices (markedTowerPhysicalChildSlots first))
    (subtypeListing second.vertices (markedTowerPhysicalChildSlots second))
    childLabels.forward childLabels.backward childLabels.left_inverse childLabels.right_inverse
  rw [subtypeListing_length,subtypeListing_length] at singletons children
  exact ⟨total,singletons,children⟩

noncomputable def markedTowerPhysicalFrameNativeChildIndexingLabels :
    LabelIso (MarkedTowerFiniteNativeChildIndexing first) (MarkedTowerFiniteNativeChildIndexing second) := by
  let counts := marked_tower_physical_frame_ENTIRE_native_shape_counts first second marks coords marked
  let indices := finLabelIso counts.2.2
  let slots := markedTowerPhysicalFrameNativeChildSlotsLabels first second marks coords marked
  refine ⟨fun indexing => (indices.symm.trans indexing).trans slots,
    fun indexing => (indices.trans indexing).trans slots.symm,?_,?_⟩
  · intro indexing
    apply label_iso_ext
    intro i
    change slots.backward (slots.forward (indexing.forward (indices.backward (indices.forward i))))=indexing.forward i
    rw [indices.left_inverse,slots.left_inverse]
  · intro indexing
    apply label_iso_ext
    intro i
    change slots.forward (slots.backward (indexing.forward (indices.forward (indices.backward i))))=indexing.forward i
    rw [indices.right_inverse,slots.right_inverse]

noncomputable def markedTowerPhysicalFrameNativeFullKeyLabels :
    LabelIso (MarkedTowerFiniteNativeFullKey first) (MarkedTowerFiniteNativeFullKey second) :=
  let counts := marked_tower_physical_frame_ENTIRE_native_shape_counts first second marks coords marked
  markedTowerNumericFullKeyEqualLabels (congrArg (fun n => n-1) counts.1) counts.2.2

theorem marked_tower_physical_frame_ENTIRE_FULL_key_native_coefficient
    (key : MarkedTowerFiniteNativeFullKey first) :
    markedTowerFiniteReturnedFULLKeyNativeCoefficient first marks none key=
      markedTowerFiniteReturnedFULLKeyNativeCoefficient second marks none
        ((markedTowerPhysicalFrameNativeFullKeyLabels first second marks coords marked).forward key) :=
  let counts := marked_tower_physical_frame_ENTIRE_native_shape_counts first second marks coords marked
  marked_tower_numeric_FULL_key_equal_ENTIRE_native_coefficient (congrArg (fun n => n-1) counts.1)
    counts.2.1 counts.2.2 key false

theorem marked_tower_physical_frame_ENTIRE_FULL_key_signature
    (indexing : MarkedTowerFiniteNativeChildIndexing first) (key : MarkedTowerFiniteNativeFullKey first) :
    markedTowerFiniteFULLKeyPhysicalSignature second
      ((markedTowerPhysicalFrameNativeChildIndexingLabels first second marks coords marked).forward indexing)
      ((markedTowerPhysicalFrameNativeFullKeyLabels first second marks coords marked).forward key)=
      (fun r => markedTowerFiniteFULLKeyPhysicalSignature first indexing key (coords.quotient.backward r)) := by
  let counts := marked_tower_physical_frame_ENTIRE_native_shape_counts first second marks coords marked
  let indices := finLabelIso counts.2.2
  let slots := markedTowerPhysicalFrameNativeChildSlotsLabels first second marks coords marked
  let otherIndex := (markedTowerPhysicalFrameNativeChildIndexingLabels first second marks coords marked).forward indexing
  let otherKey := (markedTowerPhysicalFrameNativeFullKeyLabels first second marks coords marked).forward key
  have mapped (q : first.quotient) :
      markedTowerFiniteFULLKeyPhysicalSignature second otherIndex otherKey (coords.quotient.forward q)=
        markedTowerFiniteFULLKeyPhysicalSignature first indexing key q := by
    unfold markedTowerFiniteFULLKeyPhysicalSignature
    by_cases fat : MarkedTowerPhysicalCellFat first q
    · have otherFat := (marked_tower_physical_matched_ALL_fat_cells coords q).mp fat
      rw [dite_eq_left fat,dite_eq_left otherFat]
      let old := (markedTowerPhysicalNativeFatChildIndexLabels first indexing).backward ⟨q,fat⟩
      have named : (otherIndex.forward (indices.forward old)).val=coords.quotient.forward q := by
        change (slots.forward (indexing.forward (indices.backward (indices.forward old)))).val=coords.quotient.forward q
        rw [indices.left_inverse]
        exact congrArg (fun r : {q : first.quotient // MarkedTowerPhysicalCellFat first q} => coords.quotient.forward r.val)
          ((markedTowerPhysicalNativeFatChildIndexLabels first indexing).right_inverse ⟨q,fat⟩)
      have selected : (markedTowerPhysicalNativeFatChildIndexLabels second otherIndex).backward
          ⟨coords.quotient.forward q,otherFat⟩=indices.forward old := by
        apply label_iso_injective (markedTowerPhysicalNativeFatChildIndexLabels second otherIndex)
        exact ((markedTowerPhysicalNativeFatChildIndexLabels second otherIndex).right_inverse _).trans
          (Subtype.ext named.symm)
      rw [selected]
      exact marked_tower_numeric_FULL_key_equal_ENTIRE_child_coordinates (congrArg (fun n => n-1) counts.1) counts.2.2 key old
    · have otherThin : ¬ MarkedTowerPhysicalCellFat second (coords.quotient.forward q) :=
        fun h => fat ((marked_tower_physical_matched_ALL_fat_cells coords q).mpr h)
      rw [dite_eq_right fat,dite_eq_right otherThin]
  funext r
  have law := mapped (coords.quotient.backward r)
  rw [coords.quotient.right_inverse] at law
  exact law

end WholePhysicalFrameKeyNormalization

section WholeIdentityFrameKeyNormalization
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (first second : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (coords : MarkedTowerPhysicalFrameCoordinates (LabelIso.identity C) first second)

theorem marked_tower_physical_identity_frame_ENTIRE_literal_FULL_key_compatible_census
    (indexing : MarkedTowerFiniteNativeChildIndexing first) (key : MarkedTowerFiniteNativeFullKey first) :
    markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices first marks indexing key=
      markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices second marks
        ((markedTowerPhysicalFrameNativeChildIndexingLabels first second marks coords (fun _ => Iff.rfl)).forward indexing)
        ((markedTowerPhysicalFrameNativeFullKeyLabels first second marks coords (fun _ => Iff.rfl)).forward key) := by
  rw [marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum,
    marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum]
  rw [marked_tower_physical_frame_ENTIRE_FULL_key_signature first second marks coords (fun _ => Iff.rfl) indexing key]
  exact marked_tower_physical_identity_frame_ENTIRE_compatible_signature_child_scalar_sum fuel vertices first second marks coords _

noncomputable def markedTowerFiniteRootALLKeyIndexingCensus
    (frame : MarkedTowerPhysicalLevelFrame C) : Nat :=
  (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
        ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks none key : Int) *
          markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key).toNat)).sum)).sum)

include coords in
theorem marked_tower_physical_identity_frame_ENTIRE_ALL_key_indexing_census :
    markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks first=
      markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks second := by
  unfold markedTowerFiniteRootALLKeyIndexingCensus
  apply weighted_sum_relabel _ _ (markedTowerPhysicalFrameNativeFullKeyLabels first second marks coords (fun _ => Iff.rfl)) _ _
  intro key
  apply weighted_sum_relabel _ _ (markedTowerPhysicalFrameNativeChildIndexingLabels first second marks coords (fun _ => Iff.rfl)) _ _
  intro indexing
  rw [marked_tower_physical_frame_ENTIRE_FULL_key_native_coefficient first second marks coords (fun _ => Iff.rfl) key,
    marked_tower_physical_identity_frame_ENTIRE_literal_FULL_key_compatible_census fuel vertices first second marks coords indexing key]

end WholeIdentityFrameKeyNormalization
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

noncomputable def markedTowerFiniteRootFrameCensus (fuel : Nat) (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) : Nat :=
  markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame /
    Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))

theorem marked_tower_finite_root_ENTIRE_ALL_key_indexing_before_J_division
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame
        (frame.entry frame.root) marks none⟩ *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  have original := marked_tower_finite_native_ENTIRE_ALL_FULL_key_fibers_count frame marks fuel vertices
    (frame.entry frame.root) none (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  rw [←original]
  unfold markedTowerFiniteRootALLKeyIndexingCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [marked_tower_finite_native_ENTIRE_FULL_key_recursive_population_count frame marks fuel vertices
    (frame.entry frame.root) none (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks) key]
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  have count := marked_tower_finite_returned_ENTIRE_recursive_FULL_key_native_profile_scalar_census
    fuel vertices frame marks none (frame.entry frame.root) rfl indexing key
    (marked_tower_physical_ENTIRE_no_return_slot_colors frame marks)
  exact (congrArg Int.toNat count).symm.trans (Int.toNat_natCast _)

theorem marked_tower_finite_root_ENTIRE_frame_census_actual_physical_population
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    markedTowerFiniteRootFrameCensus fuel vertices frame marks=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame
        (frame.entry frame.root) marks none⟩ := by
  unfold markedTowerFiniteRootFrameCensus
  rw [marked_tower_finite_root_ENTIRE_ALL_key_indexing_before_J_division,Nat.mul_div_cancel _ (factorial_positive _)]

section AllocatedWholeCensus
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks)

include allocation in
theorem marked_tower_physical_allocated_ENTIRE_ALL_key_indexing_census :
    markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame=
      markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) := by
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
  let coords := markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation
  have marked : ∀ a,marks a ↔ marks ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a) :=
    fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation a).symm
  unfold markedTowerFiniteRootALLKeyIndexingCensus
  apply weighted_sum_relabel _ _ (markedTowerPhysicalFrameNativeFullKeyLabels frame other marks coords marked) _ _
  intro key
  apply weighted_sum_relabel _ _ (markedTowerPhysicalFrameNativeChildIndexingLabels frame other marks coords marked) _ _
  intro indexing
  rw [marked_tower_physical_frame_ENTIRE_FULL_key_native_coefficient frame other marks coords marked key]
  apply congrArg (fun scalar : Int => ((markedTowerFiniteReturnedFULLKeyNativeCoefficient other marks none
    ((markedTowerPhysicalFrameNativeFullKeyLabels frame other marks coords marked).forward key) : Int) * scalar).toNat)
  rw [marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum,
    marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum]
  rw [marked_tower_physical_frame_ENTIRE_FULL_key_signature frame other marks coords marked indexing key]
  exact marked_tower_physical_allocated_ENTIRE_compatible_signature_child_scalar_sum fuel vertices frame marks allocation _

include allocation in
theorem marked_tower_physical_allocated_ENTIRE_root_frame_census :
    markedTowerFiniteRootFrameCensus fuel vertices frame marks=
      markedTowerFiniteRootFrameCensus fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks := by
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
  let coords := markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation
  have marked : ∀ a,marks a ↔ marks ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a) :=
    fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation a).symm
  have counts := marked_tower_physical_frame_ENTIRE_native_shape_counts frame other marks coords marked
  unfold markedTowerFiniteRootFrameCensus
  rw [marked_tower_physical_allocated_ENTIRE_ALL_key_indexing_census fuel vertices frame marks allocation,counts.2.2]

end AllocatedWholeCensus

section WholeProfileNamingDivision
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

include frame in
theorem marked_tower_physical_ENTIRE_profile_named_actual_entry_root_census
    (shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks) :
    markedTowerFiniteRootFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) marks=
      markedTowerFiniteRootFrameCensus fuel vertices frame marks := by
  let named := markedTowerPhysicalProfileNamedShapeFrame vertices frame marks shape
  let actual := markedTowerFiniteEntryShapeFrame vertices shape.fst.val
  let coords := markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks shape
  have counts := marked_tower_physical_frame_ENTIRE_native_shape_counts named actual marks coords (fun _ => Iff.rfl)
  have entire := marked_tower_physical_identity_frame_ENTIRE_ALL_key_indexing_census fuel vertices named actual marks coords
  have normalization : markedTowerFiniteRootFrameCensus fuel vertices named marks=
      markedTowerFiniteRootFrameCensus fuel vertices actual marks := by
    unfold markedTowerFiniteRootFrameCensus
    rw [entire,counts.2.2]
  exact normalization.symm.trans
    (marked_tower_physical_allocated_ENTIRE_root_frame_census fuel vertices frame marks
      (markedTowerPhysicalProfileShapeToAllocation vertices frame marks shape)).symm

theorem marked_tower_physical_ENTIRE_unframed_profile_actual_entry_root_census
    (shape : MarkedTowerPhysicalProfileShape vertices frame marks) :
    markedTowerFiniteRootFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks=
      markedTowerFiniteRootFrameCensus fuel vertices frame marks :=
  marked_tower_physical_ENTIRE_profile_named_actual_entry_root_census fuel vertices frame marks
    ⟨shape.val,Classical.choice shape.property⟩

/- BOTH naming divisions are applied to the ENTIRE actual compatible population,
   all literal FULL keys and every child indexing, not a factor-only fiber. -/
theorem marked_tower_physical_ENTIRE_original_root_profile_whole_census_both_naming_divisions :
    ((markedTowerFiniteRootNativeProfileShapeListing vertices frame marks).elements.map (fun shape =>
      markedTowerFiniteRootFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks)).sum=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
        markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame) /
        (markedTowerPhysicalProfileNamingFactor vertices frame marks *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  let labels := markedTowerFiniteRootNativeProfileShapeLabels vertices frame marks
  have same := weighted_sum_relabel (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks)
    (markedTowerPhysicalProfileShapeListing vertices frame marks) labels
    (fun shape => markedTowerFiniteRootFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks)
    (fun shape => markedTowerFiniteRootFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks)
    (fun _ => rfl)
  rw [same]
  have constant : (fun shape : MarkedTowerPhysicalProfileShape vertices frame marks =>
      markedTowerFiniteRootFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks)=
      (fun _ => markedTowerFiniteRootFrameCensus fuel vertices frame marks) := by
    funext shape
    exact marked_tower_physical_ENTIRE_unframed_profile_actual_entry_root_census fuel vertices frame marks shape
  rw [constant,sum_map_constant]
  have numerator := marked_tower_finite_root_ENTIRE_ALL_key_indexing_before_J_division fuel vertices frame marks
  rw [← marked_tower_physical_ENTIRE_profile_shape_naming_product vertices frame marks,numerator,
    marked_tower_finite_root_ENTIRE_frame_census_actual_physical_population]
  have rearrange : ∀ a b c d : Nat,(a*b)*(c*d)=(a*c)*(b*d) := by
    intro a b c d
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [rearrange,Nat.mul_div_cancel _ (Nat.mul_pos
    (marked_tower_physical_ENTIRE_profile_naming_factor_positive vertices frame marks) (factorial_positive _))]



noncomputable def MarkedTowerFiniteRootNativeProfileMember
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices (frame.entry frame.root) marks none) : Prop :=
  let shape := (markedTowerFiniteNativePopulationNodeLabels fuel vertices (frame.entry frame.root) marks none).forward finite
  Nonempty (ColoredLabelIso (markedTowerPhysicalSlotProfile vertices frame marks)
    (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape.fst.val))

noncomputable def markedTowerFiniteRootNativeProfilePopulationListing :=
  subtypeListing (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices (frame.entry frame.root) marks none)
    (MarkedTowerFiniteRootNativeProfileMember fuel vertices frame marks)

noncomputable def markedTowerFiniteRootNativeProfileNodeListing :=
  sigmaListing (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks) (fun shape =>
    markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks none)

def markedTowerFiniteRootNativeProfileNodeSplitLabels :
    LabelIso
      {node : MarkedTowerFiniteNativeNodeContents fuel vertices (frame.entry frame.root) marks none //
        Nonempty (ColoredLabelIso (markedTowerPhysicalSlotProfile vertices frame marks)
          (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks node.fst.val))}
      (Sigma fun shape : MarkedTowerFiniteRootNativeProfileShape vertices frame marks =>
        {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks none //
          MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks none contents}) where
  forward node := ⟨⟨node.val.fst,node.property⟩,node.val.snd⟩
  backward node := ⟨⟨node.fst.val,node.snd⟩,node.fst.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def markedTowerFiniteRootNativeProfilePopulationNodeLabels :
    LabelIso
      {finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices (frame.entry frame.root) marks none //
        MarkedTowerFiniteRootNativeProfileMember fuel vertices frame marks finite}
      (Sigma fun shape : MarkedTowerFiniteRootNativeProfileShape vertices frame marks =>
        {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks none //
          MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks none contents}) :=
  (markedSubtypeLabels (markedTowerFiniteNativePopulationNodeLabels fuel vertices (frame.entry frame.root) marks none)
    (MarkedTowerFiniteRootNativeProfileMember fuel vertices frame marks)
    (fun node => Nonempty (ColoredLabelIso (markedTowerPhysicalSlotProfile vertices frame marks)
      (markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks node.fst.val)))
    (fun _ => Iff.rfl)).trans (markedTowerFiniteRootNativeProfileNodeSplitLabels fuel vertices frame marks)

/- The actual profile-restricted native population has BOTH maps to independent
   shape/complete-node stocks; every accepted outer graph/source/child is kept. -/
theorem marked_tower_finite_root_ENTIRE_native_profile_population_both_naming_census :
    (markedTowerFiniteRootNativeProfilePopulationListing fuel vertices frame marks).elements.length=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
        markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame) /
        (markedTowerPhysicalProfileNamingFactor vertices frame marks *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  let labels := markedTowerFiniteRootNativeProfilePopulationNodeLabels fuel vertices frame marks
  rw [←cardinality_from_listing ⟨markedTowerFiniteRootNativeProfilePopulationListing fuel vertices frame marks⟩
    (markedTowerFiniteRootNativeProfilePopulationListing fuel vertices frame marks)]
  rw [cardinality_bijection _ ⟨markedTowerFiniteRootNativeProfileNodeListing fuel vertices frame marks⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  rw [cardinality_sigma (markedTowerFiniteRootNativeProfileShapeListing vertices frame marks)
    (fun shape => ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks none⟩)]
  have point (shape : MarkedTowerFiniteRootNativeProfileShape vertices frame marks) :
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks none⟩=
      markedTowerFiniteRootFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks := by
    have root : (markedTowerFiniteEntryShapeFrame vertices shape.val.val).entry
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val).root=frame.entry frame.root := shape.val.property.1
    exact (congrArg (fun h => finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) h marks none⟩) root).symm.trans
        (marked_tower_finite_root_ENTIRE_frame_census_actual_physical_population fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks).symm
  simp only [point]
  exact marked_tower_physical_ENTIRE_original_root_profile_whole_census_both_naming_divisions fuel vertices frame marks

end WholeProfileNamingDivision

section OriginalProfileGraphCensus
variable (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

/- Actual original graph population; profile is read through the faithful,
   unique whole native inverse at the proved physical-size depth bound. -/
noncomputable def MarkedTowerFiniteOriginalRootProfileMember
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C (frame.entry frame.root) marks) : Prop :=
  MarkedTowerFiniteRootNativeProfileMember (2*vertices.elements.length) vertices frame marks
    ((markedTowerFiniteIndependentNativeOriginalLabels vertices (frame.entry frame.root) marks).backward graph)

noncomputable def markedTowerFiniteOriginalRootProfileGraphListing :=
  subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices (frame.entry frame.root) marks)
    (MarkedTowerFiniteOriginalRootProfileMember vertices frame marks)

noncomputable def markedTowerFiniteOriginalRootProfileNativeLabels :
    LabelIso
      {graph : MarkedTowerFiniteOriginalJointCoreGraphs C (frame.entry frame.root) marks //
        MarkedTowerFiniteOriginalRootProfileMember vertices frame marks graph}
      {finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices (frame.entry frame.root) marks none //
        MarkedTowerFiniteRootNativeProfileMember (2*vertices.elements.length) vertices frame marks finite} :=
  markedSubtypeLabels (markedTowerFiniteIndependentNativeOriginalLabels vertices (frame.entry frame.root) marks).symm
    (MarkedTowerFiniteOriginalRootProfileMember vertices frame marks)
    (MarkedTowerFiniteRootNativeProfileMember (2*vertices.elements.length) vertices frame marks) (fun _ => Iff.rfl)

theorem marked_tower_ENTIRE_original_root_profile_graph_both_naming_multinomial_census :
    (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks).elements.length=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
        markedTowerFiniteRootALLKeyIndexingCensus (2*vertices.elements.length) vertices marks frame) /
        (markedTowerPhysicalProfileNamingFactor vertices frame marks *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  let labels := markedTowerFiniteOriginalRootProfileNativeLabels vertices frame marks
  exact (bijection_listing_length (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks)
    (markedTowerFiniteRootNativeProfilePopulationListing (2*vertices.elements.length) vertices frame marks)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (marked_tower_finite_root_ENTIRE_native_profile_population_both_naming_census (2*vertices.elements.length) vertices frame marks)

end OriginalProfileGraphCensus
end ReducibleFlow.Formal

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

/- Numeric classes are the distinct histograms of the independently enumerated
   physical owner/entry shapes. Neither original graph acceptance nor a SOURCE
   evaluator is used to supply the classes. -/
abbrev MarkedTowerNumericPhysicalProfile := (Bool × Bool × Nat × Nat) → Nat

noncomputable def markedTowerPhysicalProfileHistogram
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) :
    MarkedTowerNumericPhysicalProfile :=
  fun profile => (tagFiberListing frame.vertices
    (markedTowerPhysicalSlotProfile vertices frame marks) profile).elements.length

noncomputable def markedTowerFiniteNativeShapeProfileHistogram
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (shape : MarkedTowerFiniteNativeShape vertices header marks none) : MarkedTowerNumericPhysicalProfile :=
  fun profile => (tagFiberListing (subtypeListing vertices (fun a => shape.val.fst.val a=a))
    (markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val) profile).elements.length

abbrev MarkedTowerFiniteRootNumericProfiles
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :=
  FiniteTagImage (markedTowerFiniteNativeShapeProfileHistogram vertices header marks)

noncomputable def markedTowerFiniteRootNumericProfilesListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    FiniteListing (MarkedTowerFiniteRootNumericProfiles vertices header marks) :=
  finiteTagImageListing (markedTowerFiniteNativeShapeListing vertices header marks none)
    (markedTowerFiniteNativeShapeProfileHistogram vertices header marks)

noncomputable def markedTowerFiniteRootNumericProfileReferenceShape
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    MarkedTowerFiniteNativeShape vertices header marks none :=
  Classical.choose profile.property

theorem marked_tower_finite_root_ENTIRE_numeric_profile_reference_histogram
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    markedTowerFiniteNativeShapeProfileHistogram vertices header marks
      (markedTowerFiniteRootNumericProfileReferenceShape vertices header marks profile)=profile.val :=
  Classical.choose_spec profile.property

noncomputable def markedTowerFiniteRootNumericProfileReferenceFrame
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) : MarkedTowerPhysicalLevelFrame C :=
  markedTowerFiniteEntryShapeFrame vertices
    (markedTowerFiniteRootNumericProfileReferenceShape vertices header marks profile).val

theorem marked_tower_finite_root_ENTIRE_numeric_profile_reference_header
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    (markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile).entry
      (markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile).root=header :=
  (markedTowerFiniteRootNumericProfileReferenceShape vertices header marks profile).property.1

theorem marked_tower_finite_root_ENTIRE_numeric_profile_reference_frame_histogram
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    markedTowerPhysicalProfileHistogram vertices
      (markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile) marks=profile.val := by
  have same := marked_tower_finite_root_ENTIRE_numeric_profile_reference_histogram vertices header marks profile
  have root := marked_tower_finite_root_ENTIRE_numeric_profile_reference_header vertices header marks profile
  unfold markedTowerPhysicalProfileHistogram markedTowerPhysicalSlotProfile
  unfold markedTowerFiniteNativeShapeProfileHistogram at same
  rw [root]
  exact same

noncomputable def markedTowerFiniteOriginalRootNumericProfileHistogram
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) : MarkedTowerNumericPhysicalProfile :=
  let finite := (markedTowerFiniteIndependentNativeOriginalLabels vertices header marks).backward graph
  let node := (markedTowerFiniteNativePopulationNodeLabels (2*vertices.elements.length) vertices header marks none).forward finite
  markedTowerFiniteNativeShapeProfileHistogram vertices header marks node.fst

noncomputable def markedTowerFiniteOriginalRootNumericProfileTag
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) :
    MarkedTowerFiniteRootNumericProfiles vertices header marks :=
  let finite := (markedTowerFiniteIndependentNativeOriginalLabels vertices header marks).backward graph
  let node := (markedTowerFiniteNativePopulationNodeLabels (2*vertices.elements.length) vertices header marks none).forward finite
  finiteTagImageTag (markedTowerFiniteNativeShapeProfileHistogram vertices header marks) node.fst

noncomputable def markedTowerFiniteOriginalRootNumericProfileGraphListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :=
  subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
    (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices header marks graph=profile.val)

noncomputable def markedTowerFiniteOriginalRootALLNumericProfilesGraphListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :=
  sigmaListing (markedTowerFiniteRootNumericProfilesListing vertices header marks)
    (markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks)

noncomputable def markedTowerFiniteOriginalRootALLNumericProfilesGraphLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    LabelIso (MarkedTowerFiniteOriginalJointCoreGraphs C header marks)
      (Sigma fun profile : MarkedTowerFiniteRootNumericProfiles vertices header marks =>
        {graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks //
          markedTowerFiniteOriginalRootNumericProfileHistogram vertices header marks graph=profile.val}) where
  forward graph := ⟨markedTowerFiniteOriginalRootNumericProfileTag vertices header marks graph,graph,rfl⟩
  backward stock := stock.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨profile,graph,same⟩
    have tag : markedTowerFiniteOriginalRootNumericProfileTag vertices header marks graph=profile :=
      Subtype.ext same
    cases tag
    rfl

theorem marked_tower_ENTIRE_original_root_graph_ALL_numeric_profile_partition
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map (fun profile =>
        (markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks profile).elements.length)).sum := by
  let labels := markedTowerFiniteOriginalRootALLNumericProfilesGraphLabels vertices header marks
  have count := cardinality_bijection ⟨markedTowerFiniteOriginalJointCoreGraphListing vertices header marks⟩
    ⟨markedTowerFiniteOriginalRootALLNumericProfilesGraphListing vertices header marks⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)] at count
  rw [cardinality_sigma (markedTowerFiniteRootNumericProfilesListing vertices header marks)
    (fun profile => ⟨markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks profile⟩)] at count
  have point (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
      finiteCardinality ⟨markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks profile⟩=
        (markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks profile).elements.length :=
    cardinality_from_listing _ _
  simpa only [point] using count

theorem marked_tower_ENTIRE_original_root_profile_member_iff_numeric_histogram
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C (frame.entry frame.root) marks) :
    MarkedTowerFiniteOriginalRootProfileMember vertices frame marks graph ↔
      markedTowerFiniteOriginalRootNumericProfileHistogram vertices (frame.entry frame.root) marks graph=
        markedTowerPhysicalProfileHistogram vertices frame marks := by
  unfold MarkedTowerFiniteOriginalRootProfileMember MarkedTowerFiniteRootNativeProfileMember
  dsimp only
  rw [colored_labels_exist_iff_sizes frame.vertices
    (subtypeListing vertices (fun a =>
      ((markedTowerFiniteNativePopulationNodeLabels (2*vertices.elements.length) vertices (frame.entry frame.root) marks none).forward
        ((markedTowerFiniteIndependentNativeOriginalLabels vertices (frame.entry frame.root) marks).backward graph)).fst.val.fst.val a=a))]
  constructor
  · intro same
    funext profile
    exact (same profile).symm
  · intro same profile
    exact (congrFun same profile).symm

theorem marked_tower_ENTIRE_original_root_numeric_histogram_graph_census
    (vertices : FiniteListing C) (header : C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (root : frame.entry frame.root=header) :
    (subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks)
      (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices header marks graph=
        markedTowerPhysicalProfileHistogram vertices frame marks)).elements.length=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
        markedTowerFiniteRootALLKeyIndexingCensus (2*vertices.elements.length) vertices marks frame) /
        (markedTowerPhysicalProfileNamingFactor vertices frame marks *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  subst header
  let labels := markedSubtypeLabels
    (LabelIso.identity (MarkedTowerFiniteOriginalJointCoreGraphs C (frame.entry frame.root) marks))
    (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices (frame.entry frame.root) marks graph=
      markedTowerPhysicalProfileHistogram vertices frame marks)
    (MarkedTowerFiniteOriginalRootProfileMember vertices frame marks)
    (fun graph => marked_tower_ENTIRE_original_root_profile_member_iff_numeric_histogram vertices frame marks graph)
  exact (bijection_listing_length _ (markedTowerFiniteOriginalRootProfileGraphListing vertices frame marks)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (marked_tower_ENTIRE_original_root_profile_graph_both_naming_multinomial_census vertices frame marks)

noncomputable def markedTowerFiniteRootNumericProfileCensus
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) : Nat :=
  let frame := markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile
  (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
    markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame) /
    (markedTowerPhysicalProfileNamingFactor vertices frame marks *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))

theorem marked_tower_ENTIRE_original_root_numeric_profile_graph_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    (markedTowerFiniteOriginalRootNumericProfileGraphListing vertices header marks profile).elements.length=
      markedTowerFiniteRootNumericProfileCensus (2*vertices.elements.length) vertices header marks profile := by
  have count := marked_tower_ENTIRE_original_root_numeric_histogram_graph_census vertices header
    (markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile) marks
    (marked_tower_finite_root_ENTIRE_numeric_profile_reference_header vertices header marks profile)
  rw [marked_tower_finite_root_ENTIRE_numeric_profile_reference_frame_histogram] at count
  exact count

/- EVERY actual original joint-core graph occurs exactly once, and every class
   is evaluated by the genuine ALL-key/indexing scalar census with both divisions. -/
theorem marked_tower_ENTIRE_original_root_graph_ALL_numeric_profiles_both_naming_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks).elements.length=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map
        (markedTowerFiniteRootNumericProfileCensus (2*vertices.elements.length) vertices header marks)).sum := by
  rw [marked_tower_ENTIRE_original_root_graph_ALL_numeric_profile_partition]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact marked_tower_ENTIRE_original_root_numeric_profile_graph_census vertices header marks profile

noncomputable def markedTowerFiniteRootNativeNumericProfileHistogram
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks none) :
    MarkedTowerNumericPhysicalProfile :=
  markedTowerFiniteNativeShapeProfileHistogram vertices header marks
    ((markedTowerFiniteNativePopulationNodeLabels fuel vertices header marks none).forward finite).fst

noncomputable def markedTowerFiniteRootNativeNumericProfileTag
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks none) :
    MarkedTowerFiniteRootNumericProfiles vertices header marks :=
  finiteTagImageTag (markedTowerFiniteNativeShapeProfileHistogram vertices header marks)
    ((markedTowerFiniteNativePopulationNodeLabels fuel vertices header marks none).forward finite).fst

noncomputable def markedTowerFiniteRootNativeNumericProfilePopulationListing
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :=
  subtypeListing (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks none)
    (fun finite => markedTowerFiniteRootNativeNumericProfileHistogram fuel vertices header marks finite=profile.val)

noncomputable def markedTowerFiniteRootNativeALLNumericProfilesPopulationListing
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) :=
  sigmaListing (markedTowerFiniteRootNumericProfilesListing vertices header marks)
    (markedTowerFiniteRootNativeNumericProfilePopulationListing fuel vertices header marks)

noncomputable def markedTowerFiniteRootNativeALLNumericProfilesPopulationLabels
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    LabelIso (MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks none)
      (Sigma fun profile : MarkedTowerFiniteRootNumericProfiles vertices header marks =>
        {finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks none //
          markedTowerFiniteRootNativeNumericProfileHistogram fuel vertices header marks finite=profile.val}) where
  forward finite := ⟨markedTowerFiniteRootNativeNumericProfileTag fuel vertices header marks finite,finite,rfl⟩
  backward stock := stock.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨profile,finite,same⟩
    have tag : markedTowerFiniteRootNativeNumericProfileTag fuel vertices header marks finite=profile := Subtype.ext same
    cases tag
    rfl

theorem marked_tower_finite_root_ENTIRE_native_profile_member_iff_numeric_histogram
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices (frame.entry frame.root) marks none) :
    MarkedTowerFiniteRootNativeProfileMember fuel vertices frame marks finite ↔
      markedTowerFiniteRootNativeNumericProfileHistogram fuel vertices (frame.entry frame.root) marks finite=
        markedTowerPhysicalProfileHistogram vertices frame marks := by
  unfold MarkedTowerFiniteRootNativeProfileMember
  dsimp only
  rw [colored_labels_exist_iff_sizes frame.vertices
    (subtypeListing vertices (fun a =>
      ((markedTowerFiniteNativePopulationNodeLabels fuel vertices (frame.entry frame.root) marks none).forward finite).fst.val.fst.val a=a))]
  constructor
  · intro same
    funext profile
    exact (same profile).symm
  · intro same profile
    exact (congrFun same profile).symm

theorem marked_tower_finite_root_ENTIRE_native_numeric_histogram_population_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (root : frame.entry frame.root=header) :
    (subtypeListing (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks none)
      (fun finite => markedTowerFiniteRootNativeNumericProfileHistogram fuel vertices header marks finite=
        markedTowerPhysicalProfileHistogram vertices frame marks)).elements.length=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
        markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame) /
        (markedTowerPhysicalProfileNamingFactor vertices frame marks *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  subst header
  let labels := markedSubtypeLabels
    (LabelIso.identity (MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices (frame.entry frame.root) marks none))
    (fun finite => markedTowerFiniteRootNativeNumericProfileHistogram fuel vertices (frame.entry frame.root) marks finite=
      markedTowerPhysicalProfileHistogram vertices frame marks)
    (MarkedTowerFiniteRootNativeProfileMember fuel vertices frame marks)
    (fun finite => marked_tower_finite_root_ENTIRE_native_profile_member_iff_numeric_histogram fuel vertices frame marks finite)
  exact (bijection_listing_length _ (markedTowerFiniteRootNativeProfilePopulationListing fuel vertices frame marks)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (marked_tower_finite_root_ENTIRE_native_profile_population_both_naming_census fuel vertices frame marks)

theorem marked_tower_finite_root_ENTIRE_native_numeric_profile_population_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    (markedTowerFiniteRootNativeNumericProfilePopulationListing fuel vertices header marks profile).elements.length=
      markedTowerFiniteRootNumericProfileCensus fuel vertices header marks profile := by
  have count := marked_tower_finite_root_ENTIRE_native_numeric_histogram_population_census fuel vertices header
    (markedTowerFiniteRootNumericProfileReferenceFrame vertices header marks profile) marks
    (marked_tower_finite_root_ENTIRE_numeric_profile_reference_header vertices header marks profile)
  rw [marked_tower_finite_root_ENTIRE_numeric_profile_reference_frame_histogram] at count
  exact count

/- The formula is independent of the chosen physical representative, at EVERY
   fuel, because it counts the same exact histogram-restricted native stock. -/
theorem marked_tower_finite_root_ENTIRE_numeric_profile_census_reference_independent
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks)
    (frame : MarkedTowerPhysicalLevelFrame C) (root : frame.entry frame.root=header)
    (same : markedTowerPhysicalProfileHistogram vertices frame marks=profile.val) :
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks *
      markedTowerFiniteRootALLKeyIndexingCensus fuel vertices marks frame) /
      (markedTowerPhysicalProfileNamingFactor vertices frame marks *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))=
      markedTowerFiniteRootNumericProfileCensus fuel vertices header marks profile := by
  have count := marked_tower_finite_root_ENTIRE_native_numeric_histogram_population_census fuel vertices header frame marks root
  rw [same] at count
  exact count.symm.trans (marked_tower_finite_root_ENTIRE_native_numeric_profile_population_census fuel vertices header marks profile)

theorem marked_tower_finite_root_ENTIRE_native_population_ALL_numeric_profiles_both_naming_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks none).elements.length=
      ((markedTowerFiniteRootNumericProfilesListing vertices header marks).elements.map
        (markedTowerFiniteRootNumericProfileCensus fuel vertices header marks)).sum := by
  let labels := markedTowerFiniteRootNativeALLNumericProfilesPopulationLabels fuel vertices header marks
  have count := cardinality_bijection ⟨markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks none⟩
    ⟨markedTowerFiniteRootNativeALLNumericProfilesPopulationListing fuel vertices header marks⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks none)] at count
  rw [cardinality_sigma (markedTowerFiniteRootNumericProfilesListing vertices header marks)
    (fun profile => ⟨markedTowerFiniteRootNativeNumericProfilePopulationListing fuel vertices header marks profile⟩)] at count
  have point (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
      finiteCardinality ⟨markedTowerFiniteRootNativeNumericProfilePopulationListing fuel vertices header marks profile⟩=
        markedTowerFiniteRootNumericProfileCensus fuel vertices header marks profile :=
    (cardinality_from_listing _ _).trans
      (marked_tower_finite_root_ENTIRE_native_numeric_profile_population_census fuel vertices header marks profile)
  simpa only [point] using count

/- Restrict the protected WHOLE graph/native inverse pair to the SAME exact
   numeric class. The underlying graph and complete recursive code maps remain
   the original maps; allocation is not defined by reversing a SOURCE decoder. -/
noncomputable def markedTowerFiniteOriginalRootNumericProfileNativeLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    LabelIso
      {graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks //
        markedTowerFiniteOriginalRootNumericProfileHistogram vertices header marks graph=profile.val}
      {finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none //
        markedTowerFiniteRootNativeNumericProfileHistogram (2*vertices.elements.length) vertices header marks finite=profile.val} :=
  markedSubtypeLabels (markedTowerFiniteIndependentNativeOriginalLabels vertices header marks).symm
    (fun graph => markedTowerFiniteOriginalRootNumericProfileHistogram vertices header marks graph=profile.val)
    (fun finite => markedTowerFiniteRootNativeNumericProfileHistogram (2*vertices.elements.length) vertices header marks finite=profile.val)
    (fun _ => Iff.rfl)

theorem marked_tower_ENTIRE_original_root_numeric_profile_ALL_graph_native_inverse_coordinates
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (profile : MarkedTowerFiniteRootNumericProfiles vertices header marks) :
    (∀ graph,
      ((markedTowerFiniteOriginalRootNumericProfileNativeLabels vertices header marks profile).forward graph).val=
        (markedTowerFiniteIndependentNativeOriginalLabels vertices header marks).backward graph.val) ∧
    (∀ finite,
      ((markedTowerFiniteOriginalRootNumericProfileNativeLabels vertices header marks profile).backward finite).val=
        (markedTowerFiniteIndependentNativeOriginalLabels vertices header marks).forward finite.val) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

end ReducibleFlow.Formal



namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

section PhysicalAllocationRelabeling
variable (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (labels : LabelIso C C)
variable (header : labels.forward (frame.entry frame.root)=frame.entry frame.root)
variable (colored : ∀ a,decide (marks (labels.forward a))=decide (marks a))

noncomputable def markedTowerPhysicalAllocationRelabelFiberLabels
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (color : Bool) (q : frame.quotient) :
    LabelIso
      (TagFiber (fun a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color} => allocation.owner a.val) q)
      (TagFiber (fun a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=color} => allocation.owner (labels.backward a.val)) q) where
  forward a := ⟨⟨labels.forward a.val.val,by
    intro same
    exact a.val.property.1 (label_iso_injective labels (same.trans header.symm)),
    (colored a.val.val).trans a.val.property.2⟩,by
      change allocation.owner (labels.backward (labels.forward a.val.val))=q
      rw [labels.left_inverse]; exact a.property⟩
  backward a := ⟨⟨labels.backward a.val.val,by
    intro same
    have recovered := congrArg labels.forward same
    rw [labels.right_inverse,header] at recovered
    exact a.val.property.1 recovered,
    by have same := colored (labels.backward a.val.val)
       rw [labels.right_inverse] at same
       exact same.symm.trans a.val.property.2⟩,a.property⟩
  left_inverse a := by apply Subtype.ext; apply Subtype.ext; exact labels.left_inverse _
  right_inverse a := by apply Subtype.ext; apply Subtype.ext; exact labels.right_inverse _

noncomputable def markedTowerPhysicalAllocationRelabel
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    MarkedTowerPhysicalLabelAllocation vertices frame marks where
  owner a := allocation.owner (labels.backward a)
  entry q := labels.forward (allocation.entry q)
  headerOwner := by
    have fixed := congrArg labels.backward header
    rw [labels.left_inverse] at fixed
    rw [←fixed]
    exact allocation.headerOwner
  headerEntry := (congrArg labels.forward allocation.headerEntry).trans header
  entryIn q := by rw [labels.left_inverse]; exact allocation.entryIn q
  entryColor q proper := (colored (allocation.entry q)).trans (allocation.entryColor q proper)
  populations color q := (allocation.populations color q).trans
    (by let iso := markedTowerPhysicalAllocationRelabelFiberLabels vertices frame marks labels header colored allocation color q
        exact bijection_listing_length _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse)

end PhysicalAllocationRelabeling

section FreshPinnedPhysicalAllocations
variable (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (fresh : C) (proper : fresh≠frame.entry frame.root) (unmarked : ¬marks fresh)
variable (entry : frame.entry (frame.owner fresh)=fresh)

abbrev MarkedTowerPhysicalFreshPinnedAllocation :=
  {allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks // allocation.entry (frame.owner fresh)=fresh}

noncomputable def markedTowerPhysicalFreshPinnedAllocationListing :
    FiniteListing (MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :=
  subtypeListing (markedTowerPhysicalLabelAllocationListing vertices frame marks) _

include proper entry in
theorem marked_tower_physical_fresh_ENTIRE_slot_nonroot : frame.owner fresh≠frame.root := by
  intro same
  exact proper (entry.symm.trans (congrArg frame.entry same))

include proper unmarked entry in
noncomputable def markedTowerPhysicalAllocatedFreshChoice
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    {a : C // a≠frame.entry frame.root ∧ decide (marks a)=false} :=
  ⟨allocation.entry (frame.owner fresh),by
    intro same
    exact marked_tower_physical_fresh_ENTIRE_slot_nonroot frame fresh proper entry
      ((allocation.entryIn _).symm.trans ((congrArg allocation.owner same).trans allocation.headerOwner)),
    (allocation.entryColor _ (marked_tower_physical_fresh_ENTIRE_slot_nonroot frame fresh proper entry)).trans
      (by rw [entry]; exact decide_eq_false unmarked)⟩

noncomputable def markedTowerPhysicalFreshSwapAllocation
    (a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=false})
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    MarkedTowerPhysicalLabelAllocation vertices frame marks :=
  markedTowerPhysicalAllocationRelabel vertices frame marks (swapLabelIso fresh a.val)
    (by change swapLabels fresh a.val (frame.entry frame.root)=frame.entry frame.root
        simp only [swapLabels,ite_eq_right (Ne.symm proper),ite_eq_right (Ne.symm a.property.1)])
    (marked_tower_colored_swap_ENTIRE_tag (fun b => decide (marks b)) fresh a.val
      ((decide_eq_false unmarked).trans a.property.2.symm)) allocation

theorem marked_tower_physical_fresh_swap_ENTIRE_involution
    (a : {a : C // a≠frame.entry frame.root ∧ decide (marks a)=false})
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    markedTowerPhysicalFreshSwapAllocation vertices frame marks fresh proper unmarked a
      (markedTowerPhysicalFreshSwapAllocation vertices frame marks fresh proper unmarked a allocation)=allocation := by
  apply marked_tower_physical_label_allocation_ENTIRE_ext
  · funext b
    change allocation.owner (swapLabels fresh a.val (swapLabels fresh a.val b))=allocation.owner b
    rw [swap_labels_twice]
  · funext q
    change swapLabels fresh a.val (swapLabels fresh a.val (allocation.entry q))=allocation.entry q
    exact swap_labels_twice _ _ _

noncomputable def markedTowerPhysicalAllocationToFreshPinnedChoice
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) :
    MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh ×
      {a : C // a≠frame.entry frame.root ∧ decide (marks a)=false} := by
  let a := markedTowerPhysicalAllocatedFreshChoice vertices frame marks fresh proper unmarked entry allocation
  refine ⟨⟨markedTowerPhysicalFreshSwapAllocation vertices frame marks fresh proper unmarked a allocation,?_⟩,a⟩
  change swapLabels fresh a.val (allocation.entry (frame.owner fresh))=fresh
  change swapLabels fresh a.val a.val=fresh
  by_cases same : a.val=fresh
  · rw [same,swap_labels_first]
  · simp [swapLabels,same]

noncomputable def markedTowerPhysicalFreshPinnedChoiceToAllocation
    (choice : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh ×
      {a : C // a≠frame.entry frame.root ∧ decide (marks a)=false}) :
    MarkedTowerPhysicalLabelAllocation vertices frame marks :=
  markedTowerPhysicalFreshSwapAllocation vertices frame marks fresh proper unmarked choice.2 choice.1.val

noncomputable def markedTowerPhysicalFreshPinnedAllocationChoiceLabels :
    LabelIso (MarkedTowerPhysicalLabelAllocation vertices frame marks)
      (MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh ×
        {a : C // a≠frame.entry frame.root ∧ decide (marks a)=false}) where
  forward := markedTowerPhysicalAllocationToFreshPinnedChoice vertices frame marks fresh proper unmarked entry
  backward := markedTowerPhysicalFreshPinnedChoiceToAllocation vertices frame marks fresh proper unmarked
  left_inverse allocation := marked_tower_physical_fresh_swap_ENTIRE_involution vertices frame marks fresh proper unmarked _ allocation
  right_inverse choice := by
    have chosen : markedTowerPhysicalAllocatedFreshChoice vertices frame marks fresh proper unmarked entry
        (markedTowerPhysicalFreshPinnedChoiceToAllocation vertices frame marks fresh proper unmarked choice)=choice.2 := by
      apply Subtype.ext
      change swapLabels fresh choice.2.val (choice.1.val.entry (frame.owner fresh))=choice.2.val
      rw [choice.1.property,swap_labels_first]
    apply Prod.ext
    · apply Subtype.ext
      change markedTowerPhysicalFreshSwapAllocation vertices frame marks fresh proper unmarked
        (markedTowerPhysicalAllocatedFreshChoice vertices frame marks fresh proper unmarked entry
          (markedTowerPhysicalFreshPinnedChoiceToAllocation vertices frame marks fresh proper unmarked choice))
        (markedTowerPhysicalFreshPinnedChoiceToAllocation vertices frame marks fresh proper unmarked choice)=choice.1.val
      rw [chosen]
      exact marked_tower_physical_fresh_swap_ENTIRE_involution vertices frame marks fresh proper unmarked choice.2 choice.1.val
    · exact chosen

include proper unmarked entry in
theorem marked_tower_physical_fresh_pinned_ENTIRE_allocation_scaled_multinomial :
    (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh).elements.length *
      (markedTowerPhysicalLabelPool vertices frame marks false).elements.length=
        markedTowerPhysicalSlotAllocationFactor vertices frame marks := by
  let labels := markedTowerPhysicalFreshPinnedAllocationChoiceLabels vertices frame marks fresh proper unmarked entry
  have count := bijection_listing_length (markedTowerPhysicalLabelAllocationListing vertices frame marks)
    (productListing (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh)
      (markedTowerPhysicalLabelPool vertices frame marks false))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have original := marked_tower_physical_ENTIRE_label_allocation_cell_factor_count vertices frame marks
  rw [cardinality_from_listing _ (markedTowerPhysicalLabelAllocationListing vertices frame marks)] at original
  change _=(listProduct (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh).elements
    (markedTowerPhysicalLabelPool vertices frame marks false).elements).length at count
  rw [listProduct_length] at count
  exact count.symm.trans original

include proper unmarked entry in
theorem marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial :
    (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh).elements.length=
      markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length := by
  have positive := finite_listing_positive (markedTowerPhysicalLabelPool vertices frame marks false)
    ⟨fresh,proper,decide_eq_false unmarked⟩
  rw [←marked_tower_physical_fresh_pinned_ENTIRE_allocation_scaled_multinomial vertices frame marks fresh proper unmarked entry,
    Nat.mul_div_cancel _ positive]

include entry in
theorem marked_tower_physical_fresh_pinned_ENTIRE_global_fresh_fixed
    (allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :
    (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation.val).val.forward fresh=fresh := by
  exact (congrArg (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation.val).val.forward entry.symm).trans
    ((marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation.val _).trans allocation.property)

end FreshPinnedPhysicalAllocations

section ReturnedPhysicalAllocationCensus
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

theorem marked_tower_physical_native_fresh_ENTIRE_derived_pins (fresh : C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    fresh≠frame.entry frame.root ∧ ¬marks fresh ∧ frame.entry (frame.owner fresh)=fresh ∧
      (∀ a,frame.owner a=frame.owner fresh → a=fresh) := by
  have returned := colors.properReturn (frame.owner fresh) rfl
  have thin : ¬MarkedTowerPhysicalCellFat frame (frame.owner fresh) :=
    fun fat => returned.2.2 ⟨returned.1,fat⟩
  have singleton : ∀ a,frame.owner a=frame.owner fresh → a=fresh := by
    intro a owner
    exact Classical.byContradiction (fun different => thin ⟨a,fresh,owner,rfl,different⟩)
  refine ⟨?_,?_,singleton _ (frame.entryIn _),singleton⟩
  · intro same
    exact returned.1 ((congrArg frame.owner same).trans (frame.entryIn _))
  · intro marked
    exact returned.2.1 ⟨returned.1,⟨fresh,marked,rfl⟩,thin⟩

noncomputable def markedTowerFiniteReturnedALLKeyIndexingCensus (ret : Option C) : Nat :=
  (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
        ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int) *
          markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key).toNat)).sum)).sum)

noncomputable def markedTowerFiniteReturnedFrameCensus (ret : Option C) : Nat :=
  markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks ret /
    Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))

theorem marked_tower_finite_returned_ENTIRE_ALL_key_indexing_before_J_division (ret : Option C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)) :
    markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks ret=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame
        (frame.entry frame.root) marks ret⟩ *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  have original := marked_tower_finite_native_ENTIRE_ALL_FULL_key_fibers_count frame marks fuel vertices
    (frame.entry frame.root) ret colors
  rw [←original]
  unfold markedTowerFiniteReturnedALLKeyIndexingCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [marked_tower_finite_native_ENTIRE_FULL_key_recursive_population_count frame marks fuel vertices
    (frame.entry frame.root) ret colors key]
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  have count := marked_tower_finite_returned_ENTIRE_recursive_FULL_key_native_profile_scalar_census
    fuel vertices frame marks ret (frame.entry frame.root) rfl indexing key colors
  exact (congrArg Int.toNat count).symm.trans (Int.toNat_natCast _)

theorem marked_tower_finite_returned_ENTIRE_frame_census_actual_physical_population (ret : Option C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)) :
    markedTowerFiniteReturnedFrameCensus fuel vertices frame marks ret=
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame
        (frame.entry frame.root) marks ret⟩ := by
  unfold markedTowerFiniteReturnedFrameCensus
  rw [marked_tower_finite_returned_ENTIRE_ALL_key_indexing_before_J_division fuel vertices frame marks ret colors,
    Nat.mul_div_cancel _ (factorial_positive _)]

theorem marked_tower_physical_allocated_returned_ENTIRE_ALL_key_indexing_census
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (ret : Option C) :
    markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks ret=
      markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks ret := by
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
  let coords := markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation
  have marked : ∀ a,marks a ↔ marks ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a) :=
    fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation a).symm
  have counts := marked_tower_physical_frame_ENTIRE_native_shape_counts frame other marks coords marked
  unfold markedTowerFiniteReturnedALLKeyIndexingCensus
  apply weighted_sum_relabel _ _ (markedTowerPhysicalFrameNativeFullKeyLabels frame other marks coords marked) _ _
  intro key
  apply weighted_sum_relabel _ _ (markedTowerPhysicalFrameNativeChildIndexingLabels frame other marks coords marked) _ _
  intro indexing
  have coefficient : markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key=
      markedTowerFiniteReturnedFULLKeyNativeCoefficient other marks ret
        ((markedTowerPhysicalFrameNativeFullKeyLabels frame other marks coords marked).forward key) := by
    have same : (ret.map frame.owner).isSome=(ret.map other.owner).isSome := by cases ret <;> rfl
    unfold markedTowerFiniteReturnedFULLKeyNativeCoefficient
    rw [same]
    exact marked_tower_numeric_FULL_key_equal_ENTIRE_native_coefficient (congrArg (fun n => n-1) counts.1)
      counts.2.1 counts.2.2 key _
  rw [coefficient]
  apply congrArg (fun scalar : Int => ((markedTowerFiniteReturnedFULLKeyNativeCoefficient other marks ret
    ((markedTowerPhysicalFrameNativeFullKeyLabels frame other marks coords marked).forward key) : Int) * scalar).toNat)
  rw [marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum,
    marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum]
  rw [marked_tower_physical_frame_ENTIRE_FULL_key_signature frame other marks coords marked indexing key]
  exact marked_tower_physical_allocated_ENTIRE_compatible_signature_child_scalar_sum fuel vertices frame marks allocation _

theorem marked_tower_physical_allocated_returned_ENTIRE_frame_census
    (allocation : MarkedTowerPhysicalLabelAllocation vertices frame marks) (ret : Option C) :
    markedTowerFiniteReturnedFrameCensus fuel vertices frame marks ret=
      markedTowerFiniteReturnedFrameCensus fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation) marks ret := by
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation
  let coords := markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation
  have marked : ∀ a,marks a ↔ marks ((markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation).val.forward a) :=
    fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation a).symm
  have counts := marked_tower_physical_frame_ENTIRE_native_shape_counts frame other marks coords marked
  unfold markedTowerFiniteReturnedFrameCensus
  rw [marked_tower_physical_allocated_returned_ENTIRE_ALL_key_indexing_census fuel vertices frame marks allocation ret,counts.2.2]

theorem marked_tower_physical_fresh_pinned_ENTIRE_native_slot_colors (fresh : C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
    (allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :
    let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val
    LevelSlotColorSpec other.root (markedTowerPhysicalSingletonSlots other marks)
      (markedTowerPhysicalChildSlots other) ((some fresh).map other.owner) := by
  dsimp only
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val
  have slots := marked_tower_physical_ENTIRE_allocated_native_slot_colors vertices frame marks allocation.val
  have owner : allocation.val.owner fresh=frame.owner fresh :=
    (congrArg allocation.val.owner allocation.property.symm).trans (allocation.val.entryIn _)
  refine ⟨fun q h => colors.markNonroot q ((slots q).1.mpr h),
    fun q h => colors.childNonroot q ((slots q).2.mpr h),
    fun q h k => colors.disjoint q ((slots q).1.mpr h) ((slots q).2.mpr k),?_⟩
  intro r returned
  have same : r=frame.owner fresh := (Option.some.inj returned).symm.trans owner
  cases same
  have proper := colors.properReturn (frame.owner fresh) rfl
  exact ⟨proper.1,fun h => proper.2.1 ((slots _).1.mpr h),fun h => proper.2.2 ((slots _).2.mpr h)⟩

noncomputable def markedTowerPhysicalFreshPinnedFiniteAcceptedContentsListing (fresh : C) :=
  sigmaListing (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh) (fun allocation =>
    markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) (frame.entry frame.root) marks (some fresh))

noncomputable def markedTowerPhysicalFreshPinnedFiniteSourceLabels (fresh : C) :
    LabelIso
      (Sigma (fun allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh =>
        {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices
            (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) marks (some fresh) //
          MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices
            (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) (frame.entry frame.root) marks (some fresh) contents}))
      (Sigma (fun allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh =>
        MarkedTowerFiniteReturnedLiftContents fuel vertices
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) marks (some fresh))) :=
  sigmaFiberwiseLabels _ _ (fun allocation =>
    (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) (frame.entry frame.root) marks (some fresh)).trans
    (markedTowerFiniteReturnedLiftContentsLabels fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) marks (some fresh)
      (frame.entry frame.root) allocation.val.headerEntry))

theorem marked_tower_physical_fresh_pinned_ENTIRE_accepted_contents_multinomial_J_census (fresh : C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    finiteCardinality ⟨markedTowerPhysicalFreshPinnedFiniteAcceptedContentsListing fuel vertices frame marks fresh⟩=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
      (markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks (some fresh) /
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  rw [cardinality_sigma (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh)]
  have each (allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) (frame.entry frame.root) marks (some fresh)⟩=
        markedTowerFiniteReturnedFrameCensus fuel vertices frame marks (some fresh) := by
    let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val
    have counted := marked_tower_finite_returned_ENTIRE_frame_census_actual_physical_population fuel vertices other marks
      (some fresh) (marked_tower_physical_fresh_pinned_ENTIRE_native_slot_colors vertices frame marks fresh colors allocation)
    have header : other.entry other.root=frame.entry frame.root := allocation.val.headerEntry
    have same := congrArg (fun h => finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing
      fuel vertices other h marks (some fresh)⟩) header
    exact same.symm.trans (counted.symm.trans
      (marked_tower_physical_allocated_returned_ENTIRE_frame_census fuel vertices frame marks allocation.val (some fresh)).symm)
  change ((markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh).elements.map
    (fun allocation => finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) (frame.entry frame.root) marks (some fresh)⟩)).sum=_
  simp only [each]
  rw [sum_map_constant,
    marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1]
  rfl

noncomputable def markedTowerPhysicalFreshPinnedFiniteSourceListing (fresh : C) :=
  sigmaListing (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh) (fun allocation =>
    let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val
    sigmaListing (levelMarkedFlatGraphListing other.vertices other.root
      (fun q => markedTowerPhysicalSingletonSlots other marks q ∨ markedTowerPhysicalChildSlots other q)
      ((some fresh).map other.owner)) (fun outer =>
      sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices other marks) (fun children =>
        markedTowerFiniteReturnedCoveredCellProductListing fuel vertices other marks (some fresh) outer children.val)))

theorem marked_tower_physical_fresh_pinned_ENTIRE_independent_source_multinomial_J_census (fresh : C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    finiteCardinality ⟨markedTowerPhysicalFreshPinnedFiniteSourceListing fuel vertices frame marks fresh⟩=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
      (markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks (some fresh) /
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  let labels := markedTowerPhysicalFreshPinnedFiniteSourceLabels fuel vertices frame marks fresh
  have same := cardinality_bijection
    ⟨markedTowerPhysicalFreshPinnedFiniteAcceptedContentsListing fuel vertices frame marks fresh⟩
    ⟨markedTowerPhysicalFreshPinnedFiniteSourceListing fuel vertices frame marks fresh⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact same.symm.trans
    (marked_tower_physical_fresh_pinned_ENTIRE_accepted_contents_multinomial_J_census fuel vertices frame marks fresh colors)

theorem marked_tower_physical_fresh_pinned_ENTIRE_source_ALL_actual_return_columns (fresh : C)
    (stock : Sigma (fun allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh =>
      {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) marks (some fresh) //
        MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) (frame.entry frame.root) marks (some fresh) contents})) :
    let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks stock.fst.val
    let sources := ((markedTowerPhysicalFreshPinnedFiniteSourceLabels fuel vertices frame marks fresh).forward stock).snd
    ∀ q (a : SelfcoreTowerCell other.owner q),
      markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices other marks (some fresh)
        sources.fst sources.snd.fst.val q (sources.snd.snd q) a ↔
      markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel vertices other marks (some fresh) stock.snd.val) a.val fresh := by
  dsimp only
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks stock.fst.val
  let node := (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices other
    (frame.entry frame.root) marks (some fresh)).forward stock.snd
  exact marked_tower_finite_returned_ENTIRE_physical_inherited_profile_actual_graph fuel vertices other marks (some fresh)
    (frame.entry frame.root) stock.fst.val.headerEntry node fresh rfl

theorem marked_tower_physical_fresh_pinned_ENTIRE_source_ALL_actual_return_populations (fresh : C)
    (stock : Sigma (fun allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh =>
      {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) marks (some fresh) //
        MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices
          (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) (frame.entry frame.root) marks (some fresh) contents})) :
    let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks stock.fst.val
    let sources := ((markedTowerPhysicalFreshPinnedFiniteSourceLabels fuel vertices frame marks fresh).forward stock).snd
    let graph := markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode fuel vertices other marks (some fresh) stock.snd.val)
    ∀ q (fat : MarkedTowerPhysicalCellFat other q),
      let profile := ((markedTowerFiniteReturnedFatCellProfileLabels fuel vertices other marks (some fresh)
        sources.fst sources.snd.fst.val q fat).forward (sources.snd.snd q)).fst
      (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices other marks sources.snd.fst.val q fat) profile.val).elements.length=
        selectionSize (subtypeListing vertices (fun a => other.owner a=q)).elements (fun a => graph a.val fresh) ∧
      (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices other marks sources.snd.fst.val q fat)
        (fun a => ¬profile.val a)).elements.length=
        selectionSize (subtypeListing vertices (fun a => other.owner a=q)).elements
          (fun a => markedTowerPhysicalTreeRelation
            (markedTowerFiniteRootDecodedChildren fuel vertices other marks sources.snd.fst.val q fat) (some a) none ∧
            ¬graph a.val fresh) := by
  dsimp only
  let other := markedTowerPhysicalAllocatedLevelFrame vertices frame marks stock.fst.val
  let node := (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices other
    (frame.entry frame.root) marks (some fresh)).forward stock.snd
  exact marked_tower_finite_returned_ENTIRE_profile_actual_graph_populations fuel vertices other marks (some fresh)
    (frame.entry frame.root) stock.fst.val.headerEntry node fresh rfl

end ReturnedPhysicalAllocationCensus

/- The fresh-slot premises above are derived for EVERY actual original returned
   node, without a supplied alphabet or a conditional grammar premise. -/
theorem marked_tower_original_return_node_ENTIRE_fresh_pinned_source_multinomial_J_census
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) (fuel : Nat) :
    let returned := node.returnState state
    let frame := markedTowerOriginalPhysicalLevelFrame returned
    finiteCardinality ⟨markedTowerPhysicalFreshPinnedFiniteSourceListing fuel returned.vertices frame returned.marks none⟩=
      (markedTowerPhysicalSlotAllocationFactor returned.vertices frame returned.marks /
        (markedTowerPhysicalLabelPool returned.vertices frame returned.marks false).elements.length) *
      (markedTowerFiniteReturnedALLKeyIndexingCensus fuel returned.vertices frame returned.marks (some none) /
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  dsimp only
  exact marked_tower_physical_fresh_pinned_ENTIRE_independent_source_multinomial_J_census fuel
    (node.returnState state).vertices (markedTowerOriginalPhysicalLevelFrame (node.returnState state))
    (node.returnState state).marks none
    (marked_tower_original_ENTIRE_actual_fresh_slot_colors (node.returnState state) none
      (original_tower_return_fresh_fiber state node)
      (marked_tower_original_node_ENTIRE_actual_native_return_spec state node))

end ReducibleFlow.Formal

/-! FR467: ENTIRE fresh-distinguished returned profile/source census with both
physical naming divisions. Routed arithmetic and SOURCE/cache/PROGRAM remain open. -/

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}
section FreshPhysicalProfiles
variable (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C)

noncomputable def markedTowerPhysicalFreshSlotProfile (q : frame.quotient) : Bool × (Bool × Bool × Nat × Nat) :=
  (decide (q=frame.owner fresh),markedTowerPhysicalSlotProfile vertices frame marks q)

noncomputable def markedTowerFiniteEntryShapeFreshSlotProfile (shape : MarkedTowerFiniteEntryShape C)
    (q : MarkedTowerFiniteEntrySlot shape.fst) : Bool × (Bool × Bool × Nat × Nat) :=
  (decide (q.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices (frame.entry frame.root) marks shape q)

abbrev MarkedTowerPhysicalFreshProfileNamedShape :=
  Sigma (fun shape : {shape : MarkedTowerFiniteEntryShape C // shape.snd.val.val=frame.entry frame.root} =>
    ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
      (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val))

noncomputable def markedTowerPhysicalFreshProfileShapeNamesListing (shape : MarkedTowerFiniteEntryShape C) :=
  subtypeListing (markedTowerFiniteBetweenLabelsListing frame.vertices
    (subtypeListing vertices (fun a => shape.fst.val a=a)))
    (fun labels => ∀ q,markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape (labels.forward q)=
      markedTowerPhysicalFreshSlotProfile vertices frame marks fresh q)

noncomputable def markedTowerPhysicalFreshProfileNamedShapeListing :
    FiniteListing (MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh) :=
  sigmaListing (subtypeListing (markedTowerFiniteEntryShapeListing vertices)
    (fun shape => shape.snd.val.val=frame.entry frame.root))
    (fun shape => markedTowerPhysicalFreshProfileShapeNamesListing vertices frame marks fresh shape.val)

def markedTowerPhysicalFreshProfileForget
    (shape : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh) :
    MarkedTowerPhysicalProfileNamedShape vertices frame marks :=
  ⟨shape.fst,shape.snd.val,fun q => congrArg Prod.snd (shape.snd.property q)⟩

theorem marked_tower_physical_fresh_ENTIRE_profile_forget_injective
    (first second : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh)
    (same : markedTowerPhysicalFreshProfileForget vertices frame marks fresh first=
      markedTowerPhysicalFreshProfileForget vertices frame marks fresh second) : first=second := by
  rcases first with ⟨first,firstNames⟩
  rcases second with ⟨second,secondNames⟩
  have shapes : first=second := congrArg Sigma.fst same
  cases shapes
  have names : firstNames=secondNames := by
    apply Subtype.ext
    apply label_iso_ext
    intro q
    have physical := congrArg (fun shape : MarkedTowerPhysicalProfileNamedShape vertices frame marks =>
      (shape.snd.val.forward q).val) same
    exact Subtype.ext physical
  cases names
  rfl

noncomputable def markedTowerPhysicalFreshPinnedAllocationToProfileShape
    (allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :
    MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh :=
  let old := markedTowerPhysicalAllocationToProfileShape vertices frame marks allocation.val
  ⟨old.fst,old.snd.val,fun q => by
    apply Prod.ext
    · have pins : allocation.val.entry q=fresh ↔ q=frame.owner fresh :=
        ⟨fun same => (allocation.val.entryIn q).symm.trans
          (congrArg allocation.val.owner (same.trans allocation.property.symm) |>.trans (allocation.val.entryIn _)),
          fun same => (congrArg allocation.val.entry same).trans allocation.property⟩
      exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (propext pins)
    · exact old.snd.property q⟩

noncomputable def markedTowerPhysicalFreshProfileShapeToAllocation
    (shape : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh) :
    MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh :=
  ⟨markedTowerPhysicalProfileShapeToAllocation vertices frame marks
    (markedTowerPhysicalFreshProfileForget vertices frame marks fresh shape),by
      change (shape.snd.val.forward (frame.owner fresh)).val=fresh
      have pin := congrArg Prod.fst (shape.snd.property (frame.owner fresh))
      simpa only [markedTowerFiniteEntryShapeFreshSlotProfile,markedTowerPhysicalFreshSlotProfile,
        decide_true,decide_eq_true_eq] using pin⟩

noncomputable def markedTowerPhysicalFreshPinnedAllocationProfileShapeLabels :
    LabelIso (MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh)
      (MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh) where
  forward := markedTowerPhysicalFreshPinnedAllocationToProfileShape vertices frame marks fresh
  backward := markedTowerPhysicalFreshProfileShapeToAllocation vertices frame marks fresh
  left_inverse allocation := by
    apply Subtype.ext
    exact marked_tower_physical_ENTIRE_allocation_profile_shape_inverse vertices frame marks allocation.val
  right_inverse shape := by
    apply marked_tower_physical_fresh_ENTIRE_profile_forget_injective vertices frame marks fresh
    exact marked_tower_physical_ENTIRE_profile_shape_allocation_inverse vertices frame marks
      (markedTowerPhysicalFreshProfileForget vertices frame marks fresh shape)

abbrev MarkedTowerPhysicalFreshProfileShape :=
  {shape : {shape : MarkedTowerFiniteEntryShape C // shape.snd.val.val=frame.entry frame.root} //
    Nonempty (ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
      (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val))}

noncomputable def markedTowerPhysicalFreshProfileShapeListing :
    FiniteListing (MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh) :=
  subtypeListing (subtypeListing (markedTowerFiniteEntryShapeListing vertices)
    (fun shape => shape.snd.val.val=frame.entry frame.root)) _

theorem marked_tower_physical_fresh_ENTIRE_profile_shape_iff_numeric_histograms
    (shape : {shape : MarkedTowerFiniteEntryShape C // shape.snd.val.val=frame.entry frame.root}) :
    Nonempty (ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
      (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val)) ↔
    ∀ profile : Bool × (Bool × Bool × Nat × Nat),
      (tagFiberListing frame.vertices (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh) profile).elements.length=
        (tagFiberListing (subtypeListing vertices (fun a => shape.val.fst.val a=a))
          (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val) profile).elements.length :=
  colored_labels_exist_iff_sizes frame.vertices (subtypeListing vertices (fun a => shape.val.fst.val a=a)) _ _

def markedTowerPhysicalFreshProfileShapeNameSplitLabels :
    LabelIso (MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh)
      (Sigma (fun shape : MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh =>
        ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
          (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val))) where
  forward shape := ⟨⟨shape.fst,⟨shape.snd⟩⟩,shape.snd⟩
  backward shape := ⟨shape.fst.val,shape.snd⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def markedTowerPhysicalFreshProfileSlotImageTag :=
  finiteTagImageTag (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
noncomputable def markedTowerPhysicalFreshProfileSlotImageListing :=
  finiteTagImageListing frame.vertices (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)

def markedTowerPhysicalFreshProfilePermutationImageLabels :
    LabelIso (ColoredPermutation (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh))
      (ColoredPermutation (markedTowerPhysicalFreshProfileSlotImageTag vertices frame marks fresh)) where
  forward labels := ⟨labels.val,fun q => Subtype.ext (labels.property q)⟩
  backward labels := ⟨labels.val,fun q => congrArg Subtype.val (labels.property q)⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def markedTowerPhysicalFreshProfileNamingFactor : Nat :=
  ((markedTowerPhysicalFreshProfileSlotImageListing vertices frame marks fresh).elements.map (fun profile =>
    Factorial (tagFiberListing frame.vertices
      (markedTowerPhysicalFreshProfileSlotImageTag vertices frame marks fresh) profile).elements.length)).prod

theorem marked_tower_physical_fresh_ENTIRE_profile_permutation_factor :
    (coloredPermutationListing frame.vertices (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)).elements.length=
      markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh := by
  let labels := markedTowerPhysicalFreshProfilePermutationImageLabels vertices frame marks fresh
  exact (bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (colored_permutation_factorial_product frame.vertices
      (markedTowerPhysicalFreshProfileSlotImageListing vertices frame marks fresh)
      (markedTowerPhysicalFreshProfileSlotImageTag vertices frame marks fresh))

theorem marked_tower_physical_fresh_ENTIRE_profile_naming_fiber_count
    (shape : MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh) :
    (markedTowerPhysicalFreshProfileShapeNamesListing vertices frame marks fresh shape.val.val).elements.length=
      markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh := by
  let labels := coloredLabelIsoBaseLabels (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
    (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val) (Classical.choice shape.property)
  exact (bijection_listing_length
    (coloredPermutationListing frame.vertices (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh))
    (markedTowerPhysicalFreshProfileShapeNamesListing vertices frame marks fresh shape.val.val)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).symm.trans
      (marked_tower_physical_fresh_ENTIRE_profile_permutation_factor vertices frame marks fresh)

theorem marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive :
    0<markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh := by
  rw [←marked_tower_physical_fresh_ENTIRE_profile_permutation_factor vertices frame marks fresh]
  exact finite_listing_positive _ ⟨LabelIso.identity _,fun _ => rfl⟩

theorem marked_tower_physical_fresh_ENTIRE_profile_shape_naming_product :
    (markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length *
      markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh=
        (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh).elements.length := by
  let stock := sigmaListing (markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh)
    (fun shape => markedTowerPhysicalFreshProfileShapeNamesListing vertices frame marks fresh shape.val.val)
  let split := markedTowerPhysicalFreshProfileShapeNameSplitLabels vertices frame marks fresh
  let alloc := markedTowerPhysicalFreshPinnedAllocationProfileShapeLabels vertices frame marks fresh
  have same := bijection_listing_length (markedTowerPhysicalFreshProfileNamedShapeListing vertices frame marks fresh)
    stock split.forward split.backward split.left_inverse split.right_inverse
  have allocated := bijection_listing_length (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh)
    (markedTowerPhysicalFreshProfileNamedShapeListing vertices frame marks fresh)
    alloc.forward alloc.backward alloc.left_inverse alloc.right_inverse
  have count := cardinality_sigma (markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh)
    (fun shape => ⟨markedTowerPhysicalFreshProfileShapeNamesListing vertices frame marks fresh shape.val.val⟩) ⟨stock⟩
  rw [cardinality_from_listing _ stock] at count
  have fibers (shape : MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh) :
      finiteCardinality ⟨markedTowerPhysicalFreshProfileShapeNamesListing vertices frame marks fresh shape.val.val⟩=
        markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh :=
    (cardinality_from_listing _ _).trans
      (marked_tower_physical_fresh_ENTIRE_profile_naming_fiber_count vertices frame marks fresh shape)
  simp only [fibers] at count
  rw [sum_map_constant] at count
  exact count.symm.trans (same.symm.trans allocated.symm)

theorem marked_tower_physical_fresh_ENTIRE_unframed_profile_shape_multinomial_count
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    (markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh).elements.length=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) /
        markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh := by
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  rw [←marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,
    ←marked_tower_physical_fresh_ENTIRE_profile_shape_naming_product vertices frame marks fresh,
    Nat.mul_div_cancel _ (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh)]

end FreshPhysicalProfiles
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

section ReturnedIdentityCensus
variable (fuel : Nat) (vertices : FiniteListing C) (first second : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (coords : MarkedTowerPhysicalFrameCoordinates (LabelIso.identity C) first second)

include coords in
theorem marked_tower_physical_identity_frame_returned_ENTIRE_ALL_key_indexing_census (ret : Option C) :
    markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices first marks ret=
      markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices second marks ret := by
  have counts := marked_tower_physical_frame_ENTIRE_native_shape_counts first second marks coords (fun _ => Iff.rfl)
  unfold markedTowerFiniteReturnedALLKeyIndexingCensus
  apply weighted_sum_relabel _ _ (markedTowerPhysicalFrameNativeFullKeyLabels first second marks coords (fun _ => Iff.rfl)) _ _
  intro key
  apply weighted_sum_relabel _ _ (markedTowerPhysicalFrameNativeChildIndexingLabels first second marks coords (fun _ => Iff.rfl)) _ _
  intro indexing
  have coefficient : markedTowerFiniteReturnedFULLKeyNativeCoefficient first marks ret key=
      markedTowerFiniteReturnedFULLKeyNativeCoefficient second marks ret
        ((markedTowerPhysicalFrameNativeFullKeyLabels first second marks coords (fun _ => Iff.rfl)).forward key) := by
    have same : (ret.map first.owner).isSome=(ret.map second.owner).isSome := by cases ret <;> rfl
    unfold markedTowerFiniteReturnedFULLKeyNativeCoefficient
    rw [same]
    exact marked_tower_numeric_FULL_key_equal_ENTIRE_native_coefficient (congrArg (fun n => n-1) counts.1)
      counts.2.1 counts.2.2 key _
  rw [coefficient,marked_tower_physical_identity_frame_ENTIRE_literal_FULL_key_compatible_census
    fuel vertices first second marks coords indexing key]

end ReturnedIdentityCensus

section WholeFreshProfileCensus
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))

include colors in
theorem marked_tower_physical_fresh_ENTIRE_profile_named_actual_entry_slot_colors
    (shape : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh) :
    let actual := markedTowerFiniteEntryShapeFrame vertices shape.fst.val
    LevelSlotColorSpec actual.root (markedTowerPhysicalSingletonSlots actual marks)
      (markedTowerPhysicalChildSlots actual) ((some fresh).map actual.owner) := by
  dsimp only
  let old := markedTowerPhysicalFreshProfileForget vertices frame marks fresh shape
  let allocation := markedTowerPhysicalFreshProfileShapeToAllocation vertices frame marks fresh shape
  let named := markedTowerPhysicalProfileNamedShapeFrame vertices frame marks old
  let actual := markedTowerFiniteEntryShapeFrame vertices shape.fst.val
  let coords := markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks old
  have slots := marked_tower_physical_identity_ENTIRE_native_slot_colors coords marks marks (fun _ => Iff.rfl)
  have returned := (marked_tower_physical_fresh_pinned_ENTIRE_native_slot_colors vertices frame marks fresh colors allocation).properReturn
    (named.owner fresh) rfl
  have noneColors := marked_tower_physical_ENTIRE_no_return_slot_colors actual marks
  refine ⟨noneColors.markNonroot,noneColors.childNonroot,noneColors.disjoint,?_⟩
  intro r equality
  have chosen : r=actual.owner fresh := (Option.some.inj equality).symm
  cases chosen
  have owned : coords.quotient.forward (named.owner fresh)=actual.owner fresh := coords.owner fresh
  rw [←owned]
  refine ⟨?_,fun marked => returned.2.1 ((slots _).1.mp marked),fun fat => returned.2.2 ((slots _).2.mp fat)⟩
  intro same
  exact returned.1 (label_iso_injective coords.quotient (same.trans coords.root.symm))

include frame in
theorem marked_tower_physical_fresh_ENTIRE_profile_named_actual_entry_returned_census
    (shape : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh) :
    markedTowerFiniteReturnedFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.fst.val) marks (some fresh)=
      markedTowerFiniteReturnedFrameCensus fuel vertices frame marks (some fresh) := by
  let old := markedTowerPhysicalFreshProfileForget vertices frame marks fresh shape
  let named := markedTowerPhysicalProfileNamedShapeFrame vertices frame marks old
  let actual := markedTowerFiniteEntryShapeFrame vertices shape.fst.val
  let coords := markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks old
  have counts := marked_tower_physical_frame_ENTIRE_native_shape_counts named actual marks coords (fun _ => Iff.rfl)
  have entire := marked_tower_physical_identity_frame_returned_ENTIRE_ALL_key_indexing_census fuel vertices named actual marks coords (some fresh)
  have normalization : markedTowerFiniteReturnedFrameCensus fuel vertices named marks (some fresh)=
      markedTowerFiniteReturnedFrameCensus fuel vertices actual marks (some fresh) := by
    unfold markedTowerFiniteReturnedFrameCensus
    rw [entire,counts.2.2]
  exact normalization.symm.trans
    (marked_tower_physical_allocated_returned_ENTIRE_frame_census fuel vertices frame marks
      (markedTowerPhysicalProfileShapeToAllocation vertices frame marks old) (some fresh)).symm

include colors in
theorem marked_tower_physical_fresh_ENTIRE_unframed_profile_actual_entry_slot_colors
    (shape : MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh) :
    let actual := markedTowerFiniteEntryShapeFrame vertices shape.val.val
    LevelSlotColorSpec actual.root (markedTowerPhysicalSingletonSlots actual marks)
      (markedTowerPhysicalChildSlots actual) ((some fresh).map actual.owner) :=
  marked_tower_physical_fresh_ENTIRE_profile_named_actual_entry_slot_colors vertices frame marks fresh colors
    ⟨shape.val,Classical.choice shape.property⟩

include frame in
theorem marked_tower_physical_fresh_ENTIRE_unframed_profile_actual_entry_returned_census
    (shape : MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh) :
    markedTowerFiniteReturnedFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh)=
      markedTowerFiniteReturnedFrameCensus fuel vertices frame marks (some fresh) :=
  marked_tower_physical_fresh_ENTIRE_profile_named_actual_entry_returned_census fuel vertices frame marks fresh
    ⟨shape.val,Classical.choice shape.property⟩

abbrev MarkedTowerFiniteReturnedFreshNativeProfileShape :=
  {shape : MarkedTowerFiniteNativeShape vertices (frame.entry frame.root) marks (some fresh) //
    Nonempty (ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
      (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val))}

noncomputable def markedTowerFiniteReturnedFreshNativeProfileShapeListing :
    FiniteListing (MarkedTowerFiniteReturnedFreshNativeProfileShape vertices frame marks fresh) :=
  subtypeListing (markedTowerFiniteNativeShapeListing vertices (frame.entry frame.root) marks (some fresh)) _

noncomputable def markedTowerFiniteReturnedFreshNativeProfileShapeLabels :
    LabelIso (MarkedTowerFiniteReturnedFreshNativeProfileShape vertices frame marks fresh)
      (MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh) where
  forward shape := ⟨⟨shape.val.val,shape.val.property.1⟩,shape.property⟩
  backward shape := ⟨⟨shape.val.val,shape.val.property,
    marked_tower_physical_fresh_ENTIRE_unframed_profile_actual_entry_slot_colors vertices frame marks fresh colors shape⟩,
      shape.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

include colors in
theorem marked_tower_physical_fresh_ENTIRE_returned_profile_whole_census_both_naming_divisions :
    ((markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh).elements.map (fun shape =>
      markedTowerFiniteReturnedFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh))).sum=
      ((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
        markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks (some fresh)) /
        (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  let labels := markedTowerFiniteReturnedFreshNativeProfileShapeLabels vertices frame marks fresh colors
  have same := weighted_sum_relabel (markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh)
    (markedTowerPhysicalFreshProfileShapeListing vertices frame marks fresh) labels
    (fun shape => markedTowerFiniteReturnedFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh))
    (fun shape => markedTowerFiniteReturnedFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh))
    (fun _ => rfl)
  rw [same]
  have constant : (fun shape : MarkedTowerPhysicalFreshProfileShape vertices frame marks fresh =>
      markedTowerFiniteReturnedFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh))=
      (fun _ => markedTowerFiniteReturnedFrameCensus fuel vertices frame marks (some fresh)) := by
    funext shape
    exact marked_tower_physical_fresh_ENTIRE_unframed_profile_actual_entry_returned_census fuel vertices frame marks fresh shape
  rw [constant,sum_map_constant]
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have numerator := marked_tower_finite_returned_ENTIRE_ALL_key_indexing_before_J_division fuel vertices frame marks (some fresh) colors
  rw [←marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial vertices frame marks fresh pins.1 pins.2.1 pins.2.2.1,
    ←marked_tower_physical_fresh_ENTIRE_profile_shape_naming_product vertices frame marks fresh,numerator,
    marked_tower_finite_returned_ENTIRE_frame_census_actual_physical_population fuel vertices frame marks (some fresh) colors]
  have rearrange : ∀ a b c d : Nat,(a*b)*(c*d)=(a*c)*(b*d) := by
    intro a b c d
    simp only [Nat.mul_comm,Nat.mul_left_comm]
  rw [rearrange,Nat.mul_div_cancel _ (Nat.mul_pos
    (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh) (factorial_positive _))]

noncomputable def MarkedTowerFiniteReturnedFreshNativeProfileMember
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices (frame.entry frame.root) marks (some fresh)) : Prop :=
  let shape := (markedTowerFiniteNativePopulationNodeLabels fuel vertices (frame.entry frame.root) marks (some fresh)).forward finite
  Nonempty (ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
    (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.fst.val))

noncomputable def markedTowerFiniteReturnedFreshNativeProfilePopulationListing :=
  subtypeListing (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices (frame.entry frame.root) marks (some fresh))
    (MarkedTowerFiniteReturnedFreshNativeProfileMember fuel vertices frame marks fresh)

noncomputable def markedTowerFiniteReturnedFreshNativeProfileNodeListing :=
  sigmaListing (markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh) (fun shape =>
    markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks (some fresh))

def markedTowerFiniteReturnedFreshNativeProfileNodeSplitLabels :
    LabelIso
      {node : MarkedTowerFiniteNativeNodeContents fuel vertices (frame.entry frame.root) marks (some fresh) //
        Nonempty (ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
          (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh node.fst.val))}
      (Sigma fun shape : MarkedTowerFiniteReturnedFreshNativeProfileShape vertices frame marks fresh =>
        {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh) //
          MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks (some fresh) contents}) where
  forward node := ⟨⟨node.val.fst,node.property⟩,node.val.snd⟩
  backward node := ⟨⟨node.fst.val,node.snd⟩,node.fst.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def markedTowerFiniteReturnedFreshNativeProfilePopulationNodeLabels :
    LabelIso
      {finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices (frame.entry frame.root) marks (some fresh) //
        MarkedTowerFiniteReturnedFreshNativeProfileMember fuel vertices frame marks fresh finite}
      (Sigma fun shape : MarkedTowerFiniteReturnedFreshNativeProfileShape vertices frame marks fresh =>
        {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh) //
          MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks (some fresh) contents}) :=
  (markedSubtypeLabels (markedTowerFiniteNativePopulationNodeLabels fuel vertices (frame.entry frame.root) marks (some fresh))
    (MarkedTowerFiniteReturnedFreshNativeProfileMember fuel vertices frame marks fresh)
    (fun node => Nonempty (ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
      (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh node.fst.val)))
    (fun _ => Iff.rfl)).trans (markedTowerFiniteReturnedFreshNativeProfileNodeSplitLabels fuel vertices frame marks fresh)

include colors in
theorem marked_tower_finite_returned_fresh_ENTIRE_native_profile_population_both_naming_census :
    (markedTowerFiniteReturnedFreshNativeProfilePopulationListing fuel vertices frame marks fresh).elements.length=
      ((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
        markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks (some fresh)) /
        (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  let labels := markedTowerFiniteReturnedFreshNativeProfilePopulationNodeLabels fuel vertices frame marks fresh
  rw [←cardinality_from_listing ⟨markedTowerFiniteReturnedFreshNativeProfilePopulationListing fuel vertices frame marks fresh⟩
    (markedTowerFiniteReturnedFreshNativeProfilePopulationListing fuel vertices frame marks fresh)]
  rw [cardinality_bijection _ ⟨markedTowerFiniteReturnedFreshNativeProfileNodeListing fuel vertices frame marks fresh⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  rw [cardinality_sigma (markedTowerFiniteReturnedFreshNativeProfileShapeListing vertices frame marks fresh)
    (fun shape => ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks (some fresh)⟩)]
  have point (shape : MarkedTowerFiniteReturnedFreshNativeProfileShape vertices frame marks fresh) :
      finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val) (frame.entry frame.root) marks (some fresh)⟩=
      markedTowerFiniteReturnedFrameCensus fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh) := by
    have root : (markedTowerFiniteEntryShapeFrame vertices shape.val.val).entry
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val).root=frame.entry frame.root := shape.val.property.1
    exact (congrArg (fun h => finiteCardinality ⟨markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) h marks (some fresh)⟩) root).symm.trans
        (marked_tower_finite_returned_ENTIRE_frame_census_actual_physical_population fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh) shape.val.property.2).symm
  simp only [point]
  exact marked_tower_physical_fresh_ENTIRE_returned_profile_whole_census_both_naming_divisions fuel vertices frame marks fresh colors

end WholeFreshProfileCensus
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

abbrev MarkedTowerNumericFreshPhysicalProfile := (Bool × (Bool × Bool × Nat × Nat)) → Nat

noncomputable def markedTowerPhysicalFreshProfileHistogram
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C) :
    MarkedTowerNumericFreshPhysicalProfile :=
  fun profile => (tagFiberListing frame.vertices
    (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh) profile).elements.length

noncomputable def markedTowerFiniteNativeShapeFreshProfileHistogram
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh)) : MarkedTowerNumericFreshPhysicalProfile :=
  fun profile => (tagFiberListing (subtypeListing vertices (fun a => shape.val.fst.val a=a))
    (fun q => (decide (q.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val q)) profile).elements.length

abbrev MarkedTowerFiniteReturnedFreshNumericProfiles
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :=
  FiniteTagImage (markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh)

noncomputable def markedTowerFiniteReturnedFreshNumericProfilesListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    FiniteListing (MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :=
  finiteTagImageListing (markedTowerFiniteNativeShapeListing vertices header marks (some fresh))
    (markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh)

noncomputable def markedTowerFiniteReturnedFreshNumericProfileReferenceShape
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    MarkedTowerFiniteNativeShape vertices header marks (some fresh) :=
  Classical.choose profile.property

noncomputable def markedTowerFiniteReturnedFreshNumericProfileReferenceFrame
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) : MarkedTowerPhysicalLevelFrame C :=
  markedTowerFiniteEntryShapeFrame vertices
    (markedTowerFiniteReturnedFreshNumericProfileReferenceShape vertices header marks fresh profile).val

theorem marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile).entry
      (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile).root=header :=
  (markedTowerFiniteReturnedFreshNumericProfileReferenceShape vertices header marks fresh profile).property.1

theorem marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
    LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)) :=
  (markedTowerFiniteReturnedFreshNumericProfileReferenceShape vertices header marks fresh profile).property.2

theorem marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_frame_histogram
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    markedTowerPhysicalFreshProfileHistogram vertices
      (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh=profile.val := by
  let shape := markedTowerFiniteReturnedFreshNumericProfileReferenceShape vertices header marks fresh profile
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  have root := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile
  have colors := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors vertices header marks fresh profile
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have tags : markedTowerPhysicalFreshSlotProfile vertices frame marks fresh=
      (fun q : MarkedTowerFiniteEntrySlot shape.val.fst =>
        (decide (q.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val q)) := by
    funext q
    apply Prod.ext
    · have same : q=frame.owner fresh ↔ q.val=fresh :=
        ⟨fun same => (congrArg Subtype.val same).trans pins.2.2.1,
          fun same => Subtype.ext (same.trans pins.2.2.1.symm)⟩
      exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (propext same)
    · change markedTowerPhysicalSlotProfile vertices frame marks q=
        markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val q
      unfold markedTowerPhysicalSlotProfile markedTowerFiniteEntryShapeSlotProfile
      rw [root]
      rfl
  have same := Classical.choose_spec profile.property
  change markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh shape=profile.val at same
  unfold markedTowerPhysicalFreshProfileHistogram
  rw [tags]
  exact same

noncomputable def markedTowerFiniteReturnedFreshNativeNumericProfileHistogram
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks (some fresh)) :
    MarkedTowerNumericFreshPhysicalProfile :=
  markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh
    ((markedTowerFiniteNativePopulationNodeLabels fuel vertices header marks (some fresh)).forward finite).fst

noncomputable def markedTowerFiniteReturnedFreshNativeNumericProfileTag
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks (some fresh)) :
    MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh :=
  finiteTagImageTag (markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh)
    ((markedTowerFiniteNativePopulationNodeLabels fuel vertices header marks (some fresh)).forward finite).fst

noncomputable def markedTowerFiniteReturnedFreshNativeNumericProfilePopulationListing
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :=
  subtypeListing (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks (some fresh))
    (fun finite => markedTowerFiniteReturnedFreshNativeNumericProfileHistogram fuel vertices header marks fresh finite=profile.val)

noncomputable def markedTowerFiniteReturnedFreshNativeALLNumericProfilesPopulationListing
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :=
  sigmaListing (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (markedTowerFiniteReturnedFreshNativeNumericProfilePopulationListing fuel vertices header marks fresh)

noncomputable def markedTowerFiniteReturnedFreshNativeALLNumericProfilesPopulationLabels
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    LabelIso (MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks (some fresh))
      (Sigma fun profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh =>
        {finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks (some fresh) //
          markedTowerFiniteReturnedFreshNativeNumericProfileHistogram fuel vertices header marks fresh finite=profile.val}) where
  forward finite := ⟨markedTowerFiniteReturnedFreshNativeNumericProfileTag fuel vertices header marks fresh finite,finite,rfl⟩
  backward stock := stock.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨profile,finite,same⟩
    have tag : markedTowerFiniteReturnedFreshNativeNumericProfileTag fuel vertices header marks fresh finite=profile := Subtype.ext same
    cases tag
    rfl

theorem marked_tower_finite_returned_fresh_ENTIRE_native_profile_member_iff_numeric_histogram
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C)
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices (frame.entry frame.root) marks (some fresh)) :
    MarkedTowerFiniteReturnedFreshNativeProfileMember fuel vertices frame marks fresh finite ↔
      markedTowerFiniteReturnedFreshNativeNumericProfileHistogram fuel vertices (frame.entry frame.root) marks fresh finite=
        markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh := by
  unfold MarkedTowerFiniteReturnedFreshNativeProfileMember
  dsimp only
  rw [colored_labels_exist_iff_sizes frame.vertices
    (subtypeListing vertices (fun a =>
      ((markedTowerFiniteNativePopulationNodeLabels fuel vertices (frame.entry frame.root) marks (some fresh)).forward finite).fst.val.fst.val a=a))]
  constructor
  · intro same
    funext profile
    exact (same profile).symm
  · intro same profile
    exact (congrFun same profile).symm

theorem marked_tower_finite_returned_fresh_ENTIRE_native_numeric_histogram_population_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C)
    (root : frame.entry frame.root=header)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    (subtypeListing (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks (some fresh))
      (fun finite => markedTowerFiniteReturnedFreshNativeNumericProfileHistogram fuel vertices header marks fresh finite=
        markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh)).elements.length=
      ((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
        markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks (some fresh)) /
        (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  subst header
  let labels := markedSubtypeLabels
    (LabelIso.identity (MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices (frame.entry frame.root) marks (some fresh)))
    (fun finite => markedTowerFiniteReturnedFreshNativeNumericProfileHistogram fuel vertices (frame.entry frame.root) marks fresh finite=
      markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh)
    (MarkedTowerFiniteReturnedFreshNativeProfileMember fuel vertices frame marks fresh)
    (fun finite => marked_tower_finite_returned_fresh_ENTIRE_native_profile_member_iff_numeric_histogram fuel vertices frame marks fresh finite)
  exact (bijection_listing_length _ (markedTowerFiniteReturnedFreshNativeProfilePopulationListing fuel vertices frame marks fresh)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (marked_tower_finite_returned_fresh_ENTIRE_native_profile_population_both_naming_census fuel vertices frame marks fresh colors)

noncomputable def markedTowerFiniteReturnedFreshNumericProfileCensus
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) : Nat :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  ((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
    (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
    markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks (some fresh)) /
    (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))

theorem marked_tower_finite_returned_fresh_ENTIRE_native_numeric_profile_population_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    (markedTowerFiniteReturnedFreshNativeNumericProfilePopulationListing fuel vertices header marks fresh profile).elements.length=
      markedTowerFiniteReturnedFreshNumericProfileCensus fuel vertices header marks fresh profile := by
  have count := marked_tower_finite_returned_fresh_ENTIRE_native_numeric_histogram_population_census fuel vertices header
    (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile)
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors vertices header marks fresh profile)
  rw [marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_frame_histogram] at count
  exact count

/- EVERY returned native graph/code occurs once over ALL distinct fresh-tagged
   profiles; all compatible children/source columns and both naming divisions
   are retained. This is a whole finite population, not the production evaluator. -/
theorem marked_tower_finite_returned_fresh_ENTIRE_native_ALL_numeric_profiles_both_naming_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks (some fresh)).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerFiniteReturnedFreshNumericProfileCensus fuel vertices header marks fresh)).sum := by
  let labels := markedTowerFiniteReturnedFreshNativeALLNumericProfilesPopulationLabels fuel vertices header marks fresh
  have count := cardinality_bijection
    ⟨markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks (some fresh)⟩
    ⟨markedTowerFiniteReturnedFreshNativeALLNumericProfilesPopulationListing fuel vertices header marks fresh⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks (some fresh))] at count
  rw [cardinality_sigma (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (fun profile => ⟨markedTowerFiniteReturnedFreshNativeNumericProfilePopulationListing fuel vertices header marks fresh profile⟩)] at count
  have point (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
      finiteCardinality ⟨markedTowerFiniteReturnedFreshNativeNumericProfilePopulationListing fuel vertices header marks fresh profile⟩=
        markedTowerFiniteReturnedFreshNumericProfileCensus fuel vertices header marks fresh profile :=
    (cardinality_from_listing _ _).trans
      (marked_tower_finite_returned_fresh_ENTIRE_native_numeric_profile_population_census fuel vertices header marks fresh profile)
  simpa only [point] using count

theorem marked_tower_original_return_node_ENTIRE_fresh_profile_population_multinomial_both_naming_census
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) (fuel : Nat) :
    let returned := node.returnState state
    let frame := markedTowerOriginalPhysicalLevelFrame returned
    (markedTowerFiniteReturnedFreshNativeProfilePopulationListing fuel returned.vertices frame returned.marks none).elements.length=
      ((markedTowerPhysicalSlotAllocationFactor returned.vertices frame returned.marks /
        (markedTowerPhysicalLabelPool returned.vertices frame returned.marks false).elements.length) *
        markedTowerFiniteReturnedALLKeyIndexingCensus fuel returned.vertices frame returned.marks (some none)) /
        (markedTowerPhysicalFreshProfileNamingFactor returned.vertices frame returned.marks none *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  dsimp only
  exact marked_tower_finite_returned_fresh_ENTIRE_native_profile_population_both_naming_census fuel
    (node.returnState state).vertices (markedTowerOriginalPhysicalLevelFrame (node.returnState state))
    (node.returnState state).marks none
    (marked_tower_original_ENTIRE_actual_fresh_slot_colors (node.returnState state) none
      (original_tower_return_fresh_fiber state node)
      (marked_tower_original_node_ENTIRE_actual_native_return_spec state node))

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

theorem marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_census_reference_independent
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (frame : MarkedTowerPhysicalLevelFrame C) (root : frame.entry frame.root=header)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
    (same : markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh=profile.val) :
    ((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
      (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
      markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks (some fresh)) /
      (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))=
      markedTowerFiniteReturnedFreshNumericProfileCensus fuel vertices header marks fresh profile := by
  have count := marked_tower_finite_returned_fresh_ENTIRE_native_numeric_histogram_population_census
    fuel vertices header frame marks fresh root colors
  rw [same] at count
  exact count.symm.trans
    (marked_tower_finite_returned_fresh_ENTIRE_native_numeric_profile_population_census fuel vertices header marks fresh profile)

abbrev MarkedTowerFiniteReturnedFreshIndependentSourceStocks
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :=
  Sigma fun shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) =>
    MarkedTowerFiniteReturnedLiftContents fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val) marks (some fresh)

noncomputable def markedTowerFiniteReturnedFreshIndependentSourceListing
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    FiniteListing (MarkedTowerFiniteReturnedFreshIndependentSourceStocks fuel vertices header marks fresh) :=
  sigmaListing (markedTowerFiniteNativeShapeListing vertices header marks (some fresh)) (fun shape =>
    let actual := markedTowerFiniteEntryShapeFrame vertices shape.val
    sigmaListing (levelMarkedFlatGraphListing actual.vertices actual.root
      (fun q => markedTowerPhysicalSingletonSlots actual marks q ∨ markedTowerPhysicalChildSlots actual q)
      ((some fresh).map actual.owner)) (fun outer =>
      sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices actual marks) (fun children =>
        markedTowerFiniteReturnedCoveredCellProductListing fuel vertices actual marks (some fresh) outer children.val)))

noncomputable def markedTowerFiniteReturnedFreshNativePopulationIndependentSourceLabels
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    LabelIso (MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks (some fresh))
      (MarkedTowerFiniteReturnedFreshIndependentSourceStocks fuel vertices header marks fresh) :=
  (markedTowerFiniteNativePopulationNodeLabels fuel vertices header marks (some fresh)).trans
    (sigmaFiberwiseLabels _ _ (fun shape =>
      (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val)
        header marks (some fresh)).trans
      (markedTowerFiniteReturnedLiftContentsLabels fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val)
        marks (some fresh) header shape.property.1)))

theorem marked_tower_finite_returned_fresh_ENTIRE_independent_source_ALL_numeric_profiles_both_naming_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    (markedTowerFiniteReturnedFreshIndependentSourceListing fuel vertices header marks fresh).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerFiniteReturnedFreshNumericProfileCensus fuel vertices header marks fresh)).sum := by
  let labels := markedTowerFiniteReturnedFreshNativePopulationIndependentSourceLabels fuel vertices header marks fresh
  exact (bijection_listing_length
    (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks (some fresh))
    (markedTowerFiniteReturnedFreshIndependentSourceListing fuel vertices header marks fresh)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).symm.trans
      (marked_tower_finite_returned_fresh_ENTIRE_native_ALL_numeric_profiles_both_naming_census fuel vertices header marks fresh)

noncomputable def markedTowerFiniteReturnedFreshIndependentSourceDecode
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (stock : MarkedTowerFiniteReturnedFreshIndependentSourceStocks fuel vertices header marks fresh) :=
  let actual := markedTowerFiniteEntryShapeFrame vertices stock.fst.val
  let node := (markedTowerFiniteReturnedLiftContentsLabels fuel vertices actual marks (some fresh) header stock.fst.property.1).backward stock.snd
  markedTowerFiniteNativePhysicalContentsDecode fuel vertices actual marks (some fresh)
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices actual marks (some fresh) node.val)

theorem marked_tower_finite_returned_fresh_ENTIRE_independent_source_ALL_actual_return_columns
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (stock : MarkedTowerFiniteReturnedFreshIndependentSourceStocks fuel vertices header marks fresh) :
    let actual := markedTowerFiniteEntryShapeFrame vertices stock.fst.val
    ∀ q (a : SelfcoreTowerCell actual.owner q),
      markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices actual marks (some fresh)
        stock.snd.fst stock.snd.snd.fst.val q (stock.snd.snd.snd q) a ↔
      markedTowerPhysicalTreeRelation
        (markedTowerFiniteReturnedFreshIndependentSourceDecode fuel vertices header marks fresh stock) a.val fresh := by
  dsimp only
  let actual := markedTowerFiniteEntryShapeFrame vertices stock.fst.val
  let labels := markedTowerFiniteReturnedLiftContentsLabels fuel vertices actual marks (some fresh) header stock.fst.property.1
  let node := labels.backward stock.snd
  have columns := marked_tower_finite_returned_ENTIRE_physical_inherited_profile_actual_graph fuel vertices actual marks (some fresh)
    header stock.fst.property.1 node fresh rfl
  change ∀ q (a : SelfcoreTowerCell actual.owner q),
    markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices actual marks (some fresh)
      stock.snd.fst stock.snd.snd.fst.val q (stock.snd.snd.snd q) a ↔ _
  have recovered : labels.forward node=stock.snd := labels.right_inverse stock.snd
  rw [recovered] at columns
  exact columns

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

theorem marked_tower_finite_returned_fresh_ENTIRE_population_source_decode
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (finite : MarkedTowerFiniteIndependentNativePopulation (fuel+1) vertices header marks (some fresh)) :
    markedTowerFiniteReturnedFreshIndependentSourceDecode fuel vertices header marks fresh
      ((markedTowerFiniteReturnedFreshNativePopulationIndependentSourceLabels fuel vertices header marks fresh).forward finite)=
      markedTowerFinitePhysicalCodesDecode (fuel+1) vertices finite.val := by
  let contents := (markedTowerFiniteNativePopulationNodeLabels fuel vertices header marks (some fresh)).forward finite
  let actual := markedTowerFiniteEntryShapeFrame vertices contents.fst.val
  let node := (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices actual header marks (some fresh)).forward contents.snd
  let labels := markedTowerFiniteReturnedLiftContentsLabels fuel vertices actual marks (some fresh) header contents.fst.property.1
  have recovered := congrArg (fun returned => markedTowerFiniteNativePhysicalContentsDecode fuel vertices actual marks (some fresh)
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices actual marks (some fresh) returned.val))
    (labels.left_inverse node)
  exact recovered.trans
    (marked_tower_finite_population_ENTIRE_compatible_recursive_node_decode fuel vertices header marks (some fresh) finite)

theorem marked_tower_finite_returned_fresh_ENTIRE_source_population_decode
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (stock : MarkedTowerFiniteReturnedFreshIndependentSourceStocks fuel vertices header marks fresh) :
    markedTowerFinitePhysicalCodesDecode (fuel+1) vertices
      ((markedTowerFiniteReturnedFreshNativePopulationIndependentSourceLabels fuel vertices header marks fresh).backward stock).val=
      markedTowerFiniteReturnedFreshIndependentSourceDecode fuel vertices header marks fresh stock := by
  let labels := markedTowerFiniteReturnedFreshNativePopulationIndependentSourceLabels fuel vertices header marks fresh
  have same := marked_tower_finite_returned_fresh_ENTIRE_population_source_decode fuel vertices header marks fresh (labels.backward stock)
  rw [labels.right_inverse] at same
  exact same.symm

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

theorem marked_tower_physical_ENTIRE_native_erase_own_return
    (code : MarkedTowerPhysicalTreeCode C) (marks : C → Prop) (ret : Option C)
    (native : MarkedTowerPhysicalTreeNativeLevels code marks ret) :
    MarkedTowerPhysicalTreeNativeLevels code marks none := by
  cases code with
  | node frame sources children =>
    refine ⟨⟨native.1.seedNonroot,?_,native.1.strong,native.1.flat,native.1.loopless,native.1.marked,?_⟩,native.2⟩
    · intro r impossible; cases impossible
    · intro r impossible; cases impossible

noncomputable def markedTowerFiniteNativeEraseOwnReturn
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :
    MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks none :=
  ⟨finite.val,marked_tower_physical_ENTIRE_native_erase_own_return _ marks ret finite.property.1,finite.property.2⟩

/- The own-level physical return is transported to the ACTUAL canonical quotient
   of the decoded original graph; no original return premise is supplied. -/
theorem marked_tower_physical_ENTIRE_native_derives_original_return_spec
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (code : MarkedTowerPhysicalTreeCode state.carrier)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (pins : markedTowerPhysicalTreePins code state.header state.marks)
    (graph : markedTowerPhysicalTreeRelation code=state.relation)
    (ret : Option state.carrier)
    (native : MarkedTowerPhysicalTreeNativeLevels code state.marks ret) :
    MarkedLevelNativeReturnSpec state (ret.map (markedLevelLabel state)) := by
  cases ret with
  | none => exact markedLevelRootReturnSpec state
  | some fresh =>
    cases code with
    | node frame sources children =>
      let data := markedTowerPhysicalTreeInflationData state.vertices frame sources children body
      have same : singleEntryInflationRelation data=state.relation :=
        (marked_tower_physical_tree_ENTIRE_independent_inflation state.vertices frame sources children body).trans graph
      let coords := markedTowerIndependentCanonicalLevelIso state loopless frame.entryIn frame.root data
        frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same
      let iso : GraphIso frame.outer.val (markedLevelRelation state) :=
        ⟨coords.forward,coords.backward,coords.left_inverse,coords.right_inverse,
          marked_tower_independent_ENTIRE_canonical_outer state loopless frame.entryIn frame.root data
            frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same⟩
      have rootCoord : coords.forward frame.root=markedLevelLabel state state.header :=
        congrArg (markedLevelLabel state) pins.1
      have freshCoord : coords.forward (frame.owner fresh)=markedLevelLabel state fresh :=
        marked_tower_independent_ALL_canonical_quotient_coordinates state loopless frame.entryIn frame.root data
          frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same fresh
      have proper := native.1.properReturn (frame.owner fresh) rfl
      have physical := native.1.physical (frame.owner fresh) rfl
      constructor
      · intro r returned
        have equal : markedLevelLabel state fresh=r := Option.some.inj returned
        subst r
        refine ⟨?_,?_⟩
        · intro equal
          exact proper.1 (label_iso_injective coords (rootCoord.trans (equal.symm.trans freshCoord.symm)))
        · intro marked
          have member := (marked_tower_independent_ALL_native_mark_fibers state loopless frame.entryIn frame.root data
            frame.outer.property.2.1 frame.outer.property.1 frame.singletonRoot frame.flat pins.1 same (frame.owner fresh)).mpr
              (freshCoord.symm ▸ marked)
          exact proper.2 ⟨Ne.symm proper.1,Or.inl member⟩
      · intro r returned
        have equal : markedLevelLabel state fresh=r := Option.some.inj returned
        subst r
        have survivor : Strong (inducedRelation frame.outer.val
            (fun q => q≠iso.symm.forward (coords.forward (frame.owner fresh)))) := by
          change Strong (inducedRelation frame.outer.val (fun q => q≠coords.backward (coords.forward (frame.owner fresh))))
          rw [coords.left_inverse]
          exact physical.1
        have actual := graph_iso_surviving_strong_pullback iso.symm (coords.forward (frame.owner fresh)) survivor
        refine ⟨freshCoord ▸ actual,?_⟩
        intro v
        have edges := iso.edge_iff (frame.owner fresh) (coords.backward v)
        change frame.outer.val (frame.owner fresh) (coords.backward v) ↔
          markedLevelRelation state (coords.forward (frame.owner fresh)) (coords.forward (coords.backward v)) at edges
        rw [coords.right_inverse,freshCoord,physical.2] at edges
        exact edges.symm.trans ⟨fun equal => ((coords.right_inverse v).symm.trans (congrArg coords.forward equal)).trans rootCoord,
          fun equal => label_iso_injective coords ((coords.right_inverse v).trans (equal.trans rootCoord.symm))⟩

noncomputable def markedTowerFiniteOriginalJointCoreGraphState
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) : MarkedStrongState :=
  ⟨C,vertices,graph.val.val,header,marks,graph.val.property.1,graph.val.property.2.2⟩

abbrev MarkedTowerFiniteOriginalReturnedJointCoreGraphs
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :=
  {graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks //
    let state := markedTowerFiniteOriginalJointCoreGraphState vertices header marks graph
    MarkedLevelNativeReturnSpec state (ret.map (markedLevelLabel state))}

noncomputable def markedTowerFiniteOriginalReturnedJointCoreGraphListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :
    FiniteListing (MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) :=
  subtypeListing (markedTowerFiniteOriginalJointCoreGraphListing vertices header marks) _

noncomputable def markedTowerFiniteReturnedNativeToOriginal
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :
    MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret := by
  let original := markedTowerFiniteIndependentNativeToOriginal fuel vertices header marks
    (markedTowerFiniteNativeEraseOwnReturn fuel vertices header marks ret finite)
  let state := markedTowerFiniteOriginalJointCoreGraphState vertices header marks original
  refine ⟨original,?_⟩
  exact marked_tower_physical_ENTIRE_native_derives_original_return_spec state original.val.property.2.1
    _ finite.property.2.1 finite.property.2.2.2.1 rfl ret finite.property.1

theorem marked_tower_finite_returned_native_to_original_ENTIRE_graph
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret) :
    (markedTowerFiniteReturnedNativeToOriginal fuel vertices header marks ret finite).val.val.val=
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel vertices finite.val) := rfl

theorem marked_tower_finite_returned_original_ENTIRE_native_exists
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) :
    ∃ finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks ret,
      markedTowerFiniteReturnedNativeToOriginal _ vertices header marks ret finite=graph := by
  let state := markedTowerFiniteOriginalJointCoreGraphState vertices header marks graph.val
  obtain ⟨finite,same⟩ := marked_ENTIRE_original_joint_core_finite_returned_native_coverage state
    graph.val.val.property.2.1 graph.val.property ret graph.property
  refine ⟨finite,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact same

noncomputable def markedTowerFiniteReturnedOriginalToNative
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) :
    MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks ret :=
  Classical.choose (marked_tower_finite_returned_original_ENTIRE_native_exists vertices header marks ret graph)

theorem marked_tower_finite_returned_original_ENTIRE_native_graph_inverse
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) :
    markedTowerFiniteReturnedNativeToOriginal _ vertices header marks ret
      (markedTowerFiniteReturnedOriginalToNative vertices header marks ret graph)=graph :=
  Classical.choose_spec (marked_tower_finite_returned_original_ENTIRE_native_exists vertices header marks ret graph)

theorem marked_tower_finite_returned_native_ENTIRE_original_code_inverse
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks ret) :
    markedTowerFiniteReturnedOriginalToNative vertices header marks ret
      (markedTowerFiniteReturnedNativeToOriginal _ vertices header marks ret finite)=finite := by
  let recovered := markedTowerFiniteReturnedOriginalToNative vertices header marks ret
    (markedTowerFiniteReturnedNativeToOriginal _ vertices header marks ret finite)
  have inverse := marked_tower_finite_returned_original_ENTIRE_native_graph_inverse vertices header marks ret
    (markedTowerFiniteReturnedNativeToOriginal _ vertices header marks ret finite)
  have same := congrArg (fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret => graph.val.val.val) inverse
  rw [marked_tower_finite_returned_native_to_original_ENTIRE_graph,
    marked_tower_finite_returned_native_to_original_ENTIRE_graph] at same
  apply Subtype.ext
  exact marked_tower_finite_recursive_native_ENTIRE_graph_injective _ vertices recovered.val finite.val header marks
    recovered.property.2.1 finite.property.2.1 recovered.property.2.2.1 finite.property.2.2.1
    recovered.property.2.2.2.1 finite.property.2.2.2.1 same

noncomputable def markedTowerFiniteReturnedNativeOriginalLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :
    LabelIso (MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks ret)
      (MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) where
  forward := markedTowerFiniteReturnedNativeToOriginal _ vertices header marks ret
  backward := markedTowerFiniteReturnedOriginalToNative vertices header marks ret
  left_inverse := marked_tower_finite_returned_native_ENTIRE_original_code_inverse vertices header marks ret
  right_inverse := marked_tower_finite_returned_original_ENTIRE_native_graph_inverse vertices header marks ret


/- The full returned ORIGINAL graph domain, at the universal actual-size fuel,
   is partitioned by all realized numeric profiles. -/
noncomputable def markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh)) :
    MarkedTowerNumericFreshPhysicalProfile :=
  markedTowerFiniteReturnedFreshNativeNumericProfileHistogram (2*vertices.elements.length) vertices header marks fresh
    ((markedTowerFiniteReturnedNativeOriginalLabels vertices header marks (some fresh)).backward graph)

noncomputable def markedTowerFiniteReturnedFreshOriginalNumericProfileTag
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh)) :
    MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh :=
  markedTowerFiniteReturnedFreshNativeNumericProfileTag (2*vertices.elements.length) vertices header marks fresh
    ((markedTowerFiniteReturnedNativeOriginalLabels vertices header marks (some fresh)).backward graph)

noncomputable def markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :=
  subtypeListing (markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh))
    (fun graph => markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh graph=profile.val)

noncomputable def markedTowerFiniteReturnedFreshOriginalNumericProfileNativeLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    LabelIso
      {graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh) //
        markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh graph=profile.val}
      {finite : MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks (some fresh) //
        markedTowerFiniteReturnedFreshNativeNumericProfileHistogram (2*vertices.elements.length) vertices header marks fresh finite=profile.val} :=
  markedSubtypeLabels (markedTowerFiniteReturnedNativeOriginalLabels vertices header marks (some fresh)).symm
    (fun graph => markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh graph=profile.val)
    (fun finite => markedTowerFiniteReturnedFreshNativeNumericProfileHistogram (2*vertices.elements.length) vertices header marks fresh finite=profile.val)
    (fun _ => Iff.rfl)

noncomputable def markedTowerFiniteReturnedFreshOriginalALLNumericProfilesGraphListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :=
  sigmaListing (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing vertices header marks fresh)

noncomputable def markedTowerFiniteReturnedFreshOriginalALLNumericProfilesGraphLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    LabelIso (MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh))
      (Sigma fun profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh =>
        {graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh) //
          markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh graph=profile.val}) where
  forward graph := ⟨markedTowerFiniteReturnedFreshOriginalNumericProfileTag vertices header marks fresh graph,graph,rfl⟩
  backward stock := stock.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨profile,graph,same⟩
    have tag : markedTowerFiniteReturnedFreshOriginalNumericProfileTag vertices header marks fresh graph=profile :=
      Subtype.ext same
    cases tag
    rfl

theorem marked_tower_ENTIRE_original_returned_graph_ALL_numeric_profile_partition
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    (markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh)).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        (markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing vertices header marks fresh profile).elements.length)).sum := by
  let labels := markedTowerFiniteReturnedFreshOriginalALLNumericProfilesGraphLabels vertices header marks fresh
  have count := cardinality_bijection ⟨markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh)⟩
    ⟨markedTowerFiniteReturnedFreshOriginalALLNumericProfilesGraphListing vertices header marks fresh⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ (markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh))] at count
  rw [cardinality_sigma (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (fun profile => ⟨markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing vertices header marks fresh profile⟩)] at count
  have point (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
      finiteCardinality ⟨markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing vertices header marks fresh profile⟩=
        (markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing vertices header marks fresh profile).elements.length :=
    cardinality_from_listing _ _
  simpa only [point] using count

theorem marked_tower_ENTIRE_original_returned_numeric_profile_graph_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    (markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing vertices header marks fresh profile).elements.length=
      markedTowerFiniteReturnedFreshNumericProfileCensus (2*vertices.elements.length) vertices header marks fresh profile := by
  let labels := markedTowerFiniteReturnedFreshOriginalNumericProfileNativeLabels vertices header marks fresh profile
  exact (bijection_listing_length
    (markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing vertices header marks fresh profile)
    (markedTowerFiniteReturnedFreshNativeNumericProfilePopulationListing (2*vertices.elements.length) vertices header marks fresh profile)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (marked_tower_finite_returned_fresh_ENTIRE_native_numeric_profile_population_census
        (2*vertices.elements.length) vertices header marks fresh profile)

theorem marked_tower_ENTIRE_original_returned_graph_ALL_numeric_profiles_both_naming_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    (markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh)).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerFiniteReturnedFreshNumericProfileCensus (2*vertices.elements.length) vertices header marks fresh)).sum := by
  rw [marked_tower_ENTIRE_original_returned_graph_ALL_numeric_profile_partition]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact marked_tower_ENTIRE_original_returned_numeric_profile_graph_census vertices header marks fresh profile

/- BOTH complete maps retain the graph while joining the independently specified
   source-column/child stock, with every return column still visible. -/
noncomputable def markedTowerFiniteReturnedFreshOriginalIndependentSourceLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    LabelIso (MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh))
      (MarkedTowerFiniteReturnedFreshIndependentSourceStocks (2*vertices.elements.length) vertices header marks fresh) :=
  (markedTowerFiniteReturnedNativeOriginalLabels vertices header marks (some fresh)).symm.trans
    (markedTowerFiniteReturnedFreshNativePopulationIndependentSourceLabels (2*vertices.elements.length) vertices header marks fresh)

theorem marked_tower_ENTIRE_original_returned_graph_source_decode
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh)) :
    markedTowerPhysicalTreeRelation (markedTowerFiniteReturnedFreshIndependentSourceDecode
      (2*vertices.elements.length) vertices header marks fresh
      ((markedTowerFiniteReturnedFreshOriginalIndependentSourceLabels vertices header marks fresh).forward graph))=
        graph.val.val.val := by
  let finite := (markedTowerFiniteReturnedNativeOriginalLabels vertices header marks (some fresh)).backward graph
  change markedTowerPhysicalTreeRelation (markedTowerFiniteReturnedFreshIndependentSourceDecode
    (2*vertices.elements.length) vertices header marks fresh
    ((markedTowerFiniteReturnedFreshNativePopulationIndependentSourceLabels (2*vertices.elements.length) vertices header marks fresh).forward finite))=graph.val.val.val
  rw [marked_tower_finite_returned_fresh_ENTIRE_population_source_decode]
  have recovered := marked_tower_finite_returned_original_ENTIRE_native_graph_inverse vertices header marks (some fresh) graph
  exact congrArg (fun g : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh) => g.val.val.val) recovered

theorem marked_tower_ENTIRE_original_returned_source_graph_decode
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (stock : MarkedTowerFiniteReturnedFreshIndependentSourceStocks (2*vertices.elements.length) vertices header marks fresh) :
    ((markedTowerFiniteReturnedFreshOriginalIndependentSourceLabels vertices header marks fresh).backward stock).val.val.val=
      markedTowerPhysicalTreeRelation (markedTowerFiniteReturnedFreshIndependentSourceDecode
        (2*vertices.elements.length) vertices header marks fresh stock) := by
  let labels := markedTowerFiniteReturnedFreshOriginalIndependentSourceLabels vertices header marks fresh
  have same := marked_tower_ENTIRE_original_returned_graph_source_decode vertices header marks fresh (labels.backward stock)
  rw [labels.right_inverse] at same
  exact same.symm

theorem marked_tower_ENTIRE_original_returned_source_ALL_actual_return_columns
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (stock : MarkedTowerFiniteReturnedFreshIndependentSourceStocks (2*vertices.elements.length) vertices header marks fresh) :
    let actual := markedTowerFiniteEntryShapeFrame vertices stock.fst.val
    ∀ q (a : SelfcoreTowerCell actual.owner q),
      markedTowerFiniteReturnedInheritedPhysicalProfile (2*vertices.elements.length) vertices actual marks (some fresh)
        stock.snd.fst stock.snd.snd.fst.val q (stock.snd.snd.snd q) a ↔
      ((markedTowerFiniteReturnedFreshOriginalIndependentSourceLabels vertices header marks fresh).backward stock).val.val.val a.val fresh := by
  rw [marked_tower_ENTIRE_original_returned_source_graph_decode]
  exact marked_tower_finite_returned_fresh_ENTIRE_independent_source_ALL_actual_return_columns
    (2*vertices.elements.length) vertices header marks fresh stock

theorem marked_tower_ENTIRE_original_returned_graph_independent_source_count
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    (markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh)).elements.length=
      (markedTowerFiniteReturnedFreshIndependentSourceListing (2*vertices.elements.length) vertices header marks fresh).elements.length := by
  let labels := markedTowerFiniteReturnedFreshOriginalIndependentSourceLabels vertices header marks fresh
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def markedTowerOriginalReturnNodeReturnedGraph
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (node : OriginalTowerReturnNode state) :
    MarkedTowerFiniteOriginalReturnedJointCoreGraphs (node.returnState state).vertices
      (node.returnState state).header (node.returnState state).marks (some none) :=
  ⟨⟨⟨(node.returnState state).relation,(node.returnState state).strong,
      original_tower_ENTIRE_node_return_loopless state loopless node,(node.returnState state).headerValid⟩,
      original_tower_ENTIRE_node_ALL_marks_valid state accepted.1 node,
      marked_tower_original_node_ENTIRE_derived_return_core state node
        (original_tower_ENTIRE_node_return_loopless state loopless node) accepted.2⟩,
    marked_tower_original_node_ENTIRE_actual_native_return_spec state node⟩

theorem marked_tower_original_return_node_ENTIRE_graph_independent_source_recovery
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (node : OriginalTowerReturnNode state) :
    let returned := node.returnState state
    let graph := markedTowerOriginalReturnNodeReturnedGraph state loopless accepted node
    let source := (markedTowerFiniteReturnedFreshOriginalIndependentSourceLabels returned.vertices returned.header returned.marks none).forward graph
    markedTowerPhysicalTreeRelation (markedTowerFiniteReturnedFreshIndependentSourceDecode
      (2*returned.vertices.elements.length) returned.vertices returned.header returned.marks none source)=returned.relation :=
  marked_tower_ENTIRE_original_returned_graph_source_decode (node.returnState state).vertices
    (node.returnState state).header (node.returnState state).marks none
    (markedTowerOriginalReturnNodeReturnedGraph state loopless accepted node)

theorem marked_tower_original_return_node_ENTIRE_original_domain_ALL_profile_census
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) :
    let returned := node.returnState state
    (markedTowerFiniteOriginalReturnedJointCoreGraphListing returned.vertices returned.header returned.marks (some none)).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing returned.vertices returned.header returned.marks none).elements.map
        (markedTowerFiniteReturnedFreshNumericProfileCensus (2*returned.vertices.elements.length)
          returned.vertices returned.header returned.marks none)).sum :=
  marked_tower_ENTIRE_original_returned_graph_ALL_numeric_profiles_both_naming_census
    (node.returnState state).vertices (node.returnState state).header (node.returnState state).marks none

end ReducibleFlow.Formal

/-! Numeric inherited-shooter lifts joined to the entire returned graph census. -/

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

/- Literal bounded arithmetic for ALL inherited subsets of a child shooter
   pool. The FULL degree is converted to the original non-return degree. -/
def markedTowerNumericReturnShooterLift (fullDegree : Nat) (flag : Bool) (shooters : Nat) : Int :=
  IntPrefixSum (shooters+1) (fun free =>
    (Binomial shooters free : Int) *
      (if (0<free ↔ flag=true) then
        standaloneSelfcoreLift (fullDegree-bitValue flag) free (shooters-free) else 0))

theorem marked_tower_ENTIRE_inherited_shooter_subsets_numeric_lift
    (vertices : FiniteListing C) (fullDegree : Nat) (flag : Bool) :
    ((subtypeListing (predicateListing vertices.elements vertices.complete)
      (fun inherited => (∃ a,inherited a) ↔ flag=true)).elements.map (fun profile =>
        standaloneSelfcoreLift (fullDegree-bitValue flag)
          (subtypeListing vertices profile.val).elements.length
          (subtypeListing vertices (fun a => ¬ profile.val a)).elements.length)).sum=
      markedTowerNumericReturnShooterLift fullDegree flag vertices.elements.length := by
  refine (weighted_subtype_sum_integer
    (predicateListing vertices.elements vertices.complete)
    (fun inherited => (∃ a,inherited a) ↔ flag=true)
    (fun inherited => standaloneSelfcoreLift (fullDegree-bitValue flag)
      (subtypeListing vertices inherited).elements.length
      (subtypeListing vertices (fun a => ¬ inherited a)).elements.length)).trans ?_
  let weight : Nat → Int := fun free => if (0<free ↔ flag=true) then
    standaloneSelfcoreLift (fullDegree-bitValue flag) free (vertices.elements.length-free) else 0
  have terms : ∀ inherited : C → Prop,
      (if ((∃ a,inherited a) ↔ flag=true) then
        standaloneSelfcoreLift (fullDegree-bitValue flag)
          (subtypeListing vertices inherited).elements.length
          (subtypeListing vertices (fun a => ¬ inherited a)).elements.length else 0)=
      weight (selectionSize vertices.elements inherited) := by
    intro inherited
    have split := subset_and_complement_size vertices inherited
    have selected := selection_size_listing vertices inherited
    have complement : (subtypeListing vertices (fun a => ¬ inherited a)).elements.length=
        vertices.elements.length-selectionSize vertices.elements inherited := by omega
    have nonempty := selection_size_positive_iff_exists vertices inherited
    have condition : ((∃ a,inherited a) ↔ flag=true) ↔
        (0<selectionSize vertices.elements inherited ↔ flag=true) :=
      iff_congr nonempty.symm Iff.rfl
    simp only [selected,complement,weight,←condition]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (predicateListing vertices.elements vertices.complete).elements) (fun inherited _ => terms inherited))
  refine changed.trans ?_
  change ((uniqueList (predicateCandidates vertices.elements)).map
    (fun inherited => weight (selectionSize vertices.elements inherited))).sum=_
  rw [uniqueList_eq_of_nodup (predicateCandidates_nodup vertices.nodup)]
  exact subset_integer_size_sum vertices weight

section NumericWholeChildCensus
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)

noncomputable def markedTowerFiniteChildActualShooterCount
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) : Nat :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements.length
  else 0

theorem marked_tower_finite_ENTIRE_child_actual_shooter_count_bound
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) :
    markedTowerFiniteChildActualShooterCount fuel vertices frame marks children q≤
      (subtypeListing vertices (fun a => frame.owner a=q)).elements.length := by
  unfold markedTowerFiniteChildActualShooterCount
  split
  · rename_i fat
    change (subtypeListing (subtypeListing vertices (fun a => frame.owner a=q))
      (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none)).elements.length≤_
    rw [selection_size_listing]
    exact selection_size_bound _ _
  · exact Nat.zero_le _

abbrev MarkedTowerFiniteChildNumericShooterVector :=
  ∀ q : frame.quotient,Fin ((subtypeListing vertices (fun a => frame.owner a=q)).elements.length+1)

noncomputable def markedTowerFiniteChildNumericShooterVectorListing :
    FiniteListing (MarkedTowerFiniteChildNumericShooterVector vertices frame) :=
  generalPiListing frame.vertices (fun q => finListing ((subtypeListing vertices (fun a => frame.owner a=q)).elements.length+1))

noncomputable def markedTowerFiniteChildActualShooterVector
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :
    MarkedTowerFiniteChildNumericShooterVector vertices frame :=
  fun q => ⟨markedTowerFiniteChildActualShooterCount fuel vertices frame marks children q,
    Nat.lt_succ_of_le (marked_tower_finite_ENTIRE_child_actual_shooter_count_bound fuel vertices frame marks children q)⟩

noncomputable def markedTowerFiniteCompatibleChildShooterVectorListing
    (vector : MarkedTowerFiniteChildNumericShooterVector vertices frame) :=
  tagFiberListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
    (fun children => markedTowerFiniteChildActualShooterVector fuel vertices frame marks children.val) vector

noncomputable def markedTowerFiniteCompatibleChildShooterVectorCoefficient
    (vector : MarkedTowerFiniteChildNumericShooterVector vertices frame) : Nat :=
  (markedTowerFiniteCompatibleChildShooterVectorListing fuel vertices frame marks vector).elements.length

noncomputable def markedTowerFiniteNumericSignatureCellScalar
    (signature : frame.quotient → Nat × Bool)
    (vector : MarkedTowerFiniteChildNumericShooterVector vertices frame) (q : frame.quotient) : Int :=
  if MarkedTowerPhysicalCellFat frame q then
    markedTowerNumericReturnShooterLift (signature q).1 (signature q).2 (vector q).val else 1

theorem marked_tower_finite_ENTIRE_actual_signature_cell_numeric_lift
    (signature : frame.quotient → Nat × Bool)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) :
    markedTowerFiniteSignatureCellScalarSum fuel vertices frame marks signature children q=
      markedTowerFiniteNumericSignatureCellScalar vertices frame signature
        (markedTowerFiniteChildActualShooterVector fuel vertices frame marks children) q := by
  unfold markedTowerFiniteSignatureCellScalarSum markedTowerFiniteNumericSignatureCellScalar
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · rw [dite_eq_left fat,ite_eq_left fat]
    have actual : (markedTowerFiniteChildActualShooterVector fuel vertices frame marks children q).val=
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements.length := by
      change markedTowerFiniteChildActualShooterCount fuel vertices frame marks children q=_
      rw [markedTowerFiniteChildActualShooterCount,dite_eq_left fat]
    rw [actual]
    exact marked_tower_ENTIRE_inherited_shooter_subsets_numeric_lift _ (signature q).1 (signature q).2
  · rw [dite_eq_right fat,ite_eq_right fat]

noncomputable def markedTowerFiniteNumericCompatibleSignatureChildScalarSum
    (signature : frame.quotient → Nat × Bool) : Int :=
  ((markedTowerFiniteChildNumericShooterVectorListing vertices frame).elements.map (fun vector =>
    (markedTowerFiniteCompatibleChildShooterVectorCoefficient fuel vertices frame marks vector : Int) *
      (frame.vertices.elements.map (markedTowerFiniteNumericSignatureCellScalar vertices frame signature vector)).prod)).sum

theorem marked_tower_finite_ENTIRE_compatible_child_actual_vector_multiplicity
    (vector : MarkedTowerFiniteChildNumericShooterVector vertices frame) :
    ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
      if markedTowerFiniteChildActualShooterVector fuel vertices frame marks children.val=vector then (1 : Int) else 0)).sum=
      (markedTowerFiniteCompatibleChildShooterVectorCoefficient fuel vertices frame marks vector : Int) := by
  rw [sum_map_indicator_filter_integer,Int.mul_one]
  exact congrArg (fun n : Nat => (n : Int)) (subtypeListing_length _ _).symm

theorem marked_tower_finite_ENTIRE_compatible_signature_child_numeric_census
    (signature : frame.quotient → Nat × Bool) :
    markedTowerFiniteCompatibleSignatureChildScalarSum fuel vertices frame marks signature=
      markedTowerFiniteNumericCompatibleSignatureChildScalarSum fuel vertices frame marks signature := by
  let stock := markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks
  let value := fun vector : MarkedTowerFiniteChildNumericShooterVector vertices frame =>
    (frame.vertices.elements.map (markedTowerFiniteNumericSignatureCellScalar vertices frame signature vector)).prod
  have grouped := weighted_tag_grouping_integer stock.elements
    (markedTowerFiniteChildNumericShooterVectorListing vertices frame)
    (fun children => markedTowerFiniteChildActualShooterVector fuel vertices frame marks children.val)
    (fun _ => (1 : Int)) value
  simp only [Int.one_mul] at grouped
  refine Eq.trans ?_ (grouped.trans ?_)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro children _
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    exact marked_tower_finite_ENTIRE_actual_signature_cell_numeric_lift fuel vertices frame marks signature children.val q
  · apply congrArg List.sum
    apply List.map_congr_left
    intro vector _
    rw [marked_tower_finite_ENTIRE_compatible_child_actual_vector_multiplicity]

end NumericWholeChildCensus

section NumericLiteralFULLKeyCensus
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop)

theorem marked_tower_finite_ENTIRE_FULL_key_actual_shooter_numeric_lift
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) :
    markedTowerFiniteReturnedFULLKeyCellScalarSum fuel vertices frame marks indexing key children q=
      markedTowerFiniteNumericSignatureCellScalar vertices frame
        (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key)
        (markedTowerFiniteChildActualShooterVector fuel vertices frame marks children) q :=
  (marked_tower_finite_ENTIRE_FULL_key_physical_signature_cell_scalar_sum
    fuel vertices frame marks indexing key children q).trans
    (marked_tower_finite_ENTIRE_actual_signature_cell_numeric_lift fuel vertices frame marks
      (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key) children q)

theorem marked_tower_finite_ENTIRE_FULL_key_compatible_child_shooter_numeric_census
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame) :
    markedTowerFiniteReturnedFULLKeyChildScalarSum fuel vertices frame marks indexing key=
      markedTowerFiniteNumericCompatibleSignatureChildScalarSum fuel vertices frame marks
        (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key) :=
  (marked_tower_finite_ENTIRE_FULL_key_physical_signature_compatible_child_scalar_sum
    fuel vertices frame marks indexing key).trans
    (marked_tower_finite_ENTIRE_compatible_signature_child_numeric_census fuel vertices frame marks
      (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key))

/- ALL ordered FULL keys and child indexings are summed before either naming
   division. The coefficient retains the entire original child compatibility. -/
noncomputable def markedTowerFiniteReturnedALLKeyShooterGroupedCensus (ret : Option C) : Nat :=
  (((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
        ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int) *
          markedTowerFiniteNumericCompatibleSignatureChildScalarSum fuel vertices frame marks
            (markedTowerFiniteFULLKeyPhysicalSignature frame indexing key)).toNat)).sum)).sum)

theorem marked_tower_finite_returned_ENTIRE_ALL_key_shooter_grouped_census (ret : Option C) :
    markedTowerFiniteReturnedALLKeyIndexingCensus fuel vertices frame marks ret=
      markedTowerFiniteReturnedALLKeyShooterGroupedCensus fuel vertices frame marks ret := by
  unfold markedTowerFiniteReturnedALLKeyIndexingCensus markedTowerFiniteReturnedALLKeyShooterGroupedCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  rw [marked_tower_finite_ENTIRE_FULL_key_compatible_child_shooter_numeric_census]

end NumericLiteralFULLKeyCensus

/- The numeric lift grouping is carried through the complete returned graph
   population. Realized shape classes and compatible-child multiplicities still
   require routed arithmetic evaluation for the production W recurrence. -/
noncomputable def markedTowerFiniteReturnedFreshShooterGroupedProfileCensus
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) : Nat :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  ((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
    (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
    markedTowerFiniteReturnedALLKeyShooterGroupedCensus fuel vertices frame marks (some fresh)) /
    (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))

theorem marked_tower_finite_returned_fresh_ENTIRE_shooter_grouped_profile_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    markedTowerFiniteReturnedFreshNumericProfileCensus fuel vertices header marks fresh profile=
      markedTowerFiniteReturnedFreshShooterGroupedProfileCensus fuel vertices header marks fresh profile := by
  unfold markedTowerFiniteReturnedFreshNumericProfileCensus markedTowerFiniteReturnedFreshShooterGroupedProfileCensus
  dsimp only
  rw [marked_tower_finite_returned_ENTIRE_ALL_key_shooter_grouped_census]

theorem marked_tower_finite_returned_fresh_ENTIRE_native_ALL_profiles_shooter_numeric_census
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    (markedTowerFiniteIndependentNativePopulationListing (fuel+1) vertices header marks (some fresh)).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerFiniteReturnedFreshShooterGroupedProfileCensus fuel vertices header marks fresh)).sum := by
  rw [marked_tower_finite_returned_fresh_ENTIRE_native_ALL_numeric_profiles_both_naming_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact marked_tower_finite_returned_fresh_ENTIRE_shooter_grouped_profile_census fuel vertices header marks fresh profile

theorem marked_tower_ENTIRE_original_returned_numeric_profile_graph_shooter_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    (markedTowerFiniteReturnedFreshOriginalNumericProfileGraphListing vertices header marks fresh profile).elements.length=
      markedTowerFiniteReturnedFreshShooterGroupedProfileCensus (2*vertices.elements.length) vertices header marks fresh profile :=
  (marked_tower_ENTIRE_original_returned_numeric_profile_graph_census vertices header marks fresh profile).trans
    (marked_tower_finite_returned_fresh_ENTIRE_shooter_grouped_profile_census
      (2*vertices.elements.length) vertices header marks fresh profile)

theorem marked_tower_ENTIRE_original_returned_graph_ALL_profiles_shooter_numeric_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    (markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh)).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerFiniteReturnedFreshShooterGroupedProfileCensus (2*vertices.elements.length) vertices header marks fresh)).sum := by
  rw [marked_tower_ENTIRE_original_returned_graph_ALL_numeric_profiles_both_naming_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact marked_tower_finite_returned_fresh_ENTIRE_shooter_grouped_profile_census
    (2*vertices.elements.length) vertices header marks fresh profile

theorem marked_tower_ENTIRE_original_returned_source_ALL_profiles_shooter_numeric_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) :
    (markedTowerFiniteReturnedFreshIndependentSourceListing (2*vertices.elements.length) vertices header marks fresh).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerFiniteReturnedFreshShooterGroupedProfileCensus (2*vertices.elements.length) vertices header marks fresh)).sum :=
  (marked_tower_ENTIRE_original_returned_graph_independent_source_count vertices header marks fresh).symm.trans
    (marked_tower_ENTIRE_original_returned_graph_ALL_profiles_shooter_numeric_census vertices header marks fresh)

theorem marked_tower_original_return_node_ENTIRE_original_domain_ALL_profiles_shooter_numeric_census
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) :
    let returned := node.returnState state
    (markedTowerFiniteOriginalReturnedJointCoreGraphListing returned.vertices returned.header returned.marks (some none)).elements.length=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing returned.vertices returned.header returned.marks none).elements.map
        (markedTowerFiniteReturnedFreshShooterGroupedProfileCensus (2*returned.vertices.elements.length)
          returned.vertices returned.header returned.marks none)).sum :=
  marked_tower_ENTIRE_original_returned_graph_ALL_profiles_shooter_numeric_census
    (node.returnState state).vertices (node.returnState state).header (node.returnState state).marks none

end ReducibleFlow.Formal

/-! Complete tagged shooter/source-cell stocks and their exact multinomial lift
fibers. Actual original ancestors derive the tags and recover every histogram
column and source edge through both independent placement maps. These decorated
stocks still require cross-sibling/parent routing before the whole W census. -/
namespace ReducibleFlow.Formal
open Classical
universe u
variable {X R : Type u}

def markedTowerFullExitSignaturePrefix (depth : Nat) (signature : Fin (depth+1) → Nat) : Nat :=
  ((finListing depth).elements.map (fun i => signature i.castSucc)).sum

theorem marked_tower_ENTIRE_FULL_signature_prefix_last (depth : Nat) (signature : Fin (depth+1) → Nat) :
    ((finListing (depth+1)).elements.map signature).sum=
      markedTowerFullExitSignaturePrefix depth signature+signature (Fin.last depth) := by
  change ((List.finRange (depth+1)).map signature).sum=_
  rw [List.finRange_succ_last,List.map_append,List.sum_append,List.map_map]
  rfl

theorem marked_tower_ENTIRE_shooter_FULL_tag_prefix
    (pool : FiniteListing X) (depth : Nat) (tag : X → Fin (depth+1)) :
    (subtypeListing pool (fun a => tag a≠Fin.last depth)).elements.length=
      markedTowerFullExitSignaturePrefix depth (fun i => (colorPopulationVector pool tag i).val) := by
  have split := subset_and_complement_size pool (fun a => tag a≠Fin.last depth)
  have complement : (subtypeListing pool (fun a => ¬tag a≠Fin.last depth)).elements.length=
      (colorPopulationVector pool tag (Fin.last depth)).val := by
    apply congrArg (fun P : X → Prop => (subtypeListing pool P).elements.length)
    funext a
    exact propext Classical.not_not
  have total := color_population_vector_total pool (finListing (depth+1)) tag
  have last := marked_tower_ENTIRE_FULL_signature_prefix_last depth (fun i => (colorPopulationVector pool tag i).val)
  rw [complement] at split
  omega

theorem marked_tower_ENTIRE_shooter_FULL_tag_last
    (pool : FiniteListing X) (depth : Nat) (tag : X → Fin (depth+1)) :
    (subtypeListing pool (fun a => tag a=Fin.last depth)).elements.length=
      (colorPopulationVector pool tag (Fin.last depth)).val := rfl

abbrev MarkedTowerRoutedShooterTag (pool : FiniteListing X) (depth : Nat) (flag : Bool) :=
  {tag : X → Fin (depth+1) // (∃ a,tag a≠Fin.last depth) ↔ flag=true}

noncomputable def markedTowerRoutedShooterTagListing (pool : FiniteListing X) (depth : Nat) (flag : Bool) :=
  subtypeListing (generalPiListing pool (fun _ => finListing (depth+1)))
    (fun tag => (∃ a,tag a≠Fin.last depth) ↔ flag=true)

abbrev MarkedTowerRoutedShooterPlacements (targets : FiniteListing R) (pool : FiniteListing X)
    (depth : Nat) (flag : Bool) :=
  Sigma (fun tag : MarkedTowerRoutedShooterTag pool depth flag =>
    ExitLiftEdges R X (fun a => tag.val a=Fin.last depth))

noncomputable def markedTowerRoutedShooterPlacementListing (targets : FiniteListing R) (pool : FiniteListing X)
    (depth : Nat) (flag : Bool) :=
  sigmaListing (markedTowerRoutedShooterTagListing pool depth flag)
    (fun tag => exitLiftEdgesListing targets pool (fun a => tag.val a=Fin.last depth))

noncomputable def markedTowerRoutedShooterNumericLift (targets : Nat) (pool : FiniteListing X)
    (depth : Nat) (flag : Bool) : Int :=
  ((colorPopulationVectorListing pool (finListing (depth+1))).elements.map (fun signature =>
    (numericPopulationSequentialCoefficient pool.elements.length (finListing (depth+1)).elements
      (fun i => (signature i).val) : Int) *
      (if (0<markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val) ↔ flag=true) then
        standaloneSelfcoreLift targets
          (markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val))
          (signature (Fin.last depth)).val else 0))).sum

theorem marked_tower_ENTIRE_routed_shooter_placement_FULL_signature_census
    (targets : FiniteListing R) (pool : FiniteListing X) (depth : Nat) (flag : Bool) :
    (finiteCardinality ⟨markedTowerRoutedShooterPlacementListing targets pool depth flag⟩ : Int)=
      markedTowerRoutedShooterNumericLift targets.elements.length pool depth flag := by
  rw [cardinality_sigma (markedTowerRoutedShooterTagListing pool depth flag)
    (fun tag => ⟨exitLiftEdgesListing targets pool (fun a => tag.val a=Fin.last depth)⟩),←sum_map_nat_cast]
  have terms (tag : MarkedTowerRoutedShooterTag pool depth flag) :
      (finiteCardinality ⟨exitLiftEdgesListing targets pool (fun a => tag.val a=Fin.last depth)⟩ : Int)=
        standaloneSelfcoreLift targets.elements.length
          (markedTowerFullExitSignaturePrefix depth (fun i => (colorPopulationVector pool tag.val i).val))
          (colorPopulationVector pool tag.val (Fin.last depth)).val := by
    have scalar := tower_exit_placement_scalar_formula targets pool (fun a => tag.val a≠Fin.last depth)
    have complement : (fun a => ¬tag.val a≠Fin.last depth) =
        (fun a => tag.val a=Fin.last depth) := funext (fun _ => propext Classical.not_not)
    rw [complement] at scalar
    change (finiteCardinality ⟨exitLiftEdgesListing targets pool (fun a => tag.val a=Fin.last depth)⟩ : Int)=
      standaloneSelfcoreLift targets.elements.length
        (subtypeListing pool (fun a => tag.val a≠Fin.last depth)).elements.length
        (subtypeListing pool (fun a => tag.val a=Fin.last depth)).elements.length at scalar
    rw [marked_tower_ENTIRE_shooter_FULL_tag_prefix,marked_tower_ENTIRE_shooter_FULL_tag_last] at scalar
    exact scalar
  refine (congrArg List.sum (List.map_congr_left (fun tag _ => terms tag))).trans ?_
  let value : ColorPopulationVector pool (Fin (depth+1)) → Int := fun signature =>
    if (0<markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val) ↔ flag=true) then
      standaloneSelfcoreLift targets.elements.length
        (markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val))
        (signature (Fin.last depth)).val else 0
  have masked := weighted_subtype_sum_integer (generalPiListing pool (fun _ => finListing (depth+1)))
    (fun tag => (∃ a,tag a≠Fin.last depth) ↔ flag=true)
    (fun tag => standaloneSelfcoreLift targets.elements.length
      (markedTowerFullExitSignaturePrefix depth (fun i => (colorPopulationVector pool tag i).val))
      (colorPopulationVector pool tag (Fin.last depth)).val)
  refine masked.trans (Eq.trans ?_ ((color_population_vector_weighted_grouping pool (finListing (depth+1)) value).trans ?_))
  · apply congrArg List.sum
    apply List.map_congr_left
    intro tag _
    have prefixCount := marked_tower_ENTIRE_shooter_FULL_tag_prefix pool depth tag
    have nonempty := selection_size_positive_iff_exists pool (fun a => tag a≠Fin.last depth)
    rw [←selection_size_listing, prefixCount] at nonempty
    simp only [value,nonempty]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro signature _
    rw [color_population_vector_coefficient_numeric,←numeric_population_sequential_coefficient_exact]

/- The independent data contain every physical source edge and every minimum
   tag. The last tag means a mandatory source; earlier tags mean inherited. -/
abbrev MarkedTowerRoutedShooterData (targets : FiniteListing R) (pool : FiniteListing X)
    (depth : Nat) (flag : Bool) :=
  {data : (X → Fin (depth+1)) × (X → R → Prop) //
    ((∃ a,data.1 a≠Fin.last depth) ↔ flag=true) ∧
    (∀ r,∃ a,data.2 a r) ∧ (∀ a,data.1 a=Fin.last depth → ∃ r,data.2 a r)}

noncomputable def markedTowerRoutedShooterDataPlacementLabels
    (targets : FiniteListing R) (pool : FiniteListing X) (depth : Nat) (flag : Bool) :
    LabelIso (MarkedTowerRoutedShooterData targets pool depth flag)
      (MarkedTowerRoutedShooterPlacements targets pool depth flag) where
  forward data := ⟨⟨data.val.1,data.property.1⟩,⟨data.val.2,data.property.2⟩⟩
  backward data := ⟨(data.fst.val,data.snd.val),data.fst.property,data.snd.property⟩
  left_inverse := by intro data; apply Subtype.ext; rfl
  right_inverse := by rintro ⟨⟨tag,presence⟩,⟨edges,covered,mandatory⟩⟩; rfl


noncomputable def markedTowerRoutedShooterFixedSignatureTagListing
    (pool : FiniteListing X) (depth : Nat) (flag : Bool)
    (signature : ColorPopulationVector pool (Fin (depth+1))) :=
  subtypeListing (generalPiListing pool (fun _ => finListing (depth+1)))
    (fun tag => ((∃ a,tag a≠Fin.last depth) ↔ flag=true) ∧ colorPopulationVector pool tag=signature)

noncomputable def markedTowerRoutedShooterFixedSignaturePlacementListing
    (targets : FiniteListing R) (pool : FiniteListing X) (depth : Nat) (flag : Bool)
    (signature : ColorPopulationVector pool (Fin (depth+1))) :=
  sigmaListing (markedTowerRoutedShooterFixedSignatureTagListing pool depth flag signature)
    (fun tag => exitLiftEdgesListing targets pool (fun a => tag.val a=Fin.last depth))

theorem marked_tower_ENTIRE_fixed_FULL_signature_tag_multinomial
    (pool : FiniteListing X) (depth : Nat) (flag : Bool)
    (signature : ColorPopulationVector pool (Fin (depth+1))) :
    (finiteCardinality ⟨markedTowerRoutedShooterFixedSignatureTagListing pool depth flag signature⟩ : Int)=
      if (0<markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val) ↔ flag=true) then
        (numericPopulationSequentialCoefficient pool.elements.length (finListing (depth+1)).elements
          (fun i => (signature i).val) : Int) else 0 := by
  rw [←finite_listing_ones_integer]
  change ((subtypeListing (generalPiListing pool (fun _ => finListing (depth+1)))
    (fun tag => ((∃ a,tag a≠Fin.last depth) ↔ flag=true) ∧ colorPopulationVector pool tag=signature)).elements.map
      (fun _ => (1 : Int))).sum=_
  refine (weighted_subtype_sum_integer (generalPiListing pool (fun _ => finListing (depth+1)))
    (fun tag => ((∃ a,tag a≠Fin.last depth) ↔ flag=true) ∧ colorPopulationVector pool tag=signature)
    (fun _ => (1 : Int))).trans ?_
  have terms (tag : X → Fin (depth+1)) :
      (if ((∃ a,tag a≠Fin.last depth) ↔ flag=true) ∧ colorPopulationVector pool tag=signature then (1 : Int) else 0)=
        if (0<markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val) ↔ flag=true) then
          (if colorPopulationVector pool tag=signature then 1 else 0) else 0 := by
    by_cases same : colorPopulationVector pool tag=signature
    · have nonempty := selection_size_positive_iff_exists pool (fun a => tag a≠Fin.last depth)
      rw [←selection_size_listing,marked_tower_ENTIRE_shooter_FULL_tag_prefix,same] at nonempty
      simp only [same,and_true,nonempty,ite_true]
    · simp only [same,and_false,if_false,ite_self]
  rw [congrArg List.sum (List.map_congr_left (fun tag _ => terms tag))]
  by_cases allowed : 0<markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val) ↔ flag=true
  · simp only [if_pos allowed]
    rw [color_population_vector_multiplicity,color_population_vector_coefficient_numeric,
      ←numeric_population_sequential_coefficient_exact]
  · simp only [if_neg allowed]
    exact sum_map_zero_integer _

theorem marked_tower_ENTIRE_fixed_FULL_signature_placement_multinomial_lift
    (targets : FiniteListing R) (pool : FiniteListing X) (depth : Nat) (flag : Bool)
    (signature : ColorPopulationVector pool (Fin (depth+1))) :
    (finiteCardinality ⟨markedTowerRoutedShooterFixedSignaturePlacementListing targets pool depth flag signature⟩ : Int)=
      (numericPopulationSequentialCoefficient pool.elements.length (finListing (depth+1)).elements
        (fun i => (signature i).val) : Int) *
      (if (0<markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val) ↔ flag=true) then
        standaloneSelfcoreLift targets.elements.length
          (markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val))
          (signature (Fin.last depth)).val else 0) := by
  rw [cardinality_sigma (markedTowerRoutedShooterFixedSignatureTagListing pool depth flag signature)
    (fun tag => ⟨exitLiftEdgesListing targets pool (fun a => tag.val a=Fin.last depth)⟩),←sum_map_nat_cast]
  have terms (tag : {tag : X → Fin (depth+1) //
      ((∃ a,tag a≠Fin.last depth) ↔ flag=true) ∧ colorPopulationVector pool tag=signature}) :
      (finiteCardinality ⟨exitLiftEdgesListing targets pool (fun a => tag.val a=Fin.last depth)⟩ : Int)=
        standaloneSelfcoreLift targets.elements.length
          (markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val))
          (signature (Fin.last depth)).val := by
    have scalar := tower_exit_placement_scalar_formula targets pool (fun a => tag.val a≠Fin.last depth)
    have complement : (fun a => ¬tag.val a≠Fin.last depth) =
        (fun a => tag.val a=Fin.last depth) := funext (fun _ => propext Classical.not_not)
    rw [complement] at scalar
    change (finiteCardinality ⟨exitLiftEdgesListing targets pool (fun a => tag.val a=Fin.last depth)⟩ : Int)=
      standaloneSelfcoreLift targets.elements.length
        (subtypeListing pool (fun a => tag.val a≠Fin.last depth)).elements.length
        (subtypeListing pool (fun a => tag.val a=Fin.last depth)).elements.length at scalar
    rw [marked_tower_ENTIRE_shooter_FULL_tag_prefix,marked_tower_ENTIRE_shooter_FULL_tag_last,tag.property.2] at scalar
    exact scalar
  rw [congrArg List.sum (List.map_congr_left (fun tag _ => terms tag)),finite_listing_constant_integer,
    marked_tower_ENTIRE_fixed_FULL_signature_tag_multinomial]
  by_cases allowed : 0<markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val) ↔ flag=true
  · rw [if_pos allowed,if_pos allowed]
    exact Int.mul_comm _ _
  · rw [if_neg allowed,if_neg allowed,Int.mul_zero,Int.mul_zero]

section RoutedPhysicalSources
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)

abbrev MarkedTowerFiniteRoutedCellSources :=
  {data : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q ×
      (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1)) //
    ∀ a,data.2 a≠Fin.last depth ↔
      ((markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward data.1).val.1 a}

noncomputable def markedTowerFiniteRoutedCellSourcesListing :=
  subtypeListing (productListing (markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q)
    (generalPiListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (fun _ => finListing (depth+1))))
    (fun data => ∀ a,data.2 a≠Fin.last depth ↔
      ((markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward data.1).val.1 a)

noncomputable def markedTowerFiniteRoutedCellDataToSplit
    (data : MarkedTowerRoutedShooterData (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)) :
    MarkedTowerFiniteReturnedFatSplit fuel vertices frame marks ret outer children q fat :=
  ⟨(fun a => data.val.1 a≠Fin.last depth,data.val.2),data.property.1,data.property.2.1,
    fun a mandatory => data.property.2.2 a (Classical.not_not.mp mandatory)⟩

noncomputable def markedTowerFiniteRoutedCellSourcesDataLabels :
    LabelIso (MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth)
      (MarkedTowerRoutedShooterData (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
        (levelActualReturnShot outer.val (ret.map frame.owner) q)) where
  forward source :=
    let split := (markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward source.val.1
    ⟨(source.val.2,split.val.2),
      (Iff.trans ⟨fun ⟨a,hit⟩ => ⟨a,(source.property a).mp hit⟩,
        fun ⟨a,hit⟩ => ⟨a,(source.property a).mpr hit⟩⟩ split.property.1),
      split.property.2.1,fun a last => split.property.2.2 a
        (fun inherited => (source.property a).mpr inherited last)⟩
  backward data :=
    let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
    let split := markedTowerFiniteRoutedCellDataToSplit fuel vertices frame marks ret outer children q fat depth data
    ⟨(labels.backward split,data.val.1),by
      intro a
      have recovered := congrArg (fun s => s.val.1 a) (labels.right_inverse split)
      change data.val.1 a≠Fin.last depth ↔ (labels.forward (labels.backward split)).val.1 a
      rw [recovered]
      rfl⟩
  left_inverse := by
    intro source
    apply Subtype.ext
    apply Prod.ext
    · let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
      change labels.backward _=source.val.1
      let data : MarkedTowerRoutedShooterData (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
          (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
          (levelActualReturnShot outer.val (ret.map frame.owner) q) :=
        ⟨(source.val.2,(labels.forward source.val.1).val.2),
          (Iff.trans ⟨fun ⟨a,hit⟩ => ⟨a,(source.property a).mp hit⟩,
            fun ⟨a,hit⟩ => ⟨a,(source.property a).mpr hit⟩⟩ (labels.forward source.val.1).property.1),
          (labels.forward source.val.1).property.2.1,fun a last => (labels.forward source.val.1).property.2.2 a
            (fun inherited => (source.property a).mpr inherited last)⟩
      have same : markedTowerFiniteRoutedCellDataToSplit fuel vertices frame marks ret outer children q fat depth
          data=labels.forward source.val.1 := by
        apply Subtype.ext
        apply Prod.ext
        · exact funext (fun a => propext (source.property a))
        · rfl
      rw [same,labels.left_inverse]
    · rfl
  right_inverse := by
    intro data
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
      exact congrArg (fun split => split.val.2) (labels.right_inverse
        (markedTowerFiniteRoutedCellDataToSplit fuel vertices frame marks ret outer children q fat depth data))

noncomputable def markedTowerFiniteRoutedCellSourcePlacementLabels :=
  (markedTowerFiniteRoutedCellSourcesDataLabels fuel vertices frame marks ret outer children q fat depth).trans
    (markedTowerRoutedShooterDataPlacementLabels (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q))

theorem marked_tower_finite_ENTIRE_routed_source_cell_FULL_signature_census :
    (finiteCardinality ⟨markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat depth⟩ : Int)=
      markedTowerRoutedShooterNumericLift
        (levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q)
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
        (levelActualReturnShot outer.val (ret.map frame.owner) q) := by
  let labels := markedTowerFiniteRoutedCellSourcePlacementLabels fuel vertices frame marks ret outer children q fat depth
  have counted := cardinality_bijection
    ⟨markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat depth⟩
    ⟨markedTowerRoutedShooterPlacementListing (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have degree : (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.length=
      levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q := by
    rw [markedTowerFiniteReturnedNonReturnTargetsListing,selection_size_listing]
    rfl
  exact (congrArg (fun n : Nat => (n : Int)) counted).trans
    ((marked_tower_ENTIRE_routed_shooter_placement_FULL_signature_census _ _ depth _).trans
      (congrArg (fun n => markedTowerRoutedShooterNumericLift n
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
        (levelActualReturnShot outer.val (ret.map frame.owner) q)) degree))


noncomputable def markedTowerFiniteRoutedCellFixedSignatureSourcesListing
    (signature : ColorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (Fin (depth+1))) :=
  subtypeListing (markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat depth)
    (fun source => colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      source.val.2=signature)

noncomputable def markedTowerFiniteRoutedCellFixedSignaturePlacementLabels
    (signature : ColorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (Fin (depth+1))) :
    LabelIso
      {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth //
        colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
          source.val.2=signature}
      (Sigma (fun tag : {tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1) //
          ((∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true) ∧
            colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) tag=signature} =>
        ExitLiftEdges (MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q)
          (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) (fun a => tag.val a=Fin.last depth))) where
  forward source :=
    let placement := (markedTowerFiniteRoutedCellSourcePlacementLabels fuel vertices frame marks ret outer children q fat depth).forward source.val
    ⟨⟨placement.fst.val,placement.fst.property,source.property⟩,placement.snd⟩
  backward placement :=
    let labels := markedTowerFiniteRoutedCellSourcePlacementLabels fuel vertices frame marks ret outer children q fat depth
    let plain : MarkedTowerRoutedShooterPlacements (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
        (levelActualReturnShot outer.val (ret.map frame.owner) q) :=
      ⟨⟨placement.fst.val,placement.fst.property.1⟩,placement.snd⟩
    ⟨labels.backward plain,by
      have tag := congrArg (fun source => source.fst.val) (labels.right_inverse plain)
      change colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
        (labels.forward (labels.backward plain)).fst.val=signature
      exact (congrArg (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)) tag).trans
        placement.fst.property.2⟩
  left_inverse := by
    intro source
    apply Subtype.ext
    exact (markedTowerFiniteRoutedCellSourcePlacementLabels fuel vertices frame marks ret outer children q fat depth).left_inverse source.val
  right_inverse := by
    intro placement
    let labels := markedTowerFiniteRoutedCellSourcePlacementLabels fuel vertices frame marks ret outer children q fat depth
    let plain : MarkedTowerRoutedShooterPlacements (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
        (levelActualReturnShot outer.val (ret.map frame.owner) q) :=
      ⟨⟨placement.fst.val,placement.fst.property.1⟩,placement.snd⟩
    have recovered := labels.right_inverse plain
    have sameTag := congrArg (fun p => p.fst.val) recovered
    refine Sigma.ext (Subtype.ext sameTag) ?_
    have pair := congrArg (fun p => (p.fst.val,p.snd.val)) recovered
    have sameEdges := congrArg Prod.snd pair
    apply HEq.trans (heq_of_eq (Subtype.ext sameEdges))
    rfl

theorem marked_tower_finite_ENTIRE_fixed_FULL_signature_source_multinomial_lift
    (signature : ColorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
      (Fin (depth+1))) :
    (finiteCardinality ⟨markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer children q fat depth signature⟩ : Int)=
      (numericPopulationSequentialCoefficient
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat).elements.length
        (finListing (depth+1)).elements (fun i => (signature i).val) : Int) *
      (if (0<markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val) ↔
          levelActualReturnShot outer.val (ret.map frame.owner) q=true) then
        standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q)
          (markedTowerFullExitSignaturePrefix depth (fun i => (signature i).val))
          (signature (Fin.last depth)).val else 0) := by
  let labels := markedTowerFiniteRoutedCellFixedSignaturePlacementLabels fuel vertices frame marks ret outer children q fat depth signature
  have counted := cardinality_bijection
    ⟨markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel vertices frame marks ret outer children q fat depth signature⟩
    ⟨markedTowerRoutedShooterFixedSignaturePlacementListing (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q) signature⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have degree : (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.length=
      levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q := by
    rw [markedTowerFiniteReturnedNonReturnTargetsListing,selection_size_listing]
    rfl
  refine (congrArg (fun n : Nat => (n : Int)) counted).trans ?_
  have formula := marked_tower_ENTIRE_fixed_FULL_signature_placement_multinomial_lift
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
    (levelActualReturnShot outer.val (ret.map frame.owner) q) signature
  rw [degree] at formula
  exact formula

end RoutedPhysicalSources

section RoutedWholeCompatibleSourceStock
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner)) (depth : Nat)

noncomputable def MarkedTowerFiniteRoutedSourceCell
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) : Type u :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth
  else MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q

noncomputable def markedTowerFiniteRoutedSourceCellListing
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) :
    FiniteListing (MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) := by
  unfold MarkedTowerFiniteRoutedSourceCell
  split
  · rename_i fat
    exact markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat depth
  · exact markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q

noncomputable def markedTowerFiniteRoutedSourceCellScalar
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    markedTowerRoutedShooterNumericLift (levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)
  else 1

theorem marked_tower_finite_ENTIRE_routed_ALL_cell_FULL_signature_census
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) :
    (finiteCardinality ⟨markedTowerFiniteRoutedSourceCellListing fuel vertices frame marks ret outer depth children q⟩ : Int)=
      markedTowerFiniteRoutedSourceCellScalar fuel vertices frame marks ret outer depth children q := by
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · simpa only [MarkedTowerFiniteRoutedSourceCell,markedTowerFiniteRoutedSourceCellListing,
      markedTowerFiniteRoutedSourceCellScalar,dite_eq_left fat] using
      marked_tower_finite_ENTIRE_routed_source_cell_FULL_signature_census fuel vertices frame marks ret outer children q fat depth
  · simpa only [MarkedTowerFiniteRoutedSourceCell,markedTowerFiniteRoutedSourceCellListing,
      markedTowerFiniteRoutedSourceCellScalar,dite_eq_right fat,Int.natCast_one] using congrArg (fun n : Nat => (n : Int))
      (marked_tower_finite_returned_ENTIRE_singleton_cell_source_count fuel vertices frame marks ret outer children q fat)

noncomputable def markedTowerFiniteRoutedCoveredCellsListing
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :=
  generalPiListing frame.vertices (markedTowerFiniteRoutedSourceCellListing fuel vertices frame marks ret outer depth children)

theorem marked_tower_finite_ENTIRE_routed_ALL_cell_FULL_signature_product
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :
    (finiteCardinality ⟨markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children⟩ : Int)=
      (frame.vertices.elements.map (markedTowerFiniteRoutedSourceCellScalar fuel vertices frame marks ret outer depth children)).prod := by
  rw [cardinality_pi_general frame.vertices
    (fun q => ⟨markedTowerFiniteRoutedSourceCellListing fuel vertices frame marks ret outer depth children q⟩),←product_map_nat_cast]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_ENTIRE_routed_ALL_cell_FULL_signature_census fuel vertices frame marks ret outer depth children q

noncomputable def markedTowerFiniteCompatibleRoutedChildSourceStockListing :=
  sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
    (fun children => markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children.val)

noncomputable def markedTowerFiniteCompatibleRoutedChildNumericCensus : Int :=
  ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
    (frame.vertices.elements.map (markedTowerFiniteRoutedSourceCellScalar fuel vertices frame marks ret outer depth children.val)).prod)).sum

theorem marked_tower_finite_ENTIRE_compatible_ALL_routed_child_source_FULL_signature_census :
    (finiteCardinality ⟨markedTowerFiniteCompatibleRoutedChildSourceStockListing fuel vertices frame marks ret outer depth⟩ : Int)=
      markedTowerFiniteCompatibleRoutedChildNumericCensus fuel vertices frame marks ret outer depth := by
  rw [cardinality_sigma (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
    (fun children => ⟨markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children.val⟩),←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro children _
  exact marked_tower_finite_ENTIRE_routed_ALL_cell_FULL_signature_product fuel vertices frame marks ret outer depth children.val

end RoutedWholeCompatibleSourceStock

section RoutedOriginalAncestorSources
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)


variable (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_exists
    (a : MarkedTowerFiniteReturnedShooters fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) :
    ∃ i,markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a.val=some i := by
  let labels := markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph
  have shot := marked_tower_finite_ancestor_ENTIRE_child_shooter_actual_minimum state d ancestor positive fuel frame node graph fat
    (labels.backward a.val)
  rw [labels.right_inverse] at shot
  exact shot.mp a.property

noncomputable def markedTowerFiniteAncestorChosenChildFullExitTag
    (a : MarkedTowerFiniteReturnedShooters fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) : Fin (d+1) :=
  Classical.choose (marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_exists state d ancestor positive fuel frame node graph fat a)

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_spec
    (a : MarkedTowerFiniteReturnedShooters fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) :
    markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a.val=
      some (markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat a) :=
  Classical.choose_spec (marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_exists state d ancestor positive fuel frame node graph fat a)

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_FULL_histogram :
    (fun i => (colorPopulationVector
      (markedTowerFiniteRootCellShootersListing fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
        (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
        (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat)
      (markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat) i).val)=
        towerAncestorHistogram state d ancestor := by
  rw [←marked_tower_finite_ancestor_ENTIRE_chosen_child_FULL_exit_signature state d ancestor positive fuel frame node graph fat]
  funext i
  change (subtypeListing
    (markedTowerFiniteRootCellShootersListing fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat)
    (fun a => markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat a=i)).elements.length=_
  rw [selection_size_listing]
  apply congrArg (selectionSize _)
  funext a
  apply propext
  rw [marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_spec state d ancestor positive fuel frame node graph fat a]
  exact ⟨congrArg some,Option.some.inj⟩

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_inherited
    (a : MarkedTowerFiniteReturnedShooters fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) :
    markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat a≠Fin.last d ↔
      markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node a.val := by
  let labels := markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph
  have mandatory := marked_tower_finite_ancestor_ENTIRE_mandatory_profile_actual_last_minimum state d ancestor positive fuel frame node graph fat
    (labels.backward a.val)
  rw [labels.right_inverse] at mandatory
  change (_ ∧ ¬markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node a.val) ↔
    markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node graph a.val=some (Fin.last d) at mandatory
  rw [marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_spec state d ancestor positive fuel frame node graph fat a] at mandatory
  have last : ¬markedTowerFiniteAncestorNodeInheritedProfile state d ancestor positive fuel frame node a.val ↔
      markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat a=Fin.last d := by
    have shot : markedTowerFiniteAncestorNodeShooterPredicate state d ancestor positive fuel frame node fat a.val := a.property
    simpa only [shot,true_and,Option.some.injEq] using mandatory
  exact (not_congr last).symm.trans Classical.not_not

noncomputable def markedTowerFiniteAncestorChosenChildRoutedSources :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    MarkedTowerFiniteRoutedCellSources fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat d := by
  dsimp only
  refine ⟨((markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node).snd.snd
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame),
    markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat),?_⟩
  intro a
  exact marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_inherited state d ancestor positive fuel frame node graph fat a

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_routed_source_placement_histogram :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    let routed := markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node graph fat
    let placement := (markedTowerFiniteRoutedCellSourcePlacementLabels fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val q fat d).forward routed
    (fun i => (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks
      contents.snd.fst.val q fat) placement.fst.val i).val)=towerAncestorHistogram state d ancestor := by
  exact marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_FULL_histogram state d ancestor positive fuel frame node graph fat

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_routed_source_placement_ALL_source_edges :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    let routed := markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node graph fat
    let placement := (markedTowerFiniteRoutedCellSourcePlacementLabels fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val q fat d).forward routed
    ∀ a r,placement.snd.val a r ↔ (contents.snd.snd q).val a.val ⟨r.val,r.property.2⟩ := by
  intros
  rfl


include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_FULL_histogram_source_multinomial_lift
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    let pool := markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks contents.snd.fst.val q fat
    let tag := markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat
    let signature := colorPopulationVector pool tag
    let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
    let i := (markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩
    (finiteCardinality ⟨markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel parent.vertices frame parent.marks
      (some none) contents.fst contents.snd.fst.val q fat d signature⟩ : Int)=
      (numericPopulationSequentialCoefficient pool.elements.length (finListing (d+1)).elements
        (towerAncestorHistogram state d ancestor) : Int) *
      standaloneSelfcoreLift ((key.1 i).1.val-bitValue (key.1 i).2)
        (markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor))
        (towerAncestorHistogram state d ancestor (Fin.last d)) := by
  dsimp only
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
  let pool := markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks contents.snd.fst.val q fat
  let tag := markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat
  have formula := marked_tower_finite_ENTIRE_fixed_FULL_signature_source_multinomial_lift fuel parent.vertices frame parent.marks
    (some none) contents.fst contents.snd.fst.val q fat d (colorPopulationVector pool tag)
  have histogram := marked_tower_finite_ancestor_ENTIRE_actual_shooter_tag_FULL_histogram state d ancestor positive fuel frame node graph fat
  change (fun i => (colorPopulationVector pool tag i).val)=towerAncestorHistogram state d ancestor at histogram
  rw [histogram] at formula
  have present := marked_tower_finite_ancestor_ENTIRE_counted_profile_actual_histogram_return_bit state d ancestor positive fuel frame node graph fat
  have allowed : 0<markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor) ↔
      levelActualReturnShot contents.fst.val ((some none).map frame.owner) q=true := present.symm
  have evaluation :
      (if 0<markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor) ↔
          levelActualReturnShot contents.fst.val ((some none).map frame.owner) q=true then
        standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices contents.fst.val ((some none).map frame.owner) q)
          (markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor))
          (colorPopulationVector pool tag (Fin.last d)).val else 0)=
      standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices contents.fst.val ((some none).map frame.owner) q)
        (markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor))
        (towerAncestorHistogram state d ancestor (Fin.last d)) :=
    (if_pos allowed).trans (congrArg
      (standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices contents.fst.val ((some none).map frame.owner) q)
        (markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor)))
      (congrFun histogram (Fin.last d)))
  have evaluated := formula.trans (congrArg (fun value =>
    (numericPopulationSequentialCoefficient pool.elements.length (finListing (d+1)).elements
      (towerAncestorHistogram state d ancestor) : Int)*value) evaluation)
  have degree := marked_tower_finite_ancestor_ENTIRE_actual_FULL_child_key_degree state d ancestor positive fuel frame node fat
    indexing (levelActualNamedChildInputKey frame.vertices indexing node.val.fst) rfl
  exact evaluated.trans (congrArg (fun targets =>
    (numericPopulationSequentialCoefficient pool.elements.length (finListing (d+1)).elements
      (towerAncestorHistogram state d ancestor) : Int)*
      standaloneSelfcoreLift targets (markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor))
        (towerAncestorHistogram state d ancestor (Fin.last d))) degree)

end RoutedOriginalAncestorSources

/- Every original accepted graph derives this routed stock member from the
   actual recovered parent; neither an alphabet nor a graph identity is supplied. -/
theorem marked_tower_original_ancestor_ENTIRE_actual_routed_source_FULL_histogram_and_edges
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    ∀ fat : MarkedTowerPhysicalCellFat frame q,
      let routed := markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node same fat
      let labels := markedTowerFiniteRoutedCellSourcePlacementLabels fuel parent.vertices frame parent.marks (some none)
        contents.fst contents.snd.fst.val q fat d
      let placement := labels.forward routed
      labels.backward placement=routed ∧
      (∀ independent,labels.forward (labels.backward independent)=independent) ∧
      (fun i => (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks
        contents.snd.fst.val q fat) placement.fst.val i).val)=towerAncestorHistogram state d ancestor ∧
      (∀ a r,placement.snd.val a r ↔ (contents.snd.snd q).val a.val ⟨r.val,r.property.2⟩) := by
  dsimp only
  intro fat
  exact ⟨LabelIso.left_inverse _ _,LabelIso.right_inverse _,
    marked_tower_finite_ancestor_ENTIRE_actual_routed_source_placement_histogram state d ancestor positive _ _ _ _ fat,
    marked_tower_finite_ancestor_ENTIRE_actual_routed_source_placement_ALL_source_edges state d ancestor positive _ _ _ _ fat⟩


theorem marked_tower_original_ancestor_ENTIRE_original_domain_FULL_histogram_multinomial_source_lift
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    ∀ fat : MarkedTowerPhysicalCellFat frame q,
      let pool := markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks contents.snd.fst.val q fat
      let signature := colorPopulationVector pool
        (markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node same fat)
      ∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
        let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
        let i := (markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩
        (finiteCardinality ⟨markedTowerFiniteRoutedCellFixedSignatureSourcesListing fuel parent.vertices frame parent.marks
          (some none) contents.fst contents.snd.fst.val q fat d signature⟩ : Int)=
          (numericPopulationSequentialCoefficient pool.elements.length (finListing (d+1)).elements
            (towerAncestorHistogram state d ancestor) : Int) *
          standaloneSelfcoreLift ((key.1 i).1.val-bitValue (key.1 i).2)
            (markedTowerFullExitSignaturePrefix d (towerAncestorHistogram state d ancestor))
            (towerAncestorHistogram state d ancestor (Fin.last d)) := by
  dsimp only
  intro fat indexing
  exact marked_tower_finite_ancestor_ENTIRE_actual_FULL_histogram_source_multinomial_lift state d ancestor positive _ _ _ _ fat indexing


/-! Actual parent FULL tags constrain ALL recursive sibling source populations. -/

/-- The parent keeps its complete earlier tag. A source absent from the parent
return column receives the new last tag in a returned child. -/
def markedTowerParentTagExtend (depth : Nat) : Option (Fin depth) → Fin (depth+1)
  | none => Fin.last depth
  | some i => i.castSucc

theorem marked_tower_ENTIRE_parent_tag_extend_earlier (depth : Nat) (tag : Option (Fin depth)) :
    markedTowerParentTagExtend depth tag≠Fin.last depth ↔ tag≠none := by
  cases tag with
  | none => simp [markedTowerParentTagExtend]
  | some i =>
    have different : i.castSucc≠Fin.last depth := by
      intro same
      have values := congrArg Fin.val same
      change i.val=depth at values
      have bounded := i.isLt
      omega
    change i.castSucc≠Fin.last depth ↔ some i≠none
    exact ⟨fun _ => Option.some_ne_none i,fun _ => different⟩

section FixedParentTagSources
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (depth : Nat) (parentTag : C → Option (Fin depth))

abbrev MarkedTowerFiniteParentTagCellSources (q : frame.quotient) :=
  {source : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q //
    ∀ a,markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q source a ↔
      parentTag a.val≠none}

noncomputable def markedTowerFiniteParentTagCellSourcesListing (q : frame.quotient) :=
  subtypeListing (markedTowerFiniteReturnedCellSourcesListing fuel vertices frame marks ret outer children q)
    (fun source => ∀ a,markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q source a ↔
      parentTag a.val≠none)

noncomputable def markedTowerFiniteParentTagFatCompatible
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) : Prop :=
  (∀ a : SelfcoreTowerCell frame.owner q,parentTag a.val≠none →
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none) ∧
  ((∃ a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat,parentTag a.val.val≠none) ↔
    levelActualReturnShot outer.val (ret.map frame.owner) q=true)

noncomputable def markedTowerFiniteParentTagFatProfile
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (compatible : markedTowerFiniteParentTagFatCompatible fuel vertices frame marks ret outer children depth parentTag q fat) :
    MarkedTowerFiniteReturnedCellProfile fuel vertices frame marks ret outer children q fat :=
  ⟨fun a => parentTag a.val.val≠none,compatible.2⟩

theorem marked_tower_finite_ENTIRE_parent_tag_source_derives_fat_compatibility
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (source : MarkedTowerFiniteParentTagCellSources fuel vertices frame marks ret outer children depth parentTag q) :
    markedTowerFiniteParentTagFatCompatible fuel vertices frame marks ret outer children depth parentTag q fat := by
  constructor
  · intro a earlier
    obtain ⟨r,_,edge⟩ := (source.property a).mpr earlier
    exact (source.val.property.2 fat a).mp ⟨r,edge⟩
  · let split := (markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward source.val
    refine (Iff.trans ?_ split.property.1)
    constructor
    · rintro ⟨a,earlier⟩
      exact ⟨a,(source.property a.val).mpr earlier⟩
    · rintro ⟨a,inherited⟩
      exact ⟨a,(source.property a.val).mp inherited⟩

noncomputable def markedTowerFiniteParentTagFatSourcePlacementLabels
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (compatible : markedTowerFiniteParentTagFatCompatible fuel vertices frame marks ret outer children depth parentTag q fat) :
    LabelIso (MarkedTowerFiniteParentTagCellSources fuel vertices frame marks ret outer children depth parentTag q)
      (ExitLiftEdges (MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q)
        (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat)
        (fun a => ¬parentTag a.val.val≠none)) where
  forward source :=
    let split := (markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat).forward source.val
    ⟨split.val.2,split.property.2.1,fun a mandatory => split.property.2.2 a
      (fun inherited => mandatory ((source.property a.val).mp inherited))⟩
  backward placement :=
    let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
    let split : MarkedTowerFiniteReturnedFatSplit fuel vertices frame marks ret outer children q fat :=
      ⟨(fun a => parentTag a.val.val≠none,placement.val),compatible.2,placement.property⟩
    ⟨labels.backward split,by
      intro a
      constructor
      · rintro ⟨r,same,hit⟩
        obtain ⟨shot,(⟨_,earlier⟩ | ⟨different,_⟩)⟩ := hit
        · exact earlier
        · exact False.elim (different same)
      · intro earlier
        let shot := compatible.1 a earlier
        obtain ⟨r,same,edge⟩ := (decide_eq_true_eq).mp (compatible.2.mp ⟨⟨a,shot⟩,earlier⟩)
        exact ⟨⟨r,edge⟩,same,shot,Or.inl ⟨same,earlier⟩⟩⟩
  left_inverse := by
    intro source
    apply Subtype.ext
    let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
    have same : (⟨(fun a => parentTag a.val.val≠none,(labels.forward source.val).val.2),
        compatible.2,(labels.forward source.val).property.2.1,
        fun a mandatory => (labels.forward source.val).property.2.2 a
          (fun inherited => mandatory ((source.property a.val).mp inherited))⟩ :
        MarkedTowerFiniteReturnedFatSplit fuel vertices frame marks ret outer children q fat)=labels.forward source.val := by
      apply Subtype.ext
      apply Prod.ext
      · exact funext (fun a => propext (source.property a.val).symm)
      · rfl
    change labels.backward _=source.val
    rw [same,labels.left_inverse]
  right_inverse := by
    intro placement
    apply Subtype.ext
    let labels := markedTowerFiniteReturnedFatCellSplitLabels fuel vertices frame marks ret outer children q fat
    exact congrArg (fun split => split.val.2) (labels.right_inverse
      ⟨(fun a => parentTag a.val.val≠none,placement.val),compatible.2,placement.property⟩)

noncomputable def markedTowerFiniteParentTagFatScalar
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) : Int :=
  if compatible : markedTowerFiniteParentTagFatCompatible fuel vertices frame marks ret outer children depth parentTag q fat then
    markedTowerFiniteReturnedCellProfileScalar fuel vertices frame marks ret outer children q fat
      (markedTowerFiniteParentTagFatProfile fuel vertices frame marks ret outer children depth parentTag q fat compatible)
  else 0

theorem marked_tower_finite_ENTIRE_parent_tag_fat_source_scalar_count
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    (finiteCardinality ⟨markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q⟩ : Int)=
      markedTowerFiniteParentTagFatScalar fuel vertices frame marks ret outer children depth parentTag q fat := by
  by_cases compatible : markedTowerFiniteParentTagFatCompatible fuel vertices frame marks ret outer children depth parentTag q fat
  · rw [markedTowerFiniteParentTagFatScalar,dite_eq_left compatible]
    let labels := markedTowerFiniteParentTagFatSourcePlacementLabels fuel vertices frame marks ret outer children depth parentTag q fat compatible
    have counted := cardinality_bijection
      ⟨markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q⟩
      ⟨exitLiftEdgesListing (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) (fun a => ¬parentTag a.val.val≠none)⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    exact (congrArg (fun n : Nat => (n : Int)) counted).trans
      (marked_tower_finite_returned_ENTIRE_profile_scalar_lift fuel vertices frame marks ret outer children q fat
        (markedTowerFiniteParentTagFatProfile fuel vertices frame marks ret outer children depth parentTag q fat compatible))
  · rw [markedTowerFiniteParentTagFatScalar,dite_eq_right compatible]
    have absent (source : MarkedTowerFiniteParentTagCellSources fuel vertices frame marks ret outer children depth parentTag q) : False :=
      compatible (marked_tower_finite_ENTIRE_parent_tag_source_derives_fat_compatibility fuel vertices frame marks ret outer children depth parentTag q fat source)
    rw [cardinality_from_listing _ (markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q)]
    cases values : (markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q).elements with
    | nil => rfl
    | cons source rest => exact False.elim (absent source)

noncomputable def markedTowerFiniteParentTagRoutedFatSourceLabels
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    LabelIso (MarkedTowerFiniteParentTagCellSources fuel vertices frame marks ret outer children depth parentTag q)
      {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth //
        (∀ a,markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q source.val.1 a ↔
          parentTag a.val≠none) ∧
        ∀ a,source.val.2 a=markedTowerParentTagExtend depth (parentTag a.val.val)} where
  forward source := ⟨⟨(source.val,fun a => markedTowerParentTagExtend depth (parentTag a.val.val)),by
      intro a
      exact (marked_tower_ENTIRE_parent_tag_extend_earlier depth _).trans (source.property a.val).symm⟩,
    source.property,fun _ => rfl⟩
  backward source := ⟨source.val.val.1,source.property.1⟩
  left_inverse := by intro source; rfl
  right_inverse := by
    intro source
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact funext (fun a => (source.property.2 a).symm)

noncomputable def markedTowerFiniteParentTagCellScalar (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    markedTowerFiniteParentTagFatScalar fuel vertices frame marks ret outer children depth parentTag q fat
  else if ∀ a : SelfcoreTowerCell frame.owner q,levelActualReturnShot outer.val (ret.map frame.owner) q=true ↔ parentTag a.val≠none then 1 else 0

theorem marked_tower_finite_ENTIRE_parent_tag_thin_source_column
    (q : frame.quotient) (thin : ¬MarkedTowerPhysicalCellFat frame q)
    (source : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q)
    (a : SelfcoreTowerCell frame.owner q) :
    markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q source a ↔
      levelActualReturnShot outer.val (ret.map frame.owner) q=true := by
  rw [marked_tower_finite_returned_ENTIRE_singleton_cell_source_unique fuel vertices frame marks ret outer children q thin source]
  change (∃ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret outer q,ret.map frame.owner=some r.val ∧ True) ↔ _
  simp only [and_true]
  exact ⟨fun ⟨r,same⟩ => (decide_eq_true_eq).mpr ⟨r.val,same,r.property⟩,
    fun shot => by obtain ⟨r,same,edge⟩ := (decide_eq_true_eq).mp shot; exact ⟨⟨r,edge⟩,same⟩⟩

theorem marked_tower_finite_ENTIRE_parent_tag_ALL_cell_scalar_count (q : frame.quotient) :
    (finiteCardinality ⟨markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q⟩ : Int)=
      markedTowerFiniteParentTagCellScalar fuel vertices frame marks ret outer children depth parentTag q := by
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · rw [markedTowerFiniteParentTagCellScalar,dite_eq_left fat]
    exact marked_tower_finite_ENTIRE_parent_tag_fat_source_scalar_count fuel vertices frame marks ret outer children depth parentTag q fat
  · rw [markedTowerFiniteParentTagCellScalar,dite_eq_right fat]
    by_cases compatible : ∀ a : SelfcoreTowerCell frame.owner q,levelActualReturnShot outer.val (ret.map frame.owner) q=true ↔ parentTag a.val≠none
    · rw [ite_eq_left compatible]
      let source := markedTowerFiniteReturnedSingletonCellSources fuel vertices frame marks ret outer children q fat
      have accepted : ∀ a,markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q source a ↔
          parentTag a.val≠none := fun a =>
        (marked_tower_finite_ENTIRE_parent_tag_thin_source_column fuel vertices frame marks ret outer children q fat source a).trans (compatible a)
      have counted := cardinality_bijection
        ⟨markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q⟩ ⟨unitListing⟩
        (fun _ => ()) (fun _ => ⟨source,accepted⟩)
        (fun s => Subtype.ext (marked_tower_finite_returned_ENTIRE_singleton_cell_source_unique fuel vertices frame marks ret outer children q fat s.val).symm)
        (fun _ => rfl)
      exact (congrArg (fun n : Nat => (n : Int)) counted).trans (by rw [cardinality_from_listing _ unitListing]; rfl)
    · rw [ite_eq_right compatible]
      have absent (source : MarkedTowerFiniteParentTagCellSources fuel vertices frame marks ret outer children depth parentTag q) : False := by
        apply compatible
        intro a
        exact (marked_tower_finite_ENTIRE_parent_tag_thin_source_column fuel vertices frame marks ret outer children q fat source.val a).symm.trans
          (source.property a)
      rw [cardinality_from_listing _ (markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q)]
      cases values : (markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q).elements with
      | nil => rfl
      | cons source rest => exact False.elim (absent source)

noncomputable def markedTowerFiniteParentTagCoveredCellsListing :=
  generalPiListing frame.vertices (markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag)

theorem marked_tower_finite_ENTIRE_parent_tag_ALL_cell_scalar_product :
    (finiteCardinality ⟨markedTowerFiniteParentTagCoveredCellsListing fuel vertices frame marks ret outer children depth parentTag⟩ : Int)=
      (frame.vertices.elements.map (markedTowerFiniteParentTagCellScalar fuel vertices frame marks ret outer children depth parentTag)).prod := by
  rw [cardinality_pi_general frame.vertices
    (fun q => ⟨markedTowerFiniteParentTagCellSourcesListing fuel vertices frame marks ret outer children depth parentTag q⟩),←product_map_nat_cast]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_ENTIRE_parent_tag_ALL_cell_scalar_count fuel vertices frame marks ret outer children depth parentTag q

end FixedParentTagSources

section FixedParentTagWholeFiber
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (header : C) (root : frame.entry frame.root=header)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
variable (depth : Nat) (parentTag : C → Option (Fin depth))

abbrev MarkedTowerFiniteParentTagFULLKeyLiftContents :=
  Sigma (fun outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key} =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      ∀ q,MarkedTowerFiniteParentTagCellSources fuel vertices frame marks ret outer.val children.val depth parentTag q))

noncomputable def markedTowerFiniteParentTagFULLKeyLiftContentsListing :
    FiniteListing (MarkedTowerFiniteParentTagFULLKeyLiftContents fuel vertices frame marks ret indexing key depth parentTag) :=
  sigmaListing (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key) (fun outer =>
    sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks) (fun children =>
      markedTowerFiniteParentTagCoveredCellsListing fuel vertices frame marks ret outer.val children.val depth parentTag))

noncomputable def markedTowerFiniteParentTagFULLKeyScalarSum : Int :=
  ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.map (fun outer =>
    ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
      (frame.vertices.elements.map (markedTowerFiniteParentTagCellScalar fuel vertices frame marks ret outer.val children.val depth parentTag)).prod)).sum)).sum

noncomputable def markedTowerFiniteParentTagFULLKeyFlattenLabels :
    LabelIso
      {contents : MarkedTowerFiniteReturnedFULLKeyLiftContents fuel vertices frame marks ret indexing key //
        ∀ q a,markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret
          contents.fst.val contents.snd.fst.val q (contents.snd.snd q) a ↔ parentTag a.val≠none}
      (MarkedTowerFiniteParentTagFULLKeyLiftContents fuel vertices frame marks ret indexing key depth parentTag) where
  forward contents := ⟨contents.val.fst,contents.val.snd.fst,fun q => ⟨contents.val.snd.snd q,contents.property q⟩⟩
  backward contents := ⟨⟨contents.fst,contents.snd.fst,fun q => (contents.snd.snd q).val⟩,
    fun q => (contents.snd.snd q).property⟩
  left_inverse := by rintro ⟨⟨outer,children,cells⟩,agree⟩; rfl
  right_inverse := by rintro ⟨outer,children,cells⟩; rfl

noncomputable def markedTowerFiniteParentTagNativePattern
    (fresh : C)
    (node : {node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} //
      levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key}) : Prop :=
  ∀ a,markedTowerPhysicalTreeRelation
    (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val.val)) a fresh ↔
    parentTag a≠none

noncomputable def markedTowerFiniteParentTagNativeFULLKeyListing (fresh : C) :=
  subtypeListing (markedTowerFiniteNativeRecursiveFULLKeyFiberListing fuel vertices frame header marks ret indexing key)
    (markedTowerFiniteParentTagNativePattern fuel vertices frame marks ret header indexing key depth parentTag fresh)

include root in
noncomputable def markedTowerFiniteParentTagNativeSourceLabels (fresh : C) (returned : ret=some fresh) :
    LabelIso
      {node : {node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} //
        levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key} //
        markedTowerFiniteParentTagNativePattern fuel vertices frame marks ret header indexing key depth parentTag fresh node}
      (MarkedTowerFiniteParentTagFULLKeyLiftContents fuel vertices frame marks ret indexing key depth parentTag) := by
  let labels := markedTowerFiniteReturnedFULLKeyLiftContentsLabels fuel vertices frame marks ret header root indexing key
  let first := restrictedLabelIso labels
    (markedTowerFiniteParentTagNativePattern fuel vertices frame marks ret header indexing key depth parentTag fresh)
    (fun contents => ∀ q a,markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret
      contents.fst.val contents.snd.fst.val q (contents.snd.snd q) a ↔ parentTag a.val≠none) (by
      intro node
      have graph := marked_tower_finite_returned_ENTIRE_physical_inherited_profile_actual_graph
        fuel vertices frame marks ret header root node.val fresh returned
      constructor
      · intro pattern q a
        exact (graph q a).trans (pattern a.val)
      · intro pattern a
        exact (graph (frame.owner a) ⟨a,rfl⟩).symm.trans (pattern (frame.owner a) ⟨a,rfl⟩))
  exact first.trans (markedTowerFiniteParentTagFULLKeyFlattenLabels fuel vertices frame marks ret indexing key depth parentTag)

include root in
theorem marked_tower_finite_ENTIRE_parent_tag_native_source_ALL_inverse
    (fresh : C) (returned : ret=some fresh) :
    let labels := markedTowerFiniteParentTagNativeSourceLabels fuel vertices frame marks ret header root indexing key depth parentTag fresh returned
    (∀ node,labels.backward (labels.forward node)=node) ∧
    (∀ sources,labels.forward (labels.backward sources)=sources) :=
  ⟨LabelIso.left_inverse _,LabelIso.right_inverse _⟩

theorem marked_tower_finite_ENTIRE_parent_tag_FULL_key_source_scalar_census :
    (finiteCardinality ⟨markedTowerFiniteParentTagFULLKeyLiftContentsListing fuel vertices frame marks ret indexing key depth parentTag⟩ : Int)=
      markedTowerFiniteParentTagFULLKeyScalarSum fuel vertices frame marks ret indexing key depth parentTag := by
  let target := markedTowerFiniteParentTagFULLKeyLiftContentsListing fuel vertices frame marks ret indexing key depth parentTag
  let outers := markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key
  let children := markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks
  have outerCount := cardinality_sigma outers
    (fun outer => ⟨sigmaListing children (fun child => markedTowerFiniteParentTagCoveredCellsListing fuel vertices frame marks ret outer.val child.val depth parentTag)⟩)
    ⟨target⟩
  change (finiteCardinality ⟨target⟩ : Int)=_
  refine (congrArg (fun n : Nat => (n : Int)) outerCount).trans ?_
  rw [←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  have childCount := cardinality_sigma children
    (fun child => ⟨markedTowerFiniteParentTagCoveredCellsListing fuel vertices frame marks ret outer.val child.val depth parentTag⟩)
    ⟨sigmaListing children (fun child => markedTowerFiniteParentTagCoveredCellsListing fuel vertices frame marks ret outer.val child.val depth parentTag)⟩
  refine (congrArg (fun n : Nat => (n : Int)) childCount).trans ?_
  rw [←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact marked_tower_finite_ENTIRE_parent_tag_ALL_cell_scalar_product fuel vertices frame marks ret outer.val child.val depth parentTag

include root in
theorem marked_tower_finite_ENTIRE_parent_tag_actual_native_FULL_key_scalar_census
    (fresh : C) (returned : ret=some fresh) :
    (finiteCardinality ⟨markedTowerFiniteParentTagNativeFULLKeyListing fuel vertices frame marks ret header indexing key depth parentTag fresh⟩ : Int)=
      markedTowerFiniteParentTagFULLKeyScalarSum fuel vertices frame marks ret indexing key depth parentTag := by
  let labels := markedTowerFiniteParentTagNativeSourceLabels fuel vertices frame marks ret header root indexing key depth parentTag fresh returned
  have counted := cardinality_bijection
    ⟨markedTowerFiniteParentTagNativeFULLKeyListing fuel vertices frame marks ret header indexing key depth parentTag fresh⟩
    ⟨markedTowerFiniteParentTagFULLKeyLiftContentsListing fuel vertices frame marks ret indexing key depth parentTag⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (congrArg (fun n : Nat => (n : Int)) counted).trans
    (marked_tower_finite_ENTIRE_parent_tag_FULL_key_source_scalar_census fuel vertices frame marks ret indexing key depth parentTag)

end FixedParentTagWholeFiber

/-- Restrict the actual full minimum to the exterior of the current parent. -/
noncomputable def markedTowerParentTagPrefix (depth : Nat) : Option (Fin (depth+1)) → Option (Fin depth)
  | none => none
  | some i => if earlier : i.val<depth then some ⟨i.val,earlier⟩ else none

theorem marked_tower_ENTIRE_parent_tag_prefix_nonempty (depth : Nat) (minimum : Option (Fin (depth+1))) :
    markedTowerParentTagPrefix depth minimum≠none ↔ ∃ i,minimum=some i ∧ i.val<depth := by
  cases minimum with
  | none => simp [markedTowerParentTagPrefix]
  | some i =>
    by_cases earlier : i.val<depth
    · simp [markedTowerParentTagPrefix,earlier]
    · simp [markedTowerParentTagPrefix,earlier]

theorem marked_tower_ENTIRE_parent_tag_prefix_extend (depth : Nat) (i : Fin (depth+1)) :
    markedTowerParentTagExtend depth (markedTowerParentTagPrefix depth (some i))=i := by
  by_cases earlier : i.val<depth
  · simp only [markedTowerParentTagPrefix,dite_eq_left earlier,markedTowerParentTagExtend]
    exact Fin.ext rfl
  · simp only [markedTowerParentTagPrefix,dite_eq_right earlier,markedTowerParentTagExtend]
    apply Fin.ext
    change depth=i.val
    have bounded := i.isLt
    omega

noncomputable def markedTowerOriginalAncestorParentFullExitTag
    (state : MarkedStrongState.{u}) (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier → Option (Fin d)
  | none => none
  | some a => markedTowerParentTagPrefix d (towerPhysicalMinimumExit state ancestor a.val)

theorem marked_tower_original_ancestor_ENTIRE_parent_FULL_tag_actual_return_column
    (state : MarkedStrongState.{u}) (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
    (a : (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier) :
    markedTowerOriginalAncestorParentFullExitTag state d ancestor positive a≠none ↔
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation a none := by
  cases a with
  | none => change (none : Option (Fin d))≠none ↔ False; simp
  | some a =>
    change markedTowerParentTagPrefix d (towerPhysicalMinimumExit state ancestor a.val)≠none ↔
      ∃ b,¬ancestor.region d b ∧ state.relation a.val b
    exact (marked_tower_ENTIRE_parent_tag_prefix_nonempty d _).trans
      (tower_physical_minimum_prefix state ancestor a.val d (by omega))

section OriginalParentTagRouting
variable (state : MarkedStrongState.{u}) (d : Nat)
variable (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
variable (fuel : Nat)
variable (frame : MarkedTowerPhysicalLevelFrame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).carrier)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node})
variable (graph : markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none) node.val))=(MarkedTowerOriginalAncestorNumericParent state d ancestor positive).relation)

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_ALL_sibling_parent_tag_source_routing :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    ∀ q a,markedTowerFiniteReturnedInheritedPhysicalProfile fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val q (contents.snd.snd q) a ↔
      markedTowerOriginalAncestorParentFullExitTag state d ancestor positive a.val≠none := by
  dsimp only
  intro q a
  have actual := marked_tower_finite_returned_ENTIRE_physical_inherited_profile_actual_graph fuel
    (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
    (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks (some none)
    (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).header node.property.1 node none rfl q a
  have same := Iff.of_eq (congrArg (fun relation => relation a.val none) graph)
  exact actual.trans (same.trans
    (marked_tower_original_ancestor_ENTIRE_parent_FULL_tag_actual_return_column state d ancestor positive a.val).symm)

include graph in
theorem marked_tower_finite_ancestor_ENTIRE_actual_chosen_child_tag_parent_routing
    (fat : MarkedTowerPhysicalCellFat frame (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame))
    (a : MarkedTowerFiniteReturnedShooters fuel (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).vertices frame
      (MarkedTowerOriginalAncestorNumericParent state d ancestor positive).marks node.val.snd.2
      (markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame) fat) :
    markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat a=
      markedTowerParentTagExtend d (markedTowerOriginalAncestorParentFullExitTag state d ancestor positive a.val.val) := by
  let labels := markedTowerFiniteAncestorNodeCellLabels state d ancestor positive fuel frame node graph
  have coordinate := congrArg Subtype.val (labels.right_inverse a.val)
  have found := marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_spec state d ancestor positive fuel frame node graph fat a
  change towerPhysicalMinimumExit state ancestor (labels.backward a.val).val=some _ at found
  have tagCoordinate : markedTowerOriginalAncestorParentFullExitTag state d ancestor positive a.val.val=
      markedTowerParentTagPrefix d (towerPhysicalMinimumExit state ancestor (labels.backward a.val).val) := by
    rw [←coordinate]
    rfl
  rw [tagCoordinate,found]
  exact (marked_tower_ENTIRE_parent_tag_prefix_extend d _).symm

end OriginalParentTagRouting

/- The original ancestor supplies the parent pattern itself. No native grammar,
   signature assignment or graph-identity premise is part of this interface. -/
theorem marked_tower_original_ancestor_ENTIRE_parent_tag_original_domain_native_source_census
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let parentTag := markedTowerOriginalAncestorParentFullExitTag state d ancestor positive
    ∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
      let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
      let labels := markedTowerFiniteParentTagNativeSourceLabels fuel parent.vertices frame parent.marks (some none)
        parent.header node.property.1 indexing key d parentTag none rfl
      (∃ original,original.val.val=node ∧ labels.backward (labels.forward original)=original) ∧
      (∀ sources,labels.forward (labels.backward sources)=sources) ∧
      (finiteCardinality ⟨markedTowerFiniteParentTagNativeFULLKeyListing fuel parent.vertices frame parent.marks (some none)
        parent.header indexing key d parentTag none⟩ : Int)=
        markedTowerFiniteParentTagFULLKeyScalarSum fuel parent.vertices frame parent.marks (some none) indexing key d parentTag := by
  dsimp only
  intro indexing
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
  let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
  let node := recovered.snd
  let fuel := 2*parent.vertices.elements.length
  let parentTag := markedTowerOriginalAncestorParentFullExitTag state d ancestor positive
  let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
  let labels := markedTowerFiniteParentTagNativeSourceLabels fuel parent.vertices frame parent.marks (some none)
    parent.header node.property.1 indexing key d parentTag none rfl
  have same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
  have pattern : markedTowerFiniteParentTagNativePattern fuel parent.vertices frame parent.marks (some none)
      parent.header indexing key d parentTag none ⟨node,rfl⟩ := by
    intro a
    have actual := Iff.of_eq (congrArg (fun relation => relation a none) same)
    exact actual.trans (marked_tower_original_ancestor_ENTIRE_parent_FULL_tag_actual_return_column state d ancestor positive a).symm
  exact ⟨⟨⟨⟨node,rfl⟩,pattern⟩,rfl,labels.left_inverse _⟩,labels.right_inverse,
    marked_tower_finite_ENTIRE_parent_tag_actual_native_FULL_key_scalar_census fuel parent.vertices frame parent.marks (some none)
      parent.header node.property.1 indexing key d parentTag none rfl⟩


theorem marked_tower_original_ancestor_ENTIRE_parent_tag_ALL_sibling_and_chosen_FULL_tag_routing
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let parentTag := markedTowerOriginalAncestorParentFullExitTag state d ancestor positive
    (∀ q a,markedTowerFiniteReturnedInheritedPhysicalProfile fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val q (contents.snd.snd q) a ↔ parentTag a.val≠none) ∧
    (∀ fat a,markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node same fat a=
      markedTowerParentTagExtend d (parentTag a.val.val)) := by
  dsimp only
  have same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
  exact ⟨marked_tower_finite_ancestor_ENTIRE_ALL_sibling_parent_tag_source_routing state d ancestor positive _ _ _ same,
    marked_tower_finite_ancestor_ENTIRE_actual_chosen_child_tag_parent_routing state d ancestor positive _ _ _ _⟩


section ParentTagFULLKeyArithmetic
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
variable (depth : Nat) (parentTag : C → Option (Fin depth))

noncomputable def markedTowerFiniteParentTagFULLKeyFatCompatible
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) : Prop :=
  (∀ a : SelfcoreTowerCell frame.owner q,parentTag a.val≠none →
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none) ∧
  ((∃ a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat,parentTag a.val.val≠none) ↔
    (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2=true)

noncomputable def markedTowerFiniteParentTagFULLKeyChildCellScalar
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    if markedTowerFiniteParentTagFULLKeyFatCompatible fuel vertices frame marks indexing key depth parentTag children q fat then
      standaloneSelfcoreLift
        ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).1.val -
          bitValue ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2))
        (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
          (fun a => parentTag a.val.val≠none)).elements.length
        (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
          (fun a => ¬parentTag a.val.val≠none)).elements.length
    else 0
  else 1

noncomputable def markedTowerFiniteParentTagThinOuterCompatible
    (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner)) : Prop :=
  ∀ q,¬MarkedTowerPhysicalCellFat frame q →
    ∀ a : SelfcoreTowerCell frame.owner q,levelActualReturnShot outer.val (ret.map frame.owner) q=true ↔ parentTag a.val≠none

noncomputable def markedTowerFiniteParentTagThinOuterFULLKeyListing :=
  subtypeListing (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key)
    (fun outer => markedTowerFiniteParentTagThinOuterCompatible frame marks ret depth parentTag outer.val)

noncomputable def markedTowerFiniteParentTagThinOuterFULLKeyCoefficient : Nat :=
  finiteCardinality ⟨markedTowerFiniteParentTagThinOuterFULLKeyListing frame marks ret indexing key depth parentTag⟩

noncomputable def markedTowerFiniteParentTagFULLKeyChildScalarSum : Int :=
  ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
    (frame.vertices.elements.map (markedTowerFiniteParentTagFULLKeyChildCellScalar fuel vertices frame marks indexing key depth parentTag children.val)).prod)).sum

theorem marked_tower_finite_ENTIRE_parent_tag_FULL_key_fat_scalar_independence
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    markedTowerFiniteParentTagFatScalar fuel vertices frame marks ret outer.val children depth parentTag q fat=
      markedTowerFiniteParentTagFULLKeyChildCellScalar fuel vertices frame marks indexing key depth parentTag children q := by
  have shot := marked_tower_finite_returned_ENTIRE_FULL_key_cell_shot frame marks ret indexing key outer q fat
  have degree := marked_tower_finite_returned_ENTIRE_FULL_key_cell_degree frame marks ret indexing key outer q fat
  have guard : markedTowerFiniteParentTagFatCompatible fuel vertices frame marks ret outer.val children depth parentTag q fat=
      markedTowerFiniteParentTagFULLKeyFatCompatible fuel vertices frame marks indexing key depth parentTag children q fat := by
    unfold markedTowerFiniteParentTagFatCompatible markedTowerFiniteParentTagFULLKeyFatCompatible
    rw [shot]
  unfold markedTowerFiniteParentTagFatScalar markedTowerFiniteParentTagFULLKeyChildCellScalar
  rw [dite_eq_left fat]
  by_cases compatible : markedTowerFiniteParentTagFatCompatible fuel vertices frame marks ret outer.val children depth parentTag q fat
  · rw [dite_eq_left compatible,ite_eq_left (guard ▸ compatible)]
    change standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val.val (ret.map frame.owner) q) _ _=_
    exact congrArg (fun n => standaloneSelfcoreLift n
      (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
        (fun a => parentTag a.val.val≠none)).elements.length
      (subtypeListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat)
        (fun a => ¬parentTag a.val.val≠none)).elements.length) degree
  · rw [dite_eq_right compatible,ite_eq_right (fun accepted => compatible (guard.symm ▸ accepted))]

theorem marked_tower_finite_ENTIRE_parent_tag_FULL_key_ALL_cell_guarded_product
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) :
    (frame.vertices.elements.map (markedTowerFiniteParentTagCellScalar fuel vertices frame marks ret outer.val children depth parentTag)).prod=
      if markedTowerFiniteParentTagThinOuterCompatible frame marks ret depth parentTag outer.val then
        (frame.vertices.elements.map (markedTowerFiniteParentTagFULLKeyChildCellScalar fuel vertices frame marks indexing key depth parentTag children)).prod
      else 0 := by
  by_cases thinCompatible : markedTowerFiniteParentTagThinOuterCompatible frame marks ret depth parentTag outer.val
  · rw [ite_eq_left thinCompatible]
    apply congrArg List.prod
    apply List.map_congr_left
    intro q _
    by_cases fat : MarkedTowerPhysicalCellFat frame q
    · rw [markedTowerFiniteParentTagCellScalar,dite_eq_left fat]
      exact marked_tower_finite_ENTIRE_parent_tag_FULL_key_fat_scalar_independence fuel vertices frame marks ret indexing key depth parentTag outer children q fat
    · rw [markedTowerFiniteParentTagCellScalar,dite_eq_right fat,ite_eq_left (thinCompatible q fat)]
      rw [markedTowerFiniteParentTagFULLKeyChildCellScalar,dite_eq_right fat]
  · rw [ite_eq_right thinCompatible]
    have failed : ∃ q,¬MarkedTowerPhysicalCellFat frame q ∧
        ¬(∀ a : SelfcoreTowerCell frame.owner q,levelActualReturnShot outer.val.val (ret.map frame.owner) q=true ↔ parentTag a.val≠none) := by
      apply Classical.byContradiction
      intro absent
      apply thinCompatible
      intro q thin
      apply Classical.byContradiction
      intro mismatch
      exact absent ⟨q,thin,mismatch⟩
    obtain ⟨q,thin,mismatch⟩ := failed
    apply list_product_zero_member_integer
    refine List.mem_map.mpr ⟨q,frame.vertices.complete q,?_⟩
    rw [markedTowerFiniteParentTagCellScalar,dite_eq_right thin,ite_eq_right mismatch]

theorem marked_tower_finite_ENTIRE_parent_tag_FULL_key_thin_native_coefficient_factorization :
    markedTowerFiniteParentTagFULLKeyScalarSum fuel vertices frame marks ret indexing key depth parentTag=
      (markedTowerFiniteParentTagThinOuterFULLKeyCoefficient frame marks ret indexing key depth parentTag : Int)*
        markedTowerFiniteParentTagFULLKeyChildScalarSum fuel vertices frame marks indexing key depth parentTag := by
  let outers := markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key
  let childSum := markedTowerFiniteParentTagFULLKeyChildScalarSum fuel vertices frame marks indexing key depth parentTag
  let guard := fun outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
    levelActualNamedChildInputKey frame.vertices indexing outer=key} =>
      markedTowerFiniteParentTagThinOuterCompatible frame marks ret depth parentTag outer.val
  have cells (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key}) :
      ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
        (frame.vertices.elements.map (markedTowerFiniteParentTagCellScalar fuel vertices frame marks ret outer.val children.val depth parentTag)).prod)).sum=
      if guard outer then childSum else 0 := by
    by_cases allowed : guard outer
    · rw [ite_eq_left allowed]
      apply congrArg List.sum
      apply List.map_congr_left
      intro children _
      exact (marked_tower_finite_ENTIRE_parent_tag_FULL_key_ALL_cell_guarded_product fuel vertices frame marks ret indexing key depth parentTag outer children.val).trans
        (ite_eq_left allowed)
    · rw [ite_eq_right allowed]
      have zero : ∀ items : List {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
          MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children},
          (items.map (fun children =>
            (frame.vertices.elements.map (markedTowerFiniteParentTagCellScalar fuel vertices frame marks ret outer.val children.val depth parentTag)).prod)).sum=0 := by
        intro items
        induction items with
        | nil => rfl
        | cons child rest ih =>
          rw [List.map_cons,List.sum_cons,
            marked_tower_finite_ENTIRE_parent_tag_FULL_key_ALL_cell_guarded_product fuel vertices frame marks ret indexing key depth parentTag outer child.val,
            ite_eq_right allowed,ih,Int.zero_add]
      exact zero _
  have regroup : markedTowerFiniteParentTagFULLKeyScalarSum fuel vertices frame marks ret indexing key depth parentTag=
      (outers.elements.map (fun outer => if guard outer then childSum else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro outer _
    exact cells outer
  rw [regroup]
  have selected := weighted_subtype_sum_integer outers guard (fun _ => childSum)
  refine selected.symm.trans ?_
  have constant : ∀ (items : List {outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
        levelActualNamedChildInputKey frame.vertices indexing outer=key} // guard outer}),
      (items.map (fun _ => childSum)).sum=(items.length : Int)*childSum := by
    intro items
    induction items with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
      exact Int.add_comm _ _
  refine (constant _).trans ?_
  exact congrArg (fun n : Nat => (n : Int)*childSum)
    (cardinality_from_listing ⟨markedTowerFiniteParentTagThinOuterFULLKeyListing frame marks ret indexing key depth parentTag⟩
      (markedTowerFiniteParentTagThinOuterFULLKeyListing frame marks ret indexing key depth parentTag)).symm

end ParentTagFULLKeyArithmetic

/-- Complete constrained physical graph fiber, including every singleton return
column, evaluated by the literal FULL-key child lifts and the restricted native
outer population. This does not identify the production W recurrence. -/
theorem marked_tower_finite_ENTIRE_parent_tag_native_source_factored_FULL_key_census
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
    (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
    (header : C) (root : frame.entry frame.root=header)
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (depth : Nat) (parentTag : C → Option (Fin depth)) (fresh : C) (returned : ret=some fresh) :
    (finiteCardinality ⟨markedTowerFiniteParentTagNativeFULLKeyListing fuel vertices frame marks ret header indexing key depth parentTag fresh⟩ : Int)=
      (markedTowerFiniteParentTagThinOuterFULLKeyCoefficient frame marks ret indexing key depth parentTag : Int)*
        markedTowerFiniteParentTagFULLKeyChildScalarSum fuel vertices frame marks indexing key depth parentTag :=
  (marked_tower_finite_ENTIRE_parent_tag_actual_native_FULL_key_scalar_census fuel vertices frame marks ret header root indexing key depth parentTag fresh returned).trans
    (marked_tower_finite_ENTIRE_parent_tag_FULL_key_thin_native_coefficient_factorization fuel vertices frame marks ret indexing key depth parentTag)


theorem marked_tower_original_ancestor_ENTIRE_actual_ALL_parent_tag_native_guards
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let parentTag := markedTowerOriginalAncestorParentFullExitTag state d ancestor positive
    markedTowerFiniteParentTagThinOuterCompatible frame parent.marks (some none) d parentTag contents.fst ∧
    ∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
      let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
      ∀ q fat,markedTowerFiniteParentTagFULLKeyFatCompatible fuel parent.vertices frame parent.marks indexing key d parentTag contents.snd.fst.val q fat := by
  dsimp only
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
  let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
  let node := recovered.snd
  let fuel := 2*parent.vertices.elements.length
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  let parentTag := markedTowerOriginalAncestorParentFullExitTag state d ancestor positive
  have same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
  have source := marked_tower_finite_ancestor_ENTIRE_ALL_sibling_parent_tag_source_routing state d ancestor positive fuel frame node same
  constructor
  · intro q thin a
    exact (marked_tower_finite_ENTIRE_parent_tag_thin_source_column fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val q thin (contents.snd.snd q) a).symm.trans (source q a)
  · intro indexing q fat
    let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
    have compatible := marked_tower_finite_ENTIRE_parent_tag_source_derives_fat_compatibility fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val d parentTag q fat ⟨contents.snd.snd q,source q⟩
    have shot := marked_tower_finite_returned_ENTIRE_FULL_key_cell_shot frame parent.marks (some none) indexing key
      ⟨contents.fst,rfl⟩ q fat
    exact ⟨compatible.1,compatible.2.trans (Iff.of_eq (congrArg (fun flag => flag=true) shot))⟩



/-! Whole physical parent tags split into independent hard tags and ALL routed
child sources. The actual FULL-key graph stock has both source inverses and its
exact hard-histogram/native-coefficient census. Global histogram aggregation and
the production W recurrence remain separate obligations. -/

theorem marked_tower_ENTIRE_parent_tag_prefix_extend_option (depth : Nat) (tag : Option (Fin depth)) :
    markedTowerParentTagPrefix depth (some (markedTowerParentTagExtend depth tag))=tag := by
  cases tag with
  | none => simp [markedTowerParentTagPrefix,markedTowerParentTagExtend]
  | some i => simp [markedTowerParentTagPrefix,markedTowerParentTagExtend,i.isLt]

noncomputable def markedTowerPresentParentTag (depth : Nat) (tag : Option (Fin depth))
    (present : tag≠none) : Fin depth :=
  match tag with
  | some i => i
  | none => False.elim (present rfl)

theorem marked_tower_ENTIRE_present_parent_tag (depth : Nat) (tag : Option (Fin depth))
    (present : tag≠none) : some (markedTowerPresentParentTag depth tag present)=tag := by
  cases tag with
  | none => exact False.elim (present rfl)
  | some i => rfl

section HardAndChildParentTags
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)

abbrev MarkedTowerFiniteHardShooters :=
  {q : frame.quotient // ¬MarkedTowerPhysicalCellFat frame q ∧ levelActualReturnShot outer.val (ret.map frame.owner) q=true}

noncomputable def markedTowerFiniteHardShootersListing : FiniteListing (MarkedTowerFiniteHardShooters frame marks ret outer) :=
  subtypeListing frame.vertices _

abbrev MarkedTowerFiniteHardParentTags := MarkedTowerFiniteHardShooters frame marks ret outer → Fin depth

noncomputable def markedTowerFiniteRoutedFatCellLabels (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    LabelIso (MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)
      (MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth) := by
  have same : MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q=
      MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth := by
    unfold MarkedTowerFiniteRoutedSourceCell
    exact dite_eq_left fat
  exact {
    forward := Eq.mp same
    backward := Eq.mpr same
    left_inverse := by
      intro a
      simp
    right_inverse := by
      intro a
      simp }

noncomputable def markedTowerFiniteRoutedThinCellLabels (q : frame.quotient) (thin : ¬MarkedTowerPhysicalCellFat frame q) :
    LabelIso (MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)
      (MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q) := by
  have same : MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q=
      MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q := by
    unfold MarkedTowerFiniteRoutedSourceCell
    exact dite_eq_right thin
  exact {
    forward := Eq.mp same
    backward := Eq.mpr same
    left_inverse := by
      intro a
      simp
    right_inverse := by
      intro a
      simp }

noncomputable def markedTowerFiniteRoutedCellErase (q : frame.quotient)
    (data : MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    ((markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q fat).forward data).val.1
  else (markedTowerFiniteRoutedThinCellLabels fuel vertices frame marks ret outer children depth q fat).forward data

noncomputable def markedTowerFiniteRoutedCellTag (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (data : MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1) :=
  ((markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q fat).forward data).val.2

noncomputable def markedTowerFiniteRoutedCellsErase
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :=
  fun q => markedTowerFiniteRoutedCellErase fuel vertices frame marks ret outer children depth q (cells q)

noncomputable def markedTowerFiniteHardAndChildParentTag
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) (a : C) :
    Option (Fin depth) :=
  if fat : MarkedTowerPhysicalCellFat frame (frame.owner a) then
    if shot : markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children (frame.owner a) fat) (some ⟨a,rfl⟩) none then
      markedTowerParentTagPrefix depth (some
        (markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth (frame.owner a) fat
          (cells (frame.owner a)) ⟨⟨a,rfl⟩,shot⟩))
    else none
  else if shot : levelActualReturnShot outer.val (ret.map frame.owner) (frame.owner a)=true then
    some (hard ⟨frame.owner a,fat,shot⟩)
  else none

theorem marked_tower_finite_ENTIRE_routed_cell_tag_profile
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (data : MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)
    (a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) :
    markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q fat data a≠Fin.last depth ↔
      markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q
        (markedTowerFiniteRoutedCellErase fuel vertices frame marks ret outer children depth q data) a.val := by
  simpa only [markedTowerFiniteRoutedCellTag,markedTowerFiniteRoutedCellErase,dite_eq_left fat,
    markedTowerFiniteReturnedFatCellSplitLabels,markedTowerFiniteReturnedInheritedPhysicalProfile] using
    ((markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q fat).forward data).property a

theorem marked_tower_finite_ENTIRE_hard_child_parent_tag_fat_coordinate
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) :
    markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val.val=
      markedTowerParentTagPrefix depth (some
        (markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q fat (cells q) a)) := by
  rcases a with ⟨⟨v,owned⟩,shot⟩
  cases owned
  simp only [markedTowerFiniteHardAndChildParentTag,dite_eq_left fat,dite_eq_left shot]

theorem marked_tower_finite_ENTIRE_hard_child_parent_tag_thin_coordinate
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)
    (q : MarkedTowerFiniteHardShooters frame marks ret outer)
    (a : SelfcoreTowerCell frame.owner q.val) :
    markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val=some (hard q) := by
  unfold markedTowerFiniteHardAndChildParentTag
  simp only [a.property,dite_eq_right q.property.1,dite_eq_left q.property.2]

theorem marked_tower_finite_ENTIRE_hard_child_parent_tag_ALL_source_pattern
    (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    ∀ q (a : SelfcoreTowerCell frame.owner q),
      markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q
        (markedTowerFiniteRoutedCellsErase fuel vertices frame marks ret outer children depth cells q) a ↔
      markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val≠none := by
  intro q ⟨v,owned⟩
  cases owned
  let a : SelfcoreTowerCell frame.owner (frame.owner v) := ⟨v,rfl⟩
  by_cases fat : MarkedTowerPhysicalCellFat frame (frame.owner v)
  · by_cases shot : markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children (frame.owner v) fat) (some a) none
    · rw [marked_tower_finite_ENTIRE_hard_child_parent_tag_fat_coordinate fuel vertices frame marks ret outer children depth hard cells (frame.owner v) fat ⟨a,shot⟩]
      have prefixCount := marked_tower_ENTIRE_parent_tag_extend_earlier depth
        (markedTowerParentTagPrefix depth (some (markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth (frame.owner v) fat (cells (frame.owner v)) ⟨a,shot⟩)))
      rw [marked_tower_ENTIRE_parent_tag_prefix_extend] at prefixCount
      exact (marked_tower_finite_ENTIRE_routed_cell_tag_profile fuel vertices frame marks ret outer children depth (frame.owner v) fat (cells (frame.owner v)) ⟨a,shot⟩).symm.trans prefixCount
    · have absent : ¬markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children (frame.owner v)
          (markedTowerFiniteRoutedCellsErase fuel vertices frame marks ret outer children depth cells (frame.owner v)) a := by
        rintro ⟨r,_,hit⟩
        exact shot (((markedTowerFiniteRoutedCellsErase fuel vertices frame marks ret outer children depth cells (frame.owner v)).property.2 fat a).mp ⟨r,hit⟩)
      simp only [markedTowerFiniteHardAndChildParentTag,dite_eq_left fat]
      split
      · rename_i hit
        exact False.elim (shot hit)
      · simpa only [ne_eq,not_true_eq_false] using iff_false_intro absent
  · rw [marked_tower_finite_ENTIRE_parent_tag_thin_source_column fuel vertices frame marks ret outer children (frame.owner v) fat]
    by_cases shot : levelActualReturnShot outer.val (ret.map frame.owner) (frame.owner v)=true
    · rw [marked_tower_finite_ENTIRE_hard_child_parent_tag_thin_coordinate fuel vertices frame marks ret outer children depth hard cells ⟨frame.owner v,fat,shot⟩ a]
      simp [shot]
    · simp [markedTowerFiniteHardAndChildParentTag,fat,shot]

abbrev MarkedTowerFiniteWholeSourceParentTags :=
  Sigma (fun sources : ∀ q,MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret outer children q =>
    {tag : C → Option (Fin depth) // ∀ q (a : SelfcoreTowerCell frame.owner q),
      markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q (sources q) a ↔ tag a.val≠none})

noncomputable def markedTowerFiniteWholeSourceHardTags
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth) :
    MarkedTowerFiniteHardParentTags frame marks ret outer depth :=
  fun q => markedTowerPresentParentTag depth (data.snd.val (frame.entry q.val))
    ((data.snd.property q.val ⟨frame.entry q.val,frame.entryIn q.val⟩).mp
      ((marked_tower_finite_ENTIRE_parent_tag_thin_source_column fuel vertices frame marks ret outer children q.val q.property.1
        (data.fst q.val) ⟨frame.entry q.val,frame.entryIn q.val⟩).mpr q.property.2))

noncomputable def markedTowerFiniteWholeSourceRoutedCells
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth)
    (q : frame.quotient) : MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q := by
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · exact (markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q fat).backward
      ⟨(data.fst q,fun a => markedTowerParentTagExtend depth (data.snd.val a.val.val)),fun a =>
        (marked_tower_ENTIRE_parent_tag_extend_earlier depth _).trans (data.snd.property q a.val).symm⟩
  · exact (markedTowerFiniteRoutedThinCellLabels fuel vertices frame marks ret outer children depth q fat).backward (data.fst q)

theorem marked_tower_finite_ENTIRE_whole_source_routed_cells_erase
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth) :
    markedTowerFiniteRoutedCellsErase fuel vertices frame marks ret outer children depth
      (markedTowerFiniteWholeSourceRoutedCells fuel vertices frame marks ret outer children depth data)=data.fst := by
  funext q
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · simp only [markedTowerFiniteRoutedCellsErase,markedTowerFiniteRoutedCellErase,markedTowerFiniteWholeSourceRoutedCells,dite_eq_left fat,LabelIso.right_inverse]
  · simp only [markedTowerFiniteRoutedCellsErase,markedTowerFiniteRoutedCellErase,markedTowerFiniteWholeSourceRoutedCells,dite_eq_right fat,LabelIso.right_inverse]

theorem marked_tower_finite_ENTIRE_whole_source_parent_tag_recovered
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth) :
    markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth
      (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data)
      (markedTowerFiniteWholeSourceRoutedCells fuel vertices frame marks ret outer children depth data)=data.snd.val := by
  funext a
  let q := frame.owner a
  have owned : frame.owner a=q := rfl
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · by_cases shot : markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some ⟨a,owned⟩) none
    · rw [marked_tower_finite_ENTIRE_hard_child_parent_tag_fat_coordinate fuel vertices frame marks ret outer children depth _ _ q fat ⟨⟨a,owned⟩,shot⟩]
      simp only [markedTowerFiniteRoutedCellTag,markedTowerFiniteWholeSourceRoutedCells,dite_eq_left fat,LabelIso.right_inverse]
      change markedTowerParentTagPrefix depth (some (markedTowerParentTagExtend depth (data.snd.val a)))=_
      exact marked_tower_ENTIRE_parent_tag_prefix_extend_option depth _
    · have absent : data.snd.val a=none := by
        apply Classical.byContradiction
        intro present
        obtain ⟨r,_,hit⟩ := (data.snd.property q ⟨a,owned⟩).mpr present
        exact shot (((data.fst q).property.2 fat ⟨a,owned⟩).mp ⟨r,hit⟩)
      have fatAtOwner : MarkedTowerPhysicalCellFat frame (frame.owner a) := fat
      have shotAtOwner : ¬markedTowerPhysicalTreeRelation
          (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children (frame.owner a) fatAtOwner)
          (some ⟨a,rfl⟩) none := shot
      simp only [markedTowerFiniteHardAndChildParentTag,dite_eq_left fatAtOwner,dite_eq_right shotAtOwner,absent]
  · by_cases shot : levelActualReturnShot outer.val (ret.map frame.owner) q=true
    · rw [marked_tower_finite_ENTIRE_hard_child_parent_tag_thin_coordinate fuel vertices frame marks ret outer children depth _ _ ⟨q,fat,shot⟩ ⟨a,owned⟩]
      have same : frame.entry q=a := by
        apply Classical.byContradiction
        intro different
        exact fat ⟨frame.entry q,a,frame.entryIn q,owned,different⟩
      change some (markedTowerPresentParentTag depth (data.snd.val (frame.entry q)) _)=_
      rw [marked_tower_ENTIRE_present_parent_tag,same]
    · have absent : data.snd.val a=none := by
        apply Classical.byContradiction
        intro present
        exact shot ((marked_tower_finite_ENTIRE_parent_tag_thin_source_column fuel vertices frame marks ret outer children q fat
          (data.fst q) ⟨a,owned⟩).mp ((data.snd.property q ⟨a,owned⟩).mpr present))
      simp [markedTowerFiniteHardAndChildParentTag,owned,fat,shot,absent]

noncomputable def markedTowerFiniteHardRoutedSourcesToWholeTags
    (data : MarkedTowerFiniteHardParentTags frame marks ret outer depth ×
      (∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)) :
    MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth :=
  ⟨markedTowerFiniteRoutedCellsErase fuel vertices frame marks ret outer children depth data.2,
    markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth data.1 data.2,
    marked_tower_finite_ENTIRE_hard_child_parent_tag_ALL_source_pattern fuel vertices frame marks ret outer children depth data.1 data.2⟩

noncomputable def markedTowerFiniteWholeSourceHardRoutedLabels :
    LabelIso (MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth)
      (MarkedTowerFiniteHardParentTags frame marks ret outer depth ×
        (∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)) where
  forward data := (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data,
    markedTowerFiniteWholeSourceRoutedCells fuel vertices frame marks ret outer children depth data)
  backward := markedTowerFiniteHardRoutedSourcesToWholeTags fuel vertices frame marks ret outer children depth
  left_inverse := by
    intro data
    apply sigma_subtype_components_ext
    · exact marked_tower_finite_ENTIRE_whole_source_routed_cells_erase fuel vertices frame marks ret outer children depth data
    · exact marked_tower_finite_ENTIRE_whole_source_parent_tag_recovered fuel vertices frame marks ret outer children depth data
  right_inverse := by
    rintro ⟨hard,cells⟩
    apply Prod.ext
    · funext q
      apply Option.some.inj
      change some (markedTowerPresentParentTag depth
        (markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells (frame.entry q.val)) _)=some (hard q)
      exact (marked_tower_ENTIRE_present_parent_tag depth _ _).trans
        (marked_tower_finite_ENTIRE_hard_child_parent_tag_thin_coordinate fuel vertices frame marks ret outer children depth hard cells q ⟨frame.entry q.val,frame.entryIn q.val⟩)
    · funext q
      by_cases fat : MarkedTowerPhysicalCellFat frame q
      · let labels := markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q fat
        apply label_iso_injective labels
        simp only [labels,markedTowerFiniteWholeSourceRoutedCells,dite_eq_left fat,LabelIso.right_inverse]
        apply Subtype.ext
        apply Prod.ext
        · simp only [markedTowerFiniteHardRoutedSourcesToWholeTags,markedTowerFiniteRoutedCellsErase,
            markedTowerFiniteRoutedCellErase,dite_eq_left fat]
        · funext a
          change markedTowerParentTagExtend depth
            (markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a.val.val)=(labels.forward (cells q)).val.2 a
          rw [marked_tower_finite_ENTIRE_hard_child_parent_tag_fat_coordinate fuel vertices frame marks ret outer children depth hard cells q fat a,
            marked_tower_ENTIRE_parent_tag_prefix_extend]
          rfl
      · let labels := markedTowerFiniteRoutedThinCellLabels fuel vertices frame marks ret outer children depth q fat
        apply label_iso_injective labels
        simp only [labels,markedTowerFiniteWholeSourceRoutedCells,LabelIso.right_inverse,
          markedTowerFiniteHardRoutedSourcesToWholeTags,markedTowerFiniteRoutedCellsErase,
          markedTowerFiniteRoutedCellErase,dite_eq_right fat]

noncomputable def markedTowerFiniteHardTagHistogramListing (hist : Fin depth → Nat) :=
  subtypeListing (generalPiListing (markedTowerFiniteHardShootersListing frame marks ret outer) (fun _ => finListing depth))
    (fun hard => ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) hard i).elements.length=hist i)

noncomputable def markedTowerFiniteWholeSourceHardHistogramListing (hist : Fin depth → Nat) :=
  subtypeListing (sigmaListing (markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer children)
    (fun sources => subtypeListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
      (fun tag => ∀ q (a : SelfcoreTowerCell frame.owner q),
        markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q (sources q) a ↔ tag a.val≠none)))
    (fun data => ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer)
      (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data) i).elements.length=hist i)

noncomputable def markedTowerFiniteWholeSourceHardHistogramLabels (hist : Fin depth → Nat) :
    LabelIso
      {data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth //
        ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer)
          (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data) i).elements.length=hist i}
      ({hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth //
        ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) hard i).elements.length=hist i} ×
        (∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)) := by
  let labels := markedTowerFiniteWholeSourceHardRoutedLabels fuel vertices frame marks ret outer children depth
  let restricted := restrictedLabelIso labels
    (fun data => ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer)
      (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data) i).elements.length=hist i)
    (fun data => ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) data.1 i).elements.length=hist i)
    (fun _ => Iff.rfl)
  let flatten : LabelIso
      {data : MarkedTowerFiniteHardParentTags frame marks ret outer depth ×
        (∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) //
        ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) data.1 i).elements.length=hist i}
      ({hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth //
        ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) hard i).elements.length=hist i} ×
        (∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)) := {
    forward := fun data => (⟨data.val.1,data.property⟩,data.val.2)
    backward := fun data => ⟨(data.1.val,data.2),data.1.property⟩
    left_inverse := by intro data; rfl
    right_inverse := by intro data; rfl }
  exact restricted.trans flatten

end HardAndChildParentTags

section ExactHardTagPopulation
variable {A : Type u} (pool : FiniteListing A) (depth : Nat) (hist : Fin depth → Nat)

noncomputable def markedTowerExactHardTagPopulationListing :=
  subtypeListing (generalPiListing pool (fun _ => finListing depth))
    (fun tag => ∀ i,(tagFiberListing pool tag i).elements.length=hist i)

theorem marked_tower_ENTIRE_hard_tag_population_numeric_multinomial :
    finiteCardinality ⟨markedTowerExactHardTagPopulationListing pool depth hist⟩=
      numericColorPopulationCoefficient pool.elements.length (finListing depth).elements hist := by
  by_cases total : ((finListing depth).elements.map hist).sum=pool.elements.length
  · let reference := colorPopulationOrderedAssignment pool (finListing depth) hist total
    have realized : ∀ i,(tagFiberListing pool reference i).elements.length=hist i :=
      color_population_ordered_assignment_fiber pool (finListing depth) hist total
    let labels := markedSubtypeLabels (LabelIso.identity (A → Fin depth))
      (fun tag => ∀ i,(tagFiberListing pool tag i).elements.length=hist i)
      (fun tag => ∀ i,(tagFiberListing pool reference i).elements.length=(tagFiberListing pool tag i).elements.length)
      (fun tag => ⟨fun same i => (same i).symm.trans (realized i),
        fun same i => (realized i).trans (same i).symm⟩)
    have counted := cardinality_bijection ⟨markedTowerExactHardTagPopulationListing pool depth hist⟩
      ⟨colorPopulationAssignmentListing pool (finListing depth) reference⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    rw [cardinality_from_listing _ (colorPopulationAssignmentListing pool (finListing depth) reference),
      color_population_assignment_multinomial] at counted
    unfold numericColorPopulationCoefficient
    rw [ite_eq_left total]
    refine counted.trans ?_
    apply congrArg (fun n => Factorial pool.elements.length/n)
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    rw [realized]
  · rw [numeric_color_population_wrong_total _ _ _ total]
    apply cardinality_empty
    intro tag
    have size := color_population_vector_total pool (finListing depth) tag.val
    have same : (fun i => (colorPopulationVector pool tag.val i).val)=hist := funext tag.property
    rw [same] at size
    exact total size

end ExactHardTagPopulation

section WholeSourceHardTagCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat) (hist : Fin depth → Nat)

theorem marked_tower_finite_ENTIRE_whole_source_hard_histogram_ALL_child_census :
    (finiteCardinality ⟨markedTowerFiniteWholeSourceHardHistogramListing fuel vertices frame marks ret outer children depth hist⟩ : Int)=
      (numericColorPopulationCoefficient (markedTowerFiniteHardShootersListing frame marks ret outer).elements.length
        (finListing depth).elements hist : Int) *
      (frame.vertices.elements.map (markedTowerFiniteRoutedSourceCellScalar fuel vertices frame marks ret outer depth children)).prod := by
  let labels := markedTowerFiniteWholeSourceHardHistogramLabels fuel vertices frame marks ret outer children depth hist
  have counted := cardinality_bijection
    ⟨markedTowerFiniteWholeSourceHardHistogramListing fuel vertices frame marks ret outer children depth hist⟩
    ⟨productListing (markedTowerFiniteHardTagHistogramListing frame marks ret outer depth hist)
      (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product
    ⟨markedTowerFiniteHardTagHistogramListing frame marks ret outer depth hist⟩
    ⟨markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children⟩,
    marked_tower_ENTIRE_hard_tag_population_numeric_multinomial
      (markedTowerFiniteHardShootersListing frame marks ret outer) depth hist] at counted
  exact (congrArg (fun n : Nat => (n : Int)) counted).trans (by
    rw [Int.natCast_mul,marked_tower_finite_ENTIRE_routed_ALL_cell_FULL_signature_product])

end WholeSourceHardTagCensus

section WholeHardHistogramFULLKey
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
variable (depth : Nat) (hist : Fin depth → Nat)

noncomputable def markedTowerFiniteRoutedFULLKeyCellScalar
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) : Int :=
  if fat : MarkedTowerPhysicalCellFat frame q then
    markedTowerRoutedShooterNumericLift
      ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).1.val-
        bitValue ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2))
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward ⟨q,fat⟩)).2
  else 1

noncomputable def markedTowerFiniteRoutedFULLKeyChildCensus : Int :=
  ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
    (frame.vertices.elements.map (markedTowerFiniteRoutedFULLKeyCellScalar fuel vertices frame marks indexing key depth children.val)).prod)).sum

theorem marked_tower_finite_ENTIRE_FULL_key_hard_shooter_count
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key}) :
    (markedTowerFiniteHardShootersListing frame marks ret outer.val).elements.length=
      key.2.val-levelChildDegreeWordShots key.1 := by
  have fatChild : markedTowerPhysicalChildSlots frame=MarkedTowerPhysicalCellFat frame := by
    funext q
    apply propext
    constructor
    · exact fun child => child.2
    · intro fat
      refine ⟨?_,fat⟩
      intro root
      obtain ⟨a,b,ha,hb,different⟩ := fat
      exact different ((frame.singletonRoot a (ha.trans root)).trans (frame.singletonRoot b (hb.trans root)).symm)
  have selected := (level_actual_named_child_input_key_selection frame.vertices indexing outer.val key).mp outer.property
  have shots := level_named_child_return_shots_selected frame.vertices indexing key.1 key.2.val outer.val selected
  have hard := level_actual_hard_return_coordinate frame.vertices indexing outer.val.val (ret.map frame.owner)
  rw [shots,selected.2] at hard
  rw [markedTowerFiniteHardShootersListing,selection_size_listing]
  unfold levelActualHardReturnInDegree at hard
  have leftSame := congrArg (fun predicate : frame.quotient → Prop =>
    selectionSize frame.vertices.elements (fun q => ¬predicate q ∧ levelActualReturnShot outer.val.val (ret.map frame.owner) q=true)) fatChild.symm
  exact leftSame.trans hard

theorem marked_tower_finite_ENTIRE_routed_FULL_key_scalar_independence
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (q : frame.quotient) :
    markedTowerFiniteRoutedSourceCellScalar fuel vertices frame marks ret outer.val depth children q=
      markedTowerFiniteRoutedFULLKeyCellScalar fuel vertices frame marks indexing key depth children q := by
  unfold markedTowerFiniteRoutedSourceCellScalar markedTowerFiniteRoutedFULLKeyCellScalar
  split
  · rename_i fat
    rw [marked_tower_finite_returned_ENTIRE_FULL_key_cell_shot frame marks ret indexing key outer q fat,
      marked_tower_finite_returned_ENTIRE_FULL_key_cell_degree frame marks ret indexing key outer q fat]
  · rfl

abbrev MarkedTowerFiniteWholeHardHistogramFULLKeyContents :=
  Sigma (fun outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key} =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      {data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer.val children.val depth //
        ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer.val)
          (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer.val children.val depth data) i).elements.length=hist i}))

noncomputable def markedTowerFiniteWholeHardHistogramFULLKeyContentsListing :=
  sigmaListing (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key)
    (fun outer => sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
      (fun children => markedTowerFiniteWholeSourceHardHistogramListing fuel vertices frame marks ret outer.val children.val depth hist))

theorem marked_tower_finite_ENTIRE_hard_histogram_FULL_key_source_census
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)) :
    (finiteCardinality ⟨markedTowerFiniteWholeHardHistogramFULLKeyContentsListing fuel vertices frame marks ret indexing key depth hist⟩ : Int)=
      (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int)*
      (numericColorPopulationCoefficient (key.2.val-levelChildDegreeWordShots key.1) (finListing depth).elements hist : Int)*
      markedTowerFiniteRoutedFULLKeyChildCensus fuel vertices frame marks indexing key depth := by
  let outers := markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key
  let children := markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks
  let coefficient := (numericColorPopulationCoefficient (key.2.val-levelChildDegreeWordShots key.1)
    (finListing depth).elements hist : Int)
  let childCensus := markedTowerFiniteRoutedFULLKeyChildCensus fuel vertices frame marks indexing key depth
  have counted := cardinality_sigma outers
    (fun outer => ⟨sigmaListing children (fun child => markedTowerFiniteWholeSourceHardHistogramListing fuel vertices frame marks ret outer.val child.val depth hist)⟩)
    ⟨markedTowerFiniteWholeHardHistogramFULLKeyContentsListing fuel vertices frame marks ret indexing key depth hist⟩
  have childCount : ∀ outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key},
      (finiteCardinality ⟨sigmaListing children (fun child => markedTowerFiniteWholeSourceHardHistogramListing fuel vertices frame marks ret outer.val child.val depth hist)⟩ : Int)=coefficient*childCensus := by
    intro outer
    rw [cardinality_sigma children
      (fun child => ⟨markedTowerFiniteWholeSourceHardHistogramListing fuel vertices frame marks ret outer.val child.val depth hist⟩),←sum_map_nat_cast]
    have terms : (children.elements.map (fun child =>
        (finiteCardinality ⟨markedTowerFiniteWholeSourceHardHistogramListing fuel vertices frame marks ret outer.val child.val depth hist⟩ : Int)))=
        children.elements.map (fun child => coefficient*
          (frame.vertices.elements.map (markedTowerFiniteRoutedFULLKeyCellScalar fuel vertices frame marks indexing key depth child.val)).prod) := by
      apply List.map_congr_left
      intro child _
      rw [marked_tower_finite_ENTIRE_whole_source_hard_histogram_ALL_child_census,
        marked_tower_finite_ENTIRE_FULL_key_hard_shooter_count frame marks ret indexing key outer]
      apply congrArg (fun n : Int => coefficient*n)
      apply congrArg List.prod
      apply List.map_congr_left
      intro q _
      exact marked_tower_finite_ENTIRE_routed_FULL_key_scalar_independence fuel vertices frame marks ret indexing key depth outer child.val q
    rw [terms,sum_map_mul_left_integer]
    rfl
  refine (congrArg (fun n : Nat => (n : Int)) counted).trans ?_
  rw [←sum_map_nat_cast]
  have constant : (outers.elements.map (fun outer =>
      (finiteCardinality ⟨sigmaListing children (fun child => markedTowerFiniteWholeSourceHardHistogramListing fuel vertices frame marks ret outer.val child.val depth hist)⟩ : Int)))=
      outers.elements.map (fun _ => coefficient*childCensus) :=
    List.map_congr_left (fun outer _ => childCount outer)
  rw [constant]
  have sumConstant : ∀ items : List {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key},
      (items.map (fun _ => coefficient*childCensus)).sum=(items.length : Int)*(coefficient*childCensus) := by
    intro items
    induction items with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
      exact Int.add_comm _ _
  refine (sumConstant outers.elements).trans ?_
  have size := (cardinality_from_listing ⟨outers⟩ outers).symm.trans
    (marked_tower_finite_returned_ENTIRE_FULL_key_native_outer_count frame marks ret indexing key colors)
  exact (congrArg (fun n : Nat => (n : Int)*(coefficient*childCensus)) size).trans (Int.mul_assoc _ _ _).symm

end WholeHardHistogramFULLKey

section WholeNativeHardHistogramBridge
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (header : C) (root : frame.entry frame.root=header)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
variable (depth : Nat) (fresh : C) (returned : ret=some fresh)

abbrev MarkedTowerFiniteWholeNativeParentTags :=
  Sigma (fun tag : C → Option (Fin depth) =>
    {node : {node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
        MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node} //
        levelActualNamedChildInputKey frame.vertices indexing node.val.fst=key} //
      markedTowerFiniteParentTagNativePattern fuel vertices frame marks ret header indexing key depth tag fresh node})

abbrev MarkedTowerFiniteWholeFULLKeySourceParentTags :=
  Sigma (fun outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key} =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer.val children.val depth))

include root returned in
noncomputable def markedTowerFiniteWholeNativeSourceParentTagLabels :
    LabelIso (MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh)
      (MarkedTowerFiniteWholeFULLKeySourceParentTags fuel vertices frame marks ret indexing key depth) := by
  let first := sigmaFiberwiseLabels _ _ (fun tag =>
    markedTowerFiniteParentTagNativeSourceLabels fuel vertices frame marks ret header root indexing key depth tag fresh returned)
  let flatten : LabelIso
      (Sigma (fun tag : C → Option (Fin depth) => MarkedTowerFiniteParentTagFULLKeyLiftContents fuel vertices frame marks ret indexing key depth tag))
      (MarkedTowerFiniteWholeFULLKeySourceParentTags fuel vertices frame marks ret indexing key depth) := {
    forward := fun data => ⟨data.snd.fst,data.snd.snd.fst,
      ⟨fun q => (data.snd.snd.snd q).val,⟨data.fst,fun q => (data.snd.snd.snd q).property⟩⟩⟩
    backward := fun data => ⟨data.snd.snd.snd.val,⟨data.fst,data.snd.fst,
      fun q => ⟨data.snd.snd.fst q,data.snd.snd.snd.property q⟩⟩⟩
    left_inverse := by rintro ⟨tag,outer,children,cells⟩; rfl
    right_inverse := by rintro ⟨outer,children,⟨sources,tag,agree⟩⟩; rfl }
  exact first.trans flatten

theorem marked_tower_finite_ENTIRE_hard_histogram_physical_entry_coordinates
    (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth) (i : Fin depth) :
    (tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer)
      (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data) i).elements.length=
      selectionSize (markedTowerFiniteHardShootersListing frame marks ret outer).elements
        (fun q => data.snd.val (frame.entry q.val)=some i) := by
  refine (selection_size_listing (markedTowerFiniteHardShootersListing frame marks ret outer)
    (fun q => markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data q=i)).trans ?_
  apply congrArg (selectionSize (markedTowerFiniteHardShootersListing frame marks ret outer).elements)
  funext q
  apply propext
  have coordinate := marked_tower_ENTIRE_present_parent_tag depth (data.snd.val (frame.entry q.val))
    ((data.snd.property q.val ⟨frame.entry q.val,frame.entryIn q.val⟩).mp
      ((marked_tower_finite_ENTIRE_parent_tag_thin_source_column fuel vertices frame marks ret outer children q.val q.property.1
        (data.fst q.val) ⟨frame.entry q.val,frame.entryIn q.val⟩).mpr q.property.2))
  change some (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data q)=_ at coordinate
  constructor
  · intro same
    exact coordinate.symm.trans (congrArg some same)
  · intro same
    exact Option.some.inj (coordinate.trans same)

noncomputable def markedTowerFiniteWholeNativeHardHistogram
    (hist : Fin depth → Nat)
    (data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh) : Prop :=
  ∀ i,selectionSize (markedTowerFiniteHardShootersListing frame marks ret data.snd.val.val.val.fst).elements
    (fun q => data.fst (frame.entry q.val)=some i)=hist i

noncomputable def markedTowerFiniteWholeNativeHardHistogramListing (hist : Fin depth → Nat) :=
  subtypeListing (sigmaListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
    (fun tag => markedTowerFiniteParentTagNativeFULLKeyListing fuel vertices frame marks ret header indexing key depth tag fresh))
    (markedTowerFiniteWholeNativeHardHistogram fuel vertices frame marks ret header indexing key depth fresh hist)

include root returned in
noncomputable def markedTowerFiniteWholeNativeHardHistogramSourceLabels (hist : Fin depth → Nat) :
    LabelIso
      {data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh //
        markedTowerFiniteWholeNativeHardHistogram fuel vertices frame marks ret header indexing key depth fresh hist data}
      (MarkedTowerFiniteWholeHardHistogramFULLKeyContents fuel vertices frame marks ret indexing key depth hist) := by
  let labels := markedTowerFiniteWholeNativeSourceParentTagLabels fuel vertices frame marks ret header root indexing key depth fresh returned
  let restricted := restrictedLabelIso labels
    (markedTowerFiniteWholeNativeHardHistogram fuel vertices frame marks ret header indexing key depth fresh hist)
    (fun data => ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret data.fst.val)
      (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret data.fst.val data.snd.fst.val depth data.snd.snd) i).elements.length=hist i)
    (by
      intro data
      have coordinates := marked_tower_finite_ENTIRE_hard_histogram_physical_entry_coordinates fuel vertices frame marks ret depth
        (labels.forward data).fst.val (labels.forward data).snd.fst.val (labels.forward data).snd.snd
      constructor
      · intro same i
        exact (coordinates i).trans (same i)
      · intro same i
        exact (coordinates i).symm.trans (same i))
  let flatten : LabelIso
      {data : MarkedTowerFiniteWholeFULLKeySourceParentTags fuel vertices frame marks ret indexing key depth //
        ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret data.fst.val)
          (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret data.fst.val data.snd.fst.val depth data.snd.snd) i).elements.length=hist i}
      (MarkedTowerFiniteWholeHardHistogramFULLKeyContents fuel vertices frame marks ret indexing key depth hist) := {
    forward := fun data => ⟨data.val.fst,data.val.snd.fst,⟨data.val.snd.snd,data.property⟩⟩
    backward := fun data => ⟨⟨data.fst,data.snd.fst,data.snd.snd.val⟩,data.snd.snd.property⟩
    left_inverse := by intro data; rfl
    right_inverse := by intro data; rfl }
  exact restricted.trans flatten

include root returned in
theorem marked_tower_finite_ENTIRE_actual_native_hard_histogram_source_ALL_inverse (hist : Fin depth → Nat) :
    let labels := markedTowerFiniteWholeNativeHardHistogramSourceLabels fuel vertices frame marks ret header root indexing key depth fresh returned hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ sources,labels.forward (labels.backward sources)=sources) :=
  ⟨LabelIso.left_inverse _,LabelIso.right_inverse _⟩

include root returned in
theorem marked_tower_finite_ENTIRE_actual_native_hard_histogram_FULL_key_census (hist : Fin depth → Nat)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)) :
    (finiteCardinality ⟨markedTowerFiniteWholeNativeHardHistogramListing fuel vertices frame marks ret header indexing key depth fresh hist⟩ : Int)=
      (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int)*
      (numericColorPopulationCoefficient (key.2.val-levelChildDegreeWordShots key.1) (finListing depth).elements hist : Int)*
      markedTowerFiniteRoutedFULLKeyChildCensus fuel vertices frame marks indexing key depth := by
  let labels := markedTowerFiniteWholeNativeHardHistogramSourceLabels fuel vertices frame marks ret header root indexing key depth fresh returned hist
  have counted := cardinality_bijection
    ⟨markedTowerFiniteWholeNativeHardHistogramListing fuel vertices frame marks ret header indexing key depth fresh hist⟩
    ⟨markedTowerFiniteWholeHardHistogramFULLKeyContentsListing fuel vertices frame marks ret indexing key depth hist⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (congrArg (fun n : Nat => (n : Int)) counted).trans
    (marked_tower_finite_ENTIRE_hard_histogram_FULL_key_source_census fuel vertices frame marks ret indexing key depth hist colors)

end WholeNativeHardHistogramBridge

end ReducibleFlow.Formal

/-! Actual physical parent strata split into hard shooters and ALL child signature
prefixes. Both native/source maps retain the imposed full parent histogram and
have its exact finite convolution. Original ancestors derive every tag and stratum.
When each actual child's tag is fixed pointwise, BOTH source/incidence maps and
ALL sibling source fibers have the genuine guarded scalar lift, with tags counted
once. Production W profile/label grouping and whole PROGRAM joins remain open. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_ENTIRE_parent_tag_prefix_some_coordinate (depth : Nat)
    (tag : Fin (depth+1)) (i : Fin depth) :
    markedTowerParentTagPrefix depth (some tag)=some i ↔ tag=i.castSucc := by
  constructor
  · intro same
    have recovered := marked_tower_ENTIRE_parent_tag_prefix_extend depth tag
    rw [same] at recovered
    exact recovered.symm
  · intro same
    rw [same]
    exact marked_tower_ENTIRE_parent_tag_prefix_extend_option depth (some i)

theorem marked_tower_physical_ENTIRE_thin_cell_entry_coordinate {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C) (q : frame.quotient)
    (thin : ¬MarkedTowerPhysicalCellFat frame q) (a : SelfcoreTowerCell frame.owner q) :
    frame.entry q=a.val := by
  apply Classical.byContradiction
  intro different
  exact thin ⟨frame.entry q,a.val,frame.entryIn q,a.property,different⟩

section PhysicalParentHistogram
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth)
variable (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)

abbrev MarkedTowerFiniteChildPrefixStratum (i : Fin depth) :=
  Sigma (fun q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} =>
    {a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q.val q.property //
      markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q.val q.property (cells q.val) a=i.castSucc})

noncomputable def markedTowerFiniteChildPrefixStratumListing (i : Fin depth) :
    FiniteListing (MarkedTowerFiniteChildPrefixStratum fuel vertices frame marks ret outer children depth cells i) :=
  sigmaListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))
    (fun q => tagFiberListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property)
      (markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q.val q.property (cells q.val)) i.castSucc)

noncomputable def markedTowerFiniteChildPrefixHistogram (i : Fin depth) : Nat :=
  ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
    (tagFiberListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property)
      (markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q.val q.property (cells q.val)) i.castSucc).elements.length)).sum

noncomputable def markedTowerFiniteParentStratumSplit (i : Fin depth)
    (a : {a : C // markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a=some i}) :
    Sum {q : MarkedTowerFiniteHardShooters frame marks ret outer // hard q=i}
      (MarkedTowerFiniteChildPrefixStratum fuel vertices frame marks ret outer children depth cells i) := by
  by_cases fat : MarkedTowerPhysicalCellFat frame (frame.owner a.val)
  · by_cases shot : markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children (frame.owner a.val) fat)
        (some ⟨a.val,rfl⟩) none
    · refine Sum.inr ⟨⟨frame.owner a.val,fat⟩,⟨⟨⟨a.val,rfl⟩,shot⟩,?_⟩⟩
      exact (marked_tower_ENTIRE_parent_tag_prefix_some_coordinate depth _ i).mp
        ((marked_tower_finite_ENTIRE_hard_child_parent_tag_fat_coordinate fuel vertices frame marks ret outer children depth hard cells
          (frame.owner a.val) fat ⟨⟨a.val,rfl⟩,shot⟩).symm.trans a.property)
    · have impossible := a.property
      simp [markedTowerFiniteHardAndChildParentTag,fat,shot] at impossible
  · by_cases shot : levelActualReturnShot outer.val (ret.map frame.owner) (frame.owner a.val)=true
    · refine Sum.inl ⟨⟨frame.owner a.val,fat,shot⟩,?_⟩
      exact Option.some.inj ((marked_tower_finite_ENTIRE_hard_child_parent_tag_thin_coordinate fuel vertices frame marks ret outer children depth hard cells
        ⟨frame.owner a.val,fat,shot⟩ ⟨a.val,rfl⟩).symm.trans a.property)
    · have impossible := a.property
      simp [markedTowerFiniteHardAndChildParentTag,fat,shot] at impossible

noncomputable def markedTowerFiniteParentStratumMerge (i : Fin depth) :
    Sum {q : MarkedTowerFiniteHardShooters frame marks ret outer // hard q=i}
      (MarkedTowerFiniteChildPrefixStratum fuel vertices frame marks ret outer children depth cells i) →
    {a : C // markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a=some i}
  | .inl q => ⟨frame.entry q.val.val,
      (marked_tower_finite_ENTIRE_hard_child_parent_tag_thin_coordinate fuel vertices frame marks ret outer children depth hard cells
        q.val ⟨frame.entry q.val.val,frame.entryIn q.val.val⟩).trans (congrArg some q.property)⟩
  | .inr a => ⟨a.snd.val.val.val,
      (marked_tower_finite_ENTIRE_hard_child_parent_tag_fat_coordinate fuel vertices frame marks ret outer children depth hard cells
        a.fst.val a.fst.property a.snd.val).trans
        ((marked_tower_ENTIRE_parent_tag_prefix_some_coordinate depth _ i).mpr a.snd.property)⟩

noncomputable def markedTowerFiniteParentStratumLabels (i : Fin depth) :
    LabelIso {a : C // markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells a=some i}
      (Sum {q : MarkedTowerFiniteHardShooters frame marks ret outer // hard q=i}
        (MarkedTowerFiniteChildPrefixStratum fuel vertices frame marks ret outer children depth cells i)) where
  forward := markedTowerFiniteParentStratumSplit fuel vertices frame marks ret outer children depth hard cells i
  backward := markedTowerFiniteParentStratumMerge fuel vertices frame marks ret outer children depth hard cells i
  left_inverse := by
    intro a
    apply Subtype.ext
    unfold markedTowerFiniteParentStratumSplit
    split
    · rename_i fat
      split
      · rfl
      · rename_i absent
        have impossible := a.property
        simp [markedTowerFiniteHardAndChildParentTag,fat,absent] at impossible
    · rename_i thin
      split
      · exact marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame (frame.owner a.val) thin ⟨a.val,rfl⟩
      · rename_i absent
        have impossible := a.property
        simp [markedTowerFiniteHardAndChildParentTag,thin,absent] at impossible
  right_inverse := by
    intro data
    cases data with
    | inl q =>
      simp only [markedTowerFiniteParentStratumMerge,markedTowerFiniteParentStratumSplit,frame.entryIn,
        dite_eq_right q.val.property.1,dite_eq_left q.val.property.2]
    | inr a =>
      rcases a with ⟨⟨q,fat⟩,⟨⟨⟨v,owned⟩,shot⟩,tagged⟩⟩
      cases owned
      have fatAt : MarkedTowerPhysicalCellFat frame (frame.owner v) := fat
      have shotAt : markedTowerPhysicalTreeRelation
          (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children (frame.owner v) fatAt) (some ⟨v,rfl⟩) none := shot
      dsimp only [markedTowerFiniteParentStratumMerge]
      unfold markedTowerFiniteParentStratumSplit
      split
      · rfl
      · contradiction

theorem marked_tower_finite_ENTIRE_parent_histogram_ALL_child_prefixes (i : Fin depth) :
    (tagFiberListing vertices (markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells) (some i)).elements.length=
      (tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) hard i).elements.length+
      markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth cells i := by
  let labels := markedTowerFiniteParentStratumLabels fuel vertices frame marks ret outer children depth hard cells i
  have counted := bijection_listing_length
    (tagFiberListing vertices (markedTowerFiniteHardAndChildParentTag fuel vertices frame marks ret outer children depth hard cells) (some i))
    (sumListing (tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) hard i)
      (markedTowerFiniteChildPrefixStratumListing fuel vertices frame marks ret outer children depth cells i))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (by
    simp only [sumListing,List.length_append,List.length_map]
    exact congrArg (fun n => (tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) hard i).elements.length+n)
      (listSigma_length (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements
        (fun q => (tagFiberListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property)
          (markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q.val q.property (cells q.val)) i.castSucc).elements)))

end PhysicalParentHistogram

section HardHistogramWithChildPrefixes
variable {A : Type u} (pool : FiniteListing A) (depth : Nat)
variable (hist inheritedCounts : Fin depth → Nat)

noncomputable def markedTowerHardTagWithPrefixListing :=
  subtypeListing (generalPiListing pool (fun _ => finListing depth))
    (fun hard => ∀ i,(tagFiberListing pool hard i).elements.length+inheritedCounts i=hist i)

theorem marked_tower_ENTIRE_hard_histogram_child_prefix_residual_multinomial :
    finiteCardinality ⟨markedTowerHardTagWithPrefixListing pool depth hist inheritedCounts⟩=
      if ∀ i,inheritedCounts i≤hist i then
        numericColorPopulationCoefficient pool.elements.length (finListing depth).elements
          (fun i => hist i-inheritedCounts i) else 0 := by
  by_cases bounded : ∀ i,inheritedCounts i≤hist i
  · rw [ite_eq_left bounded]
    let labels : LabelIso
        {hard : A → Fin depth // ∀ i,(tagFiberListing pool hard i).elements.length+inheritedCounts i=hist i}
        {hard : A → Fin depth // ∀ i,(tagFiberListing pool hard i).elements.length=hist i-inheritedCounts i} :=
      restrictedLabelIso (LabelIso.identity _) _ _ (by
        intro hard
        change (∀ i,(tagFiberListing pool hard i).elements.length+inheritedCounts i=hist i) ↔
          (∀ i,(tagFiberListing pool hard i).elements.length=hist i-inheritedCounts i)
        constructor
        · intro same i
          have equation := same i
          omega
        · intro same i
          have equation := same i
          have bound := bounded i
          omega)
    have counted := cardinality_bijection ⟨markedTowerHardTagWithPrefixListing pool depth hist inheritedCounts⟩
      ⟨markedTowerExactHardTagPopulationListing pool depth (fun i => hist i-inheritedCounts i)⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    exact counted.trans (marked_tower_ENTIRE_hard_tag_population_numeric_multinomial pool depth (fun i => hist i-inheritedCounts i))
  · rw [ite_eq_right bounded]
    apply cardinality_empty
    intro hard
    apply bounded
    intro i
    have equation := hard.property i
    omega

end HardHistogramWithChildPrefixes

section WholeSourceParentHistogram
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (hist : Fin depth → Nat)

theorem marked_tower_finite_ENTIRE_whole_source_physical_parent_histogram
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth) (i : Fin depth) :
    (tagFiberListing vertices data.snd.val (some i)).elements.length=
      (tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer)
        (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data) i).elements.length+
      markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth
        (markedTowerFiniteWholeSourceRoutedCells fuel vertices frame marks ret outer children depth data) i := by
  have recovered := marked_tower_finite_ENTIRE_whole_source_parent_tag_recovered fuel vertices frame marks ret outer children depth data
  have same := congrArg (fun tag : C → Option (Fin depth) => (tagFiberListing vertices tag (some i)).elements.length) recovered
  exact same.symm.trans (marked_tower_finite_ENTIRE_parent_histogram_ALL_child_prefixes fuel vertices frame marks ret outer children depth
    (markedTowerFiniteWholeSourceHardTags fuel vertices frame marks ret outer children depth data)
    (markedTowerFiniteWholeSourceRoutedCells fuel vertices frame marks ret outer children depth data) i)


theorem marked_tower_finite_ENTIRE_whole_source_ALL_child_tag_coordinates
    (data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) :
    markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q fat
      (markedTowerFiniteWholeSourceRoutedCells fuel vertices frame marks ret outer children depth data q) a=
      markedTowerParentTagExtend depth (data.snd.val a.val.val) := by
  simp only [markedTowerFiniteRoutedCellTag,markedTowerFiniteWholeSourceRoutedCells,
    dite_eq_left fat,LabelIso.right_inverse]


abbrev MarkedTowerFiniteWholeSourceParentHistogram :=
  {data : MarkedTowerFiniteWholeSourceParentTags fuel vertices frame marks ret outer children depth //
    ∀ i,(tagFiberListing vertices data.snd.val (some i)).elements.length=hist i}

noncomputable def markedTowerFiniteWholeSourceParentHistogramListing :
    FiniteListing (MarkedTowerFiniteWholeSourceParentHistogram fuel vertices frame marks ret outer children depth hist) :=
  subtypeListing (sigmaListing (markedTowerFiniteReturnedCoveredCellProductListing fuel vertices frame marks ret outer children)
    (fun sources => subtypeListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
      (fun tag => ∀ q (a : SelfcoreTowerCell frame.owner q),
        markedTowerFiniteReturnedInheritedPhysicalProfile fuel vertices frame marks ret outer children q (sources q) a ↔ tag a.val≠none)))
    (fun data => ∀ i,(tagFiberListing vertices data.snd.val (some i)).elements.length=hist i)

abbrev MarkedTowerFiniteParentHistogramHardRoutedSources :=
  Sigma (fun cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q =>
    {hard : MarkedTowerFiniteHardParentTags frame marks ret outer depth //
      ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) hard i).elements.length+
        markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth cells i=hist i})

noncomputable def markedTowerFiniteParentHistogramHardRoutedSourcesListing :
    FiniteListing (MarkedTowerFiniteParentHistogramHardRoutedSources fuel vertices frame marks ret outer children depth hist) :=
  sigmaListing (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
    (fun cells => markedTowerHardTagWithPrefixListing (markedTowerFiniteHardShootersListing frame marks ret outer) depth hist
      (markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth cells))

noncomputable def markedTowerFiniteWholeSourceParentHistogramLabels :
    LabelIso (MarkedTowerFiniteWholeSourceParentHistogram fuel vertices frame marks ret outer children depth hist)
      (MarkedTowerFiniteParentHistogramHardRoutedSources fuel vertices frame marks ret outer children depth hist) := by
  let labels := markedTowerFiniteWholeSourceHardRoutedLabels fuel vertices frame marks ret outer children depth
  let restricted := restrictedLabelIso labels
    (fun data => ∀ i,(tagFiberListing vertices data.snd.val (some i)).elements.length=hist i)
    (fun data => ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) data.1 i).elements.length+
      markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth data.2 i=hist i)
    (by
      intro data
      have coordinates := marked_tower_finite_ENTIRE_whole_source_physical_parent_histogram fuel vertices frame marks ret outer children depth data
      constructor
      · intro same i
        exact (coordinates i).symm.trans (same i)
      · intro same i
        exact (coordinates i).trans (same i))
  let swap : LabelIso
      {data : MarkedTowerFiniteHardParentTags frame marks ret outer depth ×
          (∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) //
        ∀ i,(tagFiberListing (markedTowerFiniteHardShootersListing frame marks ret outer) data.1 i).elements.length+
          markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth data.2 i=hist i}
      (MarkedTowerFiniteParentHistogramHardRoutedSources fuel vertices frame marks ret outer children depth hist) := {
    forward := fun data => ⟨data.val.2,⟨data.val.1,data.property⟩⟩
    backward := fun data => ⟨(data.snd.val,data.fst),data.snd.property⟩
    left_inverse := by rintro ⟨⟨hard,cells⟩,agree⟩; rfl
    right_inverse := by rintro ⟨cells,hard,agree⟩; rfl }
  exact restricted.trans swap

noncomputable def markedTowerFiniteParentHistogramHardResidualCoefficient
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) : Nat :=
  if ∀ i,markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth cells i≤hist i then
    numericColorPopulationCoefficient (markedTowerFiniteHardShootersListing frame marks ret outer).elements.length
      (finListing depth).elements
      (fun i => hist i-markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth cells i)
  else 0

theorem marked_tower_finite_ENTIRE_whole_source_parent_histogram_hard_child_convolution :
    finiteCardinality ⟨markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer children depth hist⟩=
      ((markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children).elements.map
        (markedTowerFiniteParentHistogramHardResidualCoefficient fuel vertices frame marks ret outer children depth hist)).sum := by
  let labels := markedTowerFiniteWholeSourceParentHistogramLabels fuel vertices frame marks ret outer children depth hist
  have counted := cardinality_bijection
    ⟨markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer children depth hist⟩
    ⟨markedTowerFiniteParentHistogramHardRoutedSourcesListing fuel vertices frame marks ret outer children depth hist⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine counted.trans ?_
  rw [cardinality_sigma (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
    (fun cells => ⟨markedTowerHardTagWithPrefixListing (markedTowerFiniteHardShootersListing frame marks ret outer) depth hist
      (markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth cells)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  exact marked_tower_ENTIRE_hard_histogram_child_prefix_residual_multinomial
    (markedTowerFiniteHardShootersListing frame marks ret outer) depth hist
    (markedTowerFiniteChildPrefixHistogram fuel vertices frame marks ret outer children depth cells)

end WholeSourceParentHistogram

section NativeFullParentHistogram
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (header : C) (root : frame.entry frame.root=header)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
variable (depth : Nat) (fresh : C) (returned : ret=some fresh) (hist : Fin depth → Nat)

abbrev MarkedTowerFiniteWholeParentHistogramFULLKeySources :=
  Sigma (fun outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key} =>
    Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
        MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
      MarkedTowerFiniteWholeSourceParentHistogram fuel vertices frame marks ret outer.val children.val depth hist))

noncomputable def markedTowerFiniteWholeParentHistogramFULLKeySourcesListing :
    FiniteListing (MarkedTowerFiniteWholeParentHistogramFULLKeySources fuel vertices frame marks ret indexing key depth hist) :=
  sigmaListing (markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key) (fun outer =>
    sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks) (fun children =>
      markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer.val children.val depth hist))

noncomputable def markedTowerFiniteParentHistogramFULLKeySourceConvolution : Nat :=
  ((markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key).elements.map (fun outer =>
    ((markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks).elements.map (fun children =>
      ((markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer.val depth children.val).elements.map
        (markedTowerFiniteParentHistogramHardResidualCoefficient fuel vertices frame marks ret outer.val children.val depth hist)).sum)).sum)).sum

noncomputable def markedTowerFiniteWholeNativeParentHistogramListing :=
  subtypeListing (sigmaListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
    (fun tag => markedTowerFiniteParentTagNativeFULLKeyListing fuel vertices frame marks ret header indexing key depth tag fresh))
    (fun data => ∀ i,(tagFiberListing vertices data.fst (some i)).elements.length=hist i)

include root returned in
noncomputable def markedTowerFiniteWholeNativeParentHistogramSourceLabels :
    LabelIso
      {data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh //
        ∀ i,(tagFiberListing vertices data.fst (some i)).elements.length=hist i}
      (MarkedTowerFiniteWholeParentHistogramFULLKeySources fuel vertices frame marks ret indexing key depth hist) := by
  let labels := markedTowerFiniteWholeNativeSourceParentTagLabels fuel vertices frame marks ret header root indexing key depth fresh returned
  let restricted := restrictedLabelIso labels
    (fun data => ∀ i,(tagFiberListing vertices data.fst (some i)).elements.length=hist i)
    (fun data => ∀ i,(tagFiberListing vertices data.snd.snd.snd.val (some i)).elements.length=hist i)
    (fun _ => Iff.rfl)
  let flatten : LabelIso
      {data : MarkedTowerFiniteWholeFULLKeySourceParentTags fuel vertices frame marks ret indexing key depth //
        ∀ i,(tagFiberListing vertices data.snd.snd.snd.val (some i)).elements.length=hist i}
      (MarkedTowerFiniteWholeParentHistogramFULLKeySources fuel vertices frame marks ret indexing key depth hist) := {
    forward := fun data => ⟨data.val.fst,data.val.snd.fst,⟨data.val.snd.snd,data.property⟩⟩
    backward := fun data => ⟨⟨data.fst,data.snd.fst,data.snd.snd.val⟩,data.snd.snd.property⟩
    left_inverse := by rintro ⟨⟨outer,children,source⟩,agree⟩; rfl
    right_inverse := by rintro ⟨outer,children,source,agree⟩; rfl }
  exact restricted.trans flatten

include root returned in
theorem marked_tower_finite_ENTIRE_parent_histogram_native_source_ALL_inverse :
    let labels := markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel vertices frame marks ret header root indexing key depth fresh returned hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ sources,labels.forward (labels.backward sources)=sources) :=
  ⟨LabelIso.left_inverse _,LabelIso.right_inverse _⟩

include root returned in
theorem marked_tower_finite_ENTIRE_parent_histogram_native_source_ALL_tag_coordinates
    (data : {data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks ret header indexing key depth fresh //
      ∀ i,(tagFiberListing vertices data.fst (some i)).elements.length=hist i}) (a : C) :
    ((markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel vertices frame marks ret header root indexing key depth fresh returned hist).forward data).snd.snd.val.snd.val a =
      data.val.fst a := rfl

theorem marked_tower_finite_ENTIRE_parent_histogram_FULL_key_source_convolution :
    finiteCardinality ⟨markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel vertices frame marks ret indexing key depth hist⟩=
      markedTowerFiniteParentHistogramFULLKeySourceConvolution fuel vertices frame marks ret indexing key depth hist := by
  let outers := markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key
  let children := markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks
  have counted := cardinality_sigma outers
    (fun outer => ⟨sigmaListing children (fun child =>
      markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer.val child.val depth hist)⟩)
    ⟨markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel vertices frame marks ret indexing key depth hist⟩
  refine counted.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro outer _
  have childCount := cardinality_sigma children
    (fun child => ⟨markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer.val child.val depth hist⟩)
    ⟨sigmaListing children (fun child =>
      markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer.val child.val depth hist)⟩
  refine childCount.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  exact marked_tower_finite_ENTIRE_whole_source_parent_histogram_hard_child_convolution fuel vertices frame marks ret outer.val child.val depth hist

include root returned in
theorem marked_tower_finite_ENTIRE_actual_native_parent_histogram_FULL_key_convolution :
    finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks ret header indexing key depth fresh hist⟩=
      markedTowerFiniteParentHistogramFULLKeySourceConvolution fuel vertices frame marks ret indexing key depth hist := by
  let labels := markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel vertices frame marks ret header root indexing key depth fresh returned hist
  have counted := cardinality_bijection
    ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks ret header indexing key depth fresh hist⟩
    ⟨markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel vertices frame marks ret indexing key depth hist⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (marked_tower_finite_ENTIRE_parent_histogram_FULL_key_source_convolution fuel vertices frame marks ret indexing key depth hist)

end NativeFullParentHistogram

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u



/-- The original graph supplies the recovered physical parent, the FULL tags from
actual minimum exits, and the histogram. No grammar or tag stock is assumed. -/
theorem marked_tower_original_ancestor_ENTIRE_actual_parent_histogram_native_source_convolution
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let parentTag := markedTowerOriginalAncestorParentFullExitTag state d ancestor positive
    let hist := fun i => (tagFiberListing parent.vertices parentTag (some i)).elements.length
    ∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
      let key := levelActualNamedChildInputKey frame.vertices indexing node.val.fst
      let labels := markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel parent.vertices frame parent.marks (some none)
        parent.header node.property.1 indexing key d none rfl hist
      (∃ original,original.val.snd.val.val=node ∧ original.val.fst=parentTag ∧
        labels.backward (labels.forward original)=original) ∧
      (∀ sources,labels.forward (labels.backward sources)=sources) ∧
      finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
        parent.header indexing key d none hist⟩=
        markedTowerFiniteParentHistogramFULLKeySourceConvolution fuel parent.vertices frame parent.marks (some none) indexing key d hist := by
  intros parent recovered frame node fuel parentTag hist indexing key labels
  have same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
  have pattern : markedTowerFiniteParentTagNativePattern fuel parent.vertices frame parent.marks (some none)
      parent.header indexing key d parentTag none ⟨node,rfl⟩ := by
    intro a
    exact (Iff.of_eq (congrArg (fun relation => relation a none) same)).trans
      (marked_tower_original_ancestor_ENTIRE_parent_FULL_tag_actual_return_column state d ancestor positive a).symm
  let original : {data : MarkedTowerFiniteWholeNativeParentTags fuel parent.vertices frame parent.marks (some none)
      parent.header indexing key d none // ∀ i,(tagFiberListing parent.vertices data.fst (some i)).elements.length=hist i} :=
    ⟨⟨parentTag,⟨⟨node,rfl⟩,pattern⟩⟩,fun _ => rfl⟩
  exact ⟨⟨original,rfl,rfl,labels.left_inverse original⟩,labels.right_inverse,
    marked_tower_finite_ENTIRE_actual_native_parent_histogram_FULL_key_convolution fuel parent.vertices frame parent.marks (some none)
      parent.header node.property.1 indexing key d none rfl hist⟩



/-- ALL siblings use the SAME actual original minimum-exit tag on their physical
shooters. Their prefixes and the hard shooters exhaust every parent stratum. -/
theorem marked_tower_original_ancestor_ENTIRE_actual_ALL_parent_stratum_histograms
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let parentTag := markedTowerOriginalAncestorParentFullExitTag state d ancestor positive
    ∃ data : MarkedTowerFiniteWholeSourceParentTags fuel parent.vertices frame parent.marks (some none)
        contents.fst contents.snd.fst.val d,
      data.fst=contents.snd.snd ∧ data.snd.val=parentTag ∧
      (∀ i,(tagFiberListing parent.vertices parentTag (some i)).elements.length=
        (tagFiberListing (markedTowerFiniteHardShootersListing frame parent.marks (some none) contents.fst)
          (markedTowerFiniteWholeSourceHardTags fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val d data) i).elements.length+
        markedTowerFiniteChildPrefixHistogram fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val d
          (markedTowerFiniteWholeSourceRoutedCells fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val d data) i) ∧
      (∀ q fat a,markedTowerFiniteRoutedCellTag fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val d q fat
        (markedTowerFiniteWholeSourceRoutedCells fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val d data q) a=
        markedTowerParentTagExtend d (parentTag a.val.val)) := by
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
  let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
  let node := recovered.snd
  let fuel := 2*parent.vertices.elements.length
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  let parentTag := markedTowerOriginalAncestorParentFullExitTag state d ancestor positive
  have same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
  have route := marked_tower_finite_ancestor_ENTIRE_ALL_sibling_parent_tag_source_routing state d ancestor positive fuel frame node same
  let data : MarkedTowerFiniteWholeSourceParentTags fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val d := ⟨contents.snd.snd,⟨parentTag,route⟩⟩
  exact ⟨data,rfl,rfl,
    marked_tower_finite_ENTIRE_whole_source_physical_parent_histogram fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val d data,
    marked_tower_finite_ENTIRE_whole_source_ALL_child_tag_coordinates fuel parent.vertices frame parent.marks (some none)
      contents.fst contents.snd.fst.val d data⟩


end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {X R C : Type u}

noncomputable def markedTowerRoutedShooterFixedTagEdgesLabels
    (targets : FiniteListing R) (pool : FiniteListing X) (depth : Nat) (flag : Bool)
    (tag : X → Fin (depth+1)) :
    LabelIso {data : MarkedTowerRoutedShooterData targets pool depth flag // data.val.1=tag}
      {_edges : ExitLiftEdges R X (fun a => tag a=Fin.last depth) //
        (∃ a,tag a≠Fin.last depth) ↔ flag=true} where
  forward data := ⟨⟨data.val.val.2,data.val.property.2.1,by
    intro a mandatory
    exact data.val.property.2.2 a (by rw [data.property]; exact mandatory)⟩,by
    rw [←data.property]
    exact data.val.property.1⟩
  backward data := ⟨⟨(tag,data.val.val),data.property,data.val.property⟩,rfl⟩
  left_inverse := by
    intro data
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact data.property.symm
    · rfl
  right_inverse := by
    intro data
    apply Subtype.ext
    apply Subtype.ext
    rfl

section ActualFixedChildTagFiber
variable (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
variable (tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))

noncomputable def markedTowerFiniteRoutedCellFixedTagListing :=
  subtypeListing (markedTowerFiniteRoutedCellSourcesListing fuel vertices frame marks ret outer children q fat depth)
    (fun source => source.val.2=tag)

noncomputable def markedTowerFiniteRoutedCellFixedTagEdgesLabels :
    LabelIso {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth //
        source.val.2=tag}
      {_edges : ExitLiftEdges (MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q)
          (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat)
          (fun a => tag a=Fin.last depth) //
        (∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true} :=
  (restrictedLabelIso (markedTowerFiniteRoutedCellSourcesDataLabels fuel vertices frame marks ret outer children q fat depth)
    (fun source => source.val.2=tag) (fun data => data.val.1=tag) (by intro source; rfl)).trans
    (markedTowerRoutedShooterFixedTagEdgesLabels (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
      (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q) tag)

theorem marked_tower_finite_ENTIRE_fixed_child_tag_source_ALL_inverse :
    let labels := markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag
    (∀ source,labels.backward (labels.forward source)=source) ∧
    (∀ edges,labels.forward (labels.backward edges)=edges) :=
  ⟨LabelIso.left_inverse _,LabelIso.right_inverse _⟩

theorem marked_tower_finite_ENTIRE_fixed_child_tag_source_scalar_lift :
    (finiteCardinality ⟨markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag⟩ : Int)=
      if (∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true then
        standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q)
          (markedTowerFullExitSignaturePrefix depth (fun i =>
            (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) tag i).val))
          (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) tag (Fin.last depth)).val
      else 0 := by
  let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
  let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
  let allowed := (∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true
  let edges := exitLiftEdgesListing targets pool (fun a => tag a=Fin.last depth)
  let labels := markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag
  have counted := cardinality_bijection
    ⟨markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag⟩
    ⟨subtypeListing edges (fun _ => allowed)⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  by_cases yes : allowed
  · rw [ite_eq_left yes]
    let erase : LabelIso {edge : ExitLiftEdges (MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q)
        (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) (fun a => tag a=Fin.last depth) // allowed}
        (ExitLiftEdges (MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q)
          (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) (fun a => tag a=Fin.last depth)) := {
      forward := Subtype.val
      backward := fun edge => ⟨edge,yes⟩
      left_inverse := by intro edge; rfl
      right_inverse := by intro edge; rfl }
    have unrestricted := cardinality_bijection ⟨subtypeListing edges (fun _ => allowed)⟩ ⟨edges⟩
      erase.forward erase.backward erase.left_inverse erase.right_inverse
    have scalar := tower_exit_placement_scalar_formula targets pool (fun a => tag a≠Fin.last depth)
    have complement : (fun a => ¬tag a≠Fin.last depth)=(fun a => tag a=Fin.last depth) :=
      funext (fun _ => propext Classical.not_not)
    rw [complement] at scalar
    change (finiteCardinality ⟨edges⟩ : Int)=standaloneSelfcoreLift targets.elements.length
      (subtypeListing pool (fun a => tag a≠Fin.last depth)).elements.length
      (subtypeListing pool (fun a => tag a=Fin.last depth)).elements.length at scalar
    have degree : targets.elements.length=levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q := by
      change (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.length=_
      rw [markedTowerFiniteReturnedNonReturnTargetsListing,selection_size_listing]
      rfl
    rw [degree,marked_tower_ENTIRE_shooter_FULL_tag_prefix,marked_tower_ENTIRE_shooter_FULL_tag_last] at scalar
    exact (congrArg (fun n : Nat => (n : Int)) (counted.trans unrestricted)).trans scalar
  · rw [ite_eq_right yes]
    have empty : finiteCardinality ⟨subtypeListing edges (fun _ => allowed)⟩=0 := by
      apply cardinality_empty
      exact fun edge => yes edge.property
    exact (congrArg (fun n : Nat => (n : Int)) (counted.trans empty))

end ActualFixedChildTagFiber

section ALLActualFixedChildTagFibers
variable (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (tags : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
  MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q.val q.property → Fin (depth+1))

noncomputable def markedTowerFiniteALLChildFixedTagSourcesListing :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))
    (fun q => markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q.val q.property depth (tags q))

noncomputable def markedTowerFiniteALLChildFixedTagSourcesEdgesLabels :
    LabelIso
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q.val q.property depth //
          source.val.2=tags q})
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        {_edges : ExitLiftEdges (MarkedTowerFiniteReturnedNonReturnTargets frame marks ret outer q.val)
            (MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q.val q.property)
            (fun a => tags q a=Fin.last depth) //
          (∃ a,tags q a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q.val=true}) where
  forward sources q :=
    (markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q.val q.property depth (tags q)).forward (sources q)
  backward edges q :=
    (markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q.val q.property depth (tags q)).backward (edges q)
  left_inverse sources := funext (fun q =>
    (markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q.val q.property depth (tags q)).left_inverse (sources q))
  right_inverse edges := funext (fun q =>
    (markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q.val q.property depth (tags q)).right_inverse (edges q))

noncomputable def markedTowerFiniteALLChildFixedTagScalarProduct : Int :=
  ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
    if (∃ a,tags q a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q.val=true then
      standaloneSelfcoreLift (levelActualNonReturnDegree frame.vertices outer.val (ret.map frame.owner) q.val)
        (markedTowerFullExitSignaturePrefix depth (fun i =>
          (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property) (tags q) i).val))
        (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property) (tags q) (Fin.last depth)).val
    else 0)).prod

theorem marked_tower_finite_ENTIRE_ALL_child_fixed_tag_source_inverse_and_scalar_product :
    let labels := markedTowerFiniteALLChildFixedTagSourcesEdgesLabels fuel vertices frame marks ret outer children depth tags
    (∀ sources,labels.backward (labels.forward sources)=sources) ∧
    (∀ edges,labels.forward (labels.backward edges)=edges) ∧
    (finiteCardinality ⟨markedTowerFiniteALLChildFixedTagSourcesListing fuel vertices frame marks ret outer children depth tags⟩ : Int)=
      markedTowerFiniteALLChildFixedTagScalarProduct fuel vertices frame marks ret outer children depth tags := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  rw [cardinality_pi_general (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))
    (fun q => ⟨markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q.val q.property depth (tags q)⟩),
    ←product_map_nat_cast]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_ENTIRE_fixed_child_tag_source_scalar_lift fuel vertices frame marks ret outer children q.val q.property depth (tags q)

end ALLActualFixedChildTagFibers
end ReducibleFlow.Formal


/-! Actual recursive native child tags and the parent-histogram M convolution. -/
namespace ReducibleFlow.Formal
open Classical
universe u

/-- A full exit tag is present exactly on the actual fresh-return column. -/
noncomputable def markedTowerReturnedColumnFullTagLabels {A : Type u}
    (shot : Option A → Prop) (freshAbsent : ¬shot none) (depth : Nat) :
    LabelIso ({a : A // shot (some a)} → Fin depth)
      {tag : Option A → Option (Fin depth) // ∀ a,shot a ↔ tag a≠none} where
  forward tag := ⟨fun a => match a with
    | none => none
    | some a => if yes : shot (some a) then some (tag ⟨a,yes⟩) else none,by
      intro a
      cases a with
      | none => exact ⟨fun yes => False.elim (freshAbsent yes),fun yes => False.elim (yes rfl)⟩
      | some a =>
        by_cases yes : shot (some a)
        · simp only [dite_eq_left yes]; exact ⟨fun _ => Option.some_ne_none _,fun _ => yes⟩
        · simp only [dite_eq_right yes]; exact ⟨fun hit => False.elim (yes hit),fun hit => False.elim (hit rfl)⟩⟩
  backward tag a := markedTowerPresentParentTag depth (tag.val (some a.val)) ((tag.property _).mp a.property)
  left_inverse := by
    intro tag
    funext a
    apply Option.some.inj
    exact (marked_tower_ENTIRE_present_parent_tag depth _ _).trans (by simp only [dite_eq_left a.property])
  right_inverse := by
    intro tag
    apply Subtype.ext
    funext a
    cases a with
    | none =>
      apply Eq.symm
      apply Classical.byContradiction
      intro present
      exact freshAbsent ((tag.property none).mpr present)
    | some a =>
      by_cases yes : shot (some a)
      · simp only [dite_eq_left yes]
        exact marked_tower_ENTIRE_present_parent_tag depth _ _
      · simp only [dite_eq_right yes]
        apply Eq.symm
        apply Classical.byContradiction
        intro present
        exact yes ((tag.property _).mpr present)

section ActualChildNativeTags
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)

abbrev MarkedTowerFiniteALLChildShooterTags :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q.val q.property → Fin (depth+1)

noncomputable def markedTowerFiniteALLChildShooterTagsListing :
    FiniteListing (MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) (fun q =>
    generalPiListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property)
      (fun _ => finListing (depth+1)))

abbrev MarkedTowerFiniteALLChildNativeFullTags :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    {tag : Option (SelfcoreTowerCell frame.owner q.val) → Option (Fin (depth+1)) //
      ∀ a,markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q.val q.property) a none ↔ tag a≠none}

noncomputable def markedTowerFiniteALLChildNativeFullTagsListing :
    FiniteListing (MarkedTowerFiniteALLChildNativeFullTags fuel vertices frame marks children depth) :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) (fun q =>
    subtypeListing (generalPiListing (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (fun _ => optionListing (finListing (depth+1)))) _)

noncomputable def markedTowerFiniteALLChildNativeFullTagLabels :
    LabelIso (MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth)
      (MarkedTowerFiniteALLChildNativeFullTags fuel vertices frame marks children depth) :=
  dependentPiFiberwiseLabels _ _ (fun q => markedTowerReturnedColumnFullTagLabels
    (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q.val q.property) a none)
    (marked_tower_finite_root_ENTIRE_child_none_loopless fuel vertices frame marks children q.val q.property) (depth+1))

noncomputable def markedTowerFiniteALLChildTagPrefixHistogram
    (tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) (i : Fin depth) : Nat :=
  ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
    (tagFiberListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property)
      (tags q) i.castSucc).elements.length)).sum

end ActualChildNativeTags

section FixedChildNativeSourceFiber
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)

noncomputable def markedTowerFiniteRoutedCellsShooterTags
    (cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q) :
    MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth :=
  fun q => markedTowerFiniteRoutedCellTag fuel vertices frame marks ret outer children depth q.val q.property (cells q.val)

noncomputable def markedTowerFiniteFixedALLChildTagCellsListing
    (tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) :=
  subtypeListing (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
    (fun cells => markedTowerFiniteRoutedCellsShooterTags fuel vertices frame marks ret outer children depth cells=tags)

noncomputable def markedTowerFiniteFixedALLChildTagCellsLabels
    (tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) :
    LabelIso
      {cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q //
        markedTowerFiniteRoutedCellsShooterTags fuel vertices frame marks ret outer children depth cells=tags}
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q.val q.property depth //
          source.val.2=tags q}) where
  forward cells q := ⟨(markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q.val q.property).forward (cells.val q.val),
    congrFun cells.property q⟩
  backward sources := ⟨fun q => if fat : MarkedTowerPhysicalCellFat frame q then
      (markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q fat).backward (sources ⟨q,fat⟩).val
    else (markedTowerFiniteRoutedThinCellLabels fuel vertices frame marks ret outer children depth q fat).backward
      (markedTowerFiniteReturnedSingletonCellSources fuel vertices frame marks ret outer children q fat),by
    funext q
    change (markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q.val q.property).forward
      (if fat : MarkedTowerPhysicalCellFat frame q.val then
        (markedTowerFiniteRoutedFatCellLabels fuel vertices frame marks ret outer children depth q.val fat).backward (sources ⟨q.val,fat⟩).val
       else _) |>.val.2 = tags q
    simp only [dite_eq_left q.property,LabelIso.right_inverse]
    exact (sources q).property⟩
  left_inverse := by
    intro cells
    apply Subtype.ext
    funext q
    by_cases fat : MarkedTowerPhysicalCellFat frame q
    · simp only [dite_eq_left fat,LabelIso.left_inverse]
    · simp only [dite_eq_right fat]
      apply label_iso_injective (markedTowerFiniteRoutedThinCellLabels fuel vertices frame marks ret outer children depth q fat)
      rw [LabelIso.right_inverse]
      exact (marked_tower_finite_returned_ENTIRE_singleton_cell_source_unique fuel vertices frame marks ret outer children q fat _).symm
  right_inverse := by
    intro sources
    funext q
    apply Subtype.ext
    simp only [dite_eq_left q.property,LabelIso.right_inverse]

noncomputable def markedTowerFiniteRoutedCellsTagPartitionLabels :
    LabelIso (∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q)
      (Sigma (fun tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth =>
        {cells : ∀ q,MarkedTowerFiniteRoutedSourceCell fuel vertices frame marks ret outer depth children q //
          markedTowerFiniteRoutedCellsShooterTags fuel vertices frame marks ret outer children depth cells=tags})) where
  forward cells := ⟨markedTowerFiniteRoutedCellsShooterTags fuel vertices frame marks ret outer children depth cells,⟨cells,rfl⟩⟩
  backward data := data.snd.val
  left_inverse _ := rfl
  right_inverse := by
    rintro ⟨tags,cells,same⟩
    cases same
    rfl

noncomputable def markedTowerFiniteChildTagHardResidualCoefficient (hist : Fin depth → Nat)
    (tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) : Nat :=
  if ∀ i,markedTowerFiniteALLChildTagPrefixHistogram fuel vertices frame marks children depth tags i≤hist i then
    numericColorPopulationCoefficient (markedTowerFiniteHardShootersListing frame marks ret outer).elements.length
      (finListing depth).elements (fun i => hist i-markedTowerFiniteALLChildTagPrefixHistogram fuel vertices frame marks children depth tags i)
  else 0

theorem marked_tower_finite_ENTIRE_parent_histogram_child_native_tag_scalar_convolution
    (hist : Fin depth → Nat) :
    (finiteCardinality ⟨markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer children depth hist⟩ : Int)=
      ((markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks children depth).elements.map (fun tags =>
        (markedTowerFiniteChildTagHardResidualCoefficient fuel vertices frame marks ret outer children depth hist tags : Int)*
          markedTowerFiniteALLChildFixedTagScalarProduct fuel vertices frame marks ret outer children depth tags)).sum := by
  have counted := marked_tower_finite_ENTIRE_whole_source_parent_histogram_hard_child_convolution fuel vertices frame marks ret outer children depth hist
  rw [counted,←sum_map_nat_cast]
  let tags := markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks children depth
  let fibers := markedTowerFiniteFixedALLChildTagCellsListing fuel vertices frame marks ret outer children depth
  let weight := fun tag => (markedTowerFiniteChildTagHardResidualCoefficient fuel vertices frame marks ret outer children depth hist tag : Int)
  have grouped := weighted_sum_relabel_integer
    (markedTowerFiniteRoutedCoveredCellsListing fuel vertices frame marks ret outer depth children)
    (sigmaListing tags fibers) (markedTowerFiniteRoutedCellsTagPartitionLabels fuel vertices frame marks ret outer children depth)
    (fun cells => (markedTowerFiniteParentHistogramHardResidualCoefficient fuel vertices frame marks ret outer children depth hist cells : Int))
    (fun data => weight data.fst) (by intro cells; rfl)
  refine grouped.trans ?_
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  have const := finite_listing_constant_integer (fibers tag) (weight tag)
  have labels := markedTowerFiniteFixedALLChildTagCellsLabels fuel vertices frame marks ret outer children depth tag
  have size := cardinality_bijection ⟨fibers tag⟩
    ⟨markedTowerFiniteALLChildFixedTagSourcesListing fuel vertices frame marks ret outer children depth tag⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have lift := (marked_tower_finite_ENTIRE_ALL_child_fixed_tag_source_inverse_and_scalar_product fuel vertices frame marks ret outer children depth tag).2.2
  exact const.trans (by
    rw [size,lift])

end FixedChildNativeSourceFiber
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}
section CompatibleNativeTaggedChildren
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (depth : Nat)

/-- ALL actual native children with full tags on their decoded fresh columns.
The original internal-cell compatibility guard is retained. -/
abbrev MarkedTowerFiniteCompatibleALLChildNativeFullTags :=
  Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
      MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
    MarkedTowerFiniteALLChildNativeFullTags fuel vertices frame marks children.val depth)

noncomputable def markedTowerFiniteCompatibleALLChildNativeFullTagsListing :
    FiniteListing (MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks depth) :=
  sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks) (fun children =>
    markedTowerFiniteALLChildNativeFullTagsListing fuel vertices frame marks children.val depth)

noncomputable def markedTowerFiniteCompatibleALLChildNativeFullTagLabels :
    LabelIso
      (Sigma (fun children : {children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks //
          MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children} =>
        MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children.val depth))
      (MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks depth) :=
  sigmaFiberwiseLabels _ _ (fun children => markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks children.val depth)

theorem marked_tower_finite_ENTIRE_ALL_child_native_full_tag_inverse_and_graph_coordinates :
    let labels := markedTowerFiniteCompatibleALLChildNativeFullTagLabels fuel vertices frame marks depth
    (∀ children,labels.backward (labels.forward children)=children) ∧
    (∀ children,labels.forward (labels.backward children)=children) ∧
    (∀ children, (labels.forward children).fst=children.fst) ∧
    (∀ children q a,((labels.forward children).snd q).val (some a.val)=some (children.snd q a)) := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,fun _ => rfl,?_⟩
  intro children q a
  change (if yes : markedTowerPhysicalTreeRelation
      (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children.fst.val q.val q.property) (some a.val) none
    then some (children.snd q ⟨a.val,yes⟩) else none)=some (children.snd q a)
  simp only [dite_eq_left a.property]

end CompatibleNativeTaggedChildren
section NativeTaggedHistogramCensus
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
variable (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat)

noncomputable def markedTowerFiniteNativeFULLKeyChildTagResidual
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) : Nat :=
  if ∀ i,markedTowerFiniteALLChildTagPrefixHistogram fuel vertices frame marks children depth tags i≤hist i then
    numericColorPopulationCoefficient (key.2.val-levelChildDegreeWordShots key.1) (finListing depth).elements
      (fun i => hist i-markedTowerFiniteALLChildTagPrefixHistogram fuel vertices frame marks children depth tags i)
  else 0

noncomputable def markedTowerFiniteNativeFULLKeyFixedChildTagLiftProduct
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) : Int :=
  ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
    let input := key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward q)
    if (∃ a,tags q a≠Fin.last depth) ↔ input.2=true then
      standaloneSelfcoreLift (input.1.val-bitValue input.2)
        (markedTowerFullExitSignaturePrefix depth (fun i =>
          (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property) (tags q) i).val))
        (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property) (tags q) (Fin.last depth)).val
    else 0)).prod

noncomputable def markedTowerFiniteNativeFULLKeyChildFullTagWeight
    (data : MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks depth) : Int :=
  let tags := (markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks data.fst.val depth).backward data.snd
  (markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key depth hist data.fst.val tags : Int)*
    markedTowerFiniteNativeFULLKeyFixedChildTagLiftProduct fuel vertices frame marks indexing key depth data.fst.val tags

/-- The compatible recursive native-child stock supplies its own full tags.
Only the hard shooters have an independent tag multinomial. -/
noncomputable def markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus : Int :=
  ((markedTowerFiniteCompatibleALLChildNativeFullTagsListing fuel vertices frame marks depth).elements.map
    (markedTowerFiniteNativeFULLKeyChildFullTagWeight fuel vertices frame marks indexing key depth hist)).sum

theorem marked_tower_finite_ENTIRE_parent_histogram_FULL_key_native_child_tag_weight
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key})
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (tags : MarkedTowerFiniteALLChildShooterTags fuel vertices frame marks children depth) :
    (markedTowerFiniteChildTagHardResidualCoefficient fuel vertices frame marks ret outer.val children depth hist tags : Int)*
      markedTowerFiniteALLChildFixedTagScalarProduct fuel vertices frame marks ret outer.val children depth tags=
    (markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key depth hist children tags : Int)*
      markedTowerFiniteNativeFULLKeyFixedChildTagLiftProduct fuel vertices frame marks indexing key depth children tags := by
  have residual : markedTowerFiniteChildTagHardResidualCoefficient fuel vertices frame marks ret outer.val children depth hist tags=
      markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key depth hist children tags := by
    unfold markedTowerFiniteChildTagHardResidualCoefficient markedTowerFiniteNativeFULLKeyChildTagResidual
    rw [marked_tower_finite_ENTIRE_FULL_key_hard_shooter_count frame marks ret indexing key outer]
  rw [residual]
  apply congrArg (fun value : Int => (markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key depth hist children tags : Int)*value)
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  change (if (∃ a,tags q a≠Fin.last depth) ↔ levelActualReturnShot outer.val.val (ret.map frame.owner) q.val=true then _ else 0)=_
  rw [marked_tower_finite_returned_ENTIRE_FULL_key_cell_shot frame marks ret indexing key outer q.val q.property,
    marked_tower_finite_returned_ENTIRE_FULL_key_cell_degree frame marks ret indexing key outer q.val q.property]

theorem marked_tower_finite_ENTIRE_compatible_parent_histogram_native_child_tag_census
    (outer : {outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner) //
      levelActualNamedChildInputKey frame.vertices indexing outer=key}) :
    (finiteCardinality ⟨sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks)
      (fun children => markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer.val children.val depth hist)⟩ : Int)=
      markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus fuel vertices frame marks indexing key depth hist := by
  let children := markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks
  rw [cardinality_sigma children (fun child =>
    ⟨markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer.val child.val depth hist⟩),←sum_map_nat_cast]
  unfold markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus markedTowerFiniteCompatibleALLChildNativeFullTagsListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child _
  have counted := marked_tower_finite_ENTIRE_parent_histogram_child_native_tag_scalar_convolution fuel vertices frame marks ret outer.val child.val depth hist
  refine counted.trans ?_
  have numeric := congrArg List.sum (List.map_congr_left
    (l := (markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks child.val depth).elements)
    (fun tags _ => marked_tower_finite_ENTIRE_parent_histogram_FULL_key_native_child_tag_weight fuel vertices frame marks ret indexing key depth hist outer child.val tags))
  refine numeric.trans ?_
  exact weighted_sum_relabel_integer
    (markedTowerFiniteALLChildShooterTagsListing fuel vertices frame marks child.val depth)
    (markedTowerFiniteALLChildNativeFullTagsListing fuel vertices frame marks child.val depth)
    (markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks child.val depth)
    (fun tags => (markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key depth hist child.val tags : Int)*
      markedTowerFiniteNativeFULLKeyFixedChildTagLiftProduct fuel vertices frame marks indexing key depth child.val tags)
    (fun tags => markedTowerFiniteNativeFULLKeyChildFullTagWeight fuel vertices frame marks indexing key depth hist ⟨child,tags⟩)
    (by intro tags; simp only [markedTowerFiniteNativeFULLKeyChildFullTagWeight,LabelIso.left_inverse])

end NativeTaggedHistogramCensus
end ReducibleFlow.Formal
