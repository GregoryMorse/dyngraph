module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart02
import all TowerOriginalIndependentPhysicalGraftPart02

@[expose] public section

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false


namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}
section NativeTaggedHistogramCensus
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
variable (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat)

theorem marked_tower_finite_ENTIRE_parent_histogram_native_M_child_full_tag_factorization
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)) :
    (finiteCardinality ⟨markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel vertices frame marks ret indexing key depth hist⟩ : Int)=
      (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int)*
        markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus fuel vertices frame marks indexing key depth hist := by
  let outers := markedTowerFiniteReturnedNativeOuterFULLKeyListing frame marks ret indexing key
  have counted := cardinality_sigma outers (fun outer =>
    ⟨sigmaListing (markedTowerFiniteRootIndependentChildrenListing fuel vertices frame marks) (fun child =>
      markedTowerFiniteWholeSourceParentHistogramListing fuel vertices frame marks ret outer.val child.val depth hist)⟩)
    ⟨markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel vertices frame marks ret indexing key depth hist⟩
  refine (congrArg (fun n : Nat => (n : Int)) counted).trans ?_
  rw [←sum_map_nat_cast]
  have terms := congrArg List.sum (List.map_congr_left (l := outers.elements) (fun outer _ =>
    marked_tower_finite_ENTIRE_compatible_parent_histogram_native_child_tag_census fuel vertices frame marks ret indexing key depth hist outer))
  refine terms.trans ?_
  rw [finite_listing_constant_integer]
  rw [marked_tower_finite_returned_ENTIRE_FULL_key_native_outer_count frame marks ret indexing key colors,Int.mul_comm]

end NativeTaggedHistogramCensus

section WholeNativeTaggedHistogramJoin
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (ret : Option C) (header : C) (root : frame.entry frame.root=header)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
variable (depth : Nat) (fresh : C) (returned : ret=some fresh) (hist : Fin depth → Nat)

include root returned in
theorem marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_ALL_child_full_tag_census
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)) :
    let labels := markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel vertices frame marks ret header root indexing key depth fresh returned hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    (finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks ret header indexing key depth fresh hist⟩ : Int)=
      (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int)*
        markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus fuel vertices frame marks indexing key depth hist := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  let labels := markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel vertices frame marks ret header root indexing key depth fresh returned hist
  have counted := cardinality_bijection
    ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks ret header indexing key depth fresh hist⟩
    ⟨markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel vertices frame marks ret indexing key depth hist⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (congrArg (fun n : Nat => (n : Int)) counted).trans
    (marked_tower_finite_ENTIRE_parent_histogram_native_M_child_full_tag_factorization fuel vertices frame marks ret indexing key depth hist colors)

end WholeNativeTaggedHistogramJoin
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerReturnedColumnFullTagStratumLabels {A : Type u}
    (shot : Option A → Prop) (freshAbsent : ¬shot none) (depth : Nat)
    (tag : {tag : Option A → Option (Fin depth) // ∀ a,shot a ↔ tag a≠none}) (i : Fin depth) :
    LabelIso
      {a : {a : A // shot (some a)} // (markedTowerReturnedColumnFullTagLabels shot freshAbsent depth).backward tag a=i}
      {a : Option A // tag.val a=some i} where
  forward a := ⟨some a.val.val,by
    have present := marked_tower_ENTIRE_present_parent_tag depth (tag.val (some a.val.val)) ((tag.property _).mp a.val.property)
    exact present.symm.trans (congrArg some a.property)⟩
  backward := by
    rintro ⟨a,agree⟩
    cases a with
    | none =>
      have present : tag.val none≠none := by rw [agree]; exact Option.some_ne_none _
      exact False.elim (freshAbsent ((tag.property none).mpr present))
    | some v =>
      have present : tag.val (some v)≠none := by rw [agree]; exact Option.some_ne_none _
      let shooter : {a : A // shot (some a)} := ⟨v,(tag.property _).mpr present⟩
      exact ⟨shooter,Option.some.inj ((marked_tower_ENTIRE_present_parent_tag depth (tag.val (some v)) present).trans agree)⟩

  left_inverse := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inverse := by
    rintro ⟨a,agree⟩
    apply Subtype.ext
    cases a with
    | none =>
      have present : tag.val none≠none := by rw [agree]; exact Option.some_ne_none _
      exact False.elim (freshAbsent ((tag.property none).mpr present))
    | some v => rfl


section ActualChildPhysicalFullSignature
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (tags : MarkedTowerFiniteALLChildNativeFullTags fuel vertices frame marks children depth)

noncomputable def markedTowerFiniteActualChildNativeFullSignature
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) (i : Fin (depth+1)) : Nat :=
  (tagFiberListing (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) (tags q).val (some i)).elements.length

theorem marked_tower_finite_ENTIRE_child_native_full_tag_actual_physical_signature
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) (i : Fin (depth+1)) :
    (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property)
      ((markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks children depth).backward tags q) i).val=
      markedTowerFiniteActualChildNativeFullSignature fuel vertices frame marks children depth tags q i := by
  let labels := markedTowerReturnedColumnFullTagStratumLabels
    (fun a => markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q.val q.property) a none)
    (marked_tower_finite_root_ENTIRE_child_none_loopless fuel vertices frame marks children q.val q.property) (depth+1) (tags q) i
  have size := bijection_listing_length
    (tagFiberListing (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q.val q.property)
      ((markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks children depth).backward tags q) i)
    (tagFiberListing (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) (tags q).val (some i))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact size

theorem marked_tower_finite_ENTIRE_ALL_child_native_full_tag_actual_prefix_histogram (i : Fin depth) :
    markedTowerFiniteALLChildTagPrefixHistogram fuel vertices frame marks children depth
      ((markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks children depth).backward tags) i=
      ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
        markedTowerFiniteActualChildNativeFullSignature fuel vertices frame marks children depth tags q i.castSucc)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_ENTIRE_child_native_full_tag_actual_physical_signature fuel vertices frame marks children depth tags q i.castSucc

end ActualChildPhysicalFullSignature

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u
section ActualNativeSignatureArithmetic
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
variable (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat)

noncomputable def markedTowerFiniteActualChildFullSignaturePrefixSum
    (data : MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks depth) (i : Fin depth) : Nat :=
  ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
    markedTowerFiniteActualChildNativeFullSignature fuel vertices frame marks data.fst.val depth data.snd q i.castSucc)).sum

noncomputable def markedTowerFiniteActualChildFullSignatureHardResidual
    (data : MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks depth) : Nat :=
  if ∀ i,markedTowerFiniteActualChildFullSignaturePrefixSum fuel vertices frame marks depth data i≤hist i then
    numericColorPopulationCoefficient (key.2.val-levelChildDegreeWordShots key.1) (finListing depth).elements
      (fun i => hist i-markedTowerFiniteActualChildFullSignaturePrefixSum fuel vertices frame marks depth data i)
  else 0

noncomputable def markedTowerFiniteActualChildFullSignatureLiftProduct
    (data : MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks depth) : Int :=
  ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
    let input := key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward q)
    let signature := markedTowerFiniteActualChildNativeFullSignature fuel vertices frame marks data.fst.val depth data.snd q
    let inherited := markedTowerFullExitSignaturePrefix depth signature
    if (0<inherited ↔ input.2=true) then
      standaloneSelfcoreLift (input.1.val-bitValue input.2) inherited (signature (Fin.last depth)) else 0)).prod

noncomputable def markedTowerFiniteActualChildFullSignatureHistogramCensus : Int :=
  ((markedTowerFiniteCompatibleALLChildNativeFullTagsListing fuel vertices frame marks depth).elements.map (fun data =>
    (markedTowerFiniteActualChildFullSignatureHardResidual fuel vertices frame marks key depth hist data : Int)*
      markedTowerFiniteActualChildFullSignatureLiftProduct fuel vertices frame marks indexing key depth data)).sum

theorem marked_tower_finite_ENTIRE_native_child_full_tag_weight_actual_signature_arithmetic
    (data : MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks depth) :
    markedTowerFiniteNativeFULLKeyChildFullTagWeight fuel vertices frame marks indexing key depth hist data=
      (markedTowerFiniteActualChildFullSignatureHardResidual fuel vertices frame marks key depth hist data : Int)*
        markedTowerFiniteActualChildFullSignatureLiftProduct fuel vertices frame marks indexing key depth data := by
  let tags := (markedTowerFiniteALLChildNativeFullTagLabels fuel vertices frame marks data.fst.val depth).backward data.snd
  have histSame : markedTowerFiniteALLChildTagPrefixHistogram fuel vertices frame marks data.fst.val depth tags=
      markedTowerFiniteActualChildFullSignaturePrefixSum fuel vertices frame marks depth data :=
    funext (marked_tower_finite_ENTIRE_ALL_child_native_full_tag_actual_prefix_histogram fuel vertices frame marks data.fst.val depth data.snd)
  have residual : markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key depth hist data.fst.val tags=
      markedTowerFiniteActualChildFullSignatureHardResidual fuel vertices frame marks key depth hist data := by
    unfold markedTowerFiniteNativeFULLKeyChildTagResidual markedTowerFiniteActualChildFullSignatureHardResidual
    rw [histSame]
  change (markedTowerFiniteNativeFULLKeyChildTagResidual fuel vertices frame marks key depth hist data.fst.val tags : Int)*_=_
  rw [residual]
  apply congrArg (fun value : Int => (markedTowerFiniteActualChildFullSignatureHardResidual fuel vertices frame marks key depth hist data : Int)*value)
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  have signature : (fun i => (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks data.fst.val q.val q.property)
      (tags q) i).val)=markedTowerFiniteActualChildNativeFullSignature fuel vertices frame marks data.fst.val depth data.snd q :=
    funext (marked_tower_finite_ENTIRE_child_native_full_tag_actual_physical_signature fuel vertices frame marks data.fst.val depth data.snd q)
  have nonempty := selection_size_positive_iff_exists (markedTowerFiniteRootCellShootersListing fuel vertices frame marks data.fst.val q.val q.property)
    (fun a => tags q a≠Fin.last depth)
  rw [←selection_size_listing,marked_tower_ENTIRE_shooter_FULL_tag_prefix,signature] at nonempty
  change (if (∃ a,tags q a≠Fin.last depth) ↔ (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward q)).2=true then
    standaloneSelfcoreLift ((key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward q)).1.val-
      bitValue (key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward q)).2)
      (markedTowerFullExitSignaturePrefix depth (fun i => (colorPopulationVector
        (markedTowerFiniteRootCellShootersListing fuel vertices frame marks data.fst.val q.val q.property) (tags q) i).val))
      (colorPopulationVector (markedTowerFiniteRootCellShootersListing fuel vertices frame marks data.fst.val q.val q.property) (tags q) (Fin.last depth)).val else 0)=_
  rw [signature,congrFun signature (Fin.last depth)]
  simp only [nonempty]

theorem marked_tower_finite_ENTIRE_native_child_full_tag_census_actual_signature_arithmetic :
    markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus fuel vertices frame marks indexing key depth hist=
      markedTowerFiniteActualChildFullSignatureHistogramCensus fuel vertices frame marks indexing key depth hist := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  exact marked_tower_finite_ENTIRE_native_child_full_tag_weight_actual_signature_arithmetic fuel vertices frame marks indexing key depth hist data

end ActualNativeSignatureArithmetic
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u
/-- Specialization to the original domain derives the frame, fuel, FULL key,
minimum-exit tags and histogram before invoking the recursive native census. -/
theorem marked_tower_original_ancestor_ENTIRE_actual_histogram_native_M_ALL_child_full_tag_census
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
      (finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
        parent.header indexing key d none hist⟩ : Int)=
        (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
          markedTowerFiniteActualChildFullSignatureHistogramCensus fuel parent.vertices frame parent.marks indexing key d hist := by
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
  refine ⟨⟨original,rfl,rfl,labels.left_inverse original⟩,labels.right_inverse,?_⟩
  have count := (marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_ALL_child_full_tag_census fuel parent.vertices frame parent.marks
    (some none) parent.header node.property.1 indexing key d none rfl hist recovered.fst.property.2).2.2
  rw [marked_tower_finite_ENTIRE_native_child_full_tag_census_actual_signature_arithmetic] at count
  exact count

end ReducibleFlow.Formal

/-! FR475 actual returned-child compatibility and independent full-signature census. -/

namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_physical_ENTIRE_own_return_survivors_and_row
    {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header fresh : C) (marks : C → Prop)
    (body : MarkedTowerPhysicalTreeBodyAdmissible code)
    (pins : markedTowerPhysicalTreePins code header marks)
    (native : MarkedTowerPhysicalTreeNativeLevels code marks (some fresh)) :
    Strong (inducedRelation (markedTowerPhysicalTreeRelation code) (fun a => a≠fresh)) ∧
      (∀ a,markedTowerPhysicalTreeRelation code fresh a ↔ a=header) := by
  cases code with
  | node frame sources children =>
    let data := markedTowerPhysicalTreeInflationData vertices frame sources children body
    let seeds := fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q)
    let outer : LevelMarkedFlatGraph frame.quotient frame.root seeds (some (frame.owner fresh)) :=
      ⟨frame.outer.val,native.1⟩
    have singleton := marked_tower_physical_native_return_ENTIRE_singleton frame marks fresh native.1
    have entry : frame.entry (frame.owner fresh)=fresh := singleton _ (frame.entryIn _)
    have graph := marked_tower_physical_tree_ENTIRE_independent_inflation vertices frame sources children body
    have survivor := selfcore_native_physical_return_expansion_survivors_strong frame.entryIn frame.root
      (frame.owner fresh) seeds outer data (by intro a same; exact (singleton a same).trans entry.symm)
    have row := selfcore_native_physical_return_expansion_sole_exit frame.entryIn frame.root
      (frame.owner fresh) seeds outer data (by intro a same; exact (singleton a same).trans entry.symm)
    rw [entry,graph] at survivor row
    exact ⟨survivor,fun a => (row a).trans (by rw [pins.1])⟩

noncomputable def markedTowerFiniteActualReturnedChildGraph
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (point : C) (marks : Option C → Prop)
    (finite : MarkedTowerFiniteIndependentNativePopulation fuel (optionListing vertices) (some point) marks (some none)) :
    SelfcoreTowerReturnGraph C point := by
  let code := markedTowerFinitePhysicalCodesDecode fuel (optionListing vertices) finite.val
  let original := markedTowerFiniteReturnedNativeToOriginal fuel (optionListing vertices) (some point) marks (some none) finite
  have physical := marked_tower_physical_ENTIRE_own_return_survivors_and_row (optionListing vertices) code
    (some point) none marks finite.property.2.1 finite.property.2.2.2.1 finite.property.1
  let labels := someNonrootLabels C
  let iso : GraphIso (fun a b : C => markedTowerPhysicalTreeRelation code (some a) (some b))
      (inducedRelation (markedTowerPhysicalTreeRelation code) (fun a => a≠none)) :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,fun _ _ => Iff.rfl⟩
  exact ⟨original.val.val,graph_iso_strong iso.symm physical.1,
    fun a => (physical.2 (some a)).trans ⟨Option.some.inj,congrArg some⟩⟩

section ChildCompatibility
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)

noncomputable def markedTowerFiniteActualNativeChildReturnGraph
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    SelfcoreTowerReturnGraph (SelfcoreTowerCell frame.owner q) ⟨frame.entry q,frame.entryIn q⟩ :=
  markedTowerFiniteActualReturnedChildGraph fuel (subtypeListing vertices (fun a => frame.owner a=q))
    ⟨frame.entry q,frame.entryIn q⟩ (markedTowerFiniteNativeChildMarks frame marks q) (children ⟨q,fat⟩)

theorem marked_tower_finite_ENTIRE_native_child_body_core
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) :
    CoreSelfcoreShape (selfcoreMarkedReturnBodyState (subtypeListing vertices (fun a => frame.owner a=q))
      ⟨frame.entry q,frame.entryIn q⟩ (markedTowerFiniteActualNativeChildReturnGraph fuel vertices frame marks children q fat)
      (fun a => marks a.val)) := by
  apply selfcore_actual_return_core_acceptance_derives_native_body_core
  let child := children ⟨q,fat⟩
  let original := markedTowerFiniteReturnedNativeToOriginal fuel
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q)))
    (some ⟨frame.entry q,frame.entryIn q⟩) (markedTowerFiniteNativeChildMarks frame marks q) (some none) child
  intro S e descent outside clean
  have same : (markedTowerFiniteActualNativeChildReturnGraph fuel vertices frame marks children q fat).graph.val=
      original.val.val.val := by
    unfold markedTowerFiniteActualNativeChildReturnGraph markedTowerFiniteActualReturnedChildGraph
    rfl
  change HierarchyDescent (markedTowerFiniteActualNativeChildReturnGraph fuel vertices frame marks children q fat).graph.val
    (fun _ => True) (some ⟨frame.entry q,frame.entryIn q⟩) S e at descent
  rw [same] at descent
  apply original.val.property.2 S e descent outside
  intro a member marked
  apply clean a member
  cases a with
  | none => exact marked
  | some a => exact marked

theorem marked_tower_finite_ENTIRE_child_compatibility_iff_fat_mark_population :
    MarkedTowerFiniteRootChildrenSpec fuel vertices frame marks children ↔
      ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q := by
  constructor
  · intro compatible q fat
    apply Classical.byContradiction
    intro absent
    have proper : q≠frame.root := by
      intro same
      obtain ⟨a,b,ha,hb,ne⟩ := fat
      exact ne ((frame.singletonRoot a (ha.trans same)).trans (frame.singletonRoot b (hb.trans same)).symm)
    obtain ⟨a,single⟩ := compatible.2.2 q proper (fun a => frame.owner a=q) (frame.entry q) .self
      (fun a member marked => absent ⟨a,marked,member⟩)
    obtain ⟨x,y,hx,hy,ne⟩ := fat
    exact ne (((Iff.of_eq (congrFun single x)).mp hx).trans ((Iff.of_eq (congrFun single y)).mp hy).symm)
  · intro populated
    refine ⟨?_,?_,?_⟩
    · intro q fat
      let returned := markedTowerFiniteActualNativeChildReturnGraph fuel vertices frame marks children q fat
      exact (selfcoreTowerReturnBodyGraph (subtypeListing vertices (fun a => frame.owner a=q)) returned).property
    · intro q fat a
      exact (markedTowerFiniteActualNativeChildReturnGraph fuel vertices frame marks children q fat).returnRow a
    · intro q proper S e descent clean
      by_cases fat : MarkedTowerPhysicalCellFat frame q
      · rcases descent_top_or_outside descent with ⟨same,_⟩ | outside
        · obtain ⟨a,marked,member⟩ := populated q fat
          exact False.elim (clean a (same.symm ▸ member) marked)
        · let point : SelfcoreTowerCell frame.owner q := ⟨frame.entry q,frame.entryIn q⟩
          obtain ⟨member,native⟩ := selfcore_physical_cell_hierarchy_descents_native_subtype vertices point e descent
          have relation : inducedRelation (markedTowerPhysicalTreeInternal frame
              (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children)) (fun a => frame.owner a=q)=
              (fun a b : SelfcoreTowerCell frame.owner q =>
                markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) (some b)) := by
            funext a b
            exact propext (marked_tower_physical_tree_internal_ALL_cell_edges frame _ q fat a b)
          rw [relation] at native
          obtain ⟨a,single⟩ := marked_tower_finite_ENTIRE_native_child_body_core fuel vertices frame marks children q fat
            (fun a => S a.val) ⟨e,member⟩ native outside (fun a inside => clean a.val inside)
          refine ⟨a.val,?_⟩
          funext b
          apply propext
          constructor
          · intro inside
            exact congrArg Subtype.val ((Iff.of_eq (congrFun single ⟨b,descent_subset descent b inside⟩)).mp inside)
          · intro same
            subst b
            exact (Iff.of_eq (congrFun single a)).mpr rfl
      · have member : S e := by
          cases descent with
          | self => exact frame.entryIn q
          | child _ _ _ inside _ => exact inside
        refine ⟨e,?_⟩
        funext a
        apply propext
        constructor
        · intro inside
          apply Classical.byContradiction
          intro different
          exact fat ⟨a,e,descent_subset descent a inside,descent_subset descent e member,different⟩
        · intro same; exact same.symm ▸ member

end ChildCompatibility
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u
section IndependentChildSignatures
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (depth : Nat)

abbrev MarkedTowerFiniteIndependentChildNativeFullTag
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :=
  Sigma (fun child : MarkedTowerFiniteIndependentNativePopulation fuel
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) =>
    {tag : Option (SelfcoreTowerCell frame.owner q.val) → Option (Fin (depth+1)) //
      ∀ a,markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) child.val) a none ↔ tag a≠none})

noncomputable def markedTowerFiniteIndependentChildNativeFullTagListing
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    FiniteListing (MarkedTowerFiniteIndependentChildNativeFullTag fuel vertices frame marks depth q) :=
  sigmaListing (markedTowerFiniteIndependentNativePopulationListing fuel
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
    (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none))
    (fun _ => subtypeListing (generalPiListing (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (fun _ => optionListing (finListing (depth+1)))) _)

abbrev MarkedTowerFiniteIndependentALLChildNativeFullTags :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerFiniteIndependentChildNativeFullTag fuel vertices frame marks depth q

noncomputable def markedTowerFiniteIndependentALLChildNativeFullTagsListing :
    FiniteListing (MarkedTowerFiniteIndependentALLChildNativeFullTags fuel vertices frame marks depth) :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))
    (markedTowerFiniteIndependentChildNativeFullTagListing fuel vertices frame marks depth)

noncomputable def markedTowerFiniteCompatibleIndependentChildFullTagLabels
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) :
    LabelIso (MarkedTowerFiniteCompatibleALLChildNativeFullTags fuel vertices frame marks depth)
      (MarkedTowerFiniteIndependentALLChildNativeFullTags fuel vertices frame marks depth) where
  forward data q := ⟨data.fst.val q,data.snd q⟩
  backward data := ⟨⟨fun q => (data q).fst,
    (marked_tower_finite_ENTIRE_child_compatibility_iff_fat_mark_population fuel vertices frame marks _).mpr populated⟩,
    fun q => (data q).snd⟩
  left_inverse := by
    intro data
    apply Sigma.ext (Subtype.ext rfl)
    rfl
  right_inverse := by intro data; funext q; rfl

abbrev MarkedTowerFiniteIndependentChildFullSignature
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :=
  Fin (depth+1) → Fin ((optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length+1)

noncomputable def markedTowerFiniteIndependentChildFullSignatureListing
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    FiniteListing (MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :=
  generalPiListing (finListing (depth+1)) (fun _ =>
    finListing ((optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length+1))

noncomputable def markedTowerFiniteIndependentChildNativeFullSignature
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (data : MarkedTowerFiniteIndependentChildNativeFullTag fuel vertices frame marks depth q) :
    MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q :=
  fun i => colorPopulationVector (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) data.snd.val (some i)

noncomputable def markedTowerFiniteIndependentChildFullSignatureFiberListing
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :=
  subtypeListing (markedTowerFiniteIndependentChildNativeFullTagListing fuel vertices frame marks depth q)
    (fun data => markedTowerFiniteIndependentChildNativeFullSignature fuel vertices frame marks depth q data=signature)

/-- An actual returned graph/tag population count, still indexed by its physical
cell. This is the child coefficient to identify with production W. -/
noncomputable def markedTowerFiniteIndependentChildFullSignatureCount
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) : Nat :=
  finiteCardinality ⟨markedTowerFiniteIndependentChildFullSignatureFiberListing fuel vertices frame marks depth q signature⟩

theorem marked_tower_finite_ENTIRE_independent_child_signature_fiber_count
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :
    ((markedTowerFiniteIndependentChildNativeFullTagListing fuel vertices frame marks depth q).elements.map
      (fun data => if markedTowerFiniteIndependentChildNativeFullSignature fuel vertices frame marks depth q data=signature
        then (1 : Int) else 0)).sum=
      (markedTowerFiniteIndependentChildFullSignatureCount fuel vertices frame marks depth q signature : Int) := by
  have counted := finite_listing_constant_integer
    (markedTowerFiniteIndependentChildFullSignatureFiberListing fuel vertices frame marks depth q signature) 1
  rw [Int.one_mul] at counted
  exact (weighted_subtype_sum_integer
    (markedTowerFiniteIndependentChildNativeFullTagListing fuel vertices frame marks depth q) _ (fun _ => (1 : Int))).symm.trans counted

end IndependentChildSignatures

section NumericIndependentChildConvolution
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
variable (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat)

abbrev MarkedTowerFiniteIndependentALLChildFullSignatures :=
  ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
    MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q

noncomputable def markedTowerFiniteIndependentALLChildFullSignaturesListing :=
  generalPiListing (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame))
    (markedTowerFiniteIndependentChildFullSignatureListing vertices frame depth)

noncomputable def markedTowerFiniteIndependentSignatureHardResidual
    (signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices frame depth) : Nat :=
  let prefixCount := fun i : Fin depth => ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
    (fun q => (signatures q i.castSucc).val)).sum
  if ∀ i,prefixCount i≤hist i then
    numericColorPopulationCoefficient (key.2.val-levelChildDegreeWordShots key.1) (finListing depth).elements
      (fun i => hist i-prefixCount i)
  else 0

noncomputable def markedTowerFiniteIndependentSignatureLiftProduct
    (signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices frame depth) : Int :=
  ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
    let input := key.1 ((markedTowerPhysicalNativeFatChildIndexLabels frame indexing).backward q)
    let signature := fun i => (signatures q i).val
    let inherited := markedTowerFullExitSignaturePrefix depth signature
    if (0<inherited ↔ input.2=true) then
      standaloneSelfcoreLift (input.1.val-bitValue input.2) inherited (signature (Fin.last depth)) else 0)).prod

noncomputable def markedTowerFiniteIndependentChildSignatureHistogramConvolution : Int :=
  ((markedTowerFiniteIndependentALLChildFullSignaturesListing vertices frame depth).elements.map (fun signatures =>
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
      (markedTowerFiniteIndependentChildFullSignatureCount fuel vertices frame marks depth q (signatures q) : Int))).prod *
    ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
      markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))).sum

theorem marked_tower_finite_ENTIRE_compatible_child_signature_independent_convolution
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) :
    markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus fuel vertices frame marks indexing key depth hist=
      markedTowerFiniteIndependentChildSignatureHistogramConvolution fuel vertices frame marks indexing key depth hist := by
  rw [marked_tower_finite_ENTIRE_native_child_full_tag_census_actual_signature_arithmetic]
  let domain := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let stocks := markedTowerFiniteIndependentChildNativeFullTagListing fuel vertices frame marks depth
  let target := markedTowerFiniteIndependentChildFullSignatureListing vertices frame depth
  let signature := markedTowerFiniteIndependentChildNativeFullSignature fuel vertices frame marks depth
  let weight := fun signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices frame depth =>
    (markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
      markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures
  let labels := markedTowerFiniteCompatibleIndependentChildFullTagLabels fuel vertices frame marks depth populated
  have transport := weighted_sum_relabel_integer
    (markedTowerFiniteCompatibleALLChildNativeFullTagsListing fuel vertices frame marks depth)
    (markedTowerFiniteIndependentALLChildNativeFullTagsListing fuel vertices frame marks depth) labels
    (fun data => (markedTowerFiniteActualChildFullSignatureHardResidual fuel vertices frame marks key depth hist data : Int)*
      markedTowerFiniteActualChildFullSignatureLiftProduct fuel vertices frame marks indexing key depth data)
    (fun data => weight (fun q => signature q (data q))) (by intro data; rfl)
  refine transport.trans ?_
  have grouped := weighted_pi_tag_grouping_integer domain stocks target signature (fun _ _ => (1 : Int)) weight
  have ones : (domain.elements.map (fun _ => (1 : Int))).prod=1 := by
    induction domain.elements with
    | nil => rfl
    | cons a rest ih => simp only [List.map_cons,List.prod_cons,ih,Int.one_mul]
  simp only [ones,Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  apply congrArg (fun n : Int => n*weight signatures)
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact marked_tower_finite_ENTIRE_independent_child_signature_fiber_count fuel vertices frame marks depth q (signatures q)

end NumericIndependentChildConvolution
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_finite_ENTIRE_child_signature_census_with_exact_mark_guard
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus fuel vertices frame marks indexing key depth hist=
      if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
        markedTowerFiniteIndependentChildSignatureHistogramConvolution fuel vertices frame marks indexing key depth hist
      else 0 := by
  by_cases populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q
  · rw [if_pos populated]
    exact marked_tower_finite_ENTIRE_compatible_child_signature_independent_convolution
      fuel vertices frame marks indexing key depth hist populated
  · rw [if_neg populated]
    unfold markedTowerFiniteNativeFULLKeyChildFullTagHistogramCensus
    have zero := congrArg List.sum (List.map_congr_left
      (l := (markedTowerFiniteCompatibleALLChildNativeFullTagsListing fuel vertices frame marks depth).elements)
      (fun data _ => (show markedTowerFiniteNativeFULLKeyChildFullTagWeight fuel vertices frame marks indexing key depth hist data=0 from
        False.elim (populated ((marked_tower_finite_ENTIRE_child_compatibility_iff_fat_mark_population
          fuel vertices frame marks data.fst.val).mp data.fst.property)))))
    exact zero.trans (sum_map_zero_integer _)

theorem marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_independent_signature_convolution
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (ret : Option C) (header : C) (root : frame.entry frame.root=header)
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
    (depth : Nat) (fresh : C) (returned : ret=some fresh) (hist : Fin depth → Nat)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (ret.map frame.owner)) :
    let labels := markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel vertices frame marks ret header root indexing key depth fresh returned hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    (finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks ret header indexing key depth fresh hist⟩ : Int)=
      (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks ret key : Int)*
        (if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
          markedTowerFiniteIndependentChildSignatureHistogramConvolution fuel vertices frame marks indexing key depth hist else 0) := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  have counted := (marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_ALL_child_full_tag_census
    fuel vertices frame marks ret header root indexing key depth fresh returned hist colors).2.2
  rw [marked_tower_finite_ENTIRE_child_signature_census_with_exact_mark_guard] at counted
  exact counted

theorem marked_tower_finite_ENTIRE_compatible_node_derives_fat_mark_population
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (header : C) (marks : C → Prop) (ret : Option C)
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node}) :
    ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q := by
  have spec := (marked_tower_finite_returned_ENTIRE_local_compatibility_iff fuel vertices frame marks ret
    node.val.fst header node.property.1 node.val.snd.fst node.val.snd.snd).mp node.property
  exact (marked_tower_finite_ENTIRE_child_compatibility_iff_fat_mark_population fuel vertices frame marks node.val.snd.snd).mp spec.1

/-- Every original ancestor derives the exact mark guard. Its physical graph
histogram has the native M coefficient and independent child signature counts;
the protected whole graph/source inverse pair is retained. -/
theorem marked_tower_original_ancestor_ENTIRE_histogram_native_M_independent_child_signature_convolution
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
      (finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
        parent.header indexing key d none hist⟩ : Int)=
        (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
          markedTowerFiniteIndependentChildSignatureHistogramConvolution fuel parent.vertices frame parent.marks indexing key d hist := by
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
  refine ⟨⟨original,rfl,rfl,labels.left_inverse original⟩,labels.right_inverse,?_⟩
  have populated := marked_tower_finite_ENTIRE_compatible_node_derives_fat_mark_population
    fuel parent.vertices frame parent.header parent.marks (some none) node
  have count := (marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_independent_signature_convolution
    fuel parent.vertices frame parent.marks (some none) parent.header node.property.1 indexing key d none rfl hist
    recovered.fst.property.2).2.2
  rw [if_pos populated] at count
  exact count

end ReducibleFlow.Formal

/-! FR476 sufficient-fuel original returned graph/full-signature census. -/

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

theorem marked_ENTIRE_original_joint_core_returned_native_coverage_at_sufficient_fuel
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state) (ret : Option state.carrier)
    (returns : MarkedLevelNativeReturnSpec state (ret.map (markedLevelLabel state)))
    (fuel : Nat) (bound : 2*state.vertices.elements.length+bitValue (!ret.isSome)≤fuel) :
    ∃ finite : MarkedTowerFiniteIndependentNativePopulation fuel
        state.vertices state.header state.marks ret,
      markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode _ state.vertices finite.val)=state.relation := by
  let original := markedTowerOriginalJointCoreToAdmissibleNormalizedPhysicalTree state loopless accepted
  have spec := marked_ENTIRE_original_joint_core_NORMALIZED_graph_pins_returns_body_and_core state loopless accepted
  have native := marked_tower_physical_ENTIRE_actual_native_return_levels state.vertices state.relation state.header state.marks
    state.strong state.headerValid original spec.2.2.2.1 spec.2.2.1 spec.2.1 spec.1 accepted.1
      (marked_ENTIRE_original_joint_core_NORMALIZED_all_local_conditions state loopless accepted).2 ret returns
  have depth := marked_tower_physical_native_ENTIRE_depth_actual_size_bound original state.vertices state.marks ret native
  have depth' := marked_tower_physical_ENTIRE_depth_monotone original _ _ depth bound
  obtain ⟨finite,graph,body,faithful,pins⟩ := marked_tower_physical_ENTIRE_finite_recursive_representation
    fuel state.vertices original state.header state.marks depth' spec.2.2.2.1 spec.2.2.1 spec.2.1
  let physical := markedTowerFinitePhysicalCodesDecode fuel state.vertices finite
  have same : markedTowerPhysicalTreeRelation physical=state.relation := graph.trans spec.1
  have joint : TowerPhysicalJointCore (markedTowerPhysicalTreeRelation physical) state.header state.marks := by
    rw [same]
    exact accepted
  have conditions := (marked_tower_physical_ENTIRE_joint_core_iff_local_conditions state.vertices physical state.header state.marks body faithful pins).mp joint
  have actual := marked_tower_physical_ENTIRE_actual_native_return_levels state.vertices state.relation state.header state.marks
    state.strong state.headerValid physical body faithful pins same accepted.1 conditions.2 ret returns
  exact ⟨⟨finite,actual,body,faithful,pins,conditions.2⟩,same⟩


theorem marked_tower_finite_returned_original_ENTIRE_native_exists_at_fuel
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (bound : 2*vertices.elements.length+bitValue (!ret.isSome)≤fuel)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) :
    ∃ finite : MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret,
      markedTowerFiniteReturnedNativeToOriginal fuel vertices header marks ret finite=graph := by
  let state := markedTowerFiniteOriginalJointCoreGraphState vertices header marks graph.val
  obtain ⟨finite,same⟩ := marked_ENTIRE_original_joint_core_returned_native_coverage_at_sufficient_fuel state
    graph.val.val.property.2.1 graph.val.property ret graph.property fuel bound
  refine ⟨finite,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact same

noncomputable def markedTowerFiniteReturnedOriginalToNativeAtFuel
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (bound : 2*vertices.elements.length+bitValue (!ret.isSome)≤fuel)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) :
    MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret :=
  Classical.choose (marked_tower_finite_returned_original_ENTIRE_native_exists_at_fuel fuel vertices header marks ret bound graph)

theorem marked_tower_finite_returned_original_ENTIRE_native_graph_inverse_at_fuel
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (bound : 2*vertices.elements.length+bitValue (!ret.isSome)≤fuel)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) :
    markedTowerFiniteReturnedNativeToOriginal fuel vertices header marks ret
      (markedTowerFiniteReturnedOriginalToNativeAtFuel fuel vertices header marks ret bound graph)=graph :=
  Classical.choose_spec (marked_tower_finite_returned_original_ENTIRE_native_exists_at_fuel fuel vertices header marks ret bound graph)

noncomputable def markedTowerFiniteReturnedNativeOriginalAtFuelLabels
    (fuel : Nat) (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C)
    (bound : 2*vertices.elements.length+bitValue (!ret.isSome)≤fuel) :
    LabelIso (MarkedTowerFiniteIndependentNativePopulation fuel vertices header marks ret)
      (MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) where
  forward := markedTowerFiniteReturnedNativeToOriginal fuel vertices header marks ret
  backward := markedTowerFiniteReturnedOriginalToNativeAtFuel fuel vertices header marks ret bound
  left_inverse := by
    intro finite
    apply marked_tower_finite_native_population_ENTIRE_graph_injective fuel vertices header marks ret
    have same := congrArg (fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret => graph.val.val.val)
      (marked_tower_finite_returned_original_ENTIRE_native_graph_inverse_at_fuel fuel vertices header marks ret bound
        (markedTowerFiniteReturnedNativeToOriginal fuel vertices header marks ret finite))
    exact same
  right_inverse := marked_tower_finite_returned_original_ENTIRE_native_graph_inverse_at_fuel fuel vertices header marks ret bound

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u
section OriginalChildSignatures
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (depth : Nat)

abbrev MarkedTowerFiniteOriginalChildFullTag
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :=
  Sigma (fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs
      (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) =>
    {tag : Option (SelfcoreTowerCell frame.owner q.val) → Option (Fin (depth+1)) //
      ∀ a,graph.val.val.val a none ↔ tag a≠none})

noncomputable def markedTowerFiniteOriginalChildFullTagListing
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q}) :
    FiniteListing (MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q) :=
  sigmaListing (markedTowerFiniteOriginalReturnedJointCoreGraphListing
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
    (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none))
    (fun _ => subtypeListing (generalPiListing (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
      (fun _ => optionListing (finListing (depth+1)))) _)

noncomputable def markedTowerFiniteChildNativeOriginalFullTagLabels
    (fuel : Nat) (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (bound : 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel) :
    LabelIso (MarkedTowerFiniteIndependentChildNativeFullTag fuel vertices frame marks depth q)
      (MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q) := by
  let childVertices := optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))
  let labels := markedTowerFiniteReturnedNativeOriginalAtFuelLabels fuel childVertices
    (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) bound
  have equalTags : ∀ {P Q : (Option (SelfcoreTowerCell frame.owner q.val) → Option (Fin (depth+1))) → Prop}
      (same : P=Q) (tag : Subtype P) (other : Subtype Q),tag.val=other.val → HEq tag other := by
    intro P Q same
    cases same
    intro tag other values
    exact heq_of_eq (Subtype.ext values)
  refine {
    forward := fun data => ⟨labels.forward data.fst,⟨data.snd.val,data.snd.property⟩⟩
    backward := fun data => ⟨labels.backward data.fst,⟨data.snd.val,?_⟩⟩
    left_inverse := ?_
    right_inverse := ?_ }
  · intro a
    have same := congrArg (fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs childVertices
        (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) =>
        graph.val.val.val a none) (labels.right_inverse data.fst)
    exact (Iff.of_eq same).trans (data.snd.property a)
  · intro data
    refine Sigma.ext (labels.left_inverse data.fst) ?_
    refine equalTags (congrArg (fun child : MarkedTowerFiniteIndependentNativePopulation fuel childVertices
        (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) =>
      fun tag : Option (SelfcoreTowerCell frame.owner q.val) → Option (Fin (depth+1)) =>
        ∀ a,markedTowerPhysicalTreeRelation (markedTowerFinitePhysicalCodesDecode fuel childVertices child.val) a none ↔ tag a≠none)
      (labels.left_inverse data.fst)) _ data.snd rfl
  · intro data
    refine Sigma.ext (labels.right_inverse data.fst) ?_
    refine equalTags (congrArg (fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs childVertices
        (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) (some none) =>
      fun tag : Option (SelfcoreTowerCell frame.owner q.val) → Option (Fin (depth+1)) =>
        ∀ a,graph.val.val.val a none ↔ tag a≠none) (labels.right_inverse data.fst)) _ data.snd rfl

noncomputable def markedTowerFiniteOriginalChildFullSignature
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (data : MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q) :
    MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q :=
  fun i => colorPopulationVector (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))) data.snd.val (some i)

noncomputable def markedTowerFiniteOriginalChildFullSignatureFiberListing
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :=
  subtypeListing (markedTowerFiniteOriginalChildFullTagListing vertices frame marks depth q)
    (fun data => markedTowerFiniteOriginalChildFullSignature vertices frame marks depth q data=signature)

noncomputable def markedTowerFiniteOriginalChildFullSignatureCount
    (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) : Nat :=
  finiteCardinality ⟨markedTowerFiniteOriginalChildFullSignatureFiberListing vertices frame marks depth q signature⟩

theorem marked_tower_finite_ENTIRE_child_full_tag_original_signature_coordinates
    (fuel : Nat) (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (bound : 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (data : MarkedTowerFiniteIndependentChildNativeFullTag fuel vertices frame marks depth q) :
    markedTowerFiniteOriginalChildFullSignature vertices frame marks depth q
      ((markedTowerFiniteChildNativeOriginalFullTagLabels vertices frame marks depth fuel q bound).forward data)=
      markedTowerFiniteIndependentChildNativeFullSignature fuel vertices frame marks depth q data := rfl

noncomputable def markedTowerFiniteChildNativeOriginalFullSignatureLabels
    (fuel : Nat) (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (bound : 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :
    LabelIso {data : MarkedTowerFiniteIndependentChildNativeFullTag fuel vertices frame marks depth q //
        markedTowerFiniteIndependentChildNativeFullSignature fuel vertices frame marks depth q data=signature}
      {data : MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q //
        markedTowerFiniteOriginalChildFullSignature vertices frame marks depth q data=signature} := by
  let labels := markedTowerFiniteChildNativeOriginalFullTagLabels vertices frame marks depth fuel q bound
  have forwardCoordinates := marked_tower_finite_ENTIRE_child_full_tag_original_signature_coordinates vertices frame marks depth fuel q bound
  have backwardCoordinates : ∀ data,markedTowerFiniteIndependentChildNativeFullSignature fuel vertices frame marks depth q (labels.backward data)=
      markedTowerFiniteOriginalChildFullSignature vertices frame marks depth q data := by
    intro data
    exact (forwardCoordinates (labels.backward data)).symm.trans
      (congrArg (markedTowerFiniteOriginalChildFullSignature vertices frame marks depth q) (labels.right_inverse data))
  exact {
    forward := fun data => ⟨labels.forward data.val,(forwardCoordinates data.val).trans data.property⟩
    backward := fun data => ⟨labels.backward data.val,(backwardCoordinates data.val).trans data.property⟩
    left_inverse := fun data => Subtype.ext (labels.left_inverse data.val)
    right_inverse := fun data => Subtype.ext (labels.right_inverse data.val) }

theorem marked_tower_finite_ENTIRE_child_signature_count_original_graph_at_sufficient_fuel
    (fuel : Nat) (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (bound : 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel)
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :
    markedTowerFiniteIndependentChildFullSignatureCount fuel vertices frame marks depth q signature=
      markedTowerFiniteOriginalChildFullSignatureCount vertices frame marks depth q signature :=
  (cardinality_bijection
    ⟨markedTowerFiniteIndependentChildFullSignatureFiberListing fuel vertices frame marks depth q signature⟩
    ⟨markedTowerFiniteOriginalChildFullSignatureFiberListing vertices frame marks depth q signature⟩
    (markedTowerFiniteChildNativeOriginalFullSignatureLabels vertices frame marks depth fuel q bound signature).forward
    (markedTowerFiniteChildNativeOriginalFullSignatureLabels vertices frame marks depth fuel q bound signature).backward
    (markedTowerFiniteChildNativeOriginalFullSignatureLabels vertices frame marks depth fuel q bound signature).left_inverse
    (markedTowerFiniteChildNativeOriginalFullSignatureLabels vertices frame marks depth fuel q bound signature).right_inverse)

end OriginalChildSignatures
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerOriginalChildSignatureHistogramConvolution
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) : Int :=
  ((markedTowerFiniteIndependentALLChildFullSignaturesListing vertices frame depth).elements.map (fun signatures =>
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
      (markedTowerFiniteOriginalChildFullSignatureCount vertices frame marks depth q (signatures q) : Int))).prod *
    ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
      markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))).sum

theorem marked_tower_finite_ENTIRE_child_signature_convolution_original_graphs
    {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat)
    (bound : ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤fuel) :
    markedTowerFiniteIndependentChildSignatureHistogramConvolution fuel vertices frame marks indexing key depth hist=
      markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist := by
  unfold markedTowerFiniteIndependentChildSignatureHistogramConvolution markedTowerOriginalChildSignatureHistogramConvolution
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  apply congrArg (fun coefficient : Int => coefficient*
    ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
      markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact congrArg (fun n : Nat => (n : Int))
    (marked_tower_finite_ENTIRE_child_signature_count_original_graph_at_sufficient_fuel vertices frame marks depth fuel q (bound q) (signatures q))

theorem marked_tower_finite_ENTIRE_native_node_ALL_child_fuel_sufficient
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (header : C) (marks : C → Prop) (ret : Option C)
    (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents (2*vertices.elements.length) vertices frame marks ret //
      MarkedTowerFiniteNativeRecursiveNodeCompatible (2*vertices.elements.length) vertices frame header marks ret node}) :
    ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤2*vertices.elements.length := by
  intro q
  have accepted := marked_tower_finite_native_ENTIRE_recursive_node_accepted (2*vertices.elements.length) vertices frame header marks ret
    node.val node.property
  have native := accepted.1
  let actualFrame := markedTowerPhysicalNativeContentsFrame frame marks (ret.map frame.owner) node.val.fst
  have smaller := marked_tower_physical_native_ENTIRE_returned_child_size_decrease vertices actualFrame marks ret native.1 q.val q.property
  change 2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length<
    2*vertices.elements.length+bitValue (!ret.isSome) at smaller
  cases ret with
  | none => change _<2*vertices.elements.length+1 at smaller; omega
  | some fresh => change _<2*vertices.elements.length+0 at smaller; omega

/-! Every original ancestor uses original returned graph/tag coefficients, independent of the finite code fuel. -/
theorem marked_tower_original_ancestor_ENTIRE_histogram_native_M_original_child_signature_convolution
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
      (finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
        parent.header indexing key d none hist⟩ : Int)=
        (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
          markedTowerOriginalChildSignatureHistogramConvolution parent.vertices frame parent.marks indexing key d hist := by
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
  refine ⟨⟨original,rfl,rfl,labels.left_inverse original⟩,labels.right_inverse,?_⟩
  have populated := marked_tower_finite_ENTIRE_compatible_node_derives_fat_mark_population
    fuel parent.vertices frame parent.header parent.marks (some none) node
  have count := (marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_independent_signature_convolution
    fuel parent.vertices frame parent.marks (some none) parent.header node.property.1 indexing key d none rfl hist
    recovered.fst.property.2).2.2
  rw [if_pos populated] at count
  have bound := marked_tower_finite_ENTIRE_native_node_ALL_child_fuel_sufficient parent.vertices frame parent.header parent.marks (some none) node
  rw [marked_tower_finite_ENTIRE_child_signature_convolution_original_graphs fuel parent.vertices frame parent.marks indexing key d hist bound] at count
  exact count


end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerFiniteOriginalReturnedRelabelLabels
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (ret : Option C) (otherRet : Option D)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : ret.map labels.forward=otherRet) :
    LabelIso (MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret)
      (MarkedTowerFiniteOriginalReturnedJointCoreGraphs target otherHeader otherMarks otherRet) := by
  let fuel := 2*(vertices.elements.length+target.elements.length)+1
  have bound : 2*vertices.elements.length+bitValue (!ret.isSome)≤fuel := by
    cases ret <;> change 2*vertices.elements.length+_≤2*(vertices.elements.length+target.elements.length)+1
    all_goals simp only [Option.isSome, Bool.not_true, Bool.not_false,bitValue]; omega
  have otherBound : 2*target.elements.length+bitValue (!otherRet.isSome)≤fuel := by
    cases otherRet <;> change 2*target.elements.length+_≤2*(vertices.elements.length+target.elements.length)+1
    all_goals simp only [Option.isSome, Bool.not_true, Bool.not_false,bitValue]; omega
  exact (markedTowerFiniteReturnedNativeOriginalAtFuelLabels fuel vertices header marks ret bound).symm.trans
    ((markedTowerFiniteNativePopulationRelabelLabels fuel vertices target labels header otherHeader marks otherMarks
      ret otherRet roots marked returns).trans
      (markedTowerFiniteReturnedNativeOriginalAtFuelLabels fuel target otherHeader otherMarks otherRet otherBound))

theorem marked_tower_original_returned_relabel_ENTIRE_graph
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (ret : Option C) (otherRet : Option D)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : ret.map labels.forward=otherRet)
    (graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret) :
    ∀ a b,graph.val.val.val a b ↔
      ((markedTowerFiniteOriginalReturnedRelabelLabels vertices target labels header otherHeader marks otherMarks
        ret otherRet roots marked returns).forward graph).val.val.val (labels.forward a) (labels.forward b) := by
  intro a b
  unfold markedTowerFiniteOriginalReturnedRelabelLabels
  dsimp only [LabelIso.trans, LabelIso.symm]
  let fuel := 2*(vertices.elements.length+target.elements.length)+1
  have bound : 2*vertices.elements.length+bitValue (!ret.isSome)≤fuel := by
    cases ret <;> change 2*vertices.elements.length+_≤2*(vertices.elements.length+target.elements.length)+1
    all_goals simp only [Option.isSome, Bool.not_true, Bool.not_false,bitValue]; omega
  let native := markedTowerFiniteReturnedOriginalToNativeAtFuel fuel vertices header marks ret bound graph
  have same := marked_tower_finite_returned_original_ENTIRE_native_graph_inverse_at_fuel
    fuel vertices header marks ret bound graph
  have edges := marked_tower_finite_native_population_relabel_labels_ENTIRE_graph fuel vertices target labels
    header otherHeader marks otherMarks ret otherRet roots marked returns native a b
  have first := congrArg (fun original : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks ret =>
    original.val.val.val a b) same
  exact (Iff.of_eq first.symm).trans edges

abbrev MarkedTowerOriginalReturnedFullTag
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) :=
  Sigma (fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh) =>
    {tag : C → Option (Fin (depth+1)) // ∀ a,graph.val.val.val a fresh ↔ tag a≠none})

noncomputable def markedTowerOriginalReturnedFullTagListing
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) :
    FiniteListing (MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth) :=
  sigmaListing (markedTowerFiniteOriginalReturnedJointCoreGraphListing vertices header marks (some fresh))
    (fun _ => subtypeListing (generalPiListing vertices (fun _ => optionListing (finListing (depth+1)))) _)

noncomputable def markedTowerOriginalReturnedFullTagRelabelLabels
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh) :
    LabelIso (MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth)
      (MarkedTowerOriginalReturnedFullTag target otherHeader otherMarks otherFresh depth) := by
  let graphs := markedTowerFiniteOriginalReturnedRelabelLabels vertices target labels header otherHeader marks otherMarks
    (some fresh) (some otherFresh) roots marked (congrArg some returns)
  let targetFiber := fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs target otherHeader otherMarks (some otherFresh) =>
    {tag : D → Option (Fin (depth+1)) // ∀ a,graph.val.val.val a otherFresh ↔ tag a≠none}
  let tags : ∀ graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh),
      LabelIso {tag : C → Option (Fin (depth+1)) // ∀ a,graph.val.val.val a fresh ↔ tag a≠none}
        (targetFiber (graphs.forward graph)) := fun graph => {
    forward := fun tag => ⟨fun b => tag.val (labels.backward b),by
      intro b
      have edges := marked_tower_original_returned_relabel_ENTIRE_graph vertices target labels header otherHeader
        marks otherMarks (some fresh) (some otherFresh) roots marked (congrArg some returns) graph (labels.backward b) fresh
      change graph.val.val.val (labels.backward b) fresh ↔
        (graphs.forward graph).val.val.val (labels.forward (labels.backward b)) (labels.forward fresh) at edges
      rw [labels.right_inverse,returns] at edges
      exact edges.symm.trans (tag.property (labels.backward b))⟩
    backward := fun tag => ⟨fun a => tag.val (labels.forward a),by
      intro a
      have edges := marked_tower_original_returned_relabel_ENTIRE_graph vertices target labels header otherHeader
        marks otherMarks (some fresh) (some otherFresh) roots marked (congrArg some returns) graph a fresh
      change graph.val.val.val a fresh ↔
        (graphs.forward graph).val.val.val (labels.forward a) (labels.forward fresh) at edges
      rw [returns] at edges
      exact edges.trans (tag.property (labels.forward a))⟩
    left_inverse := fun tag => Subtype.ext (funext (fun a => congrArg tag.val (labels.left_inverse a)))
    right_inverse := fun tag => Subtype.ext (funext (fun b => congrArg tag.val (labels.right_inverse b))) }
  exact (sigmaFiberwiseLabels _ _ tags).trans (dependentSigmaReindexLabels graphs targetFiber)

theorem marked_tower_original_returned_full_tag_relabel_ENTIRE_coordinates
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh)
    (data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth) :
    let other := (markedTowerOriginalReturnedFullTagRelabelLabels vertices target labels header otherHeader marks otherMarks
      fresh otherFresh depth roots marked returns).forward data
    (∀ a b,data.fst.val.val.val a b ↔ other.fst.val.val.val (labels.forward a) (labels.forward b)) ∧
      (∀ a,other.snd.val (labels.forward a)=data.snd.val a) := by
  dsimp only
  constructor
  · exact marked_tower_original_returned_relabel_ENTIRE_graph vertices target labels header otherHeader marks otherMarks
      (some fresh) (some otherFresh) roots marked (congrArg some returns) data.fst
  · intro a
    change data.snd.val (labels.backward (labels.forward a))=data.snd.val a
    rw [labels.left_inverse]

noncomputable def markedTowerOriginalReturnedFullSignature
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth) : Fin (depth+1) → Nat :=
  fun i => (tagFiberListing vertices data.snd.val (some i)).elements.length

noncomputable def markedTowerOriginalReturnedFullSignatureFiberListing
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (signature : Fin (depth+1) → Nat) :=
  subtypeListing (markedTowerOriginalReturnedFullTagListing vertices header marks fresh depth)
    (fun data => markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=signature)

noncomputable def markedTowerOriginalReturnedFullSignatureCount
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (signature : Fin (depth+1) → Nat) : Nat :=
  finiteCardinality ⟨markedTowerOriginalReturnedFullSignatureFiberListing vertices header marks fresh depth signature⟩

theorem marked_tower_original_returned_full_signature_relabel_ENTIRE_coordinates
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh)
    (data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth) :
    markedTowerOriginalReturnedFullSignature target otherHeader otherMarks otherFresh depth
      ((markedTowerOriginalReturnedFullTagRelabelLabels vertices target labels header otherHeader marks otherMarks
        fresh otherFresh depth roots marked returns).forward data)=
      markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data := by
  funext i
  let other := (markedTowerOriginalReturnedFullTagRelabelLabels vertices target labels header otherHeader marks otherMarks
    fresh otherFresh depth roots marked returns).forward data
  have coordinates := (marked_tower_original_returned_full_tag_relabel_ENTIRE_coordinates vertices target labels
    header otherHeader marks otherMarks fresh otherFresh depth roots marked returns data).2
  exact (colored_label_fiber_sizes vertices target data.snd.val other.snd.val ⟨labels,coordinates⟩ (some i)).symm

noncomputable def markedTowerOriginalReturnedFullSignatureRelabelLabels
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh) (signature : Fin (depth+1) → Nat) :
    LabelIso {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
        markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=signature}
      {data : MarkedTowerOriginalReturnedFullTag target otherHeader otherMarks otherFresh depth //
        markedTowerOriginalReturnedFullSignature target otherHeader otherMarks otherFresh depth data=signature} := by
  let tags := markedTowerOriginalReturnedFullTagRelabelLabels vertices target labels header otherHeader marks otherMarks
    fresh otherFresh depth roots marked returns
  have coordinates := marked_tower_original_returned_full_signature_relabel_ENTIRE_coordinates vertices target labels
    header otherHeader marks otherMarks fresh otherFresh depth roots marked returns
  exact markedSubtypeLabels tags _ _ (fun data => by rw [coordinates])

theorem marked_tower_original_returned_full_signature_ENTIRE_relabel_count
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (header : C) (otherHeader : D) (marks : C → Prop) (otherMarks : D → Prop)
    (fresh : C) (otherFresh : D) (depth : Nat)
    (roots : labels.forward header=otherHeader) (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
    (returns : labels.forward fresh=otherFresh) (signature : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth signature=
      markedTowerOriginalReturnedFullSignatureCount target otherHeader otherMarks otherFresh depth signature := by
  let fibers := markedTowerOriginalReturnedFullSignatureRelabelLabels vertices target labels header otherHeader marks otherMarks
    fresh otherFresh depth roots marked returns signature
  exact cardinality_bijection
    ⟨markedTowerOriginalReturnedFullSignatureFiberListing vertices header marks fresh depth signature⟩
    ⟨markedTowerOriginalReturnedFullSignatureFiberListing target otherHeader otherMarks otherFresh depth signature⟩
    fibers.forward fibers.backward fibers.left_inverse fibers.right_inverse

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerNumericReturnedCell (proper plain : Nat) := Sum (Fin proper) (Fin (plain+1))

noncomputable def markedTowerNumericReturnedCellListing (proper plain : Nat) :
    FiniteListing (MarkedTowerNumericReturnedCell proper plain) :=
  sumListing (finListing proper) (finListing (plain+1))

def markedTowerNumericReturnedCellEntry (proper plain : Nat) : MarkedTowerNumericReturnedCell proper plain :=
  Sum.inr ⟨0,Nat.zero_lt_succ plain⟩

def markedTowerNumericReturnedCellMarks (proper plain : Nat) : Option (MarkedTowerNumericReturnedCell proper plain) → Prop
  | none => False
  | some a => canonicalSinkColor a

noncomputable def markedTowerNumericOriginalReturnedFullSignatureCount
    (proper plain depth : Nat) (signature : Fin (depth+1) → Nat) : Nat :=
  markedTowerOriginalReturnedFullSignatureCount.{0} (optionListing (markedTowerNumericReturnedCellListing proper plain))
    (some (markedTowerNumericReturnedCellEntry proper plain)) (markedTowerNumericReturnedCellMarks proper plain) none depth signature

def markedTowerReturnedPointedCellMarks {C : Type} (entry : C) (marks : C → Prop) : Option C → Prop
  | none => False
  | some a => marks a ∧ a≠entry

noncomputable def markedTowerOriginalPointedCellFullSignatureNumericLabels
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :
    let properMarks := fun a => marks a ∧ a≠entry
    let proper := (splitSelectedListing vertices properMarks).elements.length
    let plain := (splitComplementListing vertices properMarks).elements.length-1
    LabelIso {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing vertices) (some entry)
        (markedTowerReturnedPointedCellMarks entry marks) none depth //
      markedTowerOriginalReturnedFullSignature.{0} (optionListing vertices) (some entry)
        (markedTowerReturnedPointedCellMarks entry marks) none depth data=signature}
      {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing (markedTowerNumericReturnedCellListing proper plain))
          (some (markedTowerNumericReturnedCellEntry proper plain)) (markedTowerNumericReturnedCellMarks proper plain) none depth //
        markedTowerOriginalReturnedFullSignature.{0} (optionListing (markedTowerNumericReturnedCellListing proper plain))
          (some (markedTowerNumericReturnedCellEntry proper plain)) (markedTowerNumericReturnedCellMarks proper plain) none depth data=signature} := by
  dsimp only
  let properMarks := fun a => marks a ∧ a≠entry
  have outside : ¬properMarks entry := fun marked => marked.2 rfl
  let cell := coloredCanonicalLabels outside vertices
  let labels := protectedOptionLabels cell
  have root := congrArg some (colored_canonical_labels_root outside vertices)
  have colors : ∀ v : Option C,
      (match v with | none => False | some a => properMarks a) ↔
        markedTowerNumericReturnedCellMarks _ _ (labels.forward v) := by
    intro v
    cases v with
    | none => exact Iff.rfl
    | some a => exact (colored_canonical_labels_color outside vertices a).symm
  exact markedTowerOriginalReturnedFullSignatureRelabelLabels.{0} (optionListing vertices)
    (optionListing (markedTowerNumericReturnedCellListing _ _)) labels (some entry)
    (some (markedTowerNumericReturnedCellEntry _ _))
    (markedTowerReturnedPointedCellMarks entry marks)
    (markedTowerNumericReturnedCellMarks _ _) none none depth root colors rfl signature

theorem marked_tower_original_pointed_cell_ENTIRE_numeric_full_signature_count
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :
    let properMarks := fun a => marks a ∧ a≠entry
    let proper := (splitSelectedListing vertices properMarks).elements.length
    let plain := (splitComplementListing vertices properMarks).elements.length-1
    markedTowerOriginalReturnedFullSignatureCount.{0} (optionListing vertices) (some entry)
        (markedTowerReturnedPointedCellMarks entry marks) none depth signature=
      markedTowerNumericOriginalReturnedFullSignatureCount proper plain depth signature := by
  dsimp only
  let labels := markedTowerOriginalPointedCellFullSignatureNumericLabels vertices entry marks depth signature
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

noncomputable def markedTowerOriginalChildFullSignatureUnboundedLabels
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (depth : Nat) (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :
    LabelIso {data : MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q //
        markedTowerFiniteOriginalChildFullSignature vertices frame marks depth q data=signature}
      {data : MarkedTowerOriginalReturnedFullTag
          (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
          (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) none depth //
        markedTowerOriginalReturnedFullSignature
          (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))
          (some ⟨frame.entry q.val,frame.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks frame marks q.val) none depth data=
            (fun i => (signature i).val)} := by
  refine {
    forward := fun data => ⟨data.val,congrArg (fun vector => fun i => (vector i).val) data.property⟩
    backward := fun data => ⟨data.val,?_⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext rfl }
  funext i
  exact Fin.ext (congrFun data.property i)

noncomputable def markedTowerOriginalChildNumericSignatureLabels
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (depth : Nat) (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    let properMarks := fun a : SelfcoreTowerCell frame.owner q.val => marks a.val ∧ a≠⟨frame.entry q.val,frame.entryIn q.val⟩
    let proper := (splitSelectedListing cell properMarks).elements.length
    let plain := (splitComplementListing cell properMarks).elements.length-1
    LabelIso {data : MarkedTowerFiniteOriginalChildFullTag vertices frame marks depth q //
        markedTowerFiniteOriginalChildFullSignature vertices frame marks depth q data=signature}
      {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing (markedTowerNumericReturnedCellListing proper plain))
          (some (markedTowerNumericReturnedCellEntry proper plain)) (markedTowerNumericReturnedCellMarks proper plain) none depth //
        markedTowerOriginalReturnedFullSignature.{0} (optionListing (markedTowerNumericReturnedCellListing proper plain))
          (some (markedTowerNumericReturnedCellEntry proper plain)) (markedTowerNumericReturnedCellMarks proper plain) none depth data=
            (fun i => (signature i).val)} := by
  dsimp only
  have numeric := markedTowerOriginalPointedCellFullSignatureNumericLabels
    (subtypeListing vertices (fun a => frame.owner a=q.val)) ⟨frame.entry q.val,frame.entryIn q.val⟩
    (fun a => marks a.val) depth (fun i => (signature i).val)
  have sameMarks : markedTowerReturnedPointedCellMarks ⟨frame.entry q.val,frame.entryIn q.val⟩ (fun a => marks a.val)=
      markedTowerFiniteNativeChildMarks frame marks q.val := by
    funext v
    cases v <;> rfl
  dsimp only at numeric
  rw [sameMarks] at numeric
  exact (markedTowerOriginalChildFullSignatureUnboundedLabels vertices frame marks depth q signature).trans numeric

theorem marked_tower_original_child_ENTIRE_numeric_full_signature_count
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (depth : Nat) (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    let properMarks := fun a : SelfcoreTowerCell frame.owner q.val => marks a.val ∧ a≠⟨frame.entry q.val,frame.entryIn q.val⟩
    let proper := (splitSelectedListing cell properMarks).elements.length
    let plain := (splitComplementListing cell properMarks).elements.length-1
    markedTowerFiniteOriginalChildFullSignatureCount vertices frame marks depth q signature=
      markedTowerNumericOriginalReturnedFullSignatureCount proper plain depth (fun i => (signature i).val) := by
  dsimp only
  let labels := markedTowerOriginalChildNumericSignatureLabels vertices frame marks depth q signature
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_original_pointed_cell_ENTIRE_numeric_state_parameters
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop) :
    let properMarks := fun a => marks a ∧ a≠entry
    let proper := (splitSelectedListing vertices properMarks).elements.length
    let plain := (splitComplementListing vertices properMarks).elements.length-1
    let mk := selectionSize vertices.elements marks
    let e := decide (marks entry)
    proper=mk-bitValue e ∧ plain=vertices.elements.length-mk-bitValue (!e) := by
  dsimp only
  let properMarks := fun a => marks a ∧ a≠entry
  have split := selection_size_test_partition vertices.elements marks (fun a => a=entry)
  have tests : (fun a => ¬a=entry ∧ marks a)=properMarks := funext (fun _ => propext And.comm)
  rw [selection_size_at_point,tests] at split
  have first := selection_size_listing vertices properMarks
  have second := selection_size_listing vertices (fun a => ¬properMarks a)
  have complement := selection_size_complement vertices.elements properMarks
  change (splitSelectedListing vertices properMarks).elements.length=selectionSize vertices.elements properMarks at first
  change (splitComplementListing vertices properMarks).elements.length=selectionSize vertices.elements (fun a => ¬properMarks a) at second
  change (splitSelectedListing vertices properMarks).elements.length=selectionSize vertices.elements marks-bitValue (decide (marks entry)) ∧
    (splitComplementListing vertices properMarks).elements.length-1=vertices.elements.length-selectionSize vertices.elements marks-bitValue (!(decide (marks entry)))
  rw [first,second]
  by_cases marked : marks entry
  · simp only [decide_eq_true marked, Bool.not_true, bitValue] at split ⊢
    omega
  · simp only [decide_eq_false marked, Bool.not_false, bitValue] at split ⊢
    omega

/-! A fixed physical entry coefficient; the production W entry-designation
    population and recurrence are separate mandatory joins. -/
noncomputable def markedTowerNumericFixedEntryReturnedSignatureCount
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) : Nat :=
  markedTowerNumericOriginalReturnedFullSignatureCount (marks-bitValue entryMarked)
    (size-marks-bitValue (!entryMarked)) depth signature

theorem marked_tower_original_child_ENTIRE_size_mark_entry_signature_count
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)
    (depth : Nat) (q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q})
    (signature : MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q) :
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    markedTowerFiniteOriginalChildFullSignatureCount vertices frame marks depth q signature=
      markedTowerNumericFixedEntryReturnedSignatureCount cell.elements.length
        (selectionSize cell.elements (fun a => marks a.val)) (decide (marks (frame.entry q.val))) depth
        (fun i => (signature i).val) := by
  dsimp only
  have count := marked_tower_original_child_ENTIRE_numeric_full_signature_count vertices frame marks depth q signature
  have parameters := marked_tower_original_pointed_cell_ENTIRE_numeric_state_parameters
    (subtypeListing vertices (fun a => frame.owner a=q.val)) ⟨frame.entry q.val,frame.entryIn q.val⟩ (fun a => marks a.val)
  dsimp only at count parameters
  rw [parameters.1,parameters.2] at count
  exact count

noncomputable def markedTowerNumericFixedEntryChildSignatureHistogramConvolution
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) : Int :=
  ((markedTowerFiniteIndependentALLChildFullSignaturesListing vertices frame depth).elements.map (fun signatures =>
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
      let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
      (markedTowerNumericFixedEntryReturnedSignatureCount cell.elements.length
        (selectionSize cell.elements (fun a => marks a.val)) (decide (marks (frame.entry q.val))) depth
        (fun i => (signatures q i).val) : Int))).prod *
      ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
        markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))).sum

theorem marked_tower_original_ENTIRE_child_signature_convolution_numeric_fixed_entry
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) :
    markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist=
      markedTowerNumericFixedEntryChildSignatureHistogramConvolution vertices frame marks indexing key depth hist := by
  unfold markedTowerOriginalChildSignatureHistogramConvolution markedTowerNumericFixedEntryChildSignatureHistogramConvolution
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  apply congrArg (fun coefficient : Int => coefficient*
    ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
      markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  exact congrArg (fun n : Nat => (n : Int))
    (marked_tower_original_child_ENTIRE_size_mark_entry_signature_count vertices frame marks depth q (signatures q))

theorem marked_tower_original_ancestor_ENTIRE_histogram_native_M_numeric_child_signature_convolution
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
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
      (finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
        parent.header indexing key d none hist⟩ : Int)=
        (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
          markedTowerNumericFixedEntryChildSignatureHistogramConvolution parent.vertices frame parent.marks indexing key d hist := by
  intros parent recovered frame node fuel parentTag hist indexing key
  have original := marked_tower_original_ancestor_ENTIRE_histogram_native_M_original_child_signature_convolution
    state loopless accepted d ancestor positive indexing
  exact original.2.2.trans (congrArg (fun convolution : Int =>
    (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*convolution)
      (marked_tower_original_ENTIRE_child_signature_convolution_numeric_fixed_entry
        parent.vertices frame parent.marks indexing key d hist))

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerNumericFixedEntryReturnedSignatureFiber
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) :=
  let proper := marks-bitValue entryMarked
  let plain := size-marks-bitValue (!entryMarked)
  {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing (markedTowerNumericReturnedCellListing proper plain))
      (some (markedTowerNumericReturnedCellEntry proper plain)) (markedTowerNumericReturnedCellMarks proper plain) none depth //
    markedTowerOriginalReturnedFullSignature.{0} (optionListing (markedTowerNumericReturnedCellListing proper plain))
      (some (markedTowerNumericReturnedCellEntry proper plain)) (markedTowerNumericReturnedCellMarks proper plain) none depth data=signature}

noncomputable def markedTowerNumericFixedEntryReturnedSignatureFiberListing
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) :
    FiniteListing (MarkedTowerNumericFixedEntryReturnedSignatureFiber size marks entryMarked depth signature) :=
  markedTowerOriginalReturnedFullSignatureFiberListing.{0}
    (optionListing (markedTowerNumericReturnedCellListing (marks-bitValue entryMarked) (size-marks-bitValue (!entryMarked))))
    (some (markedTowerNumericReturnedCellEntry _ _)) (markedTowerNumericReturnedCellMarks _ _) none depth signature

abbrev MarkedTowerOriginalEntryColoredReturnedSignaturePopulation
    {C : Type} (vertices : FiniteListing C) (marks : C → Prop)
    (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) :=
  Sigma (fun entry : {a : C // decide (marks a)=entryMarked} =>
    {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing vertices) (some entry.val)
        (markedTowerReturnedPointedCellMarks entry.val marks) none depth //
      markedTowerOriginalReturnedFullSignature.{0} (optionListing vertices) (some entry.val)
        (markedTowerReturnedPointedCellMarks entry.val marks) none depth data=signature})

noncomputable def markedTowerOriginalEntryColoredReturnedSignaturePopulationListing
    {C : Type} (vertices : FiniteListing C) (marks : C → Prop)
    (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) :
    FiniteListing (MarkedTowerOriginalEntryColoredReturnedSignaturePopulation vertices marks entryMarked depth signature) :=
  sigmaListing (subtypeListing vertices (fun a => decide (marks a)=entryMarked))
    (fun entry => markedTowerOriginalReturnedFullSignatureFiberListing.{0} (optionListing vertices) (some entry.val)
      (markedTowerReturnedPointedCellMarks entry.val marks) none depth signature)

noncomputable def markedTowerOriginalEntryColoredReturnedSignatureLabels
    {C : Type} (vertices : FiniteListing C) (marks : C → Prop)
    (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) :
    LabelIso (MarkedTowerOriginalEntryColoredReturnedSignaturePopulation vertices marks entryMarked depth signature)
      ({a : C // decide (marks a)=entryMarked} ×
        MarkedTowerNumericFixedEntryReturnedSignatureFiber vertices.elements.length
          (selectionSize vertices.elements marks) entryMarked depth signature) := by
  let target := MarkedTowerNumericFixedEntryReturnedSignatureFiber vertices.elements.length
    (selectionSize vertices.elements marks) entryMarked depth signature
  let fibers : ∀ entry : {a : C // decide (marks a)=entryMarked},
      LabelIso {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing vertices) (some entry.val)
          (markedTowerReturnedPointedCellMarks entry.val marks) none depth //
        markedTowerOriginalReturnedFullSignature.{0} (optionListing vertices) (some entry.val)
          (markedTowerReturnedPointedCellMarks entry.val marks) none depth data=signature} target := by
    intro entry
    have labels := markedTowerOriginalPointedCellFullSignatureNumericLabels vertices entry.val marks depth signature
    have parameters := marked_tower_original_pointed_cell_ENTIRE_numeric_state_parameters vertices entry.val marks
    dsimp only at labels parameters
    rw [entry.property] at parameters
    rw [parameters.1,parameters.2] at labels
    exact labels
  let labels := sigmaFiberwiseLabels _ (fun _ => target) fibers
  exact labels.trans {
    forward := fun data => (data.fst,data.snd)
    backward := fun data => ⟨data.fst,data.snd⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }

theorem marked_tower_original_ENTIRE_entry_color_population
    {C : Type} (vertices : FiniteListing C) (marks : C → Prop) (entryMarked : Bool) :
    finiteCardinality ⟨subtypeListing vertices (fun a => decide (marks a)=entryMarked)⟩=
      if entryMarked then selectionSize vertices.elements marks else vertices.elements.length-selectionSize vertices.elements marks := by
  rw [cardinality_from_listing _ (subtypeListing vertices (fun a => decide (marks a)=entryMarked)),selection_size_listing]
  cases entryMarked with
  | false =>
    have colors : (fun a => decide (marks a)=false)=(fun a => ¬marks a) := by funext a; simp
    rw [colors]
    have complement := selection_size_complement vertices.elements marks
    change selectionSize vertices.elements (fun a => ¬marks a)=vertices.elements.length-selectionSize vertices.elements marks
    omega
  | true =>
    have colors : (fun a => decide (marks a)=true)=marks := by funext a; simp
    rw [colors]
    rfl

theorem marked_tower_original_ENTIRE_entry_designated_full_signature_count
    {C : Type} (vertices : FiniteListing C) (marks : C → Prop)
    (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) :
    finiteCardinality ⟨markedTowerOriginalEntryColoredReturnedSignaturePopulationListing vertices marks entryMarked depth signature⟩=
      (if entryMarked then selectionSize vertices.elements marks else vertices.elements.length-selectionSize vertices.elements marks)*
        markedTowerNumericFixedEntryReturnedSignatureCount vertices.elements.length
          (selectionSize vertices.elements marks) entryMarked depth signature := by
  let labels := markedTowerOriginalEntryColoredReturnedSignatureLabels vertices marks entryMarked depth signature
  let entries := subtypeListing vertices (fun a => decide (marks a)=entryMarked)
  let graphs := markedTowerNumericFixedEntryReturnedSignatureFiberListing vertices.elements.length
    (selectionSize vertices.elements marks) entryMarked depth signature
  have same := cardinality_bijection
    ⟨markedTowerOriginalEntryColoredReturnedSignaturePopulationListing vertices marks entryMarked depth signature⟩
    ⟨productListing entries graphs⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨entries⟩ ⟨graphs⟩] at same
  rw [marked_tower_original_ENTIRE_entry_color_population] at same
  exact same

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical

/-! Actual fixed/variable entry stocks for the production's mixed entry convention.
These original graph/signature counts do not assume the arithmetic W recurrence. -/
abbrev MarkedTowerOriginalPointedSignatureFiber
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :=
  {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth //
    markedTowerOriginalReturnedFullSignature.{0} (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth data=signature}

abbrev MarkedTowerOriginalMixedEntrySignatureStock
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :=
  if decide (marks entry) then MarkedTowerOriginalPointedSignatureFiber vertices entry marks depth signature
  else MarkedTowerOriginalEntryColoredReturnedSignaturePopulation vertices marks false depth signature

noncomputable def markedTowerOriginalMixedEntrySignatureStockListing
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :
    FiniteListing (MarkedTowerOriginalMixedEntrySignatureStock vertices entry marks depth signature) := by
  unfold MarkedTowerOriginalMixedEntrySignatureStock
  split
  · exact markedTowerOriginalReturnedFullSignatureFiberListing.{0} (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth signature
  · exact markedTowerOriginalEntryColoredReturnedSignaturePopulationListing vertices marks false depth signature

abbrev MarkedTowerNumericMixedEntrySignatureStock
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :=
  if decide (marks entry) then
    MarkedTowerNumericFixedEntryReturnedSignatureFiber vertices.elements.length
      (selectionSize vertices.elements marks) true depth signature
  else {a : C // decide (marks a)=false} ×
    MarkedTowerNumericFixedEntryReturnedSignatureFiber vertices.elements.length
      (selectionSize vertices.elements marks) false depth signature

noncomputable def markedTowerOriginalMixedEntrySignatureLabels
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :
    LabelIso (MarkedTowerOriginalMixedEntrySignatureStock vertices entry marks depth signature)
      (MarkedTowerNumericMixedEntrySignatureStock vertices entry marks depth signature) := by
  unfold MarkedTowerOriginalMixedEntrySignatureStock MarkedTowerNumericMixedEntrySignatureStock
  by_cases hit : decide (marks entry)=true
  · rw [ite_eq_left hit,ite_eq_left hit]
    have labels := markedTowerOriginalPointedCellFullSignatureNumericLabels vertices entry marks depth signature
    have parameters := marked_tower_original_pointed_cell_ENTIRE_numeric_state_parameters vertices entry marks
    dsimp only at labels parameters
    rw [hit] at parameters
    rw [parameters.1,parameters.2] at labels
    exact labels
  · rw [ite_eq_right hit,ite_eq_right hit]
    exact markedTowerOriginalEntryColoredReturnedSignatureLabels vertices marks false depth signature

theorem marked_tower_original_ENTIRE_pointed_numeric_entry_guard
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop) :
    bitValue (decide (marks entry))≤selectionSize vertices.elements marks ∧
      selectionSize vertices.elements marks+bitValue (!(decide (marks entry)))≤vertices.elements.length := by
  have bound := selection_size_bound vertices.elements marks
  by_cases hit : marks entry
  · have positive := (selection_size_positive_iff_exists vertices marks).mpr ⟨entry,hit⟩
    simp only [decide_eq_true hit,Bool.not_true,bitValue]
    omega
  · have positive := (selection_size_positive_iff_exists vertices (fun a => ¬marks a)).mpr ⟨entry,hit⟩
    have complement := selection_size_complement vertices.elements marks
    simp only [decide_eq_false hit,Bool.not_false,bitValue]
    omega

noncomputable def markedTowerNumericMixedEntryReturnedSignatureCount
    (size marks : Nat) (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) : Nat :=
  if bitValue entryMarked≤marks ∧ marks+bitValue (!entryMarked)≤size then
    (if entryMarked then 1 else size-marks)*
      markedTowerNumericFixedEntryReturnedSignatureCount size marks entryMarked depth signature
  else 0

theorem marked_tower_original_ENTIRE_mixed_entry_signature_stock_count
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :
    finiteCardinality ⟨markedTowerOriginalMixedEntrySignatureStockListing vertices entry marks depth signature⟩=
      markedTowerNumericMixedEntryReturnedSignatureCount vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) depth signature := by
  unfold markedTowerNumericMixedEntryReturnedSignatureCount
  rw [ite_eq_left (marked_tower_original_ENTIRE_pointed_numeric_entry_guard vertices entry marks)]
  by_cases hit : marks entry
  · simp only [MarkedTowerOriginalMixedEntrySignatureStock, decide_eq_true hit,ite_true,Nat.one_mul]
    change markedTowerOriginalReturnedFullSignatureCount.{0} (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth signature=_
    have count := marked_tower_original_pointed_cell_ENTIRE_numeric_full_signature_count vertices entry marks depth signature
    have parameters := marked_tower_original_pointed_cell_ENTIRE_numeric_state_parameters vertices entry marks
    dsimp only at count parameters
    rw [decide_eq_true hit] at parameters
    rw [parameters.1,parameters.2] at count
    exact count
  · simp only [MarkedTowerOriginalMixedEntrySignatureStock, decide_eq_false hit, Bool.false_eq_true,ite_false]
    change finiteCardinality ⟨markedTowerOriginalEntryColoredReturnedSignaturePopulationListing vertices marks false depth signature⟩=_
    exact marked_tower_original_ENTIRE_entry_designated_full_signature_count vertices marks false depth signature

theorem marked_tower_original_ENTIRE_mixed_entry_signature_factor
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :
    (if decide (marks entry) then selectionSize vertices.elements marks
      else vertices.elements.length-selectionSize vertices.elements marks)*
      markedTowerNumericFixedEntryReturnedSignatureCount vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) depth signature=
    (if decide (marks entry) then selectionSize vertices.elements marks else 1)*
      markedTowerNumericMixedEntryReturnedSignatureCount vertices.elements.length
        (selectionSize vertices.elements marks) (decide (marks entry)) depth signature := by
  unfold markedTowerNumericMixedEntryReturnedSignatureCount
  rw [ite_eq_left (marked_tower_original_ENTIRE_pointed_numeric_entry_guard vertices entry marks)]
  cases decide (marks entry) <;> simp

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def markedTowerPhysicalEntryColorChoiceCount
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (q : frame.quotient) : Nat :=
  selectionSize (subtypeListing vertices (fun a => frame.owner a=q)).elements
    (fun a => decide (marks a.val)=decide (marks (frame.entry q)))

noncomputable def markedTowerPhysicalColorMultinomialFactor
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) : Nat :=
  (boolListing.elements.map (fun color =>
    Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
      (frame.vertices.elements.map (fun q => Factorial
        (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
          (fun a => frame.owner a.val) q).elements.length)).prod)).prod

theorem marked_tower_physical_ENTIRE_fat_cell_nonroot
    {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C) (q : frame.quotient)
    (fat : MarkedTowerPhysicalCellFat frame q) : q≠frame.root := by
  rcases fat with ⟨a,b,ha,hb,ne⟩
  intro same
  exact ne ((frame.singletonRoot a (ha.trans same)).trans (frame.singletonRoot b (hb.trans same)).symm)

theorem marked_tower_physical_ENTIRE_thin_entry_color_choice_count
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (q : frame.quotient) (thin : ¬MarkedTowerPhysicalCellFat frame q) :
    markedTowerPhysicalEntryColorChoiceCount vertices frame marks q=1 := by
  let point : SelfcoreTowerCell frame.owner q := ⟨frame.entry q,frame.entryIn q⟩
  have same : ∀ a : SelfcoreTowerCell frame.owner q,a=point := by
    intro a
    exact Subtype.ext (marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame q thin a).symm
  have tests : (fun a : SelfcoreTowerCell frame.owner q => decide (marks a.val)=decide (marks (frame.entry q)))=
      (fun a => a=point ∧ True) := by
    funext a
    apply propext
    constructor
    · intro _; exact ⟨same a,trivial⟩
    · intro _; exact congrArg (fun a => decide (marks a)) (congrArg Subtype.val (same a))
  unfold markedTowerPhysicalEntryColorChoiceCount
  rw [tests,selection_size_at_point]
  simp [bitValue]

theorem marked_tower_physical_ENTIRE_entry_color_choices_fat_product
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) :
    ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod := by
  rw [weighted_subtype_product,weighted_subtype_product]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · rw [ite_eq_left (marked_tower_physical_ENTIRE_fat_cell_nonroot frame q fat),ite_eq_left fat]
  · rw [ite_eq_right fat]
    by_cases proper : q≠frame.root
    · rw [ite_eq_left proper,marked_tower_physical_ENTIRE_thin_entry_color_choice_count vertices frame marks q fat]
    · rw [ite_eq_right proper]

theorem marked_tower_physical_ENTIRE_allocation_color_multinomial_fat_entries
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) :
    markedTowerPhysicalSlotAllocationFactor vertices frame marks=
      markedTowerPhysicalColorMultinomialFactor vertices frame marks*
        ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
          (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod := by
  change markedTowerPhysicalColorMultinomialFactor vertices frame marks*
    ((subtypeListing frame.vertices (fun q => q≠frame.root)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=_
  rw [marked_tower_physical_ENTIRE_entry_color_choices_fat_product]

theorem marked_tower_physical_ENTIRE_entry_color_choice_state_parameters
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (q : frame.quotient) :
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    markedTowerPhysicalEntryColorChoiceCount vertices frame marks q=
      if decide (marks (frame.entry q)) then selectionSize cell.elements (fun a => marks a.val)
      else cell.elements.length-selectionSize cell.elements (fun a => marks a.val) := by
  dsimp only
  have count := marked_tower_original_ENTIRE_entry_color_population
    (subtypeListing vertices (fun a => frame.owner a=q)) (fun a => marks a.val) (decide (marks (frame.entry q)))
  rw [cardinality_from_listing _ (subtypeListing (subtypeListing vertices (fun a => frame.owner a=q))
    (fun a => decide (marks a.val)=decide (marks (frame.entry q)))),selection_size_listing] at count
  exact count

noncomputable def markedTowerNumericMixedEntryChildSignatureHistogramConvolution
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) : Int :=
  ((markedTowerFiniteIndependentALLChildFullSignaturesListing vertices frame depth).elements.map (fun signatures =>
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
      let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
      ((if decide (marks (frame.entry q.val)) then selectionSize cell.elements (fun a => marks a.val) else 1)*
        markedTowerNumericMixedEntryReturnedSignatureCount cell.elements.length
          (selectionSize cell.elements (fun a => marks a.val)) (decide (marks (frame.entry q.val))) depth
          (fun i => (signatures q i).val) : Int))).prod *
      ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
        markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))).sum

theorem marked_tower_original_ENTIRE_child_signature_convolution_mixed_entry_product
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) :
    (((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod : Int)*
        markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist=
      markedTowerNumericMixedEntryChildSignatureHistogramConvolution vertices frame marks indexing key depth hist := by
  rw [marked_tower_original_ENTIRE_child_signature_convolution_numeric_fixed_entry]
  unfold markedTowerNumericFixedEntryChildSignatureHistogramConvolution
    markedTowerNumericMixedEntryChildSignatureHistogramConvolution
  rw [←sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro signatures _
  rw [←Int.mul_assoc,←product_map_nat_cast,←product_map_mul_integer]
  apply congrArg (fun coefficient : Int => coefficient*
    ((markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures : Int)*
      markedTowerFiniteIndependentSignatureLiftProduct vertices frame indexing key depth signatures))
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  rw [←Int.natCast_mul,marked_tower_physical_ENTIRE_entry_color_choice_state_parameters]
  exact congrArg (fun n : Nat => (n : Int))
    (marked_tower_original_ENTIRE_mixed_entry_signature_factor
      (subtypeListing vertices (fun a => frame.owner a=q.val)) ⟨frame.entry q.val,frame.entryIn q.val⟩
      (fun a => marks a.val) depth (fun i => (signatures q i).val))

theorem marked_tower_original_ENTIRE_child_signature_convolution_actual_allocation_factor
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) :
    (markedTowerPhysicalSlotAllocationFactor vertices frame marks : Int)*
      markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist=
    (markedTowerPhysicalColorMultinomialFactor vertices frame marks : Int)*
      markedTowerNumericMixedEntryChildSignatureHistogramConvolution vertices frame marks indexing key depth hist := by
  rw [marked_tower_physical_ENTIRE_allocation_color_multinomial_fat_entries,Int.natCast_mul,Int.mul_assoc,
    marked_tower_original_ENTIRE_child_signature_convolution_mixed_entry_product]

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical

/-- ALL keys, indexings and histograms on the frame derived from the original
ancestor use genuine original returned child graph/full-signature coefficients. -/
theorem marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_original_child_signature_count
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let fuel := 2*parent.vertices.elements.length
    ∀ (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
      (hist : Fin d → Nat),
      (finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
        parent.header indexing key d none hist⟩ : Int)=
        (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
          markedTowerOriginalChildSignatureHistogramConvolution parent.vertices frame parent.marks indexing key d hist := by
  intros parent recovered frame fuel indexing key hist
  let node := recovered.snd
  have populated := marked_tower_finite_ENTIRE_compatible_node_derives_fat_mark_population
    fuel parent.vertices frame parent.header parent.marks (some none) node
  have counted := (marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_independent_signature_convolution
    fuel parent.vertices frame parent.marks (some none) parent.header node.property.1 indexing key d none rfl hist
    recovered.fst.property.2).2.2
  rw [ite_eq_left populated] at counted
  have bound := marked_tower_finite_ENTIRE_native_node_ALL_child_fuel_sufficient parent.vertices frame parent.header parent.marks (some none) node
  rw [marked_tower_finite_ENTIRE_child_signature_convolution_original_graphs fuel parent.vertices frame parent.marks indexing key d hist bound] at counted
  exact counted

/-- Independent physical allocations multiplied by the ENTIRE parent histogram
stock have the production's mixed entry factors for ALL literal keys/signatures. -/
theorem marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_actual_allocation_mixed_entry_count
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let fuel := 2*parent.vertices.elements.length
    ∀ (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
      (hist : Fin d → Nat),
      (finiteCardinality ⟨productListing (markedTowerPhysicalLabelAllocationListing parent.vertices frame parent.marks)
        (markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
          parent.header indexing key d none hist)⟩ : Int)=
        (markedTowerPhysicalColorMultinomialFactor parent.vertices frame parent.marks : Int)*
          ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
            markedTowerNumericMixedEntryChildSignatureHistogramConvolution parent.vertices frame parent.marks indexing key d hist) := by
  intros parent recovered frame fuel indexing key hist
  rw [cardinality_product ⟨markedTowerPhysicalLabelAllocationListing parent.vertices frame parent.marks⟩
    ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
      parent.header indexing key d none hist⟩,Int.natCast_mul]
  have allocations := marked_tower_physical_ENTIRE_label_allocation_cell_factor_count parent.vertices frame parent.marks
  change finiteCardinality ⟨markedTowerPhysicalLabelAllocationListing parent.vertices frame parent.marks⟩=
    markedTowerPhysicalSlotAllocationFactor parent.vertices frame parent.marks at allocations
  rw [allocations,marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_original_child_signature_count
    state loopless accepted d ancestor positive indexing key hist]
  rw [Int.mul_left_comm _ (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int),
    marked_tower_original_ENTIRE_child_signature_convolution_actual_allocation_factor,Int.mul_left_comm]

theorem marked_tower_original_ENTIRE_fresh_pinned_child_signature_convolution_scaled_mixed_entry
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (fresh : C) (proper : fresh≠frame.entry frame.root) (unmarked : ¬marks fresh)
    (entry : frame.entry (frame.owner fresh)=fresh) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (key : MarkedTowerFiniteNativeFullKey frame) (depth : Nat) (hist : Fin depth → Nat) :
    ((markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh).elements.length : Int)*
      markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist*
        ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length : Int)=
    (markedTowerPhysicalColorMultinomialFactor vertices frame marks : Int)*
      markedTowerNumericMixedEntryChildSignatureHistogramConvolution vertices frame marks indexing key depth hist := by
  rw [Int.mul_right_comm,←Int.natCast_mul,
    marked_tower_physical_fresh_pinned_ENTIRE_allocation_scaled_multinomial vertices frame marks fresh proper unmarked entry]
  exact marked_tower_original_ENTIRE_child_signature_convolution_actual_allocation_factor vertices frame marks indexing key depth hist

/-- The actual original return pins are derived, then the independent allocation
and native/source parent stocks retain the exact unmarked-pool divisor. -/
theorem marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_fresh_pinned_mixed_entry_count
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let fuel := 2*parent.vertices.elements.length
    ∀ (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
      (hist : Fin d → Nat),
      (finiteCardinality ⟨productListing (markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none)
        (markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
          parent.header indexing key d none hist)⟩ : Int)*
            ((markedTowerPhysicalLabelPool parent.vertices frame parent.marks false).elements.length : Int)=
        (markedTowerPhysicalColorMultinomialFactor parent.vertices frame parent.marks : Int)*
          ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
            markedTowerNumericMixedEntryChildSignatureHistogramConvolution parent.vertices frame parent.marks indexing key d hist) := by
  intros parent recovered frame fuel indexing key hist
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame parent.marks none recovered.fst.property.2
  rw [cardinality_product ⟨markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none⟩
    ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
      parent.header indexing key d none hist⟩,Int.natCast_mul,
    cardinality_from_listing _ (markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none)]
  rw [marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_original_child_signature_count
    state loopless accepted d ancestor positive indexing key hist]
  rw [Int.mul_left_comm _ (markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int),Int.mul_assoc,
    marked_tower_original_ENTIRE_fresh_pinned_child_signature_convolution_scaled_mixed_entry
      parent.vertices frame parent.marks none pins.1 pins.2.1 pins.2.2.1,Int.mul_left_comm]

/-- The actual nonempty unmarked pool is retained as an exact divisor, for BOTH
complete native and independently specified parent SOURCE histogram stocks. -/
theorem marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_native_SOURCE_mixed_entry_division
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let fuel := 2*parent.vertices.elements.length
    ∀ (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
      (hist : Fin d → Nat),
      let coefficient := (markedTowerPhysicalColorMultinomialFactor parent.vertices frame parent.marks : Int)*
        ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
          markedTowerNumericMixedEntryChildSignatureHistogramConvolution parent.vertices frame parent.marks indexing key d hist) /
            ((markedTowerPhysicalLabelPool parent.vertices frame parent.marks false).elements.length : Int)
      (finiteCardinality ⟨productListing (markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none)
        (markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
          parent.header indexing key d none hist)⟩ : Int)=coefficient ∧
      (finiteCardinality ⟨productListing (markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none)
        (markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel parent.vertices frame parent.marks (some none)
          indexing key d hist)⟩ : Int)=coefficient := by
  intros parent recovered frame fuel indexing key hist coefficient
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame parent.marks none recovered.fst.property.2
  have inhabited := finite_listing_positive (markedTowerPhysicalLabelPool parent.vertices frame parent.marks false)
    ⟨none,pins.1,decide_eq_false pins.2.1⟩
  have nonzero : ((markedTowerPhysicalLabelPool parent.vertices frame parent.marks false).elements.length : Int)≠0 := by omega
  have scaled := marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_fresh_pinned_mixed_entry_count
    state loopless accepted d ancestor positive indexing key hist
  have native := (Int.ediv_eq_of_eq_mul_left nonzero scaled.symm).symm
  refine ⟨native,?_⟩
  let labels := markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel parent.vertices frame parent.marks (some none)
    parent.header recovered.snd.property.1 indexing key d none rfl hist
  have parentCount := cardinality_bijection
    ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
      parent.header indexing key d none hist⟩
    ⟨markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel parent.vertices frame parent.marks (some none)
      indexing key d hist⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none⟩
    ⟨markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel parent.vertices frame parent.marks (some none)
      indexing key d hist⟩,←parentCount]
  rw [cardinality_product ⟨markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none⟩
    ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
      parent.header indexing key d none hist⟩] at native
  exact native

end ReducibleFlow.Formal


/-! ENTIRE original returned full-signature graphs and independent SOURCE stocks
partition over all actual fresh-tagged physical profiles. Literal tags and all
graph edges survive BOTH maps. ALL child indexings have exact J! multiplicity;
actual profile namings have their positive repeated-profile factorial product.
Every child coefficient is an original returned graph/tag fiber at proved
sufficient fuel. Elimination of realized physical shapes into the production
W/children arithmetic and the genuine cache/PROGRAM joins remain open. -/

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

section FullSignaturePhysicalCensus
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) (hist : Fin depth → Nat)

abbrev MarkedTowerFinitePhysicalParentHistogram :=
  Sigma fun tag : C → Option (Fin depth) =>
    {contents : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices frame marks (some fresh) //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices frame header marks (some fresh) contents} //
      (∀ a,markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks (some fresh) contents.val) a fresh ↔ tag a≠none) ∧
      (∀ i,(tagFiberListing vertices tag (some i)).elements.length=hist i)}

noncomputable def markedTowerFinitePhysicalParentHistogramListing :
    FiniteListing (MarkedTowerFinitePhysicalParentHistogram fuel vertices frame header marks fresh depth hist) :=
  sigmaListing (generalPiListing vertices (fun _ => optionListing (finListing depth))) (fun _ =>
    subtypeListing (markedTowerFiniteNativeAcceptedPhysicalContentsListing fuel vertices frame header marks (some fresh)) _)

noncomputable def markedTowerFiniteParentHistogramALLKeyIndexingListing :=
  sigmaListing (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) (fun key =>
    sigmaListing (markedTowerFiniteNativeChildIndexingListing frame) (fun indexing =>
      markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks (some fresh) header indexing key depth fresh hist))

noncomputable def markedTowerFiniteParentHistogramALLKeyIndexingCensus : Nat :=
  ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
    ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
      finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks
        (some fresh) header indexing key depth fresh hist⟩)).sum)).sum

noncomputable def markedTowerFiniteParentHistogramALLKeyPhysicalLabels :
    LabelIso
      (Sigma fun key : MarkedTowerFiniteNativeFullKey frame =>
        Sigma fun indexing : MarkedTowerFiniteNativeChildIndexing frame =>
          {data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks (some fresh) header indexing key depth fresh //
            ∀ i,(tagFiberListing vertices data.fst (some i)).elements.length=hist i})
      (MarkedTowerFinitePhysicalParentHistogram fuel vertices frame header marks fresh depth hist ×
        MarkedTowerFiniteNativeChildIndexing frame) := by
  let nodes := markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame header marks (some fresh)
  exact {
    forward := fun data =>
      (⟨data.snd.snd.val.fst,⟨nodes.backward data.snd.snd.val.snd.val.val,
        data.snd.snd.val.snd.property,data.snd.snd.property⟩⟩,data.snd.fst)
    backward := fun data =>
      let node := nodes.forward data.1.snd.val
      ⟨levelActualNamedChildInputKey frame.vertices data.2 node.val.fst,data.2,
        ⟨⟨data.1.fst,⟨⟨node,rfl⟩,by
          change ∀ a,markedTowerPhysicalTreeRelation
            (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks (some fresh)
              (nodes.backward (nodes.forward data.1.snd.val)).val) a fresh ↔ data.1.fst a≠none
          rw [nodes.left_inverse]
          exact data.1.snd.property.1⟩⟩,data.1.snd.property.2⟩⟩
    left_inverse := by
      rintro ⟨key,indexing,⟨⟨tag,⟨⟨node,same⟩,pattern⟩⟩,histogram⟩⟩
      dsimp only
      simp only [nodes.right_inverse]
      cases same
      rfl
    right_inverse := by
      rintro ⟨⟨tag,⟨contents,pattern,histogram⟩⟩,indexing⟩
      dsimp only
      simp only [nodes.left_inverse] }

theorem marked_tower_finite_ENTIRE_parent_histogram_ALL_key_indexing_before_J_division :
    markedTowerFiniteParentHistogramALLKeyIndexingCensus fuel vertices frame header marks fresh depth hist=
      finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing fuel vertices frame header marks fresh depth hist⟩ *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  let labels := markedTowerFiniteParentHistogramALLKeyPhysicalLabels fuel vertices frame header marks fresh depth hist
  have count := cardinality_bijection
    ⟨markedTowerFiniteParentHistogramALLKeyIndexingListing fuel vertices frame header marks fresh depth hist⟩
    ⟨productListing (markedTowerFinitePhysicalParentHistogramListing fuel vertices frame header marks fresh depth hist)
      (markedTowerFiniteNativeChildIndexingListing frame)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_product ⟨markedTowerFinitePhysicalParentHistogramListing fuel vertices frame header marks fresh depth hist⟩
    ⟨markedTowerFiniteNativeChildIndexingListing frame⟩,marked_tower_finite_native_ENTIRE_ALL_child_indexings_J_factorial] at count
  refine (show markedTowerFiniteParentHistogramALLKeyIndexingCensus fuel vertices frame header marks fresh depth hist=
    finiteCardinality ⟨markedTowerFiniteParentHistogramALLKeyIndexingListing fuel vertices frame header marks fresh depth hist⟩ from ?_).trans count
  rw [cardinality_sigma (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    (fun key => ⟨sigmaListing (markedTowerFiniteNativeChildIndexingListing frame) (fun indexing =>
      markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks (some fresh) header indexing key depth fresh hist)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact (cardinality_sigma (markedTowerFiniteNativeChildIndexingListing frame)
    (fun indexing => ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks
      (some fresh) header indexing key depth fresh hist⟩) _).symm

end FullSignaturePhysicalCensus
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

abbrev MarkedTowerFreshHistogramDecoration (A : Type u) (shoots : A → C → Prop)
    (vertices : FiniteListing C) (depth : Nat) (hist : Fin depth → Nat) :=
  Sigma fun tag : C → Option (Fin depth) =>
    {a : A // (∀ v,shoots a v ↔ tag v≠none) ∧
      (∀ i,(tagFiberListing vertices tag (some i)).elements.length=hist i)}

noncomputable def markedTowerFreshHistogramDecorationListing
    {A : Type u} (objects : FiniteListing A) (shoots : A → C → Prop)
    (vertices : FiniteListing C) (depth : Nat) (hist : Fin depth → Nat) :
    FiniteListing (MarkedTowerFreshHistogramDecoration A shoots vertices depth hist) :=
  sigmaListing (generalPiListing vertices (fun _ => optionListing (finListing depth)))
    (fun _ => subtypeListing objects _)

def markedTowerFreshHistogramDecorationLabels
    {A B : Type u} (objects : LabelIso A B) (shoots : A → C → Prop) (other : B → C → Prop)
    (vertices : FiniteListing C) (depth : Nat) (hist : Fin depth → Nat)
    (same : ∀ a v,shoots a v ↔ other (objects.forward a) v) :
    LabelIso (MarkedTowerFreshHistogramDecoration A shoots vertices depth hist)
      (MarkedTowerFreshHistogramDecoration B other vertices depth hist) where
  forward data := ⟨data.fst,objects.forward data.snd.val,
    fun v => (same data.snd.val v).symm.trans (data.snd.property.1 v),data.snd.property.2⟩
  backward data := ⟨data.fst,objects.backward data.snd.val,by
    intro v
    have point := same (objects.backward data.snd.val) v
    rw [objects.right_inverse] at point
    exact point.trans (data.snd.property.1 v),data.snd.property.2⟩
  left_inverse := by
    rintro ⟨tag,a,pattern,histogram⟩
    dsimp only
    refine Sigma.ext rfl ?_
    exact heq_of_eq (Subtype.ext (objects.left_inverse a))
  right_inverse := by
    rintro ⟨tag,a,pattern,histogram⟩
    dsimp only
    refine Sigma.ext rfl ?_
    exact heq_of_eq (Subtype.ext (objects.right_inverse a))

noncomputable def markedTowerOriginalReturnedFullSignatureProfileListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :=
  subtypeListing (markedTowerOriginalReturnedFullSignatureFiberListing vertices header marks fresh depth hist)
    (fun data => markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh data.val.fst=profile.val)

noncomputable def markedTowerOriginalReturnedFullSignatureALLProfilesListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat) :=
  sigmaListing (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist)

noncomputable def markedTowerOriginalReturnedFullSignatureALLProfilesLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat) :
    LabelIso
      {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
        markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=hist}
      (Sigma fun profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh =>
        {data : {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
          markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=hist} //
          markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh data.val.fst=profile.val}) where
  forward data := ⟨markedTowerFiniteReturnedFreshOriginalNumericProfileTag vertices header marks fresh data.val.fst,data,rfl⟩
  backward data := data.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨profile,data,same⟩
    have equal : markedTowerFiniteReturnedFreshOriginalNumericProfileTag vertices header marks fresh data.val.fst=profile := Subtype.ext same
    cases equal
    rfl

noncomputable def markedTowerOriginalReturnedFullSignatureProfileDecorationLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    LabelIso
      {data : {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
        markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=hist} //
        markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh data.val.fst=profile.val}
      (MarkedTowerFreshHistogramDecoration
        {graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh) //
          markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh graph=profile.val}
        (fun graph a => graph.val.val.val.val a fresh) vertices (depth+1) hist) where
  forward data := ⟨data.val.val.snd.val,⟨⟨data.val.val.fst,data.property⟩,
    data.val.val.snd.property,fun i => congrFun data.val.property i⟩⟩
  backward data := ⟨⟨⟨data.snd.val.val,⟨data.fst,data.snd.property.1⟩⟩,
    funext data.snd.property.2⟩,data.snd.val.property⟩
  left_inverse := by rintro ⟨⟨⟨graph,tag,pattern⟩,histogram⟩,profile⟩; rfl
  right_inverse := by rintro ⟨tag,⟨⟨graph,profile⟩,pattern,histogram⟩⟩; rfl

abbrev MarkedTowerFiniteFullSignatureNumericProfileShapes
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :=
  {shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) //
    markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh shape=profile.val}

noncomputable def markedTowerFiniteFullSignatureNumericProfileShapeListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    FiniteListing (MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile) :=
  subtypeListing (markedTowerFiniteNativeShapeListing vertices header marks (some fresh)) _

noncomputable def markedTowerFiniteFullSignatureNumericProfilePhysicalListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :=
  sigmaListing (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile) (fun shape =>
    markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist)

noncomputable def markedTowerOriginalFullSignatureProfilePhysicalLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    LabelIso
      {data : {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
        markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=hist} //
        markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh data.val.fst=profile.val}
      (Sigma fun shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile =>
        MarkedTowerFinitePhysicalParentHistogram (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist) := by
  let graphs := markedTowerFiniteReturnedFreshOriginalNumericProfileNativeLabels vertices header marks fresh profile
  let nodes := markedSubtypeLabels
    (markedTowerFiniteNativePopulationNodeLabels (2*vertices.elements.length) vertices header marks (some fresh))
    (fun finite => markedTowerFiniteReturnedFreshNativeNumericProfileHistogram (2*vertices.elements.length) vertices header marks fresh finite=profile.val)
    (fun node => markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh node.fst=profile.val)
    (fun _ => Iff.rfl)
  let first := markedTowerFreshHistogramDecorationLabels (graphs.trans nodes)
    (fun graph a => graph.val.val.val.val a fresh)
    (fun node a => markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices node.val.fst.val) marks (some fresh) node.val.snd.val) a fresh)
    vertices (depth+1) hist (by
      intro graph a
      have inverse := (markedTowerFiniteReturnedNativeOriginalLabels vertices header marks (some fresh)).right_inverse graph.val
      have same := congrArg (fun original : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh) => original.val.val.val a fresh) inverse
      exact Iff.of_eq same.symm)
  let flatten : LabelIso
      (MarkedTowerFreshHistogramDecoration
        {node : MarkedTowerFiniteNativeNodeContents (2*vertices.elements.length) vertices header marks (some fresh) //
          markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh node.fst=profile.val}
        (fun node a => markedTowerPhysicalTreeRelation
          (markedTowerFiniteNativePhysicalContentsDecode (2*vertices.elements.length) vertices
            (markedTowerFiniteEntryShapeFrame vertices node.val.fst.val) marks (some fresh) node.val.snd.val) a fresh)
        vertices (depth+1) hist)
      (Sigma fun shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile =>
        MarkedTowerFinitePhysicalParentHistogram (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist) := {
    forward := fun data => ⟨⟨data.snd.val.val.fst,data.snd.val.property⟩,
      ⟨data.fst,data.snd.val.val.snd,data.snd.property⟩⟩
    backward := fun data => ⟨data.snd.fst,⟨⟨⟨data.fst.val,data.snd.snd.val⟩,data.fst.property⟩,data.snd.snd.property⟩⟩
    left_inverse := by rintro ⟨tag,⟨⟨⟨shape,contents⟩,profile⟩,pattern⟩⟩; rfl
    right_inverse := by rintro ⟨⟨shape,profile⟩,tag,contents,pattern⟩; rfl }
  exact (markedTowerOriginalReturnedFullSignatureProfileDecorationLabels vertices header marks fresh depth hist profile).trans
    (first.trans flatten)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

theorem marked_tower_physical_fresh_ENTIRE_ALL_child_original_fuel_bound
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    ∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
      2*(optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length≤2*vertices.elements.length := by
  intro q
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have different : frame.owner fresh≠q.val := by
    intro same
    rcases q.property with ⟨a,b,ha,hb,ne⟩
    exact ne ((pins.2.2.2 a (ha.trans same.symm)).trans (pins.2.2.2 b (hb.trans same.symm)).symm)
  let cells := subtypeListing vertices (fun a => frame.owner a=q.val)
  let inject : Option {a : C // frame.owner a=q.val} → C := fun a => a.elim fresh Subtype.val
  have outside (a : {a : C // frame.owner a=q.val}) : a.val≠fresh := by
    intro same
    exact different ((congrArg frame.owner same).symm.trans a.property)
  have one := cardinality_injection ⟨optionListing cells⟩ ⟨vertices⟩ inject (by
    intro a b same
    cases a with
    | none => cases b with
      | none => rfl
      | some b => exact False.elim (outside b same.symm)
    | some a => cases b with
      | none => exact False.elim (outside a same)
      | some b => exact congrArg some (Subtype.ext same))
  rw [cardinality_from_listing _ (optionListing cells),cardinality_from_listing _ vertices] at one
  exact Nat.mul_le_mul_left 2 one

noncomputable def markedTowerOriginalParentHistogramALLKeyCoefficient
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (header : C)
    (marks : C → Prop) (fresh : C) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
    ((markedTowerFiniteNativeChildIndexingListing frame).elements.map (fun indexing =>
      ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks (some fresh) key : Int)*
        (if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
          markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist else 0)).toNat)).sum)).sum

theorem marked_tower_original_ENTIRE_ALL_keys_parent_histogram_coefficient
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (header : C)
    (marks : C → Prop) (fresh : C) (depth : Nat) (hist : Fin depth → Nat)
    (root : frame.entry frame.root=header)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    markedTowerFiniteParentHistogramALLKeyIndexingCensus (2*vertices.elements.length) vertices frame header marks fresh depth hist=
      markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh depth hist := by
  unfold markedTowerFiniteParentHistogramALLKeyIndexingCensus markedTowerOriginalParentHistogramALLKeyCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  apply congrArg List.sum
  apply List.map_congr_left
  intro indexing _
  have counted := (marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_independent_signature_convolution
    (2*vertices.elements.length) vertices frame marks (some fresh) header root indexing key depth fresh rfl hist colors).2.2
  rw [marked_tower_finite_ENTIRE_child_signature_convolution_original_graphs _ vertices frame marks indexing key depth hist
    (marked_tower_physical_fresh_ENTIRE_ALL_child_original_fuel_bound vertices frame marks fresh colors)] at counted
  exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat counted)

noncomputable def markedTowerOriginalFullSignatureProfileCensus
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) : Nat :=
  ((markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile).elements.map (fun shape =>
    let frame := markedTowerFiniteEntryShapeFrame vertices shape.val.val
    markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist /
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))).sum

theorem marked_tower_original_ENTIRE_full_signature_profile_actual_child_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerOriginalFullSignatureProfileCensus vertices header marks fresh depth hist profile := by
  let labels := markedTowerOriginalFullSignatureProfilePhysicalLabels vertices header marks fresh depth hist profile
  have count := cardinality_bijection
    ⟨markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile⟩
    ⟨markedTowerFiniteFullSignatureNumericProfilePhysicalListing vertices header marks fresh depth hist profile⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile),
    cardinality_sigma (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile)
      (fun shape => ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist⟩)] at count
  refine count.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  have counted := marked_tower_finite_ENTIRE_parent_histogram_ALL_key_indexing_before_J_division
    (2*vertices.elements.length) vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist
  rw [marked_tower_original_ENTIRE_ALL_keys_parent_histogram_coefficient vertices
    (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist shape.val.property.1 shape.val.property.2] at counted
  exact ((congrArg (fun n => n / Factorial (selectionSize
    (markedTowerFiniteEntryShapeFrame vertices shape.val.val).vertices.elements
    (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices shape.val.val)))) counted).trans
      (Nat.mul_div_cancel _ (factorial_positive _))).symm

theorem marked_tower_original_ENTIRE_full_signature_ALL_profiles_actual_child_census
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerOriginalFullSignatureProfileCensus vertices header marks fresh depth hist)).sum := by
  let labels := markedTowerOriginalReturnedFullSignatureALLProfilesLabels vertices header marks fresh depth hist
  have count := cardinality_bijection
    ⟨markedTowerOriginalReturnedFullSignatureFiberListing vertices header marks fresh depth hist⟩
    ⟨markedTowerOriginalReturnedFullSignatureALLProfilesListing vertices header marks fresh depth hist⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_sigma (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (fun profile => ⟨markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile⟩)] at count
  refine count.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (cardinality_from_listing _ _).trans
    (marked_tower_original_ENTIRE_full_signature_profile_actual_child_census vertices header marks fresh depth hist profile)

noncomputable def markedTowerFullSignatureProfileNamingListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile) :=
  markedTowerPhysicalFreshProfileShapeNamesListing vertices
    (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh shape.val.val

theorem marked_tower_original_ENTIRE_full_signature_profile_naming_fiber
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile) :
    (markedTowerFullSignatureProfileNamingListing vertices header marks fresh profile shape).elements.length=
      markedTowerPhysicalFreshProfileNamingFactor vertices
        (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh := by
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  have root := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile
  have reference := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_frame_histogram vertices header marks fresh profile
  have tags : markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val=
      (fun q => (decide (q.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val.val q)) := by
    funext q
    unfold markedTowerFiniteEntryShapeFreshSlotProfile
    rw [root]
  have namesExist : Nonempty (ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
      (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val)) := by
    apply (colored_labels_exist_iff_sizes frame.vertices
      (subtypeListing vertices (fun a => shape.val.val.fst.val a=a)) _ _).mpr
    intro tag
    rw [tags]
    exact (congrFun reference tag).trans (congrFun shape.property tag).symm
  exact marked_tower_physical_fresh_ENTIRE_profile_naming_fiber_count vertices frame marks fresh
    ⟨⟨shape.val.val,shape.val.property.1.trans root.symm⟩,namesExist⟩

noncomputable def markedTowerOriginalFullSignatureNamedProfilePhysicalListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :=
  sigmaListing (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile) (fun shape =>
    productListing (markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist)
      (markedTowerFullSignatureProfileNamingListing vertices header marks fresh profile shape))

theorem marked_tower_original_ENTIRE_full_signature_named_profile_actual_stock_scaled_count
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    finiteCardinality ⟨markedTowerOriginalFullSignatureNamedProfilePhysicalListing vertices header marks fresh depth hist profile⟩=
      (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length *
        markedTowerPhysicalFreshProfileNamingFactor vertices
          (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh := by
  let labels := markedTowerOriginalFullSignatureProfilePhysicalLabels vertices header marks fresh depth hist profile
  have original := cardinality_bijection
    ⟨markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile⟩
    ⟨markedTowerFiniteFullSignatureNumericProfilePhysicalListing vertices header marks fresh depth hist profile⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile),
    cardinality_sigma (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile)
      (fun shape => ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist⟩)] at original
  rw [original,←sum_map_mul_right_nat]
  rw [cardinality_sigma (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile)
    (fun shape => ⟨productListing (markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist)
      (markedTowerFullSignatureProfileNamingListing vertices header marks fresh profile shape)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  rw [cardinality_product ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
    (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist⟩
    ⟨markedTowerFullSignatureProfileNamingListing vertices header marks fresh profile shape⟩,
    cardinality_from_listing _ (markedTowerFullSignatureProfileNamingListing vertices header marks fresh profile shape),
    marked_tower_original_ENTIRE_full_signature_profile_naming_fiber]

noncomputable def markedTowerOriginalFullSignatureProfileBothNamingCensus
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) : Nat :=
  ((markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile).elements.map (fun shape =>
    let frame := markedTowerFiniteEntryShapeFrame vertices shape.val.val
    ((markedTowerFullSignatureProfileNamingListing vertices header marks fresh profile shape).elements.map (fun _ =>
      markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist /
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))).sum)).sum /
      markedTowerPhysicalFreshProfileNamingFactor vertices
        (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh

theorem marked_tower_original_ENTIRE_full_signature_profile_both_actual_naming_divisions
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerOriginalFullSignatureProfileBothNamingCensus vertices header marks fresh depth hist profile := by
  unfold markedTowerOriginalFullSignatureProfileBothNamingCensus
  have point : ∀ shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile,
      ((markedTowerFullSignatureProfileNamingListing vertices header marks fresh profile shape).elements.map (fun _ =>
        markedTowerOriginalParentHistogramALLKeyCoefficient vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
          header marks fresh (depth+1) hist / Factorial (selectionSize
            (markedTowerFiniteEntryShapeFrame vertices shape.val.val).vertices.elements
            (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices shape.val.val))))).sum=
      (markedTowerOriginalParentHistogramALLKeyCoefficient vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
        header marks fresh (depth+1) hist / Factorial (selectionSize
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val).vertices.elements
          (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices shape.val.val)))) *
        markedTowerPhysicalFreshProfileNamingFactor vertices
          (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh := by
    intro shape
    rw [sum_map_constant,marked_tower_original_ENTIRE_full_signature_profile_naming_fiber,Nat.mul_comm]
  simp only [point]
  rw [sum_map_mul_right_nat]
  change _ = markedTowerOriginalFullSignatureProfileCensus vertices header marks fresh depth hist profile *
    markedTowerPhysicalFreshProfileNamingFactor vertices
      (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh /
    markedTowerPhysicalFreshProfileNamingFactor vertices
      (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh
  rw [←marked_tower_original_ENTIRE_full_signature_profile_actual_child_census,
    Nat.mul_div_cancel _ (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices
      (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh)]

theorem marked_tower_original_ENTIRE_full_signature_ALL_profiles_both_actual_naming_divisions
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerOriginalFullSignatureProfileBothNamingCensus vertices header marks fresh depth hist)).sum := by
  rw [marked_tower_original_ENTIRE_full_signature_ALL_profiles_actual_child_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_full_signature_profile_actual_child_census vertices header marks fresh depth hist profile).symm.trans
    (marked_tower_original_ENTIRE_full_signature_profile_both_actual_naming_divisions vertices header marks fresh depth hist profile)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
variable {C : Type u}

section PhysicalFullSignatureSource
variable (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) (hist : Fin depth → Nat)
variable (root : frame.entry frame.root=header)

noncomputable def markedTowerFinitePhysicalParentHistogramCanonicalSourceListing :=
  sigmaListing (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) (fun key =>
    markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel vertices frame marks (some fresh)
      (markedTowerPhysicalActualNativeChildIndexing frame) key depth hist)

noncomputable def markedTowerFinitePhysicalParentHistogramCanonicalSourceLabels :
    LabelIso (MarkedTowerFinitePhysicalParentHistogram fuel vertices frame header marks fresh depth hist)
      (Sigma fun key : MarkedTowerFiniteNativeFullKey frame =>
        MarkedTowerFiniteWholeParentHistogramFULLKeySources fuel vertices frame marks (some fresh)
          (markedTowerPhysicalActualNativeChildIndexing frame) key depth hist) := by
  let indexing := markedTowerPhysicalActualNativeChildIndexing frame
  let nodes := markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame header marks (some fresh)
  let whole := markedTowerFiniteParentHistogramALLKeyPhysicalLabels fuel vertices frame header marks fresh depth hist
  let native : LabelIso (MarkedTowerFinitePhysicalParentHistogram fuel vertices frame header marks fresh depth hist)
      (Sigma fun key : MarkedTowerFiniteNativeFullKey frame =>
        {data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks (some fresh) header indexing key depth fresh //
          ∀ i,(tagFiberListing vertices data.fst (some i)).elements.length=hist i}) := {
    forward := fun data =>
      let named := whole.backward (data,indexing)
      ⟨named.fst,named.snd.snd⟩
    backward := fun data => (whole.forward ⟨data.fst,indexing,data.snd⟩).1
    left_inverse := by
      intro data
      exact congrArg Prod.fst (whole.right_inverse (data,indexing))
    right_inverse := by
      rintro ⟨key,⟨⟨tag,⟨⟨node,same⟩,pattern⟩⟩,histogram⟩⟩
      dsimp only [whole,markedTowerFiniteParentHistogramALLKeyPhysicalLabels]
      cases same
      rfl }
  exact native.trans (sigmaFiberwiseLabels _ _ (fun key =>
    markedTowerFiniteWholeNativeParentHistogramSourceLabels fuel vertices frame marks (some fresh)
      header root indexing key depth fresh rfl hist))

include root in
theorem marked_tower_finite_ENTIRE_canonical_full_signature_SOURCE_literal_tags
    (data : MarkedTowerFinitePhysicalParentHistogram fuel vertices frame header marks fresh depth hist) (a : C) :
    ((markedTowerFinitePhysicalParentHistogramCanonicalSourceLabels fuel vertices frame header marks fresh depth hist root).forward data).snd.snd.snd.val.snd.val a=
      data.fst a := rfl

end PhysicalFullSignatureSource

noncomputable def markedTowerOriginalFullSignatureProfileSourceListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :=
  sigmaListing (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile) (fun shape =>
    markedTowerFinitePhysicalParentHistogramCanonicalSourceListing (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks fresh (depth+1) hist)

noncomputable def markedTowerOriginalFullSignatureProfileSourceLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    LabelIso
      {data : {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
        markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=hist} //
        markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh data.val.fst=profile.val}
      (Sigma fun shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile =>
        Sigma fun key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices shape.val.val) =>
          MarkedTowerFiniteWholeParentHistogramFULLKeySources (2*vertices.elements.length) vertices
            (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh)
            (markedTowerPhysicalActualNativeChildIndexing (markedTowerFiniteEntryShapeFrame vertices shape.val.val)) key (depth+1) hist) :=
  (markedTowerOriginalFullSignatureProfilePhysicalLabels vertices header marks fresh depth hist profile).trans
    (sigmaFiberwiseLabels _ _ (fun shape =>
      markedTowerFinitePhysicalParentHistogramCanonicalSourceLabels (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist shape.val.property.1))

noncomputable def markedTowerOriginalFullSignatureALLProfilesSourceListing
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat) :=
  sigmaListing (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (markedTowerOriginalFullSignatureProfileSourceListing vertices header marks fresh depth hist)

noncomputable def markedTowerOriginalFullSignatureALLProfilesSourceLabels
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat) :=
  (markedTowerOriginalReturnedFullSignatureALLProfilesLabels vertices header marks fresh depth hist).trans
    (sigmaFiberwiseLabels _ _ (markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist))

theorem marked_tower_original_ENTIRE_full_signature_ALL_profiles_SOURCE_both_inverses_and_count
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerOriginalFullSignatureProfileBothNamingCensus vertices header marks fresh depth hist)).sum := by
  dsimp only
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
  have same := cardinality_bijection
    ⟨markedTowerOriginalReturnedFullSignatureFiberListing vertices header marks fresh depth hist⟩
    ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact same.symm.trans (marked_tower_original_ENTIRE_full_signature_ALL_profiles_both_actual_naming_divisions
    vertices header marks fresh depth hist)

noncomputable def markedTowerOriginalFullSignatureProfileSourceForget
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (stock : Sigma fun shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile =>
      Sigma fun key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices shape.val.val) =>
        MarkedTowerFiniteWholeParentHistogramFULLKeySources (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh)
          (markedTowerPhysicalActualNativeChildIndexing (markedTowerFiniteEntryShapeFrame vertices shape.val.val)) key (depth+1) hist) :
    MarkedTowerFiniteReturnedFreshIndependentSourceStocks (2*vertices.elements.length) vertices header marks fresh :=
  ⟨stock.fst.val,stock.snd.snd.fst.val,stock.snd.snd.snd.fst,stock.snd.snd.snd.snd.val.fst⟩

theorem marked_tower_original_ENTIRE_full_signature_profile_SOURCE_forget_coordinates
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (data : {data : {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
      markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=hist} //
      markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh data.val.fst=profile.val}) :
    markedTowerOriginalFullSignatureProfileSourceForget vertices header marks fresh depth hist profile
      ((markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile).forward data)=
        (markedTowerFiniteReturnedFreshOriginalIndependentSourceLabels vertices header marks fresh).forward data.val.val.fst := rfl

theorem marked_tower_original_ENTIRE_full_signature_profile_SOURCE_literal_tags
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (data : {data : {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
      markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=hist} //
      markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh data.val.fst=profile.val}) (a : C) :
    ((markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile).forward data).snd.snd.snd.snd.val.snd.val a=
      data.val.val.snd.val a := rfl

theorem marked_tower_original_ENTIRE_full_signature_profile_SOURCE_decode_ENTIRE_graph
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (data : {data : {data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth //
      markedTowerOriginalReturnedFullSignature vertices header marks fresh depth data=hist} //
      markedTowerFiniteReturnedFreshOriginalNumericProfileHistogram vertices header marks fresh data.val.fst=profile.val}) :
    markedTowerPhysicalTreeRelation (markedTowerFiniteReturnedFreshIndependentSourceDecode
      (2*vertices.elements.length) vertices header marks fresh
      (markedTowerOriginalFullSignatureProfileSourceForget vertices header marks fresh depth hist profile
        ((markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile).forward data)))=
          data.val.val.fst.val.val.val := by
  rw [marked_tower_original_ENTIRE_full_signature_profile_SOURCE_forget_coordinates]
  exact marked_tower_ENTIRE_original_returned_graph_source_decode vertices header marks fresh data.val.val.fst

theorem marked_tower_original_ENTIRE_full_signature_profile_SOURCE_backward_graph_and_tags
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (stock : Sigma fun shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile =>
      Sigma fun key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices shape.val.val) =>
        MarkedTowerFiniteWholeParentHistogramFULLKeySources (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) marks (some fresh)
          (markedTowerPhysicalActualNativeChildIndexing (markedTowerFiniteEntryShapeFrame vertices shape.val.val)) key (depth+1) hist) :
    let recovered := (markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile).backward stock
    recovered.val.val.fst.val.val.val=
      markedTowerPhysicalTreeRelation (markedTowerFiniteReturnedFreshIndependentSourceDecode
        (2*vertices.elements.length) vertices header marks fresh
        (markedTowerOriginalFullSignatureProfileSourceForget vertices header marks fresh depth hist profile stock)) ∧
    (∀ a,recovered.val.val.snd.val a=stock.snd.snd.snd.snd.val.snd.val a) := by
  let labels := markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile
  have graph := marked_tower_original_ENTIRE_full_signature_profile_SOURCE_decode_ENTIRE_graph vertices header marks fresh depth hist profile
    (labels.backward stock)
  have tags := marked_tower_original_ENTIRE_full_signature_profile_SOURCE_literal_tags vertices header marks fresh depth hist profile
    (labels.backward stock)
  change markedTowerPhysicalTreeRelation (markedTowerFiniteReturnedFreshIndependentSourceDecode
    (2*vertices.elements.length) vertices header marks fresh
    (markedTowerOriginalFullSignatureProfileSourceForget vertices header marks fresh depth hist profile
      (labels.forward (labels.backward stock))))=(labels.backward stock).val.val.fst.val.val.val at graph
  rw [labels.right_inverse] at graph
  refine ⟨graph.symm,?_⟩
  intro a
  have point := tags a
  change (labels.forward (labels.backward stock)).snd.snd.snd.snd.val.snd.val a=(labels.backward stock).val.val.snd.val a at point
  rw [labels.right_inverse] at point
  exact point.symm

end ReducibleFlow.Formal


/-! FR480: BOTH complete accepted-frame and literal parent-histogram maps
through physical relabeling, independent fresh-pinned allocations and named
entry normalization. The ENTIRE original returned full-signature census now
uses the actual allocation factors and BOTH naming divisions over ALL numeric
profiles. Production W/children arithmetic and SOURCE/cache/PROGRAM remain open. -/


namespace ReducibleFlow.Formal
open Classical
universe u

section FinitePhysicalFrameContentsTransport
variable {C D : Type u} (fuel : Nat) (vertices : FiniteListing C) (target : FiniteListing D)
variable (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
variable (labels : LabelIso C D) (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marks : C → Prop) (otherMarks : D → Prop)
variable (marked : ∀ a,marks a ↔ otherMarks (labels.forward a)) (ret : Option C)

noncomputable def markedTowerFrameFiniteNativeOuterLabels :
    LabelIso (MarkedTowerPhysicalNativeOuter first marks (ret.map first.owner))
      (MarkedTowerPhysicalNativeOuter second otherMarks ((ret.map labels.forward).map second.owner)) := by
  apply levelMarkedFlatGraphRelabelLabels first.vertices second.vertices coords.quotient
    first.root second.root _ _ _ _ coords.root
  · intro q
    have proper : coords.quotient.forward q≠second.root ↔ q≠first.root := by
      rw [←coords.root]
      exact not_congr ⟨label_iso_injective coords.quotient,congrArg coords.quotient.forward⟩
    have fat := marked_tower_physical_matched_ALL_fat_cells coords q
    have mark : (∃ a,otherMarks a ∧ second.owner a=coords.quotient.forward q) ↔
        (∃ a,marks a ∧ first.owner a=q) := by
      constructor
      · rintro ⟨a,ha,owner⟩
        refine ⟨labels.backward a,?_,?_⟩
        · exact (marked _).mpr ((labels.right_inverse a).symm ▸ ha)
        · apply label_iso_injective coords.quotient
          have moved : coords.quotient.forward (first.owner (labels.backward a))=second.owner a := by
            simpa only [labels.right_inverse] using coords.owner (labels.backward a)
          exact moved.trans owner
      · rintro ⟨a,ha,owner⟩
        exact ⟨labels.forward a,(marked a).mp ha,(coords.owner a).symm.trans (congrArg coords.quotient.forward owner)⟩
    change ((coords.quotient.forward q≠second.root ∧ (∃ a,otherMarks a ∧ second.owner a=coords.quotient.forward q) ∧
      ¬ MarkedTowerPhysicalCellFat second (coords.quotient.forward q)) ∨
      (coords.quotient.forward q≠second.root ∧ MarkedTowerPhysicalCellFat second (coords.quotient.forward q))) ↔ _
    exact or_congr (and_congr proper (and_congr mark (not_congr fat.symm))) (and_congr proper fat.symm)
  · cases ret with
    | none => rfl
    | some a => exact congrArg some (coords.owner a)

noncomputable def markedTowerFrameFiniteNativeArcLabels
    (outer : MarkedTowerPhysicalNativeOuter first marks (ret.map first.owner)) :
    LabelIso (SelfcoreTowerArc outer.val)
      (SelfcoreTowerArc ((markedTowerFrameFiniteNativeOuterLabels first second labels coords marks otherMarks marked ret).forward outer).val) where
  forward arc := ⟨(coords.quotient.forward arc.val.1,coords.quotient.forward arc.val.2),by
    change outer.val (coords.quotient.backward (coords.quotient.forward arc.val.1))
      (coords.quotient.backward (coords.quotient.forward arc.val.2))
    rw [coords.quotient.left_inverse,coords.quotient.left_inverse]
    exact arc.property⟩
  backward arc := ⟨(coords.quotient.backward arc.val.1,coords.quotient.backward arc.val.2),arc.property⟩
  left_inverse arc := Subtype.ext (Prod.ext (coords.quotient.left_inverse arc.val.1) (coords.quotient.left_inverse arc.val.2))
  right_inverse arc := Subtype.ext (Prod.ext (coords.quotient.right_inverse arc.val.1) (coords.quotient.right_inverse arc.val.2))

noncomputable def markedTowerFrameFiniteNativeSourceLabels
    (outer : MarkedTowerPhysicalNativeOuter first marks (ret.map first.owner)) :
    LabelIso (MarkedTowerPhysicalNativeSources first marks (ret.map first.owner) outer)
      (MarkedTowerPhysicalNativeSources second otherMarks ((ret.map labels.forward).map second.owner)
        ((markedTowerFrameFiniteNativeOuterLabels first second labels coords marks otherMarks marked ret).forward outer)) :=
  (dependentPiFiberwiseLabels _ _ (fun arc : SelfcoreTowerArc outer.val =>
    markedTowerPhysicalNonemptyColumnLabels (markedTowerPhysicalMatchedCellLabels coords arc.val.1))).trans
    (dependentPiReindexLabels (markedTowerFrameFiniteNativeArcLabels first second labels coords marks otherMarks marked ret outer)
      (fun arc => {selected : SelfcoreTowerCell second.owner arc.val.1 → Prop // ∃ a,selected a})).symm

noncomputable def markedTowerFrameFiniteNativeChildLabels (q : first.quotient) :
    LabelIso
      (MarkedTowerFiniteIndependentNativePopulation fuel
        (optionListing (subtypeListing vertices (fun a => first.owner a=q)))
        (some ⟨first.entry q,first.entryIn q⟩) (markedTowerFiniteNativeChildMarks first marks q) (some none))
      (MarkedTowerFiniteIndependentNativePopulation fuel
        (optionListing (subtypeListing target (fun a => second.owner a=coords.quotient.forward q)))
        (some ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩)
        (markedTowerFiniteNativeChildMarks second otherMarks (coords.quotient.forward q)) (some none)) := by
  let cell := markedTowerPhysicalMatchedCellLabels coords q
  let shifted := protectedOptionLabels cell
  have point : cell.forward ⟨first.entry q,first.entryIn q⟩=
      ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩ := Subtype.ext (coords.entry q).symm
  have childMarked : ∀ a,markedTowerFiniteNativeChildMarks first marks q a ↔
      markedTowerFiniteNativeChildMarks second otherMarks (coords.quotient.forward q) (shifted.forward a) := by
    intro a
    cases a with
    | none => exact Iff.rfl
    | some a =>
      change (marks a.val ∧ a≠⟨first.entry q,first.entryIn q⟩) ↔
        (otherMarks (labels.forward a.val) ∧ cell.forward a≠⟨second.entry (coords.quotient.forward q),second.entryIn _⟩)
      rw [←point]
      exact and_congr (marked a.val) (not_congr ⟨congrArg cell.forward,label_iso_injective cell⟩)
  exact markedTowerFiniteNativePopulationRelabelLabels fuel _ _ shifted _ _ _ _ (some none) (some none)
    (congrArg some point) childMarked rfl

noncomputable def markedTowerFrameFiniteNativeFatLabels :
    LabelIso {q : first.quotient // MarkedTowerPhysicalCellFat first q}
      {q : second.quotient // MarkedTowerPhysicalCellFat second q} :=
  markedSubtypeLabels coords.quotient _ _ (fun q => (marked_tower_physical_matched_ALL_fat_cells coords q).symm)

noncomputable def markedTowerFrameFiniteNativeChildrenLabels :
    LabelIso (MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks)
      (MarkedTowerFiniteNativeRecursiveChildren fuel target second otherMarks) :=
  (dependentPiFiberwiseLabels _ _ (fun q : {q : first.quotient // MarkedTowerPhysicalCellFat first q} =>
    markedTowerFrameFiniteNativeChildLabels fuel vertices target first second labels coords marks otherMarks marked q.val)).trans
    (dependentPiReindexLabels (markedTowerFrameFiniteNativeFatLabels first second labels coords)
      (fun q => MarkedTowerFiniteIndependentNativePopulation fuel
        (optionListing (subtypeListing target (fun a => second.owner a=q.val)))
        (some ⟨second.entry q.val,second.entryIn q.val⟩) (markedTowerFiniteNativeChildMarks second otherMarks q.val) (some none))).symm

noncomputable def markedTowerFrameFiniteNativeRecursiveContentsLabels :
    LabelIso (MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices first marks ret)
      (MarkedTowerFiniteNativeRecursiveNodeContents fuel target second otherMarks (ret.map labels.forward)) :=
  (sigmaFiberwiseLabels _ _ (fun outer => productTransportLabels
    (markedTowerFrameFiniteNativeSourceLabels first second labels coords marks otherMarks marked ret outer)
    (markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked))).trans
    (dependentSigmaReindexLabels (markedTowerFrameFiniteNativeOuterLabels first second labels coords marks otherMarks marked ret)
      (fun outer => MarkedTowerPhysicalNativeSources second otherMarks ((ret.map labels.forward).map second.owner) outer ×
        MarkedTowerFiniteNativeRecursiveChildren fuel target second otherMarks))

theorem marked_tower_frame_finite_ENTIRE_source_column
    (outer : MarkedTowerPhysicalNativeOuter first marks (ret.map first.owner))
    (sources : MarkedTowerPhysicalNativeSources first marks (ret.map first.owner) outer)
    (arc : SelfcoreTowerArc outer.val) (a : SelfcoreTowerCell first.owner arc.val.1) :
    let arcLabels := markedTowerFrameFiniteNativeArcLabels first second labels coords marks otherMarks marked ret outer
    let carried := (markedTowerFrameFiniteNativeSourceLabels first second labels coords marks otherMarks marked ret outer).forward sources
    (carried (arcLabels.forward arc)).val ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).forward a) ↔
      (sources arc).val a := by
  dsimp only
  have same := congrArg (fun f => f arc)
    ((dependentPiReindexLabels (markedTowerFrameFiniteNativeArcLabels first second labels coords marks otherMarks marked ret outer)
      (fun arc => {selected : SelfcoreTowerCell second.owner arc.val.1 → Prop // ∃ a,selected a})).right_inverse
      ((dependentPiFiberwiseLabels _ _ (fun arc : SelfcoreTowerArc outer.val =>
        markedTowerPhysicalNonemptyColumnLabels (markedTowerPhysicalMatchedCellLabels coords arc.val.1))).forward sources))
  have selected := congrArg (fun column : {selected : SelfcoreTowerCell second.owner (coords.quotient.forward arc.val.1) → Prop // ∃ a,selected a} =>
    column.val ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).forward a)) same
  apply (Iff.of_eq selected).trans
  change (sources arc).val ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).backward
    ((markedTowerPhysicalMatchedCellLabels coords arc.val.1).forward a)) ↔ _
  rw [LabelIso.left_inverse]

theorem marked_tower_frame_finite_ENTIRE_ALL_child_graph
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks)
    (q : first.quotient) (fat : MarkedTowerPhysicalCellFat first q)
    (otherFat : MarkedTowerPhysicalCellFat second (coords.quotient.forward q)) :
    let carried := (markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked).forward children
    let cell := protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q)
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices first marks children q fat) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel target second otherMarks carried
        (coords.quotient.forward q) otherFat) (cell.forward a) (cell.forward b) := by
  dsimp only
  have selected : ((markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked).forward children)
      ⟨coords.quotient.forward q,otherFat⟩=
      (markedTowerFrameFiniteNativeChildLabels fuel vertices target first second labels coords marks otherMarks marked q).forward (children ⟨q,fat⟩) := by
    exact congrArg (fun f => f ⟨q,fat⟩)
      ((dependentPiReindexLabels (markedTowerFrameFiniteNativeFatLabels first second labels coords)
        (fun r => MarkedTowerFiniteIndependentNativePopulation fuel
          (optionListing (subtypeListing target (fun a => second.owner a=r.val)))
          (some ⟨second.entry r.val,second.entryIn r.val⟩) (markedTowerFiniteNativeChildMarks second otherMarks r.val) (some none))).right_inverse
        ((dependentPiFiberwiseLabels _ _ (fun r : {q : first.quotient // MarkedTowerPhysicalCellFat first q} =>
          markedTowerFrameFiniteNativeChildLabels fuel vertices target first second labels coords marks otherMarks marked r.val)).forward children))
  unfold markedTowerFiniteRootDecodedChildren
  rw [selected]
  unfold markedTowerFrameFiniteNativeChildLabels
  exact marked_tower_finite_native_population_relabel_labels_ENTIRE_graph fuel _ _ _ _ _ _ _ _ _ _ _ _ (children ⟨q,fat⟩)

noncomputable def markedTowerFrameFiniteNativeInternalGraphIso
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks) :
    GraphIso (markedTowerPhysicalTreeInternal first (markedTowerFiniteRootDecodedChildren fuel vertices first marks children))
      (markedTowerPhysicalTreeInternal second (markedTowerFiniteRootDecodedChildren fuel target second otherMarks
        ((markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked).forward children))) := by
  let nested := markedTowerFiniteRootDecodedChildren fuel target second otherMarks
    ((markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked).forward children)
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩
  intro a b
  constructor
  · rintro ⟨q,ha,hb,fat,edge⟩
    have otherFat := (marked_tower_physical_matched_ALL_fat_cells coords q).mp fat
    have law := marked_tower_frame_finite_ENTIRE_ALL_child_graph fuel vertices target first second labels coords marks otherMarks marked children
      q fat otherFat (some ⟨a,ha⟩) (some ⟨b,hb⟩)
    exact (marked_tower_physical_tree_internal_ALL_cell_edges second nested (coords.quotient.forward q) otherFat
      ((markedTowerPhysicalMatchedCellLabels coords q).forward ⟨a,ha⟩)
      ((markedTowerPhysicalMatchedCellLabels coords q).forward ⟨b,hb⟩)).mpr (law.mp edge)
  · rintro ⟨r,ha,hb,otherFat,arc⟩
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
      (marked_tower_frame_finite_ENTIRE_ALL_child_graph fuel vertices target first second labels coords marks otherMarks marked children
        q fat matchedFat (some ⟨a,oldA⟩) (some ⟨b,oldB⟩)).mpr internal⟩

theorem marked_tower_frame_finite_ENTIRE_recursive_contents_graph
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices first marks ret) :
    let carried := (markedTowerFrameFiniteNativeRecursiveContentsLabels fuel vertices target first second labels coords marks otherMarks marked ret).forward node
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks ret
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices first marks ret node)) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (ret.map labels.forward)
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel target second otherMarks (ret.map labels.forward) carried))
          (labels.forward a) (labels.forward b) := by
  rcases node with ⟨outer,sources,children⟩
  dsimp only
  let outerLabels := markedTowerFrameFiniteNativeOuterLabels first second labels coords marks otherMarks marked ret
  let arcLabels := markedTowerFrameFiniteNativeArcLabels first second labels coords marks otherMarks marked ret outer
  let selected := (markedTowerFrameFiniteNativeSourceLabels first second labels coords marks otherMarks marked ret outer).forward sources
  let nested := (markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked).forward children
  intro a b
  change (markedTowerPhysicalTreeInternal first (markedTowerFiniteRootDecodedChildren fuel vertices first marks children) a b ∨
    (first.owner a≠first.owner b ∧ b=first.entry (first.owner b) ∧
      ∃ arc : SelfcoreTowerArc outer.val,∃ ha : first.owner a=arc.val.1,
        arc.val.2=first.owner b ∧ (sources arc).val ⟨a,ha⟩)) ↔
    (markedTowerPhysicalTreeInternal second (markedTowerFiniteRootDecodedChildren fuel target second otherMarks nested) (labels.forward a) (labels.forward b) ∨
    (second.owner (labels.forward a)≠second.owner (labels.forward b) ∧
      labels.forward b=second.entry (second.owner (labels.forward b)) ∧
      ∃ arc : SelfcoreTowerArc (outerLabels.forward outer).val,∃ ha : second.owner (labels.forward a)=arc.val.1,
        arc.val.2=second.owner (labels.forward b) ∧ (selected arc).val ⟨labels.forward a,ha⟩))
  apply or_congr ((markedTowerFrameFiniteNativeInternalGraphIso fuel vertices target first second labels coords marks otherMarks marked children).edge_iff a b)
  constructor
  · rintro ⟨different,point,arc,owned,destination,hit⟩
    refine ⟨?_,?_,arcLabels.forward arc,?_,?_,?_⟩
    · intro same
      exact different (label_iso_injective coords.quotient ((coords.owner a).trans (same.trans (coords.owner b).symm)))
    · exact (congrArg labels.forward point).trans ((coords.entry (first.owner b)).symm.trans (congrArg second.entry (coords.owner b)))
    · exact (coords.owner a).symm.trans (congrArg coords.quotient.forward owned)
    · exact (congrArg coords.quotient.forward destination).trans (coords.owner b)
    · exact (marked_tower_frame_finite_ENTIRE_source_column first second labels coords marks otherMarks marked ret outer sources arc ⟨a,owned⟩).mpr hit
  · rintro ⟨different,point,otherArc,owned,destination,hit⟩
    obtain ⟨arc,rfl⟩ : ∃ arc,arcLabels.forward arc=otherArc := ⟨arcLabels.backward otherArc,arcLabels.right_inverse otherArc⟩
    have oldOwner : first.owner a=arc.val.1 :=
      label_iso_injective coords.quotient ((coords.owner a).trans owned)
    have oldDestination : arc.val.2=first.owner b :=
      label_iso_injective coords.quotient (destination.trans (coords.owner b).symm)
    refine ⟨?_,?_,arc,oldOwner,oldDestination,?_⟩
    · intro same
      exact different ((coords.owner a).symm.trans ((congrArg coords.quotient.forward same).trans (coords.owner b)))
    · apply label_iso_injective labels
      exact point.trans ((congrArg second.entry (coords.owner b)).symm.trans (coords.entry (first.owner b)))
    · exact (marked_tower_frame_finite_ENTIRE_source_column first second labels coords marks otherMarks marked ret outer sources arc ⟨a,oldOwner⟩).mp hit

theorem marked_tower_frame_finite_ENTIRE_root_children_spec_iff
    (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices first marks) :
    MarkedTowerFiniteRootChildrenSpec fuel vertices first marks children ↔
      MarkedTowerFiniteRootChildrenSpec fuel target second otherMarks
        ((markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked).forward children) := by
  let carried := (markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked).forward children
  let decoded := markedTowerFiniteRootDecodedChildren fuel vertices first marks children
  let nested := markedTowerFiniteRootDecodedChildren fuel target second otherMarks carried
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
        fun a b => marked_tower_frame_finite_ENTIRE_ALL_child_graph fuel vertices target first second labels coords marks otherMarks marked children q fat otherFat (some a) (some b)⟩
    exact marked_tower_cell_ENTIRE_body_relabel_iff (subtypeListing vertices (fun a => first.owner a=q))
      (subtypeListing target (fun a => second.owner a=coords.quotient.forward q)) iso _ _
      (show (markedTowerPhysicalMatchedCellLabels coords q).forward ⟨first.entry q,first.entryIn q⟩=
        ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩ from Subtype.ext (coords.entry q).symm)
  have fresh (q : first.quotient) (fat : MarkedTowerPhysicalCellFat first q)
      (otherFat : MarkedTowerPhysicalCellFat second (coords.quotient.forward q)) :
      (∀ a,markedTowerPhysicalTreeRelation (decoded q fat) none (some a) ↔ a=⟨first.entry q,first.entryIn q⟩) ↔
      (∀ a,markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat) none (some a) ↔
        a=⟨second.entry (coords.quotient.forward q),second.entryIn _⟩) :=
    marked_tower_cell_ENTIRE_fresh_row_relabel_iff (markedTowerPhysicalMatchedCellLabels coords q)
      (markedTowerPhysicalTreeRelation (decoded q fat)) (markedTowerPhysicalTreeRelation (nested (coords.quotient.forward q) otherFat)) _ _
      (show (markedTowerPhysicalMatchedCellLabels coords q).forward ⟨first.entry q,first.entryIn q⟩=
        ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩ from Subtype.ext (coords.entry q).symm)
      (marked_tower_frame_finite_ENTIRE_ALL_child_graph fuel vertices target first second labels coords marks otherMarks marked children q fat otherFat)
  let iso := markedTowerFrameFiniteNativeInternalGraphIso fuel vertices target first second labels coords marks otherMarks marked children
  have region (q : first.quotient) : (fun a => first.owner (iso.backward a)=q)=
      (fun a => second.owner a=coords.quotient.forward q) := by
    funext a
    apply propext
    have owner : coords.quotient.forward (first.owner (labels.backward a))=second.owner a := by
      simpa only [labels.right_inverse] using coords.owner (labels.backward a)
    exact ⟨fun same => owner.symm.trans (congrArg coords.quotient.forward same),
      fun same => label_iso_injective coords.quotient (owner.trans same)⟩
  have point (q : first.quotient) : iso.forward (first.entry q)=second.entry (coords.quotient.forward q) :=
    (coords.entry q).symm
  have clean (q : first.quotient) :
      (∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal first decoded) (fun a => first.owner a=q) (first.entry q) S e →
        (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ↔
      (∀ S e,HierarchyDescent (markedTowerPhysicalTreeInternal second nested)
        (fun a => second.owner a=coords.quotient.forward q) (second.entry (coords.quotient.forward q)) S e →
        (∀ a,S a → ¬ otherMarks a) → ∃ a,S=fun b => b=a) := by
    constructor
    · intro condition
      have law := marked_tower_region_ENTIRE_clean_descents_relabel vertices iso (fun a => first.owner a=q)
        (first.entry q) marks otherMarks marked condition
      rw [region q,point q] at law
      exact law
    · intro condition
      have reverseRegion : (fun a => second.owner (iso.forward a)=coords.quotient.forward q)=
          (fun a => first.owner a=q) := by
        funext a
        apply propext
        exact ⟨fun same => label_iso_injective coords.quotient ((coords.owner a).trans same),
          fun same => (coords.owner a).symm.trans (congrArg coords.quotient.forward same)⟩
      have reversePoint : iso.backward (second.entry (coords.quotient.forward q))=first.entry q := by
        rw [←point q,iso.left_inverse]
      have law := marked_tower_region_ENTIRE_clean_descents_relabel target iso.symm
        (fun a => second.owner a=coords.quotient.forward q) (second.entry (coords.quotient.forward q))
        otherMarks marks (fun a => by
          change otherMarks a ↔ marks (labels.backward a)
          simpa only [labels.right_inverse] using (marked (labels.backward a)).symm) condition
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
          (∀ a,S a → ¬ otherMarks a) → ∃ a,S=fun b => b=a := by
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

end FinitePhysicalFrameContentsTransport
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

section FiniteAcceptedFrameContentsTransport
variable {C D : Type u} (fuel : Nat) (vertices : FiniteListing C) (target : FiniteListing D)
variable (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
variable (labels : LabelIso C D) (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marks : C → Prop) (otherMarks : D → Prop)
variable (marked : ∀ a,marks a ↔ otherMarks (labels.forward a)) (ret : Option C)

theorem marked_tower_frame_ENTIRE_return_graph
    (E : C → C → Prop) (F : D → D → Prop)
    (graph : ∀ a b,E a b ↔ F (labels.forward a) (labels.forward b)) (q : first.quotient) :
    let cell := protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q)
    ∀ a b,returnRelation E (fun a => first.owner a=q) ⟨first.entry q,first.entryIn q⟩ a b ↔
      returnRelation F (fun a => second.owner a=coords.quotient.forward q)
        ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩ (cell.forward a) (cell.forward b) := by
  dsimp only
  have regions (a : C) : first.owner a=q ↔ second.owner (labels.forward a)=coords.quotient.forward q :=
    ⟨fun same => (coords.owner a).symm.trans (congrArg coords.quotient.forward same),
      fun same => label_iso_injective coords.quotient ((coords.owner a).trans same)⟩
  let cell := markedTowerPhysicalMatchedCellLabels coords q
  have point : cell.forward ⟨first.entry q,first.entryIn q⟩=
      ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩ := Subtype.ext (coords.entry q).symm
  intro a b
  cases a with
  | none =>
    cases b with
    | none => exact Iff.rfl
    | some b =>
      change b=⟨first.entry q,first.entryIn q⟩ ↔ cell.forward b=⟨second.entry (coords.quotient.forward q),second.entryIn _⟩
      rw [←point]
      exact ⟨congrArg cell.forward,label_iso_injective cell⟩
  | some a =>
    cases b with
    | some b => exact graph a.val b.val
    | none =>
      change (∃ b,first.owner b≠q ∧ E a.val b) ↔
        (∃ b,second.owner b≠coords.quotient.forward q ∧ F (labels.forward a.val) b)
      constructor
      · rintro ⟨b,outside,edge⟩
        exact ⟨labels.forward b,fun h => outside ((regions b).mpr h),(graph a.val b).mp edge⟩
      · rintro ⟨b,outside,edge⟩
        refine ⟨labels.backward b,?_,?_⟩
        · intro h
          have owner := (regions (labels.backward b)).mp h
          rw [labels.right_inverse] at owner
          exact outside owner
        · apply (graph a.val (labels.backward b)).mpr
          simpa only [labels.right_inverse] using edge

theorem marked_tower_frame_finite_ENTIRE_recursive_compatibility_iff
    (header : C) (otherHeader : D) (roots : labels.forward header=otherHeader)
    (node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices first marks ret) :
    MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices first header marks ret node ↔
      MarkedTowerFiniteNativeRecursiveNodeCompatible fuel target second otherHeader otherMarks (ret.map labels.forward)
        ((markedTowerFrameFiniteNativeRecursiveContentsLabels fuel vertices target first second labels coords marks otherMarks marked ret).forward node) := by
  rcases node with ⟨outer,sources,children⟩
  let carried := (markedTowerFrameFiniteNativeRecursiveContentsLabels fuel vertices target first second labels coords marks otherMarks marked ret).forward
    ⟨outer,sources,children⟩
  let nested := (markedTowerFrameFiniteNativeChildrenLabels fuel vertices target first second labels coords marks otherMarks marked).forward children
  let oldCode := markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks ret
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices first marks ret ⟨outer,sources,children⟩)
  let newCode := markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (ret.map labels.forward)
    (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel target second otherMarks (ret.map labels.forward) carried)
  have graph : ∀ a b,markedTowerPhysicalTreeRelation oldCode a b ↔
      markedTowerPhysicalTreeRelation newCode (labels.forward a) (labels.forward b) :=
    marked_tower_frame_finite_ENTIRE_recursive_contents_graph fuel vertices target first second labels coords marks otherMarks marked ret ⟨outer,sources,children⟩
  have rootPoint : second.entry second.root=labels.forward (first.entry first.root) := by
    rw [←coords.root]
    exact coords.entry first.root
  have rootLaw : first.entry first.root=header ↔ second.entry second.root=otherHeader := by
    rw [rootPoint,←roots]
    exact ⟨congrArg labels.forward,label_iso_injective labels⟩
  have childSpecs := marked_tower_frame_finite_ENTIRE_root_children_spec_iff fuel vertices target first second labels coords marks otherMarks marked children
  have returnLaw (q : first.quotient) (fat : MarkedTowerPhysicalCellFat first q)
      (otherFat : MarkedTowerPhysicalCellFat second (coords.quotient.forward q)) :
      (markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices first marks children q fat)=
        returnRelation (markedTowerPhysicalTreeRelation oldCode) (fun a => first.owner a=q) ⟨first.entry q,first.entryIn q⟩) ↔
      (markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel target second otherMarks nested (coords.quotient.forward q) otherFat)=
        returnRelation (markedTowerPhysicalTreeRelation newCode) (fun a => second.owner a=coords.quotient.forward q)
          ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩) := by
    let cell := protectedOptionLabels (markedTowerPhysicalMatchedCellLabels coords q)
    have childGraph := marked_tower_frame_finite_ENTIRE_ALL_child_graph fuel vertices target first second labels coords marks otherMarks marked children q fat otherFat
    have returned := marked_tower_frame_ENTIRE_return_graph first second labels coords _ _ graph q
    constructor
    · intro same
      funext a b
      apply propext
      have law := (childGraph (cell.backward a) (cell.backward b)).symm.trans
        ((Iff.of_eq (congrFun (congrFun same (cell.backward a)) (cell.backward b))).trans
          (returned (cell.backward a) (cell.backward b)))
      change markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel target second otherMarks nested (coords.quotient.forward q) otherFat)
        (cell.forward (cell.backward a)) (cell.forward (cell.backward b)) ↔
        returnRelation (markedTowerPhysicalTreeRelation newCode) (fun a => second.owner a=coords.quotient.forward q)
          ⟨second.entry (coords.quotient.forward q),second.entryIn _⟩
          (cell.forward (cell.backward a)) (cell.forward (cell.backward b)) at law
      simpa only [cell.right_inverse] using law
    · intro same
      funext a b
      apply propext
      exact (childGraph a b).trans ((Iff.of_eq (congrFun (congrFun same (cell.forward a)) (cell.forward b))).trans (returned a b).symm)
  have returns :
      (∀ q fat,markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices first marks children q fat)=
        returnRelation (markedTowerPhysicalTreeRelation oldCode) (fun a => first.owner a=q) ⟨first.entry q,first.entryIn q⟩) ↔
      (∀ q fat,markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel target second otherMarks nested q fat)=
        returnRelation (markedTowerPhysicalTreeRelation newCode) (fun a => second.owner a=q) ⟨second.entry q,second.entryIn q⟩) := by
    constructor
    · intro given r otherFat
      have oldFat := (marked_tower_physical_matched_ALL_fat_cells coords (coords.quotient.backward r)).mpr
        ((coords.quotient.right_inverse r).symm ▸ otherFat)
      have law := fun fat => (returnLaw (coords.quotient.backward r) oldFat fat).mp (given _ oldFat)
      rw [coords.quotient.right_inverse] at law
      exact law otherFat
    · intro given q fat
      have otherFat := (marked_tower_physical_matched_ALL_fat_cells coords q).mp fat
      exact (returnLaw q fat otherFat).mpr (given _ _)
  constructor
  · intro compatible
    have oldSpec := ((marked_tower_finite_returned_ENTIRE_local_compatibility_iff fuel vertices first marks ret outer
      header compatible.1 sources children).mp compatible).1
    have newSpec := childSpecs.mp oldSpec
    exact ⟨rootLaw.mp compatible.1,newSpec.1,returns.mp compatible.2.2.1,newSpec.2.2⟩
  · intro compatible
    have newSpec := ((marked_tower_finite_returned_ENTIRE_local_compatibility_iff fuel target second otherMarks (ret.map labels.forward)
      carried.fst otherHeader compatible.1 carried.snd.1 nested).mp compatible).1
    have oldSpec := childSpecs.mpr newSpec
    exact ⟨rootLaw.mpr compatible.1,oldSpec.1,returns.mpr compatible.2.2.1,oldSpec.2.2⟩

noncomputable def markedTowerFrameFiniteAcceptedContentsLabels (header : C) :
    LabelIso
      {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices first marks ret //
        MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices first header marks ret contents}
      {contents : MarkedTowerFiniteNativePhysicalContents fuel target second otherMarks (ret.map labels.forward) //
        MarkedTowerFiniteNativePhysicalContentsAccepted fuel target second (labels.forward header) otherMarks (ret.map labels.forward) contents} :=
  (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices first header marks ret).trans
    ((markedSubtypeLabels
      (markedTowerFrameFiniteNativeRecursiveContentsLabels fuel vertices target first second labels coords marks otherMarks marked ret) _ _
      (fun node => (marked_tower_frame_finite_ENTIRE_recursive_compatibility_iff fuel vertices target first second labels coords marks otherMarks marked ret
        header (labels.forward header) rfl node).symm)).trans
      (markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel target second (labels.forward header) otherMarks (ret.map labels.forward)).symm)

theorem marked_tower_frame_finite_ENTIRE_accepted_contents_graph (header : C)
    (contents : {contents : MarkedTowerFiniteNativePhysicalContents fuel vertices first marks ret //
      MarkedTowerFiniteNativePhysicalContentsAccepted fuel vertices first header marks ret contents}) :
    ∀ a b,markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks ret contents.val) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (ret.map labels.forward)
        ((markedTowerFrameFiniteAcceptedContentsLabels fuel vertices target first second labels coords marks otherMarks marked ret header).forward contents).val)
          (labels.forward a) (labels.forward b) :=
  marked_tower_frame_finite_ENTIRE_recursive_contents_graph fuel vertices target first second labels coords marks otherMarks marked ret
    ((markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices first header marks ret).forward contents).val

end FiniteAcceptedFrameContentsTransport
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

theorem marked_tower_frame_ENTIRE_literal_tag_fiber_length
    {C D : Type u} (vertices : FiniteListing C) (target : FiniteListing D)
    (labels : LabelIso C D) (depth : Nat) (tag : C → Option (Fin depth)) (i : Fin depth) :
    (tagFiberListing vertices tag (some i)).elements.length=
      (tagFiberListing target (fun b => tag (labels.backward b)) (some i)).elements.length := by
  let fibers := markedSubtypeLabels labels (fun a => tag a=some i)
    (fun b => tag (labels.backward b)=some i) (by
      intro a
      rw [labels.left_inverse])
  exact bijection_listing_length (tagFiberListing vertices tag (some i))
    (tagFiberListing target (fun b => tag (labels.backward b)) (some i))
    fibers.forward fibers.backward fibers.left_inverse fibers.right_inverse

section PhysicalParentHistogramTransport
variable {C D : Type u} (fuel : Nat) (vertices : FiniteListing C) (target : FiniteListing D)
variable (first : MarkedTowerPhysicalLevelFrame C) (second : MarkedTowerPhysicalLevelFrame D)
variable (labels : LabelIso C D) (coords : MarkedTowerPhysicalFrameCoordinates labels first second)
variable (marks : C → Prop) (otherMarks : D → Prop)
variable (marked : ∀ a,marks a ↔ otherMarks (labels.forward a))
variable (header fresh : C) (depth : Nat) (hist : Fin depth → Nat)

noncomputable def markedTowerFrameFinitePhysicalParentHistogramLabels :
    LabelIso
      (MarkedTowerFinitePhysicalParentHistogram fuel vertices first header marks fresh depth hist)
      (MarkedTowerFinitePhysicalParentHistogram fuel target second
        (labels.forward header) otherMarks (labels.forward fresh) depth hist) := by
  let contents := markedTowerFrameFiniteAcceptedContentsLabels fuel vertices target first second labels coords
    marks otherMarks marked (some fresh) header
  have graph := marked_tower_frame_finite_ENTIRE_accepted_contents_graph fuel vertices target first second labels coords
    marks otherMarks marked (some fresh) header
  exact {
    forward := fun data => ⟨fun b => data.fst (labels.backward b),⟨contents.forward data.snd.val,by
      constructor
      · intro b
        have law := graph data.snd.val (labels.backward b) fresh
        rw [labels.right_inverse] at law
        exact law.symm.trans (data.snd.property.1 (labels.backward b))
      · intro i
        exact (marked_tower_frame_ENTIRE_literal_tag_fiber_length vertices target labels depth data.fst i).symm.trans
          (data.snd.property.2 i)⟩⟩
    backward := fun data => ⟨fun a => data.fst (labels.forward a),⟨contents.backward data.snd.val,by
      constructor
      · intro a
        have law := graph (contents.backward data.snd.val) a fresh
        rw [contents.right_inverse] at law
        exact law.trans (data.snd.property.1 (labels.forward a))
      · intro i
        exact (marked_tower_frame_ENTIRE_literal_tag_fiber_length target vertices labels.symm depth data.fst i).symm.trans
          (data.snd.property.2 i)⟩⟩
    left_inverse := fun data => by
      apply sigma_subtype_components_ext
      · funext a
        exact congrArg data.fst (labels.left_inverse a)
      · exact contents.left_inverse data.snd.val
    right_inverse := fun data => by
      apply sigma_subtype_components_ext
      · funext b
        exact congrArg data.fst (labels.right_inverse b)
      · exact contents.right_inverse data.snd.val }

theorem marked_tower_frame_finite_ENTIRE_histogram_forward_tag
    (data : MarkedTowerFinitePhysicalParentHistogram fuel vertices first header marks fresh depth hist) (a : C) :
    ((markedTowerFrameFinitePhysicalParentHistogramLabels fuel vertices target first second labels coords
      marks otherMarks marked header fresh depth hist).forward data).fst (labels.forward a)=data.fst a :=
  congrArg data.fst (labels.left_inverse a)

theorem marked_tower_frame_finite_ENTIRE_histogram_forward_graph
    (data : MarkedTowerFinitePhysicalParentHistogram fuel vertices first header marks fresh depth hist) :
    ∀ a b,markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks (some fresh) data.snd.val.val) a b ↔
      markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (some (labels.forward fresh))
          ((markedTowerFrameFinitePhysicalParentHistogramLabels fuel vertices target first second labels coords
            marks otherMarks marked header fresh depth hist).forward data).snd.val.val)
        (labels.forward a) (labels.forward b) :=
  marked_tower_frame_finite_ENTIRE_accepted_contents_graph fuel vertices target first second labels coords
    marks otherMarks marked (some fresh) header data.snd.val

theorem marked_tower_frame_finite_ENTIRE_histogram_backward_tag
    (data : MarkedTowerFinitePhysicalParentHistogram fuel target second
      (labels.forward header) otherMarks (labels.forward fresh) depth hist) (b : D) :
    ((markedTowerFrameFinitePhysicalParentHistogramLabels fuel vertices target first second labels coords
      marks otherMarks marked header fresh depth hist).backward data).fst (labels.backward b)=data.fst b :=
  congrArg data.fst (labels.right_inverse b)

theorem marked_tower_frame_finite_ENTIRE_histogram_backward_graph
    (data : MarkedTowerFinitePhysicalParentHistogram fuel target second
      (labels.forward header) otherMarks (labels.forward fresh) depth hist) :
    ∀ a b,markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode fuel target second otherMarks (some (labels.forward fresh)) data.snd.val.val) a b ↔
      markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel vertices first marks (some fresh)
          ((markedTowerFrameFinitePhysicalParentHistogramLabels fuel vertices target first second labels coords
            marks otherMarks marked header fresh depth hist).backward data).snd.val.val)
        (labels.backward a) (labels.backward b) := by
  let carried := markedTowerFrameFinitePhysicalParentHistogramLabels fuel vertices target first second labels coords
    marks otherMarks marked header fresh depth hist
  intro a b
  have law := marked_tower_frame_finite_ENTIRE_histogram_forward_graph fuel vertices target first second labels coords
    marks otherMarks marked header fresh depth hist (carried.backward data) (labels.backward a) (labels.backward b)
  rw [carried.right_inverse,labels.right_inverse,labels.right_inverse] at law
  exact law.symm

include coords marked in
theorem marked_tower_frame_finite_ENTIRE_histogram_stock_count :
    (markedTowerFinitePhysicalParentHistogramListing fuel vertices first header marks fresh depth hist).elements.length=
      (markedTowerFinitePhysicalParentHistogramListing fuel target second
        (labels.forward header) otherMarks (labels.forward fresh) depth hist).elements.length := by
  let carried := markedTowerFrameFinitePhysicalParentHistogramLabels fuel vertices target first second labels coords
    marks otherMarks marked header fresh depth hist
  exact bijection_listing_length
    (markedTowerFinitePhysicalParentHistogramListing fuel vertices first header marks fresh depth hist)
    (markedTowerFinitePhysicalParentHistogramListing fuel target second
      (labels.forward header) otherMarks (labels.forward fresh) depth hist)
    carried.forward carried.backward carried.left_inverse carried.right_inverse

end PhysicalParentHistogramTransport

section FreshNamedHistogramAllocation
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C)
variable (depth : Nat) (hist : Fin depth → Nat)

abbrev MarkedTowerFreshAllocatedParentHistogram :=
  Sigma fun allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh =>
    MarkedTowerFinitePhysicalParentHistogram fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val)
      (frame.entry frame.root) marks fresh depth hist

abbrev MarkedTowerFreshNamedEntryParentHistogram :=
  Sigma fun shape : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh =>
    MarkedTowerFinitePhysicalParentHistogram fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.fst.val)
      (frame.entry frame.root) marks fresh depth hist

noncomputable def markedTowerFreshAllocatedParentHistogramListing :
    FiniteListing (MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) :=
  sigmaListing (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh) (fun allocation =>
    markedTowerFinitePhysicalParentHistogramListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val)
      (frame.entry frame.root) marks fresh depth hist)

noncomputable def markedTowerFreshNamedEntryParentHistogramListing :
    FiniteListing (MarkedTowerFreshNamedEntryParentHistogram fuel vertices frame marks fresh depth hist) :=
  sigmaListing (markedTowerPhysicalFreshProfileNamedShapeListing vertices frame marks fresh) (fun shape =>
    markedTowerFinitePhysicalParentHistogramListing fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.fst.val)
      (frame.entry frame.root) marks fresh depth hist)

noncomputable def markedTowerFreshNamedEntryHistogramAllocationLabels :
    LabelIso (MarkedTowerFreshNamedEntryParentHistogram fuel vertices frame marks fresh depth hist)
      (MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) := by
  let naming := markedTowerPhysicalFreshPinnedAllocationProfileShapeLabels vertices frame marks fresh
  let allocationFiber := fun allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh =>
    MarkedTowerFinitePhysicalParentHistogram fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val)
      (frame.entry frame.root) marks fresh depth hist
  let entryFiber := fun shape : MarkedTowerPhysicalFreshProfileNamedShape vertices frame marks fresh =>
    MarkedTowerFinitePhysicalParentHistogram fuel vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.fst.val)
      (frame.entry frame.root) marks fresh depth hist
  have normalized : ∀ shape,LabelIso (entryFiber shape) (allocationFiber (naming.backward shape)) := by
    intro shape
    let old := markedTowerPhysicalFreshProfileForget vertices frame marks fresh shape
    let named := markedTowerPhysicalProfileNamedShapeFrame vertices frame marks old
    let actual := markedTowerFiniteEntryShapeFrame vertices shape.fst.val
    let coords := markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks old
    exact (markedTowerFrameFinitePhysicalParentHistogramLabels fuel vertices vertices named actual
      (LabelIso.identity C) coords marks marks (fun _ => Iff.rfl)
      (frame.entry frame.root) fresh depth hist).symm
  exact (sigmaFiberwiseLabels entryFiber (fun shape => allocationFiber (naming.backward shape)) normalized).trans
    (dependentSigmaReindexLabels naming.symm allocationFiber)

noncomputable def markedTowerFreshAllocatedParentHistogramGraph
    (stock : MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) : C → C → Prop :=
  markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices
    (markedTowerPhysicalAllocatedLevelFrame vertices frame marks stock.fst.val) marks (some fresh) stock.snd.snd.val.val)

noncomputable def markedTowerFreshNamedEntryParentHistogramGraph
    (stock : MarkedTowerFreshNamedEntryParentHistogram fuel vertices frame marks fresh depth hist) : C → C → Prop :=
  markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices
    (markedTowerFiniteEntryShapeFrame vertices stock.fst.fst.val) marks (some fresh) stock.snd.snd.val.val)

theorem marked_tower_fresh_ENTIRE_named_entry_allocation_histogram_forward_tag
    (stock : MarkedTowerFreshNamedEntryParentHistogram fuel vertices frame marks fresh depth hist) (a : C) :
    ((markedTowerFreshNamedEntryHistogramAllocationLabels fuel vertices frame marks fresh depth hist).forward stock).snd.fst a=
      stock.snd.fst a := rfl

theorem marked_tower_fresh_ENTIRE_named_entry_allocation_histogram_forward_graph
    (stock : MarkedTowerFreshNamedEntryParentHistogram fuel vertices frame marks fresh depth hist) :
    ∀ a b,markedTowerFreshNamedEntryParentHistogramGraph fuel vertices frame marks fresh depth hist stock a b ↔
      markedTowerFreshAllocatedParentHistogramGraph fuel vertices frame marks fresh depth hist
        ((markedTowerFreshNamedEntryHistogramAllocationLabels fuel vertices frame marks fresh depth hist).forward stock) a b := by
  let old := markedTowerPhysicalFreshProfileForget vertices frame marks fresh stock.fst
  let named := markedTowerPhysicalProfileNamedShapeFrame vertices frame marks old
  let actual := markedTowerFiniteEntryShapeFrame vertices stock.fst.fst.val
  let coords := markedTowerPhysicalProfileNamedShapeCoordinates vertices frame marks old
  exact marked_tower_frame_finite_ENTIRE_histogram_backward_graph fuel vertices vertices named actual
    (LabelIso.identity C) coords marks marks (fun _ => Iff.rfl)
    (frame.entry frame.root) fresh depth hist stock.snd

theorem marked_tower_fresh_ENTIRE_named_entry_allocation_histogram_backward_tag
    (stock : MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) (a : C) :
    ((markedTowerFreshNamedEntryHistogramAllocationLabels fuel vertices frame marks fresh depth hist).backward stock).snd.fst a=
      stock.snd.fst a := by
  let carried := markedTowerFreshNamedEntryHistogramAllocationLabels fuel vertices frame marks fresh depth hist
  have law := marked_tower_fresh_ENTIRE_named_entry_allocation_histogram_forward_tag fuel vertices frame marks fresh depth hist
    (carried.backward stock) a
  rw [carried.right_inverse] at law
  exact law.symm

theorem marked_tower_fresh_ENTIRE_named_entry_allocation_histogram_backward_graph
    (stock : MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) :
    ∀ a b,markedTowerFreshAllocatedParentHistogramGraph fuel vertices frame marks fresh depth hist stock a b ↔
      markedTowerFreshNamedEntryParentHistogramGraph fuel vertices frame marks fresh depth hist
        ((markedTowerFreshNamedEntryHistogramAllocationLabels fuel vertices frame marks fresh depth hist).backward stock) a b := by
  let carried := markedTowerFreshNamedEntryHistogramAllocationLabels fuel vertices frame marks fresh depth hist
  intro a b
  have law := marked_tower_fresh_ENTIRE_named_entry_allocation_histogram_forward_graph fuel vertices frame marks fresh depth hist
    (carried.backward stock) a b
  rw [carried.right_inverse] at law
  exact law.symm

theorem marked_tower_fresh_ENTIRE_named_entry_allocation_histogram_stock_count :
    (markedTowerFreshNamedEntryParentHistogramListing fuel vertices frame marks fresh depth hist).elements.length=
      (markedTowerFreshAllocatedParentHistogramListing fuel vertices frame marks fresh depth hist).elements.length := by
  let carried := markedTowerFreshNamedEntryHistogramAllocationLabels fuel vertices frame marks fresh depth hist
  exact bijection_listing_length
    (markedTowerFreshNamedEntryParentHistogramListing fuel vertices frame marks fresh depth hist)
    (markedTowerFreshAllocatedParentHistogramListing fuel vertices frame marks fresh depth hist)
    carried.forward carried.backward carried.left_inverse carried.right_inverse

end FreshNamedHistogramAllocation
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

section FreshAllocatedHistogramCensus
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (fresh : C)
variable (depth : Nat) (hist : Fin depth → Nat)

theorem marked_tower_fresh_ENTIRE_allocated_histogram_fiber_count
    (entry : frame.entry (frame.owner fresh)=fresh)
    (allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :
    (markedTowerFinitePhysicalParentHistogramListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val)
      (frame.entry frame.root) marks fresh depth hist).elements.length=
      (markedTowerFinitePhysicalParentHistogramListing fuel vertices frame
        (frame.entry frame.root) marks fresh depth hist).elements.length := by
  let labels := (markedTowerPhysicalAllocationGlobalLabels vertices frame marks allocation.val).val
  let coords := markedTowerPhysicalAllocationFrameCoordinates vertices frame marks allocation.val
  have roots : labels.forward (frame.entry frame.root)=frame.entry frame.root :=
    (marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation.val frame.root).trans
      allocation.val.headerEntry
  have returns : labels.forward fresh=fresh := by
    rw [←entry]
    exact (marked_tower_physical_ENTIRE_allocation_global_entry vertices frame marks allocation.val (frame.owner fresh)).trans
      (allocation.property.trans entry.symm)
  have counted := marked_tower_frame_finite_ENTIRE_histogram_stock_count fuel vertices vertices frame
    (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val) labels coords marks marks
    (fun a => (marked_tower_physical_ENTIRE_allocation_global_marks vertices frame marks allocation.val a).symm)
    (frame.entry frame.root) fresh depth hist
  rw [roots,returns] at counted
  exact counted.symm

theorem marked_tower_fresh_ENTIRE_allocated_histogram_multinomial_product
    (proper : fresh≠frame.entry frame.root) (unmarked : ¬marks fresh)
    (entry : frame.entry (frame.owner fresh)=fresh) :
    finiteCardinality ⟨markedTowerFreshAllocatedParentHistogramListing fuel vertices frame marks fresh depth hist⟩=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
      finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing fuel vertices frame
        (frame.entry frame.root) marks fresh depth hist⟩ := by
  rw [cardinality_sigma (markedTowerPhysicalFreshPinnedAllocationListing vertices frame marks fresh)
    (fun allocation => ⟨markedTowerFinitePhysicalParentHistogramListing fuel vertices
      (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val)
      (frame.entry frame.root) marks fresh depth hist⟩)]
  have constant (allocation : MarkedTowerPhysicalFreshPinnedAllocation vertices frame marks fresh) :
      finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing fuel vertices
        (markedTowerPhysicalAllocatedLevelFrame vertices frame marks allocation.val)
        (frame.entry frame.root) marks fresh depth hist⟩=
      finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing fuel vertices frame
        (frame.entry frame.root) marks fresh depth hist⟩ :=
    (cardinality_from_listing _ _).trans
      ((marked_tower_fresh_ENTIRE_allocated_histogram_fiber_count fuel vertices frame marks fresh depth hist entry allocation).trans
        (cardinality_from_listing _ _).symm)
  simp only [constant]
  rw [sum_map_constant,marked_tower_physical_fresh_pinned_ENTIRE_allocation_multinomial
    vertices frame marks fresh proper unmarked entry]

abbrev MarkedTowerFreshNumericNamedParentHistogram :=
  Sigma fun shape : {shape : MarkedTowerFiniteNativeShape vertices (frame.entry frame.root) marks (some fresh) //
    markedTowerFiniteNativeShapeFreshProfileHistogram vertices (frame.entry frame.root) marks fresh shape=
      markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh} =>
    MarkedTowerFinitePhysicalParentHistogram fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
      (frame.entry frame.root) marks fresh depth hist ×
      ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
        (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val)

noncomputable def markedTowerFreshNumericNamedEntryHistogramLabels
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    LabelIso (MarkedTowerFreshNumericNamedParentHistogram fuel vertices frame marks fresh depth hist)
      (MarkedTowerFreshNamedEntryParentHistogram fuel vertices frame marks fresh depth hist) := by
  exact {
    forward := fun data => ⟨⟨⟨data.fst.val.val,data.fst.val.property.1⟩,data.snd.2⟩,data.snd.1⟩
    backward := fun data =>
      let native : MarkedTowerFiniteNativeShape vertices (frame.entry frame.root) marks (some fresh) :=
        ⟨data.fst.fst.val,data.fst.fst.property,
          marked_tower_physical_fresh_ENTIRE_profile_named_actual_entry_slot_colors vertices frame marks fresh colors data.fst⟩
      ⟨⟨native,by
        funext profile
        exact ((colored_labels_exist_iff_sizes frame.vertices
          (subtypeListing vertices (fun a => data.fst.fst.val.fst.val a=a))
          (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
          (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh data.fst.fst.val)).mp
          ⟨data.fst.snd⟩ profile).symm⟩,(data.snd,data.fst.snd)⟩
    left_inverse := by rintro ⟨⟨⟨shape,pins⟩,profile⟩,contents,names⟩; rfl
    right_inverse := by rintro ⟨⟨⟨shape,root⟩,names⟩,contents⟩; rfl }

noncomputable def markedTowerFreshNumericNamedHistogramAllocationLabels
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    LabelIso (MarkedTowerFreshNumericNamedParentHistogram fuel vertices frame marks fresh depth hist)
      (MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) :=
  (markedTowerFreshNumericNamedEntryHistogramLabels fuel vertices frame marks fresh depth hist colors).trans
    (markedTowerFreshNamedEntryHistogramAllocationLabels fuel vertices frame marks fresh depth hist)

theorem marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_forward_tag
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
    (stock : MarkedTowerFreshNumericNamedParentHistogram fuel vertices frame marks fresh depth hist) (a : C) :
    ((markedTowerFreshNumericNamedHistogramAllocationLabels fuel vertices frame marks fresh depth hist colors).forward stock).snd.fst a=
      stock.snd.1.fst a := rfl

theorem marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_forward_graph
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
    (stock : MarkedTowerFreshNumericNamedParentHistogram fuel vertices frame marks fresh depth hist) :
    ∀ a b,markedTowerPhysicalTreeRelation
      (markedTowerFiniteNativePhysicalContentsDecode fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices stock.fst.val.val) marks (some fresh) stock.snd.1.snd.val.val) a b ↔
      markedTowerFreshAllocatedParentHistogramGraph fuel vertices frame marks fresh depth hist
        ((markedTowerFreshNumericNamedHistogramAllocationLabels fuel vertices frame marks fresh depth hist colors).forward stock) a b :=
  marked_tower_fresh_ENTIRE_named_entry_allocation_histogram_forward_graph fuel vertices frame marks fresh depth hist
    ((markedTowerFreshNumericNamedEntryHistogramLabels fuel vertices frame marks fresh depth hist colors).forward stock)

theorem marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_backward_tag
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
    (stock : MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) (a : C) :
    ((markedTowerFreshNumericNamedHistogramAllocationLabels fuel vertices frame marks fresh depth hist colors).backward stock).snd.1.fst a=
      stock.snd.fst a := by
  let carried := markedTowerFreshNumericNamedHistogramAllocationLabels fuel vertices frame marks fresh depth hist colors
  have law := marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_forward_tag fuel vertices frame marks fresh depth hist colors
    (carried.backward stock) a
  rw [carried.right_inverse] at law
  exact law.symm

theorem marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_backward_graph
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
    (stock : MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) :
    ∀ a b,markedTowerFreshAllocatedParentHistogramGraph fuel vertices frame marks fresh depth hist stock a b ↔
      markedTowerPhysicalTreeRelation
        (markedTowerFiniteNativePhysicalContentsDecode fuel vertices
          (markedTowerFiniteEntryShapeFrame vertices
            ((markedTowerFreshNumericNamedHistogramAllocationLabels fuel vertices frame marks fresh depth hist colors).backward stock).fst.val.val)
          marks (some fresh)
          ((markedTowerFreshNumericNamedHistogramAllocationLabels fuel vertices frame marks fresh depth hist colors).backward stock).snd.1.snd.val.val) a b := by
  let carried := markedTowerFreshNumericNamedHistogramAllocationLabels fuel vertices frame marks fresh depth hist colors
  intro a b
  have law := marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_forward_graph fuel vertices frame marks fresh depth hist colors
    (carried.backward stock) a b
  rw [carried.right_inverse] at law
  exact law.symm

noncomputable def markedTowerFreshNumericNamedHistogramHeaderAllocationLabels
    (header : C) (numeric : MarkedTowerNumericFreshPhysicalProfile)
    (root : frame.entry frame.root=header)
    (same : markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh=numeric)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    LabelIso
      (Sigma fun shape : {shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh) //
        markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh shape=numeric} =>
        MarkedTowerFinitePhysicalParentHistogram fuel vertices (markedTowerFiniteEntryShapeFrame vertices shape.val.val)
          header marks fresh depth hist ×
          ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
            (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val))
      (MarkedTowerFreshAllocatedParentHistogram fuel vertices frame marks fresh depth hist) := by
  cases root
  cases same
  exact markedTowerFreshNumericNamedHistogramAllocationLabels fuel vertices frame marks fresh depth hist colors

theorem marked_tower_fresh_ENTIRE_header_numeric_allocation_both_graphs_and_tags
    (header : C) (numeric : MarkedTowerNumericFreshPhysicalProfile)
    (root : frame.entry frame.root=header)
    (same : markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh=numeric)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    let carried := markedTowerFreshNumericNamedHistogramHeaderAllocationLabels fuel vertices frame marks fresh depth hist
      header numeric root same colors
    (∀ stock a,(carried.forward stock).snd.fst a=stock.snd.1.fst a) ∧
    (∀ stock a b,markedTowerFreshAllocatedParentHistogramGraph fuel vertices frame marks fresh depth hist
        (carried.forward stock) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices stock.fst.val.val) marks (some fresh) stock.snd.1.snd.val.val) a b) ∧
    (∀ stock a,(carried.backward stock).snd.1.fst a=stock.snd.fst a) ∧
    (∀ stock a b,markedTowerFreshAllocatedParentHistogramGraph fuel vertices frame marks fresh depth hist stock a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices
        (markedTowerFiniteEntryShapeFrame vertices (carried.backward stock).fst.val.val) marks (some fresh)
        (carried.backward stock).snd.1.snd.val.val) a b) := by
  cases root
  cases same
  exact ⟨marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_forward_tag fuel vertices frame marks fresh depth hist colors,
    fun stock a b => (marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_forward_graph fuel vertices frame marks fresh depth hist colors stock a b).symm,
    marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_backward_tag fuel vertices frame marks fresh depth hist colors,
    marked_tower_fresh_ENTIRE_numeric_named_allocation_histogram_backward_graph fuel vertices frame marks fresh depth hist colors⟩

end FreshAllocatedHistogramCensus

section OriginalFullSignatureAllocationCensus
variable {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
variable (depth : Nat) (hist : Fin (depth+1) → Nat)
variable (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)

noncomputable def markedTowerOriginalNumericNamedHistogramAllocationLabels :
    let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
    LabelIso
      (Sigma fun shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile =>
        MarkedTowerFinitePhysicalParentHistogram (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist ×
          ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
            (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val))
      (MarkedTowerFreshAllocatedParentHistogram (2*vertices.elements.length) vertices frame marks fresh (depth+1) hist) := by
  dsimp only
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  have root := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile
  have reference := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_frame_histogram vertices header marks fresh profile
  have colors := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors vertices header marks fresh profile
  exact markedTowerFreshNumericNamedHistogramHeaderAllocationLabels (2*vertices.elements.length) vertices frame marks fresh
    (depth+1) hist header profile.val root reference colors

theorem marked_tower_original_ENTIRE_numeric_named_allocation_both_graphs_and_tags :
    let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
    let carried := markedTowerOriginalNumericNamedHistogramAllocationLabels vertices header marks fresh depth hist profile
    (∀ stock a,(carried.forward stock).snd.fst a=stock.snd.1.fst a) ∧
    (∀ stock a b,markedTowerFreshAllocatedParentHistogramGraph (2*vertices.elements.length) vertices frame marks fresh (depth+1) hist
        (carried.forward stock) a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices stock.fst.val.val) marks (some fresh) stock.snd.1.snd.val.val) a b) ∧
    (∀ stock a,(carried.backward stock).snd.1.fst a=stock.snd.fst a) ∧
    (∀ stock a b,markedTowerFreshAllocatedParentHistogramGraph (2*vertices.elements.length) vertices frame marks fresh (depth+1) hist stock a b ↔
      markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices (carried.backward stock).fst.val.val) marks (some fresh)
        (carried.backward stock).snd.1.snd.val.val) a b) :=
  marked_tower_fresh_ENTIRE_header_numeric_allocation_both_graphs_and_tags (2*vertices.elements.length) vertices
    (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile) marks fresh (depth+1) hist
    header profile.val
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile)
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_frame_histogram vertices header marks fresh profile)
    (marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors vertices header marks fresh profile)

theorem marked_tower_original_ENTIRE_full_signature_named_profile_independent_allocation_stock :
    finiteCardinality ⟨markedTowerOriginalFullSignatureNamedProfilePhysicalListing vertices header marks fresh depth hist profile⟩=
      finiteCardinality ⟨markedTowerFreshAllocatedParentHistogramListing (2*vertices.elements.length) vertices
        (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile)
        marks fresh (depth+1) hist⟩ := by
  let carried := markedTowerOriginalNumericNamedHistogramAllocationLabels vertices header marks fresh depth hist profile
  exact cardinality_bijection
    ⟨markedTowerOriginalFullSignatureNamedProfilePhysicalListing vertices header marks fresh depth hist profile⟩
    ⟨markedTowerFreshAllocatedParentHistogramListing (2*vertices.elements.length) vertices
      (markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile)
      marks fresh (depth+1) hist⟩ carried.forward carried.backward carried.left_inverse carried.right_inverse

theorem marked_tower_original_ENTIRE_full_signature_independent_allocation_scaled_count :
    let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length *
      markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
      finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices frame
        header marks fresh (depth+1) hist⟩ := by
  dsimp only
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  have root := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile
  have colors := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors vertices header marks fresh profile
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh colors
  have counted := marked_tower_fresh_ENTIRE_allocated_histogram_multinomial_product (2*vertices.elements.length) vertices
    frame marks fresh (depth+1) hist pins.1 pins.2.1 pins.2.2.1
  have parentCounts := congrArg (fun h : C =>
    finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices frame
      h marks fresh (depth+1) hist⟩) root
  rw [parentCounts] at counted
  exact (marked_tower_original_ENTIRE_full_signature_named_profile_actual_stock_scaled_count vertices header marks fresh depth hist profile).symm.trans
    ((marked_tower_original_ENTIRE_full_signature_named_profile_independent_allocation_stock vertices header marks fresh depth hist profile).trans counted)

noncomputable def markedTowerOriginalFullSignatureAllocatedNumericProfileCensus : Nat :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  ((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
    (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
      markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist) /
    (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))

theorem marked_tower_original_ENTIRE_full_signature_independent_allocation_both_naming_count :
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerOriginalFullSignatureAllocatedNumericProfileCensus vertices header marks fresh depth hist profile := by
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  have root := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_header vertices header marks fresh profile
  have colors := marked_tower_finite_returned_fresh_ENTIRE_numeric_profile_reference_slot_colors vertices header marks fresh profile
  have scaled := marked_tower_original_ENTIRE_full_signature_independent_allocation_scaled_count vertices header marks fresh depth hist profile
  have coefficient := (marked_tower_original_ENTIRE_ALL_keys_parent_histogram_coefficient vertices frame header marks fresh
    (depth+1) hist root colors).symm.trans
      (marked_tower_finite_ENTIRE_parent_histogram_ALL_key_indexing_before_J_division (2*vertices.elements.length)
        vertices frame header marks fresh (depth+1) hist)
  have numerator :
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
        markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist=
      (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length *
        (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
    rw [coefficient,←Nat.mul_assoc,←scaled,Nat.mul_assoc]
  unfold markedTowerOriginalFullSignatureAllocatedNumericProfileCensus
  change _ = _ / (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
    Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
  rw [numerator,Nat.mul_div_cancel _ (Nat.mul_pos
    (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh) (factorial_positive _))]

end OriginalFullSignatureAllocationCensus

theorem marked_tower_original_ENTIRE_full_signature_ALL_profiles_independent_allocation_count
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        markedTowerOriginalFullSignatureAllocatedNumericProfileCensus vertices header marks fresh depth hist profile)).sum := by
  rw [marked_tower_original_ENTIRE_full_signature_ALL_profiles_actual_child_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_full_signature_profile_actual_child_census vertices header marks fresh depth hist profile).symm.trans
    (marked_tower_original_ENTIRE_full_signature_independent_allocation_both_naming_count vertices header marks fresh depth hist profile)

end ReducibleFlow.Formal

/-! Literal ordered color-composition/binomial loops joined to ENTIRE original
returned graph and independent native/SOURCE histogram counts.
Arithmetic profile support, naming regrouping and whole PROGRAM remain open. -/
namespace ReducibleFlow.Formal
open Classical
universe u
section LiteralPhysicalColorCompositions
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

noncomputable def markedTowerPhysicalProperCellColorCount (color : Bool) (q : frame.quotient) : Nat :=
  (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => frame.owner a.val) q).elements.length

noncomputable def markedTowerPhysicalOwnColorCount (color : Bool) : Nat :=
  (frame.vertices.elements.map (fun q => if MarkedTowerPhysicalCellFat frame q then 0
    else markedTowerPhysicalProperCellColorCount vertices frame marks color q)).sum

noncomputable def markedTowerPhysicalFatColorParts (color : Bool) : List Nat :=
  ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
    (fun q => markedTowerPhysicalProperCellColorCount vertices frame marks color q.val))

noncomputable def markedTowerPhysicalCollapsedColorComposition (color : Bool) : List Nat :=
  markedTowerPhysicalOwnColorCount vertices frame marks color :: markedTowerPhysicalFatColorParts vertices frame marks color

theorem marked_tower_physical_ENTIRE_root_proper_color_zero (color : Bool) :
    markedTowerPhysicalProperCellColorCount vertices frame marks color frame.root=0 := by
  unfold markedTowerPhysicalProperCellColorCount
  let stock := tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color) (fun a => frame.owner a.val) frame.root
  exact (cardinality_from_listing ⟨stock⟩ stock).symm.trans
    (cardinality_empty ⟨stock⟩ (fun a => a.val.property.1 (frame.singletonRoot a.val.val a.property)))

theorem marked_tower_physical_ENTIRE_thin_proper_color_indicator (color : Bool) (q : frame.quotient)
    (thin : ¬MarkedTowerPhysicalCellFat frame q) :
    markedTowerPhysicalProperCellColorCount vertices frame marks color q=
      if q≠frame.root ∧ decide (marks (frame.entry q))=color then 1 else 0 := by
  by_cases root : q=frame.root
  · subst q
    rw [marked_tower_physical_ENTIRE_root_proper_color_zero]
    simp
  · simp only [ne_eq,root,not_false_eq_true,true_and]
    unfold markedTowerPhysicalProperCellColorCount
    rw [marked_tower_physical_ENTIRE_nonroot_colored_cell_population vertices frame marks q root color]
    let point : SelfcoreTowerCell frame.owner q := ⟨frame.entry q,frame.entryIn q⟩
    have same (a : SelfcoreTowerCell frame.owner q) : a=point :=
      Subtype.ext (marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame q thin a).symm
    have tests : (fun a : SelfcoreTowerCell frame.owner q => decide (marks a.val)=color)=
        (fun a => a=point ∧ decide (marks (frame.entry q))=color) := by
      funext a
      apply propext
      constructor
      · intro hit
        exact ⟨same a,by simpa only [congrArg Subtype.val (same a)] using hit⟩
      · intro hit
        exact (congrArg (fun a : SelfcoreTowerCell frame.owner q => decide (marks a.val)) hit.1).trans hit.2
    rw [tests,selection_size_at_point]
    by_cases hit : decide (marks (frame.entry q))=color <;> simp [hit,bitValue]

theorem marked_tower_physical_ENTIRE_collapsed_color_composition_sum (color : Bool) :
    (markedTowerPhysicalCollapsedColorComposition vertices frame marks color).sum=
      (markedTowerPhysicalLabelPool vertices frame marks color).elements.length := by
  unfold markedTowerPhysicalCollapsedColorComposition markedTowerPhysicalOwnColorCount markedTowerPhysicalFatColorParts
  rw [List.sum_cons,weighted_subtype_sum]
  rw [←sum_map_add_weights]
  have same : (fun q => (if MarkedTowerPhysicalCellFat frame q then 0 else
      markedTowerPhysicalProperCellColorCount vertices frame marks color q)+
      (if MarkedTowerPhysicalCellFat frame q then markedTowerPhysicalProperCellColorCount vertices frame marks color q else 0))=
      markedTowerPhysicalProperCellColorCount vertices frame marks color := by
    funext q
    by_cases fat : MarkedTowerPhysicalCellFat frame q <;> simp [fat]
  rw [same]
  exact tag_fiber_size_sum (markedTowerPhysicalLabelPool vertices frame marks color) frame.vertices (fun a => frame.owner a.val)

theorem marked_tower_physical_ENTIRE_collapsed_color_composition_membership (color : Bool) :
    markedTowerPhysicalCollapsedColorComposition vertices frame marks color ∈
      numericWeakCompositions (1+(subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.length)
        (markedTowerPhysicalLabelPool vertices frame marks color).elements.length := by
  apply (numeric_weak_compositions_mem _ _ _).mpr
  constructor
  · simp [markedTowerPhysicalCollapsedColorComposition,markedTowerPhysicalFatColorParts,Nat.add_comm]
  · exact marked_tower_physical_ENTIRE_collapsed_color_composition_sum vertices frame marks color

theorem marked_tower_physical_ENTIRE_thin_factorial_one (color : Bool) (q : frame.quotient)
    (thin : ¬MarkedTowerPhysicalCellFat frame q) :
    Factorial (markedTowerPhysicalProperCellColorCount vertices frame marks color q)=1 := by
  rw [marked_tower_physical_ENTIRE_thin_proper_color_indicator vertices frame marks color q thin]
  split <;> rfl

theorem marked_tower_physical_ENTIRE_color_factorial_fat_product (color : Bool) :
    (frame.vertices.elements.map (fun q => Factorial (markedTowerPhysicalProperCellColorCount vertices frame marks color q))).prod=
      ((markedTowerPhysicalFatColorParts vertices frame marks color).map Factorial).prod := by
  unfold markedTowerPhysicalFatColorParts
  rw [List.map_map]
  change _ = ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
    (fun q => Factorial (markedTowerPhysicalProperCellColorCount vertices frame marks color q.val))).prod
  rw [weighted_subtype_product frame.vertices (MarkedTowerPhysicalCellFat frame)
    (fun q => Factorial (markedTowerPhysicalProperCellColorCount vertices frame marks color q))]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · rw [if_pos fat]
  · rw [if_neg fat,marked_tower_physical_ENTIRE_thin_factorial_one vertices frame marks color q fat]

theorem marked_tower_physical_ENTIRE_color_collapsed_binomial_loop (color : Bool) :
    Factorial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length /
      (frame.vertices.elements.map (fun q => Factorial (markedTowerPhysicalProperCellColorCount vertices frame marks color q))).prod=
    Binomial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length
        (markedTowerPhysicalOwnColorCount vertices frame marks color)*
      Factorial (markedTowerPhysicalOwnColorCount vertices frame marks color)*
      numericSequentialMultinomial
        ((markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks color)
        (markedTowerPhysicalFatColorParts vertices frame marks color) := by
  let total := (markedTowerPhysicalLabelPool vertices frame marks color).elements.length
  let hard := markedTowerPhysicalOwnColorCount vertices frame marks color
  let parts := markedTowerPhysicalFatColorParts vertices frame marks color
  have sum := marked_tower_physical_ENTIRE_collapsed_color_composition_sum vertices frame marks color
  change hard+parts.sum=total at sum
  have scaled := numeric_sequential_multinomial_scaled total (hard::parts) sum
  simp only [numericSequentialMultinomial,List.map_cons,List.prod_cons] at scaled
  rw [marked_tower_physical_ENTIRE_color_factorial_fat_product]
  change Factorial total / (parts.map Factorial).prod = _
  have numerator : (Binomial total hard*Factorial hard*numericSequentialMultinomial (total-hard) parts)*
      (parts.map Factorial).prod=Factorial total := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using scaled
  rw [←numerator,Nat.mul_div_cancel _ (numeric_factorial_product_positive parts)]

noncomputable def markedTowerPhysicalCollapsedBinomialLabelFactor : Nat :=
  (boolListing.elements.map (fun color =>
    Binomial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length
        (markedTowerPhysicalOwnColorCount vertices frame marks color)*
      Factorial (markedTowerPhysicalOwnColorCount vertices frame marks color)*
      numericSequentialMultinomial
        ((markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks color)
        (markedTowerPhysicalFatColorParts vertices frame marks color))).prod

theorem marked_tower_physical_ENTIRE_color_multinomial_collapsed_binomial_loops :
    markedTowerPhysicalColorMultinomialFactor vertices frame marks=
      markedTowerPhysicalCollapsedBinomialLabelFactor vertices frame marks := by
  unfold markedTowerPhysicalColorMultinomialFactor markedTowerPhysicalCollapsedBinomialLabelFactor
  apply congrArg List.prod
  apply List.map_congr_left
  intro color _
  exact marked_tower_physical_ENTIRE_color_collapsed_binomial_loop vertices frame marks color

end LiteralPhysicalColorCompositions
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u
section OriginalOrderedColorLoops
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop)

public theorem physical_thin_mark_iff (q : frame.quotient) (thin : ¬MarkedTowerPhysicalCellFat frame q) :
    (∃ a,marks a ∧ frame.owner a=q) ↔ marks (frame.entry q) := by
  constructor
  · rintro ⟨a,marked,member⟩
    have same := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame q thin ⟨a,member⟩
    exact same ▸ marked
  · intro marked
    exact ⟨frame.entry q,marked,frame.entryIn q⟩

theorem marked_tower_physical_ENTIRE_own_plain_color_literal_sing :
    markedTowerPhysicalOwnColorCount vertices frame marks false=
      selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks) := by
  unfold markedTowerPhysicalOwnColorCount
  rw [selection_size_bit_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · have absent : ¬MarkedTowerPhysicalUnmarkedOwnSlots frame marks q := by
      intro own
      exact own.2.2 ⟨own.1,fat⟩
    simp [fat,absent,bitValue]
  · rw [ite_eq_right fat,marked_tower_physical_ENTIRE_thin_proper_color_indicator vertices frame marks false q fat]
    have iff : MarkedTowerPhysicalUnmarkedOwnSlots frame marks q ↔ q≠frame.root ∧ ¬marks (frame.entry q) := by
      constructor
      · intro own
        exact ⟨own.1,(marked_tower_physical_native_ENTIRE_own_singleton_slots frame marks q own).2⟩
      · rintro ⟨proper,plain⟩
        refine ⟨proper,?_,?_⟩
        · intro singleton
          exact plain ((physical_thin_mark_iff frame marks q fat).mp singleton.2.1)
        · exact fun child => fat child.2
    rw [bit_value_decide]
    simp only [iff,decide_eq_false_iff_not]

theorem marked_tower_physical_ENTIRE_own_mark_color_literal_sigma :
    markedTowerPhysicalOwnColorCount vertices frame marks true=
      selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks) := by
  unfold markedTowerPhysicalOwnColorCount
  rw [selection_size_bit_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  by_cases fat : MarkedTowerPhysicalCellFat frame q
  · have absent : ¬markedTowerPhysicalSingletonSlots frame marks q := fun singleton => singleton.2.2 fat
    simp [fat,absent,bitValue]
  · rw [ite_eq_right fat,marked_tower_physical_ENTIRE_thin_proper_color_indicator vertices frame marks true q fat]
    have iff : markedTowerPhysicalSingletonSlots frame marks q ↔ q≠frame.root ∧ marks (frame.entry q) := by
      unfold markedTowerPhysicalSingletonSlots
      rw [physical_thin_mark_iff frame marks q fat]
      simp only [fat,not_false_eq_true,and_true]
    rw [bit_value_decide]
    simp only [iff,decide_eq_true_eq]

variable (indexing : MarkedTowerFiniteNativeChildIndexing frame)

noncomputable def markedTowerPhysicalOrderedChildColorParts (color : Bool) : List Nat :=
  ((finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map
    (fun i => markedTowerPhysicalProperCellColorCount vertices frame marks color (indexing.forward i).val))

theorem marked_tower_physical_ENTIRE_ordered_child_color_parts_permutation (color : Bool) :
    (markedTowerPhysicalOrderedChildColorParts vertices frame marks indexing color).Perm
      (markedTowerPhysicalFatColorParts vertices frame marks color) := by
  let labels := markedTowerPhysicalNativeFatChildIndexLabels frame indexing
  have carried := (label_iso_listing_permutation (finListing _)
    (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) labels).map
      (fun q => markedTowerPhysicalProperCellColorCount vertices frame marks color q.val)
  simpa only [List.map_map,Function.comp_def,markedTowerPhysicalOrderedChildColorParts,
    markedTowerPhysicalFatColorParts,labels,markedTowerPhysicalNativeFatChildIndexLabels] using carried

theorem marked_tower_physical_ENTIRE_ordered_color_composition_membership (color : Bool) :
    markedTowerPhysicalOwnColorCount vertices frame marks color ::
      markedTowerPhysicalOrderedChildColorParts vertices frame marks indexing color ∈
        numericWeakCompositions (1+selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
          (markedTowerPhysicalLabelPool vertices frame marks color).elements.length := by
  apply (numeric_weak_compositions_mem _ _ _).mpr
  constructor
  · simp [markedTowerPhysicalOrderedChildColorParts,fin_listing_length,Nat.add_comm]
  · rw [List.sum_cons,permutation_sum_nat (marked_tower_physical_ENTIRE_ordered_child_color_parts_permutation vertices frame marks indexing color)]
    exact marked_tower_physical_ENTIRE_collapsed_color_composition_sum vertices frame marks color

theorem marked_tower_physical_ENTIRE_ordered_child_remaining_pool_sum (color : Bool) :
    (markedTowerPhysicalOrderedChildColorParts vertices frame marks indexing color).sum=
      (markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks color := by
  have sum := ((numeric_weak_compositions_mem _ _ _).mp
    (marked_tower_physical_ENTIRE_ordered_color_composition_membership vertices frame marks indexing color)).2
  simp only [List.sum_cons] at sum
  omega

noncomputable def markedTowerPhysicalOrderedBinomialLabelFactor : Nat :=
  (boolListing.elements.map (fun color =>
    Binomial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length
        (markedTowerPhysicalOwnColorCount vertices frame marks color)*
      Factorial (markedTowerPhysicalOwnColorCount vertices frame marks color)*
      numericSequentialMultinomial
        ((markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
          markedTowerPhysicalOwnColorCount vertices frame marks color)
        (markedTowerPhysicalOrderedChildColorParts vertices frame marks indexing color))).prod

theorem marked_tower_physical_ENTIRE_color_multinomial_original_ordered_child_loops :
    markedTowerPhysicalColorMultinomialFactor vertices frame marks=
      markedTowerPhysicalOrderedBinomialLabelFactor vertices frame marks indexing := by
  rw [marked_tower_physical_ENTIRE_color_multinomial_collapsed_binomial_loops]
  unfold markedTowerPhysicalCollapsedBinomialLabelFactor markedTowerPhysicalOrderedBinomialLabelFactor
  apply congrArg List.prod
  apply List.map_congr_left
  intro color _
  apply congrArg (fun n => Binomial (markedTowerPhysicalLabelPool vertices frame marks color).elements.length
    (markedTowerPhysicalOwnColorCount vertices frame marks color)*
      Factorial (markedTowerPhysicalOwnColorCount vertices frame marks color)*n)
  rw [numeric_sequential_multinomial_quotient _ _
    (marked_tower_physical_ENTIRE_ordered_child_remaining_pool_sum vertices frame marks indexing color)]
  have sum := marked_tower_physical_ENTIRE_collapsed_color_composition_sum vertices frame marks color
  change markedTowerPhysicalOwnColorCount vertices frame marks color+
    (markedTowerPhysicalFatColorParts vertices frame marks color).sum=_ at sum
  have tail : (markedTowerPhysicalFatColorParts vertices frame marks color).sum=
      (markedTowerPhysicalLabelPool vertices frame marks color).elements.length-
        markedTowerPhysicalOwnColorCount vertices frame marks color := by omega
  rw [numeric_sequential_multinomial_quotient _ _ tail]
  rw [permutation_product_nat ((marked_tower_physical_ENTIRE_ordered_child_color_parts_permutation vertices frame marks indexing color).map Factorial)]

/-- The two remaining pools are exhausted by the ACTUAL ordered child roster,
    and both own-level selectors are the original sigma/sing populations. -/
theorem marked_tower_physical_ENTIRE_original_ordered_color_loop_domain :
    markedTowerPhysicalOwnColorCount vertices frame marks false=
      selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks) ∧
    markedTowerPhysicalOwnColorCount vertices frame marks true=
      selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks) ∧
    (∀ color,markedTowerPhysicalOwnColorCount vertices frame marks color ::
      markedTowerPhysicalOrderedChildColorParts vertices frame marks indexing color ∈
        numericWeakCompositions (1+selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
          (markedTowerPhysicalLabelPool vertices frame marks color).elements.length) :=
  ⟨marked_tower_physical_ENTIRE_own_plain_color_literal_sing vertices frame marks,
    marked_tower_physical_ENTIRE_own_mark_color_literal_sigma vertices frame marks,
    marked_tower_physical_ENTIRE_ordered_color_composition_membership vertices frame marks indexing⟩

end OriginalOrderedColorLoops
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Each ordered component is the original child's complete free/mark population,
    with its entry retained. The histogram guard remains in the source coefficient. -/
theorem marked_tower_physical_ENTIRE_ordered_child_color_size_mark_parameters
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (i : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) (color : Bool) :
    let q := (indexing.forward i).val
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    markedTowerPhysicalProperCellColorCount vertices frame marks color q=
      if color then selectionSize cell.elements (fun a => marks a.val)
        else cell.elements.length-selectionSize cell.elements (fun a => marks a.val) := by
  dsimp only
  unfold markedTowerPhysicalProperCellColorCount
  rw [marked_tower_physical_ENTIRE_nonroot_colored_cell_population vertices frame marks
    (indexing.forward i).val (indexing.forward i).property.1 color]
  have count := marked_tower_original_ENTIRE_entry_color_population
    (subtypeListing vertices (fun a => frame.owner a=(indexing.forward i).val)) (fun a => marks a.val) color
  rw [cardinality_from_listing _ (subtypeListing (subtypeListing vertices
    (fun a => frame.owner a=(indexing.forward i).val)) (fun a => decide (marks a.val)=color)),selection_size_listing] at count
  exact count

/-- The physical return contributes exactly one of the plain own slots.
    After removing it, the level arity is the literal production arity. -/
theorem marked_tower_physical_returned_ENTIRE_original_composition_level_budget
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (fresh : C)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    0<markedTowerPhysicalOwnColorCount vertices frame marks false ∧
    frame.vertices.elements.length-1=1+markedTowerPhysicalOwnColorCount vertices frame marks true+
      (markedTowerPhysicalOwnColorCount vertices frame marks false-1)+
        selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
  have returned := colors.properReturn (frame.owner fresh) rfl
  have sing : 0<selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks) :=
    (selection_size_positive_iff_exists frame.vertices (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)).mpr
      ⟨frame.owner fresh,returned⟩
  have budget := marked_tower_physical_native_ENTIRE_literal_own_level_budget frame marks (some (frame.owner fresh)) colors
  rw [marked_tower_physical_ENTIRE_own_plain_color_literal_sing,
    marked_tower_physical_ENTIRE_own_mark_color_literal_sigma]
  exact ⟨sing,by omega⟩

/-- Every original ancestor, EVERY key/indexing/signature, uses actual ordered
    composition rows and the literal two sequential binomial child-pool loops.
    BOTH the native graph and independent SOURCE stocks retain the fresh divisor. -/
theorem marked_tower_original_ancestor_ENTIRE_ALL_keys_ordered_binomial_native_SOURCE_count
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let fuel := 2*parent.vertices.elements.length
    ∀ (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
      (hist : Fin d → Nat),
      let coefficient := (markedTowerPhysicalOrderedBinomialLabelFactor parent.vertices frame parent.marks indexing : Int)*
        ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
          markedTowerNumericMixedEntryChildSignatureHistogramConvolution parent.vertices frame parent.marks indexing key d hist) /
            ((markedTowerPhysicalLabelPool parent.vertices frame parent.marks false).elements.length : Int)
      (finiteCardinality ⟨productListing (markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none)
        (markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
          parent.header indexing key d none hist)⟩ : Int)=coefficient ∧
      (finiteCardinality ⟨productListing (markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none)
        (markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel parent.vertices frame parent.marks (some none)
          indexing key d hist)⟩ : Int)=coefficient := by
  intros parent recovered frame fuel indexing key hist coefficient
  have counts := marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_native_SOURCE_mixed_entry_division
    state loopless accepted d ancestor positive indexing key hist
  rw [marked_tower_physical_ENTIRE_color_multinomial_original_ordered_child_loops parent.vertices frame parent.marks indexing] at counts
  exact counts

noncomputable def markedTowerOriginalFullSignatureOrderedBinomialProfileCensus
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) : Nat :=
  let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
  let indexing := markedTowerPhysicalActualNativeChildIndexing frame
  (((markedTowerPhysicalOrderedBinomialLabelFactor vertices frame marks indexing*
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod) /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length)*
          markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist) /
            (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh*
              Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))

theorem marked_tower_original_ENTIRE_full_signature_ordered_binomial_profile_count
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh) :
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerOriginalFullSignatureOrderedBinomialProfileCensus vertices header marks fresh depth hist profile := by
  rw [marked_tower_original_ENTIRE_full_signature_independent_allocation_both_naming_count]
  unfold markedTowerOriginalFullSignatureAllocatedNumericProfileCensus markedTowerOriginalFullSignatureOrderedBinomialProfileCensus
  dsimp only
  rw [marked_tower_physical_ENTIRE_allocation_color_multinomial_fat_entries,
    marked_tower_physical_ENTIRE_color_multinomial_original_ordered_child_loops]

/-- ENTIRE original returned graphs, ALL signatures, actual own/child composition
    binomial loops. The realized profile quotient and BOTH naming divisions remain
    explicit; this does not assert that the production profile loops are complete. -/
theorem marked_tower_original_ENTIRE_full_signature_ALL_profiles_ordered_binomial_count
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        markedTowerOriginalFullSignatureOrderedBinomialProfileCensus vertices header marks fresh depth hist profile)).sum := by
  rw [marked_tower_original_ENTIRE_full_signature_ALL_profiles_independent_allocation_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_full_signature_independent_allocation_both_naming_count vertices header marks fresh depth hist profile).symm.trans
    (marked_tower_original_ENTIRE_full_signature_ordered_binomial_profile_count vertices header marks fresh depth hist profile)

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- An independently specified integer child row: whole size, whole mark count,
    and actual entry color. These parameters include the child's entry. -/
abbrev MarkedTowerNumericChildRow := Nat × Nat × Bool

noncomputable def markedTowerPhysicalOrderedNumericChildRows
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame) : List MarkedTowerNumericChildRow :=
  ((finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun i =>
    let q := (indexing.forward i).val
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q)))))

/-- The literal two remaining-pool loops; successive pool subtraction is the
    defining recursion of numericSequentialMultinomial, not a factorial oracle. -/
def markedTowerNumericOrderedChildBinomialFactor (free marks ownFree ownMarks : Nat)
    (children : List MarkedTowerNumericChildRow) : Nat :=
  Binomial free ownFree*Factorial ownFree*
    numericSequentialMultinomial (free-ownFree) (children.map (fun row => row.1-row.2.1))*
      (Binomial marks ownMarks*Factorial ownMarks*
        numericSequentialMultinomial (marks-ownMarks) (children.map (fun row => row.2.1)))

theorem marked_tower_physical_ENTIRE_ordered_numeric_child_color_rows
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame) (color : Bool) :
    markedTowerPhysicalOrderedChildColorParts vertices frame marks indexing color=
      (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing).map
        (fun row => if color then row.2.1 else row.1-row.2.1) := by
  unfold markedTowerPhysicalOrderedChildColorParts markedTowerPhysicalOrderedNumericChildRows
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact marked_tower_physical_ENTIRE_ordered_child_color_size_mark_parameters vertices frame marks indexing i color

theorem marked_tower_physical_ENTIRE_original_child_numeric_binomial_loop_factor
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame) :
    markedTowerPhysicalColorMultinomialFactor vertices frame marks=
      markedTowerNumericOrderedChildBinomialFactor
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length
        (markedTowerPhysicalLabelPool vertices frame marks true).elements.length
        (selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks))
        (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
        (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing) := by
  rw [marked_tower_physical_ENTIRE_color_multinomial_original_ordered_child_loops vertices frame marks indexing]
  unfold markedTowerPhysicalOrderedBinomialLabelFactor markedTowerNumericOrderedChildBinomialFactor
  simp only [boolListing,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one,
    marked_tower_physical_ENTIRE_own_plain_color_literal_sing,
    marked_tower_physical_ENTIRE_own_mark_color_literal_sigma,
    marked_tower_physical_ENTIRE_ordered_numeric_child_color_rows,Bool.false_eq_true,ite_false,ite_true]

/-- Size and mark guards follow from the real physical fat cell and accepted
    returned-child stock, rather than from an assumed production grammar. -/
theorem marked_tower_original_ENTIRE_actual_child_integer_loop_guards
    {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (indexing : MarkedTowerFiniteNativeChildIndexing frame)
    (populated : ∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) :
    ∀ row ∈ markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing,
      2≤row.1 ∧ 1≤row.2.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1 := by
  intro row included
  obtain ⟨i,_,same⟩ := List.mem_map.mp included
  subst row
  let q := (indexing.forward i).val
  let cell := subtypeListing vertices (fun a => frame.owner a=q)
  obtain ⟨a,b,ha,hb,different⟩ := (indexing.forward i).property.2
  have two : 2≤cell.elements.length := by
    have unique : ([⟨a,ha⟩,⟨b,hb⟩] : List (SelfcoreTowerCell frame.owner q)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,by simp⟩
      intro included
      exact different (congrArg Subtype.val (List.mem_singleton.mp included))
    have lower := unique.length_le_of_subset (fun z _ => cell.complete z)
    simpa only [List.length_cons,List.length_nil] using lower
  obtain ⟨a,marked,member⟩ := populated q (indexing.forward i).property.2
  have mk : 1≤selectionSize cell.elements (fun a => marks a.val) :=
    (selection_size_positive_iff_exists cell (fun a => marks a.val)).mpr ⟨⟨a,member⟩,marked⟩
  have entry := marked_tower_original_ENTIRE_pointed_numeric_entry_guard cell ⟨frame.entry q,frame.entryIn q⟩ (fun a => marks a.val)
  exact ⟨two,mk,entry⟩

/-- ALL arithmetic rows of every original ancestor are admitted by the literal
    size/mark/entry guards and the two complete composition generators. -/
theorem marked_tower_original_ancestor_ENTIRE_original_integer_loop_domain
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    ∀ indexing : MarkedTowerFiniteNativeChildIndexing frame,
      (∀ row ∈ markedTowerPhysicalOrderedNumericChildRows parent.vertices frame parent.marks indexing,
        2≤row.1 ∧ 1≤row.2.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1) ∧
      (∀ color,markedTowerPhysicalOwnColorCount parent.vertices frame parent.marks color ::
        markedTowerPhysicalOrderedChildColorParts parent.vertices frame parent.marks indexing color ∈
          numericWeakCompositions (1+selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))
            (markedTowerPhysicalLabelPool parent.vertices frame parent.marks color).elements.length) ∧
      0<markedTowerPhysicalOwnColorCount parent.vertices frame parent.marks false ∧
      frame.vertices.elements.length-1=1+markedTowerPhysicalOwnColorCount parent.vertices frame parent.marks true+
        (markedTowerPhysicalOwnColorCount parent.vertices frame parent.marks false-1)+
          selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
  intros parent recovered frame indexing
  have populated := marked_tower_finite_ENTIRE_compatible_node_derives_fat_mark_population
    (2*parent.vertices.elements.length) parent.vertices frame parent.header parent.marks (some none) recovered.snd
  exact ⟨marked_tower_original_ENTIRE_actual_child_integer_loop_guards parent.vertices frame parent.marks indexing populated,
    marked_tower_physical_ENTIRE_ordered_color_composition_membership parent.vertices frame parent.marks indexing,
    marked_tower_physical_returned_ENTIRE_original_composition_level_budget parent.vertices frame parent.marks none recovered.fst.property.2⟩

/-- Numeric size/mark/entry rows feed BOTH complete parent stocks for EVERY
    key and signature. No physical label-allocation coefficient remains. -/
theorem marked_tower_original_ancestor_ENTIRE_ALL_keys_numeric_binomial_native_SOURCE_count
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let fuel := 2*parent.vertices.elements.length
    ∀ (indexing : MarkedTowerFiniteNativeChildIndexing frame) (key : MarkedTowerFiniteNativeFullKey frame)
      (hist : Fin d → Nat),
      let coefficient := (markedTowerNumericOrderedChildBinomialFactor
        (markedTowerPhysicalLabelPool parent.vertices frame parent.marks false).elements.length
        (markedTowerPhysicalLabelPool parent.vertices frame parent.marks true).elements.length
        (selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame parent.marks))
        (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame parent.marks))
        (markedTowerPhysicalOrderedNumericChildRows parent.vertices frame parent.marks indexing) : Int)*
          ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame parent.marks (some none) key : Int)*
            markedTowerNumericMixedEntryChildSignatureHistogramConvolution parent.vertices frame parent.marks indexing key d hist) /
              ((markedTowerPhysicalLabelPool parent.vertices frame parent.marks false).elements.length : Int)
      (finiteCardinality ⟨productListing (markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none)
        (markedTowerFiniteWholeNativeParentHistogramListing fuel parent.vertices frame parent.marks (some none)
          parent.header indexing key d none hist)⟩ : Int)=coefficient ∧
      (finiteCardinality ⟨productListing (markedTowerPhysicalFreshPinnedAllocationListing parent.vertices frame parent.marks none)
        (markedTowerFiniteWholeParentHistogramFULLKeySourcesListing fuel parent.vertices frame parent.marks (some none)
          indexing key d hist)⟩ : Int)=coefficient := by
  intros parent recovered frame fuel indexing key hist coefficient
  have counts := marked_tower_original_ancestor_ENTIRE_ALL_keys_histograms_native_SOURCE_mixed_entry_division
    state loopless accepted d ancestor positive indexing key hist
  rw [marked_tower_physical_ENTIRE_original_child_numeric_binomial_loop_factor parent.vertices frame parent.marks indexing] at counts
  exact counts

/-- ENTIRE original returned full-signature census, now with pure integer
    size/mark/entry binomial label loops at each realized numeric profile.
    Completing the arithmetic profile support and naming regrouping is still required. -/
theorem marked_tower_original_ENTIRE_full_signature_ALL_profiles_numeric_child_loop_count
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map (fun profile =>
        let frame := markedTowerFiniteReturnedFreshNumericProfileReferenceFrame vertices header marks fresh profile
        let indexing := markedTowerPhysicalActualNativeChildIndexing frame
        (((markedTowerNumericOrderedChildBinomialFactor
          (markedTowerPhysicalLabelPool vertices frame marks false).elements.length
          (markedTowerPhysicalLabelPool vertices frame marks true).elements.length
          (selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks))
          (selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks))
          (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing)*
            ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
              (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod) /
                (markedTowerPhysicalLabelPool vertices frame marks false).elements.length)*
                  markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist) /
                    (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh*
                      Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))))).sum := by
  rw [marked_tower_original_ENTIRE_full_signature_ALL_profiles_ordered_binomial_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  unfold markedTowerOriginalFullSignatureOrderedBinomialProfileCensus
  dsimp only
  rw [←marked_tower_physical_ENTIRE_color_multinomial_original_ordered_child_loops,
    marked_tower_physical_ENTIRE_original_child_numeric_binomial_loop_factor]

end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Arithmetic parent rows, independently of physical owners or graphs.  The
    plain total includes the single fresh return; `sing` counts the others. -/
structure MarkedTowerNumericReturnedProfileLoop (plain marks : Nat) where
  sing : Nat
  sigma : Nat
  children : List MarkedTowerNumericChildRow
  plainTotal : sing+1+(children.map (fun row => row.1-row.2.1)).sum=plain
  markTotal : sigma+(children.map (fun row => row.2.1)).sum=marks
  guards : ∀ row ∈ children,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

abbrev MarkedTowerNumericReturnedProfileSlot {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :=
  Option (Option (Sum (Fin loop.sing) (Sum (Fin loop.sigma) (Fin loop.children.length))))

noncomputable def markedTowerNumericReturnedProfileSlotListing {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    FiniteListing (MarkedTowerNumericReturnedProfileSlot loop) :=
  optionListing (optionListing (sumListing (finListing loop.sing)
    (sumListing (finListing loop.sigma) (finListing loop.children.length))))

def markedTowerNumericReturnedProfileRow {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (i : Fin loop.children.length) :
    MarkedTowerNumericChildRow := loop.children[i.val]'i.isLt

def markedTowerNumericReturnedProfileCount {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (color : Bool) :
    MarkedTowerNumericReturnedProfileSlot loop → Nat
  | none => 0
  | some none => 0
  | some (some (.inl _)) => if color then 0 else 1
  | some (some (.inr (.inl _))) => if color then 1 else 0
  | some (some (.inr (.inr i))) =>
      let row := markedTowerNumericReturnedProfileRow loop i
      if color then row.2.1 else row.1-row.2.1

public theorem ordinal_row_map {A : Type} (rows : List A) {B : Type} (read : A → B) :
    ((finListing rows.length).elements.map (fun i => read (rows[i.val]'i.isLt)))=rows.map read := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length]
  · intro k first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]

public theorem profile_option_listing_elements {A : Type} (listing : FiniteListing A) :
    (optionListing listing).elements=none::listing.elements.map some := by
  change uniqueList (none::listing.elements.map some)=_
  apply uniqueList_eq_of_nodup
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · intro included
    obtain ⟨a,_,same⟩ := List.mem_map.mp included
    cases same
  · exact nodup_map_on listing.nodup (fun _ _ _ _ same => Option.some.inj same)

/-- The two arithmetic rows have precisely the available ordinary populations,
    after reserving the fresh unmarked return. -/
theorem marked_tower_numeric_returned_ENTIRE_requested_color_totals {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (color : Bool) :
    ((markedTowerNumericReturnedProfileSlotListing loop).elements.map
      (markedTowerNumericReturnedProfileCount loop color)).sum=if color then marks else plain-1 := by
  unfold markedTowerNumericReturnedProfileSlotListing
  simp only [profile_option_listing_elements,sumListing,List.map_cons,List.map_append,List.map_map,
    List.sum_cons,List.sum_append,markedTowerNumericReturnedProfileCount,Nat.zero_add,Function.comp_def]
  cases color
  · simp only [Bool.false_eq_true,ite_false]
    rw [sum_map_constant,sum_map_constant,fin_listing_length,fin_listing_length]
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
    unfold markedTowerNumericReturnedProfileRow
    rw [ordinal_row_map loop.children (fun row : MarkedTowerNumericChildRow => row.1-row.2.1)]
    have total := loop.plainTotal
    omega
  · simp only [ite_true]
    rw [sum_map_constant,sum_map_constant,fin_listing_length,fin_listing_length]
    simp only [Nat.mul_one,Nat.mul_zero,Nat.zero_add]
    unfold markedTowerNumericReturnedProfileRow
    rw [ordinal_row_map loop.children (fun row : MarkedTowerNumericChildRow => row.2.1)]
    exact loop.markTotal

section PhysicalLoopRealization
variable {C : Type u} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)

noncomputable def markedTowerNumericOrdinaryColorPool (color : Bool) :
    FiniteListing {a : C // a≠header ∧ a≠fresh ∧ decide (marks a)=color} := subtypeListing vertices _

noncomputable def markedTowerNumericProperColorPool (color : Bool) :
    FiniteListing {a : C // a≠header ∧ decide (marks a)=color} := subtypeListing vertices _

theorem marked_tower_numeric_returned_ENTIRE_reserved_fresh_color_pool
    (different : fresh≠header) (unmarked : ¬marks fresh) (color : Bool) :
    (markedTowerNumericProperColorPool vertices header marks color).elements.length=
      (markedTowerNumericOrdinaryColorPool vertices header fresh marks color).elements.length+
        if color then 0 else 1 := by
  rw [markedTowerNumericProperColorPool,markedTowerNumericOrdinaryColorPool,selection_size_listing,selection_size_listing]
  rw [selection_size_test_partition vertices.elements (fun a => a≠header ∧ decide (marks a)=color) (fun a => a=fresh)]
  have first : (fun a : C => ¬a=fresh ∧ (a≠header ∧ decide (marks a)=color))=
      (fun a => a≠header ∧ a≠fresh ∧ decide (marks a)=color) := by
    funext a; apply propext; exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  rw [first,selection_size_at_point,bit_value_decide]
  cases color <;> simp [different,unmarked]

variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

noncomputable def markedTowerNumericReturnedOrdinaryOwner (color : Bool) :
    {a : C // a≠header ∧ a≠fresh ∧ decide (marks a)=color} → MarkedTowerNumericReturnedProfileSlot loop :=
  colorPopulationOrderedAssignment (markedTowerNumericOrdinaryColorPool vertices header fresh marks color)
    (markedTowerNumericReturnedProfileSlotListing loop) (markedTowerNumericReturnedProfileCount loop color) (by
      have total := marked_tower_numeric_returned_ENTIRE_requested_color_totals loop color
      have reserved := marked_tower_numeric_returned_ENTIRE_reserved_fresh_color_pool
        vertices header fresh marks different unmarked color
      cases color <;>
        simp_all only [Bool.false_eq_true,eq_self_iff_true,ite_false,ite_true,Nat.add_zero] <;> omega)


theorem marked_tower_numeric_returned_ENTIRE_ordinary_owner_populations (color : Bool)
    (q : MarkedTowerNumericReturnedProfileSlot loop) :
    (tagFiberListing (markedTowerNumericOrdinaryColorPool vertices header fresh marks color)
      (markedTowerNumericReturnedOrdinaryOwner vertices header fresh marks different unmarked loop color) q).elements.length=
      markedTowerNumericReturnedProfileCount loop color q :=
  color_population_ordered_assignment_fiber _ _ _ _ q

noncomputable def markedTowerNumericReturnedPhysicalOwner (a : C) : MarkedTowerNumericReturnedProfileSlot loop :=
  if first : a=header then none else if second : a=fresh then some none else
    markedTowerNumericReturnedOrdinaryOwner vertices header fresh marks different unmarked loop (decide (marks a))
      ⟨a,first,second,rfl⟩

theorem marked_tower_numeric_returned_ENTIRE_physical_owner_ordinary
    (color : Bool) (a : {a : C // a≠header ∧ a≠fresh ∧ decide (marks a)=color}) :
    markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a.val=
      markedTowerNumericReturnedOrdinaryOwner vertices header fresh marks different unmarked loop color a := by
  obtain ⟨a,first,second,tag⟩ := a
  cases tag
  simp only [markedTowerNumericReturnedPhysicalOwner,dif_neg first,dif_neg second]

theorem marked_tower_numeric_returned_ENTIRE_ordinary_physical_populations
    (color : Bool) (q : MarkedTowerNumericReturnedProfileSlot loop) :
    selectionSize vertices.elements (fun a => a≠header ∧ a≠fresh ∧
      decide (marks a)=color ∧
      markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q)=
      markedTowerNumericReturnedProfileCount loop color q := by
  let first := tagFiberListing (markedTowerNumericOrdinaryColorPool vertices header fresh marks color)
    (markedTowerNumericReturnedOrdinaryOwner vertices header fresh marks different unmarked loop color) q
  let second := subtypeListing vertices (fun a => a≠header ∧ a≠fresh ∧ decide (marks a)=color ∧
    markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q)
  let labels : LabelIso {a : {a : C // a≠header ∧ a≠fresh ∧ decide (marks a)=color} //
      markedTowerNumericReturnedOrdinaryOwner vertices header fresh marks different unmarked loop color a=q}
      {a : C // a≠header ∧ a≠fresh ∧ decide (marks a)=color ∧
        markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q} := {
    forward := fun a => ⟨a.val.val,a.val.property.1,a.val.property.2.1,a.val.property.2.2,
      (marked_tower_numeric_returned_ENTIRE_physical_owner_ordinary vertices header fresh marks
        different unmarked loop color a.val).trans a.property⟩
    backward := fun a => ⟨⟨a.val,a.property.1,a.property.2.1,a.property.2.2.1⟩,
      (marked_tower_numeric_returned_ENTIRE_physical_owner_ordinary vertices header fresh marks
        different unmarked loop color ⟨a.val,a.property.1,a.property.2.1,a.property.2.2.1⟩).symm.trans a.property.2.2.2⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  have same := bijection_listing_length first second labels.forward labels.backward labels.left_inverse labels.right_inverse
  have count := marked_tower_numeric_returned_ENTIRE_ordinary_owner_populations vertices header fresh marks
    different unmarked loop color q
  have physical : second.elements.length=selectionSize vertices.elements (fun a => a≠header ∧ a≠fresh ∧
      decide (marks a)=color ∧ markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q) :=
    selection_size_listing vertices _
  exact physical.symm.trans (same.symm.trans count)

theorem marked_tower_numeric_returned_ENTIRE_physical_owner_header :
    markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop header=none := by
  simp [markedTowerNumericReturnedPhysicalOwner]

theorem marked_tower_numeric_returned_ENTIRE_physical_owner_fresh :
    markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop fresh=some none := by
  simp [markedTowerNumericReturnedPhysicalOwner,different]

theorem marked_tower_numeric_returned_ENTIRE_proper_physical_populations
    (color : Bool) (q : MarkedTowerNumericReturnedProfileSlot loop) :
    selectionSize vertices.elements (fun a => a≠header ∧ decide (marks a)=color ∧
      markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q)=
      markedTowerNumericReturnedProfileCount loop color q+
        if q=some none ∧ color=false then 1 else 0 := by
  rw [selection_size_test_partition vertices.elements
    (fun a => a≠header ∧ decide (marks a)=color ∧
      markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q)
    (fun a => a=fresh)]
  have first : (fun a : C => ¬a=fresh ∧ (a≠header ∧ decide (marks a)=color ∧
      markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q))=
      (fun a => a≠header ∧ a≠fresh ∧ decide (marks a)=color ∧
        markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q) := by
    funext a; apply propext
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2.1,h.2.2.2⟩⟩
  rw [first,marked_tower_numeric_returned_ENTIRE_ordinary_physical_populations,
    selection_size_at_point,bit_value_decide,marked_tower_numeric_returned_ENTIRE_physical_owner_fresh]
  cases color <;> simp [different,unmarked,eq_comm]

theorem marked_tower_numeric_returned_ENTIRE_reserved_owner_fibers (a : C) :
    (markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=none ↔ a=header) ∧
    (markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=some none ↔ a=fresh) := by
  by_cases first : a=header
  · subst a
    rw [marked_tower_numeric_returned_ENTIRE_physical_owner_header]
    simp [Ne.symm different]
  by_cases second : a=fresh
  · subst a
    rw [marked_tower_numeric_returned_ENTIRE_physical_owner_fresh]
    simp [different]
  have absent (q : MarkedTowerNumericReturnedProfileSlot loop)
      (zero : markedTowerNumericReturnedProfileCount loop (decide (marks a)) q=0) :
      markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a≠q := by
    have count := marked_tower_numeric_returned_ENTIRE_ordinary_physical_populations vertices header fresh marks
      different unmarked loop (decide (marks a)) q
    rw [zero] at count
    exact fun same => selection_size_zero_no_member count (vertices.complete a) ⟨first,second,rfl,same⟩
  exact ⟨⟨fun same => (absent none rfl same).elim,fun same => (first same).elim⟩,
    ⟨fun same => (absent (some none) rfl same).elim,fun same => (second same).elim⟩⟩

def markedTowerNumericReturnedProfileEntryColor {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    MarkedTowerNumericReturnedProfileSlot loop → Bool
  | none => rootColor
  | some none => false
  | some (some (.inl _)) => false
  | some (some (.inr (.inl _))) => true
  | some (some (.inr (.inr i))) => (markedTowerNumericReturnedProfileRow loop i).2.2

theorem marked_tower_numeric_returned_ENTIRE_requested_entry_color_positive
    {plain count : Nat} (arithmetic : MarkedTowerNumericReturnedProfileLoop plain count)
    (rootColor : Bool) (q : MarkedTowerNumericReturnedProfileSlot arithmetic)
    (proper : q≠none) (ordinary : q≠some none) :
    0<markedTowerNumericReturnedProfileCount arithmetic
      (markedTowerNumericReturnedProfileEntryColor arithmetic rootColor q) q := by
  cases q with
  | none => exact (proper rfl).elim
  | some q =>
    cases q with
    | none => exact (ordinary rfl).elim
    | some q =>
      cases q with
      | inl i => simp [markedTowerNumericReturnedProfileCount,markedTowerNumericReturnedProfileEntryColor]
      | inr q =>
        cases q with
        | inl i => simp [markedTowerNumericReturnedProfileCount,markedTowerNumericReturnedProfileEntryColor]
        | inr i =>
          have guard := arithmetic.guards (markedTowerNumericReturnedProfileRow arithmetic i)
            (List.getElem_mem i.isLt)
          change 0<(if (markedTowerNumericReturnedProfileRow arithmetic i).2.2 then
            (markedTowerNumericReturnedProfileRow arithmetic i).2.1 else
            (markedTowerNumericReturnedProfileRow arithmetic i).1-(markedTowerNumericReturnedProfileRow arithmetic i).2.1)
          cases tag : (markedTowerNumericReturnedProfileRow arithmetic i).2.2 <;>
            simp only [tag,Bool.not_false,Bool.not_true,bitValue,ite_true,Bool.false_eq_true,ite_false] at guard ⊢ <;> omega

theorem marked_tower_numeric_returned_ENTIRE_physical_entries_exist
    (q : MarkedTowerNumericReturnedProfileSlot loop) :
    ∃ a : C,markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q ∧
      decide (marks a)=markedTowerNumericReturnedProfileEntryColor loop (decide (marks header)) q := by
  by_cases root : q=none
  · subst q
    exact ⟨header,marked_tower_numeric_returned_ENTIRE_physical_owner_header vertices header fresh marks different unmarked loop,rfl⟩
  by_cases returned : q=some none
  · subst q
    exact ⟨fresh,marked_tower_numeric_returned_ENTIRE_physical_owner_fresh vertices header fresh marks different unmarked loop,
      by simp [unmarked,markedTowerNumericReturnedProfileEntryColor]⟩
  let color := markedTowerNumericReturnedProfileEntryColor loop (decide (marks header)) q
  have count := marked_tower_numeric_returned_ENTIRE_ordinary_physical_populations vertices header fresh marks
    different unmarked loop color q
  have positive := marked_tower_numeric_returned_ENTIRE_requested_entry_color_positive loop (decide (marks header)) q root returned
  rw [←count] at positive
  obtain ⟨a,_,_,tag,owner⟩ := (selection_size_positive_iff_exists vertices _).mp positive
  exact ⟨a,owner,tag⟩

noncomputable def markedTowerNumericReturnedPhysicalEntry (q : MarkedTowerNumericReturnedProfileSlot loop) : C :=
  Classical.choose (marked_tower_numeric_returned_ENTIRE_physical_entries_exist vertices header fresh marks different unmarked loop q)

theorem marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates
    (q : MarkedTowerNumericReturnedProfileSlot loop) :
    markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop
      (markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop q)=q ∧
    decide (marks (markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop q))=
      markedTowerNumericReturnedProfileEntryColor loop (decide (marks header)) q :=
  Classical.choose_spec (marked_tower_numeric_returned_ENTIRE_physical_entries_exist vertices header fresh marks different unmarked loop q)

theorem marked_tower_numeric_returned_ENTIRE_physical_reserved_entries :
    markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop none=header ∧
    markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop (some none)=fresh :=
  ⟨(marked_tower_numeric_returned_ENTIRE_reserved_owner_fibers vertices header fresh marks different unmarked loop _).1.mp
      (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop none).1,
    (marked_tower_numeric_returned_ENTIRE_reserved_owner_fibers vertices header fresh marks different unmarked loop _).2.mp
      (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop (some none)).1⟩

noncomputable def markedTowerNumericReturnedEntryOwner : MarkedTowerFiniteEntryOwner C :=
  ⟨fun a => markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop
      (markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a),by
    intro a
    exact congrArg (markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop)
      (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop _).1⟩

noncomputable def markedTowerNumericReturnedEntrySlotLabels :
    LabelIso (MarkedTowerNumericReturnedProfileSlot loop)
      (MarkedTowerFiniteEntrySlot (markedTowerNumericReturnedEntryOwner vertices header fresh marks different unmarked loop)) where
  forward q := ⟨markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop q,
    congrArg (markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop)
      (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop q).1⟩
  backward a := markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a.val
  left_inverse q := (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop q).1
  right_inverse a := Subtype.ext a.property

noncomputable def markedTowerNumericReturnedEntryShape : MarkedTowerFiniteEntryShape C :=
  ⟨markedTowerNumericReturnedEntryOwner vertices header fresh marks different unmarked loop,
    (markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward none,by
      intro a same
      have original : markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=none := by
        have image := congrArg (markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop) same
        exact ((marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop _).1).symm.trans
          (image.trans (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop none).1)
      exact ((marked_tower_numeric_returned_ENTIRE_reserved_owner_fibers vertices header fresh marks different unmarked loop a).1.mp original).trans
        (marked_tower_numeric_returned_ENTIRE_physical_reserved_entries vertices header fresh marks different unmarked loop).1.symm⟩

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_owner_coordinates
    (a : C) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    frame.owner a=(markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward
      (markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a) := rfl

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_cell_coordinates
    (a : C) (q : MarkedTowerNumericReturnedProfileSlot loop) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    frame.owner a=(markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward q ↔
      markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q := by
  dsimp only
  rw [marked_tower_numeric_returned_ENTIRE_entry_shape_owner_coordinates]
  exact ⟨label_iso_injective _,congrArg _⟩

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_fresh_singleton
    (a : C) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    frame.owner a=frame.owner fresh ↔ a=fresh := by
  dsimp only
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have freshCoordinate := (marked_tower_numeric_returned_ENTIRE_entry_shape_owner_coordinates vertices header fresh marks
    different unmarked loop fresh).trans
      (congrArg names.forward (marked_tower_numeric_returned_ENTIRE_physical_owner_fresh vertices header fresh marks different unmarked loop))
  have cells := marked_tower_numeric_returned_ENTIRE_entry_shape_cell_coordinates vertices header fresh marks different unmarked loop a (some none)
  have fibers := (marked_tower_numeric_returned_ENTIRE_reserved_owner_fibers vertices header fresh marks different unmarked loop a).2
  exact ⟨fun same => fibers.mp (cells.mp (same.trans freshCoordinate)),
    fun same => (cells.mpr (fibers.mpr same)).trans freshCoordinate.symm⟩

noncomputable def markedTowerNumericReturnedNativeShape :
    MarkedTowerFiniteNativeShape vertices header marks (some fresh) := by
  let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices shape
  have headerPin : frame.entry frame.root=header :=
    (marked_tower_numeric_returned_ENTIRE_physical_reserved_entries vertices header fresh marks different unmarked loop).1
  refine ⟨shape,headerPin,fun q member => member.1,fun q member => member.1,?_,?_⟩
  · intro q single child
    exact single.2.2 child.2
  · intro r same
    have returnSlot : r=frame.owner fresh := (Option.some.inj same).symm
    subst r
    have unique (a : C) : frame.owner a=frame.owner fresh → a=fresh :=
      (marked_tower_numeric_returned_ENTIRE_entry_shape_fresh_singleton vertices header fresh marks different unmarked loop a).mp
    refine ⟨?_,?_,?_⟩
    · intro root
      exact different ((frame.singletonRoot fresh root).trans headerPin)
    · rintro ⟨_,⟨a,marked,owned⟩,_⟩
      exact unmarked ((unique a owned) ▸ marked)
    · rintro ⟨_,a,b,first,second,separate⟩
      exact separate ((unique a first).trans (unique b second).symm)

public theorem profile_nested_fiber_length {Q : Type} (P : C → Prop) (tag : C → Q) (q : Q) :
    (tagFiberListing (subtypeListing vertices P) (fun a => tag a.val) q).elements.length=
      selectionSize vertices.elements (fun a => P a ∧ tag a=q) := by
  let labels : LabelIso {a : {a : C // P a} // tag a.val=q} {a : C // P a ∧ tag a=q} := {
    forward := fun a => ⟨a.val.val,a.val.property,a.property⟩
    backward := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact (bijection_listing_length _ (subtypeListing vertices (fun a => P a ∧ tag a=q))
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (selection_size_listing vertices _)

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_proper_color_populations
    (color : Bool) (q : MarkedTowerNumericReturnedProfileSlot loop) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    (tagFiberListing (markedTowerNumericProperColorPool vertices header marks color) (fun a => frame.owner a.val)
      ((markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward q)).elements.length=
      markedTowerNumericReturnedProfileCount loop color q+
        if q=some none ∧ color=false then 1 else 0 := by
  dsimp only
  let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices shape
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  let labels := markedSubtypeLabels
    (LabelIso.identity {a : C // a≠header ∧ decide (marks a)=color})
    (fun a => frame.owner a.val=names.forward q)
    (fun a => markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a.val=q)
    (fun a => (marked_tower_numeric_returned_ENTIRE_entry_shape_cell_coordinates vertices header fresh marks different unmarked loop a.val q).symm)
  have same := bijection_listing_length
    (tagFiberListing (markedTowerNumericProperColorPool vertices header marks color) (fun a => frame.owner a.val) (names.forward q))
    (tagFiberListing (markedTowerNumericProperColorPool vertices header marks color)
      (fun a => markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a.val) q)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have nested := profile_nested_fiber_length vertices (fun a => a≠header ∧ decide (marks a)=color)
    (markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop) q
  have predicates : (fun a : C => (a≠header ∧ decide (marks a)=color) ∧
      markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q)=
      (fun a => a≠header ∧ decide (marks a)=color ∧
        markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop a=q) := by
    funext a; apply propext
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
  rw [predicates] at nested
  exact same.trans (nested.trans (marked_tower_numeric_returned_ENTIRE_proper_physical_populations vertices header fresh marks different unmarked loop color q))

noncomputable def markedTowerNumericReturnedArithmeticSlotProfile {plain count : Nat}
    (arithmetic : MarkedTowerNumericReturnedProfileLoop plain count) (rootColor : Bool)
    (q : MarkedTowerNumericReturnedProfileSlot arithmetic) : Bool × (Bool × Bool × Nat × Nat) :=
  (decide (q=some none),(decide (q=none),markedTowerNumericReturnedProfileEntryColor arithmetic rootColor q,
    markedTowerNumericReturnedProfileCount arithmetic false q+(if q=some none then 1 else 0),
    markedTowerNumericReturnedProfileCount arithmetic true q))

noncomputable def markedTowerNumericReturnedArithmeticProfileHistogram {plain count : Nat}
    (arithmetic : MarkedTowerNumericReturnedProfileLoop plain count) (rootColor : Bool) :
    MarkedTowerNumericFreshPhysicalProfile :=
  fun profile => (tagFiberListing (markedTowerNumericReturnedProfileSlotListing arithmetic)
    (markedTowerNumericReturnedArithmeticSlotProfile arithmetic rootColor) profile).elements.length

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_fresh_slot_coordinates
    (q : MarkedTowerNumericReturnedProfileSlot loop) :
    ((markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward q).val=fresh ↔
      q=some none := by
  change markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop q=fresh ↔ _
  constructor
  · intro same
    exact (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop q).1.symm.trans
      ((congrArg (markedTowerNumericReturnedPhysicalOwner vertices header fresh marks different unmarked loop) same).trans
        (marked_tower_numeric_returned_ENTIRE_physical_owner_fresh vertices header fresh marks different unmarked loop))
  · intro same
    exact (congrArg (markedTowerNumericReturnedPhysicalEntry vertices header fresh marks different unmarked loop) same).trans
      (marked_tower_numeric_returned_ENTIRE_physical_reserved_entries vertices header fresh marks different unmarked loop).2

theorem marked_tower_numeric_returned_ENTIRE_native_shape_slot_profile
    (q : MarkedTowerNumericReturnedProfileSlot loop) :
    let shape := markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop
    let slot := (markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward q
    (decide (slot.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val slot)=
      markedTowerNumericReturnedArithmeticSlotProfile loop (decide (marks header)) q := by
  dsimp only
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have root : names.forward q=names.forward none ↔ q=none :=
    ⟨label_iso_injective names,congrArg names.forward⟩
  have color := (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop q).2
  have plain := marked_tower_numeric_returned_ENTIRE_entry_shape_proper_color_populations vertices header fresh marks different unmarked loop false q
  have marked := marked_tower_numeric_returned_ENTIRE_entry_shape_proper_color_populations vertices header fresh marks different unmarked loop true q
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [Prod.fst,markedTowerNumericReturnedArithmeticSlotProfile,decide_eq_true_eq]
    exact marked_tower_numeric_returned_ENTIRE_entry_shape_fresh_slot_coordinates vertices header fresh marks different unmarked loop q
  · dsimp only [Prod.snd,markedTowerFiniteEntryShapeSlotProfile,markedTowerPhysicalOwnerEntryProfile,markedTowerNumericReturnedArithmeticSlotProfile]
    apply Prod.ext
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact root
    · apply Prod.ext
      · exact color
      · apply Prod.ext
        · simpa only [eq_self_iff_true,and_true,markedTowerNumericProperColorPool,
            markedTowerFiniteEntryShapeFrame,markedTowerFiniteEntryLevelFrame,markedTowerFiniteEntryShapeLevel,
            markedTowerNumericReturnedNativeShape] using plain
        · simpa only [Bool.true_eq_false,and_false,ite_false,Nat.add_zero,markedTowerNumericProperColorPool,
            markedTowerFiniteEntryShapeFrame,markedTowerFiniteEntryLevelFrame,markedTowerFiniteEntryShapeLevel,
            markedTowerNumericReturnedNativeShape] using marked

/-- Every admissible arithmetic row family is realized on the actual physical
    labels, fixing header and fresh return and retaining every entry color. -/
theorem marked_tower_numeric_returned_ENTIRE_arithmetic_profile_realized :
    markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh
      (markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop)=
        markedTowerNumericReturnedArithmeticProfileHistogram loop (decide (marks header)) := by
  funext profile
  let shape := markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  let labels := markedSubtypeLabels names
    (fun q => markedTowerNumericReturnedArithmeticSlotProfile loop (decide (marks header)) q=profile)
    (fun q => (decide (q.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val q)=profile)
    (fun q => by rw [marked_tower_numeric_returned_ENTIRE_native_shape_slot_profile])
  exact (bijection_listing_length
    (tagFiberListing (markedTowerNumericReturnedProfileSlotListing loop)
      (markedTowerNumericReturnedArithmeticSlotProfile loop (decide (marks header))) profile)
    (tagFiberListing (subtypeListing vertices (fun a => shape.val.fst.val a=a))
      (fun q => (decide (q.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val q)) profile)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

noncomputable def markedTowerNumericReturnedRealizedProfile :
    MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh :=
  ⟨markedTowerNumericReturnedArithmeticProfileHistogram loop (decide (marks header)),
    markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop,
    marked_tower_numeric_returned_ENTIRE_arithmetic_profile_realized vertices header fresh marks different unmarked loop⟩

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_nonroot_cell_size
    (q : MarkedTowerNumericReturnedProfileSlot loop) (proper : q≠none) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    let slot := (markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward q
    let cell := subtypeListing vertices (fun a => frame.owner a=slot)
    cell.elements.length=markedTowerNumericReturnedProfileCount loop false q+
      markedTowerNumericReturnedProfileCount loop true q+(if q=some none then 1 else 0) ∧
    selectionSize cell.elements (fun a => marks a.val)=markedTowerNumericReturnedProfileCount loop true q := by
  dsimp only
  let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices shape
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  let cell := subtypeListing vertices (fun a => frame.owner a=names.forward q)
  change cell.elements.length=markedTowerNumericReturnedProfileCount loop false q+
    markedTowerNumericReturnedProfileCount loop true q+(if q=some none then 1 else 0) ∧
    selectionSize cell.elements (fun a => marks a.val)=markedTowerNumericReturnedProfileCount loop true q
  have headerPin : frame.entry frame.root=header :=
    (marked_tower_numeric_returned_ENTIRE_physical_reserved_entries vertices header fresh marks different unmarked loop).1
  have nonroot : names.forward q≠frame.root := fun same => proper (label_iso_injective names same)
  have counts (color : Bool) : selectionSize cell.elements (fun a => decide (marks a.val)=color)=
      markedTowerNumericReturnedProfileCount loop color q+(if q=some none ∧ color=false then 1 else 0) := by
    have same := marked_tower_numeric_returned_ENTIRE_entry_shape_proper_color_populations vertices header fresh marks different unmarked loop color q
    have tagged : (tagFiberListing (markedTowerPhysicalLabelPool vertices frame marks color)
        (fun a => frame.owner a.val) (names.forward q)).elements.length=
        markedTowerNumericReturnedProfileCount loop color q+(if q=some none ∧ color=false then 1 else 0) := by
      unfold markedTowerPhysicalLabelPool
      rw [headerPin]
      exact same
    exact (marked_tower_physical_ENTIRE_nonroot_colored_cell_population vertices frame marks (names.forward q) nonroot color).symm.trans tagged
  have marked : selectionSize cell.elements (fun a => marks a.val)=markedTowerNumericReturnedProfileCount loop true q := by
    simpa only [decide_eq_true_eq,Bool.true_eq_false,and_false,ite_false,Nat.add_zero] using counts true
  have plain : selectionSize cell.elements (fun a => ¬marks a.val)=
      markedTowerNumericReturnedProfileCount loop false q+(if q=some none then 1 else 0) := by
    simpa only [decide_eq_false_iff_not,eq_self_iff_true,and_true] using counts false
  have split := subset_and_complement_size cell (fun a => marks a.val)
  rw [selection_size_listing,selection_size_listing,marked,plain] at split
  exact ⟨by omega,marked⟩

public theorem profile_listing_two_iff {A : Type u} (listing : FiniteListing A) :
    (∃ a b : A,a≠b) ↔ 2≤listing.elements.length := by
  constructor
  · rintro ⟨a,b,different⟩
    have unique : ([a,b] : List A).Nodup := by simp [different]
    have bound := unique.length_le_of_subset (fun z _ => listing.complete z)
    simpa only [List.length_cons,List.length_nil] using bound
  · intro bound
    cases items : listing.elements with
    | nil => simp only [items,List.length_nil] at bound; omega
    | cons a tail =>
      cases tail with
      | nil => simp only [items,List.length_cons,List.length_nil] at bound; omega
      | cons b tail =>
        have unique := listing.nodup
        rw [items] at unique
        exact ⟨a,b,fun same => (List.nodup_cons.mp unique).1 (List.mem_cons.mpr (Or.inl same))⟩

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_fat_slots
    (q : MarkedTowerNumericReturnedProfileSlot loop) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    let slot := (markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward q
    MarkedTowerPhysicalCellFat frame slot ↔ ∃ i : Fin loop.children.length,q=some (some (.inr (.inr i))) := by
  dsimp only
  let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices shape
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have fatSize (q : MarkedTowerNumericReturnedProfileSlot loop) :
      MarkedTowerPhysicalCellFat frame (names.forward q) ↔
        2≤(subtypeListing vertices (fun a => frame.owner a=names.forward q)).elements.length := by
    have members : MarkedTowerPhysicalCellFat frame (names.forward q) ↔
        ∃ a b : {a : C // frame.owner a=names.forward q},a≠b := by
      constructor
      · rintro ⟨a,b,first,second,different⟩
        exact ⟨⟨a,first⟩,⟨b,second⟩,fun same => different (congrArg Subtype.val same)⟩
      · rintro ⟨a,b,different⟩
        exact ⟨a.val,b.val,a.property,b.property,fun same => different (Subtype.ext same)⟩
    exact members.trans (profile_listing_two_iff _)
  cases q with
  | none =>
    have absent : ¬MarkedTowerPhysicalCellFat frame (names.forward none) := by
      rintro ⟨a,b,first,second,different⟩
      exact different ((frame.singletonRoot a first).trans (frame.singletonRoot b second).symm)
    exact ⟨fun h => (absent h).elim,fun ⟨i,same⟩ => by cases same⟩
  | some q =>
    have proper : (some q : MarkedTowerNumericReturnedProfileSlot loop)≠none := by simp
    rw [fatSize,(marked_tower_numeric_returned_ENTIRE_entry_shape_nonroot_cell_size vertices header fresh marks different unmarked loop (some q) proper).1]
    cases q with
    | none => simp [markedTowerNumericReturnedProfileCount]
    | some q =>
      cases q with
      | inl i => simp [markedTowerNumericReturnedProfileCount]
      | inr q =>
        cases q with
        | inl i => simp [markedTowerNumericReturnedProfileCount]
        | inr i =>
          have guard := loop.guards (markedTowerNumericReturnedProfileRow loop i) (List.getElem_mem i.isLt)
          have bounded : (markedTowerNumericReturnedProfileRow loop i).2.1≤(markedTowerNumericReturnedProfileRow loop i).1 := by omega
          simp only [markedTowerNumericReturnedProfileCount,Bool.false_eq_true,ite_false,ite_true,
            Option.some.injEq,Sum.inr.injEq,exists_eq',reduceCtorEq,ite_false,Nat.add_zero,Nat.sub_add_cancel bounded]
          exact ⟨fun _ => True.intro,fun _ => guard.1⟩

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_child_slots
    (q : MarkedTowerNumericReturnedProfileSlot loop) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    let slot := (markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward q
    markedTowerPhysicalChildSlots frame slot ↔ ∃ i : Fin loop.children.length,q=some (some (.inr (.inr i))) := by
  dsimp only
  have fat := marked_tower_numeric_returned_ENTIRE_entry_shape_fat_slots vertices header fresh marks different unmarked loop q
  constructor
  · exact fun child => fat.mp child.2
  · rintro ⟨i,same⟩
    refine ⟨?_,fat.mpr ⟨i,same⟩⟩
    intro root
    have original := label_iso_injective
      (markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop) root
    rw [same] at original
    cases original

noncomputable def markedTowerNumericReturnedChildSlotLabels :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    LabelIso (Fin loop.children.length) {q : frame.quotient // markedTowerPhysicalChildSlots frame q} := by
  let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices shape
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  let raw := fun i : Fin loop.children.length => (some (some (.inr (.inr i))) : MarkedTowerNumericReturnedProfileSlot loop)
  have included (i : Fin loop.children.length) : markedTowerPhysicalChildSlots frame (names.forward (raw i)) :=
    (marked_tower_numeric_returned_ENTIRE_entry_shape_child_slots vertices header fresh marks different unmarked loop (raw i)).mpr ⟨i,rfl⟩
  have entire (q : {q : frame.quotient // markedTowerPhysicalChildSlots frame q}) : ∃ i : Fin loop.children.length,q.val=names.forward (raw i) := by
    have actual : markedTowerPhysicalChildSlots frame (names.forward (names.backward q.val)) := by
      exact (congrArg (markedTowerPhysicalChildSlots frame) (names.right_inverse q.val)).symm ▸ q.property
    obtain ⟨i,same⟩ := (marked_tower_numeric_returned_ENTIRE_entry_shape_child_slots vertices header fresh marks different unmarked loop _).mp actual
    exact ⟨i,(names.right_inverse q.val).symm.trans (congrArg names.forward same)⟩
  refine ⟨fun i => ⟨names.forward (raw i),included i⟩,fun q => Classical.choose (entire q),?_,?_⟩
  · intro i
    have same := label_iso_injective names (Classical.choose_spec (entire ⟨names.forward (raw i),included i⟩))
    exact (Sum.inr.inj (Sum.inr.inj (Option.some.inj (Option.some.inj same)))).symm
  · intro q
    exact Subtype.ext (Classical.choose_spec (entire q)).symm

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length := by
  let labels := markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop
  have count := bijection_listing_length (finListing loop.children.length)
    (subtypeListing (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)).vertices
      (markedTowerPhysicalChildSlots (markedTowerFiniteEntryShapeFrame vertices
        (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop))))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length,selection_size_listing] at count
  exact count.symm

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_child_row_coordinates
    (i : Fin loop.children.length) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    let slot := (markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop).forward i
    let cell := subtypeListing vertices (fun a => frame.owner a=slot.val)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry slot.val)))=
      markedTowerNumericReturnedProfileRow loop i := by
  dsimp only
  let raw : MarkedTowerNumericReturnedProfileSlot loop := some (some (.inr (.inr i)))
  have counts := marked_tower_numeric_returned_ENTIRE_entry_shape_nonroot_cell_size vertices header fresh marks different unmarked loop raw (by simp [raw])
  have color := (marked_tower_numeric_returned_ENTIRE_physical_entry_coordinates vertices header fresh marks different unmarked loop raw).2
  have guard := loop.guards (markedTowerNumericReturnedProfileRow loop i) (List.getElem_mem i.isLt)
  have bounded : (markedTowerNumericReturnedProfileRow loop i).2.1≤(markedTowerNumericReturnedProfileRow loop i).1 := by omega
  have size : (subtypeListing vertices (fun a =>
      (markedTowerFiniteEntryShapeFrame vertices (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)).owner a=
        (markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward raw)).elements.length=
        (markedTowerNumericReturnedProfileRow loop i).1 := by
    simpa only [raw,markedTowerNumericReturnedProfileCount,Bool.false_eq_true,ite_false,ite_true,
      Option.some.injEq,reduceCtorEq,ite_false,Nat.add_zero,Nat.sub_add_cancel bounded] using counts.1
  apply Prod.ext
  · exact size
  · apply Prod.ext
    · exact counts.2
    · exact color

noncomputable def markedTowerNumericReturnedChildIndexing :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    MarkedTowerFiniteNativeChildIndexing frame :=
  (finLabelIso (marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity vertices header fresh marks different unmarked loop)).trans
    (markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop)

def markedTowerNumericReturnedArithmeticOwnCount {plain count : Nat}
    (arithmetic : MarkedTowerNumericReturnedProfileLoop plain count) (color : Bool) :
    MarkedTowerNumericReturnedProfileSlot arithmetic → Nat
  | none => 0
  | some none => if color then 0 else 1
  | some (some (.inl _)) => if color then 0 else 1
  | some (some (.inr (.inl _))) => if color then 1 else 0
  | some (some (.inr (.inr _))) => 0

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_own_slot_populations
    (color : Bool) (q : MarkedTowerNumericReturnedProfileSlot loop) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    let slot := (markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop).forward q
    (if MarkedTowerPhysicalCellFat frame slot then 0 else
      markedTowerPhysicalProperCellColorCount vertices frame marks color slot)=
        markedTowerNumericReturnedArithmeticOwnCount loop color q := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have headerPin : frame.entry frame.root=header :=
    (marked_tower_numeric_returned_ENTIRE_physical_reserved_entries vertices header fresh marks different unmarked loop).1
  have counts : markedTowerPhysicalProperCellColorCount vertices frame marks color (names.forward q)=
      markedTowerNumericReturnedProfileCount loop color q+(if q=some none ∧ color=false then 1 else 0) := by
    unfold markedTowerPhysicalProperCellColorCount markedTowerPhysicalLabelPool
    rw [headerPin]
    exact marked_tower_numeric_returned_ENTIRE_entry_shape_proper_color_populations vertices header fresh marks different unmarked loop color q
  have fat := marked_tower_numeric_returned_ENTIRE_entry_shape_fat_slots vertices header fresh marks different unmarked loop q
  change (if MarkedTowerPhysicalCellFat frame (names.forward q) then 0 else
    markedTowerPhysicalProperCellColorCount vertices frame marks color (names.forward q))=_
  rw [counts]
  cases q with
  | none =>
    have absent : ¬MarkedTowerPhysicalCellFat frame (names.forward none) := by
      intro member
      obtain ⟨i,same⟩ := fat.mp member
      cases same
    simp [absent,markedTowerNumericReturnedProfileCount,markedTowerNumericReturnedArithmeticOwnCount]
  | some q =>
    cases q with
    | none =>
      have absent : ¬MarkedTowerPhysicalCellFat frame (names.forward (some none)) := by
        intro member
        obtain ⟨i,same⟩ := fat.mp member
        cases Option.some.inj same
      cases color <;> simp [absent,markedTowerNumericReturnedProfileCount,markedTowerNumericReturnedArithmeticOwnCount]
    | some q =>
      cases q with
      | inl i =>
        have absent : ¬MarkedTowerPhysicalCellFat frame (names.forward (some (some (.inl i)))) := by
          intro member
          obtain ⟨j,same⟩ := fat.mp member
          cases Option.some.inj (Option.some.inj same)
        simp [absent,markedTowerNumericReturnedProfileCount,markedTowerNumericReturnedArithmeticOwnCount]
      | inr q =>
        cases q with
        | inl i =>
          have absent : ¬MarkedTowerPhysicalCellFat frame (names.forward (some (some (.inr (.inl i))))) := by
            intro member
            obtain ⟨j,same⟩ := fat.mp member
            cases Sum.inr.inj (Option.some.inj (Option.some.inj same))
          simp [absent,markedTowerNumericReturnedProfileCount,markedTowerNumericReturnedArithmeticOwnCount]
        | inr i =>
          have present : MarkedTowerPhysicalCellFat frame (names.forward (some (some (.inr (.inr i))))) := fat.mpr ⟨i,rfl⟩
          simp [present,markedTowerNumericReturnedArithmeticOwnCount]

theorem marked_tower_numeric_returned_ENTIRE_entry_shape_own_color_populations
    (color : Bool) :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    markedTowerPhysicalOwnColorCount vertices frame marks color=if color then loop.sigma else loop.sing+1 := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let names := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have carried := weighted_sum_relabel (markedTowerNumericReturnedProfileSlotListing loop) frame.vertices names
    (markedTowerNumericReturnedArithmeticOwnCount loop color)
    (fun q => if MarkedTowerPhysicalCellFat frame q then 0 else markedTowerPhysicalProperCellColorCount vertices frame marks color q)
    (fun q => (marked_tower_numeric_returned_ENTIRE_entry_shape_own_slot_populations vertices header fresh marks different unmarked loop color q).symm)
  change markedTowerPhysicalOwnColorCount vertices frame marks color=if color then loop.sigma else loop.sing+1
  unfold markedTowerPhysicalOwnColorCount
  rw [←carried]
  unfold markedTowerNumericReturnedProfileSlotListing
  simp only [profile_option_listing_elements,sumListing,List.map_cons,List.map_append,List.map_map,
    List.sum_cons,List.sum_append,markedTowerNumericReturnedArithmeticOwnCount,Nat.zero_add,Function.comp_def]
  cases color <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,sum_map_constant,fin_listing_length,
      Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] <;> omega

end PhysicalLoopRealization

section OriginalOrderedLoopRealization
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_numeric_returned_ENTIRE_original_ordered_child_rows :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
    markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing=loop.children := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  have count : selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length :=
    marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity vertices header fresh marks different unmarked loop
  change markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing=loop.children
  apply List.ext_getElem
  · simp only [markedTowerPhysicalOrderedNumericChildRows,List.length_map,fin_listing_length]
    exact count
  · intro k first second
    have bounded : k<selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
      simpa only [markedTowerPhysicalOrderedNumericChildRows,List.length_map,fin_listing_length] using first
    let i : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := ⟨k,bounded⟩
    let j := (finLabelIso count).forward i
    have coordinates := marked_tower_numeric_returned_ENTIRE_entry_shape_child_row_coordinates vertices header fresh marks different unmarked loop j
    dsimp only at coordinates
    have atIndex : (finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements[k]'(by
        rw [fin_listing_length]; exact bounded)=i := by
      apply Fin.ext
      simp only [finListing,List.getElem_finRange,Fin.val_cast]
      rfl
    let read : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) → MarkedTowerNumericChildRow := fun index =>
      let slot := (indexing.forward index).val
      let cell := subtypeListing vertices (fun a => frame.owner a=slot)
      (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry slot)))
    change ((finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map read)[k]=loop.children[k]
    have mapped : ((finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map read)[k]'(by
        rw [List.length_map,fin_listing_length]; exact bounded)=
      read ((finListing (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements[k]'(by
        rw [fin_listing_length]; exact bounded)) := by
      simp only [List.getElem_map]
    exact mapped.trans ((congrArg read atIndex).trans coordinates)

/-- The independently realized arithmetic profile has exactly the production
    integer-row allocation weight on its actual ordered physical child cells. -/
theorem marked_tower_numeric_returned_ENTIRE_original_integer_row_label_factor :
    let shape := markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop
    let frame := markedTowerFiniteEntryShapeFrame vertices shape
    markedTowerPhysicalColorMultinomialFactor vertices frame marks=
      markedTowerNumericOrderedChildBinomialFactor
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (loop.sing+1) loop.sigma loop.children := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  have factor := marked_tower_physical_ENTIRE_original_child_numeric_binomial_loop_factor vertices frame marks indexing
  have plain : selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)=loop.sing+1 := by
    apply (marked_tower_physical_ENTIRE_own_plain_color_literal_sing vertices frame marks).symm.trans
    exact marked_tower_numeric_returned_ENTIRE_entry_shape_own_color_populations vertices header fresh marks different unmarked loop false
  have marked : selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)=loop.sigma := by
    apply (marked_tower_physical_ENTIRE_own_mark_color_literal_sigma vertices frame marks).symm.trans
    exact marked_tower_numeric_returned_ENTIRE_entry_shape_own_color_populations vertices header fresh marks different unmarked loop true
  have headerPin : frame.entry frame.root=header :=
    (marked_tower_numeric_returned_ENTIRE_physical_reserved_entries vertices header fresh marks different unmarked loop).1
  have pools (color : Bool) : (markedTowerPhysicalLabelPool vertices frame marks color).elements.length=
      (markedTowerNumericProperColorPool vertices header marks color).elements.length := by
    unfold markedTowerPhysicalLabelPool
    rw [headerPin]
    rfl
  have rows : markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing=loop.children :=
    marked_tower_numeric_returned_ENTIRE_original_ordered_child_rows vertices header fresh marks different unmarked loop
  rw [pools false,pools true,plain,marked,rows] at factor
  exact factor

end OriginalOrderedLoopRealization

section ChosenArithmeticProfileCensus
variable {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
variable (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
variable (chosen : MarkedTowerFiniteNativeShape vertices header marks (some fresh))
variable (realized : markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh chosen=profile.val)

include realized in
theorem marked_tower_original_ENTIRE_chosen_profile_frame_histogram :
    markedTowerPhysicalFreshProfileHistogram vertices (markedTowerFiniteEntryShapeFrame vertices chosen.val) marks fresh=profile.val := by
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh chosen.property.2
  have tags : markedTowerPhysicalFreshSlotProfile vertices frame marks fresh=
      (fun q : MarkedTowerFiniteEntrySlot chosen.val.fst =>
        (decide (q.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices header marks chosen.val q)) := by
    funext q
    apply Prod.ext
    · have same : q=frame.owner fresh ↔ q.val=fresh :=
        ⟨fun same => (congrArg Subtype.val same).trans pins.2.2.1,
          fun same => Subtype.ext (same.trans pins.2.2.1.symm)⟩
      exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (propext same)
    · change markedTowerPhysicalSlotProfile vertices frame marks q=
        markedTowerFiniteEntryShapeSlotProfile vertices header marks chosen.val q
      unfold markedTowerPhysicalSlotProfile markedTowerFiniteEntryShapeSlotProfile
      rw [chosen.property.1]
      rfl
  unfold markedTowerPhysicalFreshProfileHistogram
  rw [tags]
  exact realized


noncomputable def markedTowerOriginalChosenProfileNamingListing
    (shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile) :=
  markedTowerPhysicalFreshProfileShapeNamesListing vertices
    (markedTowerFiniteEntryShapeFrame vertices chosen.val) marks fresh shape.val.val

include realized in
theorem marked_tower_original_ENTIRE_chosen_profile_naming_fiber
    (shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile) :
    (markedTowerOriginalChosenProfileNamingListing vertices header marks fresh profile chosen shape).elements.length=
      markedTowerPhysicalFreshProfileNamingFactor vertices (markedTowerFiniteEntryShapeFrame vertices chosen.val) marks fresh := by
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  have reference := marked_tower_original_ENTIRE_chosen_profile_frame_histogram vertices header marks fresh profile chosen realized
  have tags : markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val=
      (fun q => (decide (q.val=fresh),markedTowerFiniteEntryShapeSlotProfile vertices header marks shape.val.val q)) := by
    funext q
    unfold markedTowerFiniteEntryShapeFreshSlotProfile
    rw [chosen.property.1]
  have namesExist : Nonempty (ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
      (markedTowerFiniteEntryShapeFreshSlotProfile vertices frame marks fresh shape.val.val)) := by
    apply (colored_labels_exist_iff_sizes frame.vertices
      (subtypeListing vertices (fun a => shape.val.val.fst.val a=a)) _ _).mpr
    intro tag
    rw [tags]
    exact (congrFun reference tag).trans (congrFun shape.property tag).symm
  exact marked_tower_physical_fresh_ENTIRE_profile_naming_fiber_count vertices frame marks fresh
    ⟨⟨shape.val.val,shape.val.property.1.trans chosen.property.1.symm⟩,namesExist⟩


noncomputable def markedTowerOriginalChosenProfileNamedPhysicalListing
    (depth : Nat) (hist : Fin (depth+1) → Nat) :=
  sigmaListing (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile) (fun shape =>
    productListing (markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist)
      (markedTowerOriginalChosenProfileNamingListing vertices header marks fresh profile chosen shape))

include realized in
theorem marked_tower_original_ENTIRE_chosen_profile_named_stock_scaled_count
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    finiteCardinality ⟨markedTowerOriginalChosenProfileNamedPhysicalListing vertices header marks fresh profile chosen depth hist⟩=
      (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length *
        markedTowerPhysicalFreshProfileNamingFactor vertices (markedTowerFiniteEntryShapeFrame vertices chosen.val) marks fresh := by
  let labels := markedTowerOriginalFullSignatureProfilePhysicalLabels vertices header marks fresh depth hist profile
  have original := cardinality_bijection
    ⟨markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile⟩
    ⟨markedTowerFiniteFullSignatureNumericProfilePhysicalListing vertices header marks fresh depth hist profile⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile),
    cardinality_sigma (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile)
      (fun shape => ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist⟩)] at original
  rw [original,←sum_map_mul_right_nat]
  rw [cardinality_sigma (markedTowerFiniteFullSignatureNumericProfileShapeListing vertices header marks fresh profile)
    (fun shape => ⟨productListing (markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
      (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist)
      (markedTowerOriginalChosenProfileNamingListing vertices header marks fresh profile chosen shape)⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape _
  rw [cardinality_product ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices
    (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist⟩
    ⟨markedTowerOriginalChosenProfileNamingListing vertices header marks fresh profile chosen shape⟩,
    cardinality_from_listing _ (markedTowerOriginalChosenProfileNamingListing vertices header marks fresh profile chosen shape),
    marked_tower_original_ENTIRE_chosen_profile_naming_fiber vertices header marks fresh profile chosen realized]


noncomputable def markedTowerOriginalChosenProfileNamedAllocationLabels
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    LabelIso
      (Sigma fun shape : MarkedTowerFiniteFullSignatureNumericProfileShapes vertices header marks fresh profile =>
        MarkedTowerFinitePhysicalParentHistogram (2*vertices.elements.length) vertices
          (markedTowerFiniteEntryShapeFrame vertices shape.val.val) header marks fresh (depth+1) hist ×
          ColoredLabelIso (markedTowerPhysicalFreshSlotProfile vertices (markedTowerFiniteEntryShapeFrame vertices chosen.val) marks fresh)
            (markedTowerFiniteEntryShapeFreshSlotProfile vertices (markedTowerFiniteEntryShapeFrame vertices chosen.val) marks fresh shape.val.val))
      (MarkedTowerFreshAllocatedParentHistogram (2*vertices.elements.length) vertices
        (markedTowerFiniteEntryShapeFrame vertices chosen.val) marks fresh (depth+1) hist) :=
  markedTowerFreshNumericNamedHistogramHeaderAllocationLabels (2*vertices.elements.length) vertices
    (markedTowerFiniteEntryShapeFrame vertices chosen.val) marks fresh (depth+1) hist header profile.val
    chosen.property.1
    (marked_tower_original_ENTIRE_chosen_profile_frame_histogram vertices header marks fresh profile chosen realized)
    chosen.property.2


include realized in
theorem marked_tower_original_ENTIRE_chosen_profile_independent_allocation_scaled_count
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length *
      markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh=
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
      finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices frame
        header marks fresh (depth+1) hist⟩ := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  let labels := markedTowerOriginalChosenProfileNamedAllocationLabels vertices header marks fresh profile chosen realized depth hist
  have stock := cardinality_bijection
    ⟨markedTowerOriginalChosenProfileNamedPhysicalListing vertices header marks fresh profile chosen depth hist⟩
    ⟨markedTowerFreshAllocatedParentHistogramListing (2*vertices.elements.length) vertices frame marks fresh (depth+1) hist⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh chosen.property.2
  have counted := marked_tower_fresh_ENTIRE_allocated_histogram_multinomial_product (2*vertices.elements.length) vertices
    frame marks fresh (depth+1) hist pins.1 pins.2.1 pins.2.2.1
  have parentCounts := congrArg (fun h : C =>
    finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing (2*vertices.elements.length) vertices frame
      h marks fresh (depth+1) hist⟩) chosen.property.1
  rw [parentCounts] at counted
  exact (marked_tower_original_ENTIRE_chosen_profile_named_stock_scaled_count vertices header marks fresh profile chosen realized depth hist).symm.trans
    (stock.trans counted)


include realized in
/-- The whole original graph class may be counted on ANY independently realized
    physical representative. Both profile naming and native-child naming remain exact. -/
theorem marked_tower_original_ENTIRE_chosen_profile_both_naming_count
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      ((markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
        markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist) /
      (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  have scaled := marked_tower_original_ENTIRE_chosen_profile_independent_allocation_scaled_count vertices header marks fresh profile chosen realized depth hist
  have coefficient := (marked_tower_original_ENTIRE_ALL_keys_parent_histogram_coefficient vertices frame header marks fresh
    (depth+1) hist chosen.property.1 chosen.property.2).symm.trans
      (marked_tower_finite_ENTIRE_parent_histogram_ALL_key_indexing_before_J_division (2*vertices.elements.length)
        vertices frame header marks fresh (depth+1) hist)
  have numerator :
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
        markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist=
      (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length *
        (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
    rw [coefficient,←Nat.mul_assoc,←scaled,Nat.mul_assoc]
  rw [numerator,Nat.mul_div_cancel _ (Nat.mul_pos
    (marked_tower_physical_fresh_ENTIRE_profile_naming_factor_positive vertices frame marks fresh) (factorial_positive _))]


end ChosenArithmeticProfileCensus

/-- Transfer a full original profile census through its genuine SOURCE maps,
    retaining both complete inverse identities. -/
theorem marked_tower_original_ENTIRE_profile_SOURCE_census_transport
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (depth : Nat) (hist : Fin (depth+1) → Nat)
    (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
    (census : Nat)
    (counted : (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=census) :
    let labels := markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=census ∧
    (markedTowerOriginalFullSignatureProfileSourceListing vertices header marks fresh depth hist profile).elements.length=census := by
  let labels := markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile
  have stock :
      (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      (markedTowerOriginalFullSignatureProfileSourceListing vertices header marks fresh depth hist profile).elements.length := bijection_listing_length
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile)
    (markedTowerOriginalFullSignatureProfileSourceListing vertices header marks fresh depth hist profile)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,counted,stock.symm.trans counted⟩


section ArithmeticOriginalSignatureCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_numeric_returned_ENTIRE_actual_child_entry_choice
    (i : Fin loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let slot := (markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop).forward i
    let row := markedTowerNumericReturnedProfileRow loop i
    markedTowerPhysicalEntryColorChoiceCount vertices frame marks slot.val=
      if row.2.2 then row.2.1 else row.1-row.2.1 := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let slot := (markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop).forward i
  let cell := subtypeListing vertices (fun a => frame.owner a=slot.val)
  let row := markedTowerNumericReturnedProfileRow loop i
  have coordinates := marked_tower_numeric_returned_ENTIRE_entry_shape_child_row_coordinates vertices header fresh marks different unmarked loop i
  change (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry slot.val)))=row at coordinates
  have size := congrArg (fun r : MarkedTowerNumericChildRow => r.1) coordinates
  have marked := congrArg (fun r : MarkedTowerNumericChildRow => r.2.1) coordinates
  have color := congrArg (fun r : MarkedTowerNumericChildRow => r.2.2) coordinates
  dsimp only [Prod.fst,Prod.snd] at size marked color
  unfold markedTowerPhysicalEntryColorChoiceCount
  change selectionSize cell.elements (fun a => decide (marks a.val)=decide (marks (frame.entry slot.val)))=
    if row.2.2 then row.2.1 else row.1-row.2.1
  rw [color]
  have counted := marked_tower_original_ENTIRE_entry_color_population cell (fun a => marks a.val) row.2.2
  rw [cardinality_from_listing _ (subtypeListing cell (fun a => decide (marks a.val)=row.2.2)),selection_size_listing,
    size,marked] at counted
  exact counted


theorem marked_tower_numeric_returned_ENTIRE_actual_fat_entry_choice_product :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let forgotten : LabelIso {q : frame.quotient // markedTowerPhysicalChildSlots frame q}
      {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} := {
    forward := fun q => ⟨q.val,q.property.2⟩
    backward := fun q => ⟨q.val,marked_tower_physical_ENTIRE_fat_cell_nonroot frame q.val q.property,q.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let names := (markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop).trans forgotten
  have carried := weighted_product_relabel (finListing loop.children.length)
    (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) names
    (fun i => if (markedTowerNumericReturnedProfileRow loop i).2.2 then
      (markedTowerNumericReturnedProfileRow loop i).2.1 else
      (markedTowerNumericReturnedProfileRow loop i).1-(markedTowerNumericReturnedProfileRow loop i).2.1)
    (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)
    (fun i => (marked_tower_numeric_returned_ENTIRE_actual_child_entry_choice vertices header fresh marks different unmarked loop i).symm)
  rw [←carried]
  unfold markedTowerNumericReturnedProfileRow
  rw [ordinal_row_map loop.children (fun row : MarkedTowerNumericChildRow => if row.2.2 then row.2.1 else row.1-row.2.1)]


/-- Arithmetic profile census on its independent physical realization; there
    is no chosen numeric-profile reference frame or physical multinomial oracle. -/
noncomputable def markedTowerNumericReturnedOriginalSignatureCensus
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  (((markedTowerNumericOrderedChildBinomialFactor
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
      (loop.sing+1) loop.sigma loop.children *
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod) /
      (markedTowerNumericProperColorPool vertices header marks false).elements.length) *
      markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist) /
    (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh * Factorial loop.children.length)

/-- ENTIRE original returned graphs with the arithmetic profile and the full
    minimum-exit histogram have the literal integer-row allocation weight. -/
theorem marked_tower_numeric_returned_ENTIRE_original_full_signature_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist
      (markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop)).elements.length=
        markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist := by
  let profile := markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop
  let chosen := markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  have realized : markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh chosen=profile.val :=
    marked_tower_numeric_returned_ENTIRE_arithmetic_profile_realized vertices header fresh marks different unmarked loop
  have counted := marked_tower_original_ENTIRE_chosen_profile_both_naming_count vertices header marks fresh profile chosen realized depth hist
  dsimp only at counted
  have headerPin : frame.entry frame.root=header := chosen.property.1
  have pool : (markedTowerPhysicalLabelPool vertices frame marks false).elements.length=
      (markedTowerNumericProperColorPool vertices header marks false).elements.length := by
    unfold markedTowerPhysicalLabelPool
    rw [headerPin]
    rfl
  have weight : markedTowerPhysicalColorMultinomialFactor vertices frame marks=
      markedTowerNumericOrderedChildBinomialFactor
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (loop.sing+1) loop.sigma loop.children :=
    marked_tower_numeric_returned_ENTIRE_original_integer_row_label_factor vertices header fresh marks different unmarked loop
  have entries : ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod :=
    marked_tower_numeric_returned_ENTIRE_actual_fat_entry_choice_product vertices header fresh marks different unmarked loop
  have allocation : markedTowerPhysicalSlotAllocationFactor vertices frame marks=
      markedTowerNumericOrderedChildBinomialFactor
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (loop.sing+1) loop.sigma loop.children *
        (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod :=
    (marked_tower_physical_ENTIRE_allocation_color_multinomial_fat_entries vertices frame marks).trans
      ((congrArg (fun n : Nat => n*((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
        (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod) weight).trans
        (congrArg (fun n : Nat => markedTowerNumericOrderedChildBinomialFactor
          (markedTowerNumericProperColorPool vertices header marks false).elements.length
          (markedTowerNumericProperColorPool vertices header marks true).elements.length
          (loop.sing+1) loop.sigma loop.children*n) entries))
  have arity : selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length :=
    marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity vertices header fresh marks different unmarked loop
  have parameters :
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks,
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length,
        selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))=
      (markedTowerNumericOrderedChildBinomialFactor
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (loop.sing+1) loop.sigma loop.children *
          (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod,
        (markedTowerNumericProperColorPool vertices header marks false).elements.length,loop.children.length) :=
    Prod.ext allocation (Prod.ext pool arity)
  have arithmetic := congrArg (fun parameters : Nat × Nat × Nat =>
    (parameters.1/parameters.2.1 * markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist) /
      (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh * Factorial parameters.2.2)) parameters
  exact counted.trans arithmetic


/-- BOTH genuine original-graph/SOURCE maps and their full-signature census for
    every independently supplied arithmetic profile. The raw graph domain and
    actual source columns are retained; no grammar premise is added. -/
theorem marked_tower_numeric_returned_ENTIRE_original_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let profile := markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop
    let labels := markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist ∧
    (markedTowerOriginalFullSignatureProfileSourceListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist :=
  marked_tower_original_ENTIRE_profile_SOURCE_census_transport vertices header marks fresh depth hist
    (markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop)
    (markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist)
    (marked_tower_numeric_returned_ENTIRE_original_full_signature_census vertices header fresh marks different unmarked loop depth hist)


end ArithmeticOriginalSignatureCensus
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Literal root/return/filler/mark/child strata of any disjoint returned level. -/
noncomputable def markedTowerReturnedSlotStrataLabels {V : Type} (root returned : V)
    (marks children : V → Prop)
    (colors : LevelSlotColorSpec root marks children (some returned)) :
    LabelIso (Option (Option (Sum
      {q : V // LevelOrdinaryFiller root marks children (some returned) q}
      (Sum {q : V // marks q} {q : V // children q})))) V := by
  let forward : Option (Option (Sum
      {q : V // LevelOrdinaryFiller root marks children (some returned) q}
      (Sum {q : V // marks q} {q : V // children q}))) → V
    | none => root
    | some none => returned
    | some (some (.inl q)) => q.val
    | some (some (.inr (.inl q))) => q.val
    | some (some (.inr (.inr q))) => q.val
  let backward (q : V) : Option (Option (Sum
      {q : V // LevelOrdinaryFiller root marks children (some returned) q}
      (Sum {q : V // marks q} {q : V // children q}))) :=
    if atRoot : q=root then none
    else if atReturn : q=returned then some none
    else if marked : marks q then some (some (.inr (.inl ⟨q,marked⟩)))
    else if child : children q then some (some (.inr (.inr ⟨q,child⟩)))
    else some (some (.inl ⟨q,atRoot,marked,child,fun same => atReturn (Option.some.inj same).symm⟩))
  refine ⟨forward,backward,?_,?_⟩
  · intro q
    cases q with
    | none => simp only [forward,backward,dite_eq_left]
    | some q =>
      cases q with
      | none =>
        have pins := colors.properReturn returned rfl
        simp only [forward,backward,dite_eq_right pins.1,dite_eq_left]
      | some q =>
        cases q with
        | inl q =>
          have notReturn : q.val≠returned := fun same => q.property.2.2.2 (congrArg some same.symm)
          simp only [forward,backward,dite_eq_right q.property.1,dite_eq_right notReturn,
            dite_eq_right q.property.2.1,dite_eq_right q.property.2.2.1]
        | inr q =>
          cases q with
          | inl q =>
            have notReturn : q.val≠returned := fun same =>
              (colors.properReturn returned rfl).2.1 (same ▸ q.property)
            simp only [forward,backward,dite_eq_right (colors.markNonroot q.val q.property),
              dite_eq_right notReturn,dite_eq_left q.property]
          | inr q =>
            have notReturn : q.val≠returned := fun same =>
              (colors.properReturn returned rfl).2.2 (same ▸ q.property)
            have unmarked : ¬marks q.val := fun marked => colors.disjoint q.val marked q.property
            simp only [forward,backward,dite_eq_right (colors.childNonroot q.val q.property),
              dite_eq_right notReturn,dite_eq_right unmarked,dite_eq_left q.property]
  · intro q
    dsimp only [backward]
    split <;> rename_i first
    · exact first.symm
    · split <;> rename_i second
      · exact second.symm
      · split <;> rename_i third
        · rfl
        · split <;> rfl

section ExtractActualArithmeticLoop
variable {C : Type} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (marks : C → Prop) (fresh : C)
variable (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
  (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame)

theorem marked_tower_physical_ENTIRE_child_integer_profile_guards :
    ∀ row ∈ markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing,
      2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1 := by
  intro row included
  obtain ⟨i,_,same⟩ := List.mem_map.mp included
  subst row
  let q := (indexing.forward i).val
  let cell := subtypeListing vertices (fun a => frame.owner a=q)
  obtain ⟨a,b,ha,hb,different⟩ := (indexing.forward i).property.2
  have two : 2≤cell.elements.length := by
    have unique : ([⟨a,ha⟩,⟨b,hb⟩] : List (SelfcoreTowerCell frame.owner q)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,by simp⟩
      intro included
      exact different (congrArg Subtype.val (List.mem_singleton.mp included))
    have lower := unique.length_le_of_subset (fun z _ => cell.complete z)
    simpa only [List.length_cons,List.length_nil] using lower
  have entry := marked_tower_original_ENTIRE_pointed_numeric_entry_guard cell
    ⟨frame.entry q,frame.entryIn q⟩ (fun a => marks a.val)
  exact ⟨two,entry⟩

noncomputable def markedTowerPhysicalReturnedExtractedNumericLoop :
    MarkedTowerNumericReturnedProfileLoop
      (markedTowerPhysicalLabelPool vertices frame marks false).elements.length
      (markedTowerPhysicalLabelPool vertices frame marks true).elements.length := by
  let sing := selectionSize frame.vertices.elements
    (LevelOrdinaryFiller frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)))
  let sigma := selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)
  let rows := markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing
  have own := marked_tower_physical_native_ENTIRE_sing_return_budget frame marks
    (some (frame.owner fresh)) colors
  have plain := ((numeric_weak_compositions_mem _ _ _).mp
    (marked_tower_physical_ENTIRE_ordered_color_composition_membership vertices frame marks indexing false)).2
  have marked := ((numeric_weak_compositions_mem _ _ _).mp
    (marked_tower_physical_ENTIRE_ordered_color_composition_membership vertices frame marks indexing true)).2
  simp only [List.sum_cons,marked_tower_physical_ENTIRE_own_plain_color_literal_sing,
    marked_tower_physical_ENTIRE_own_mark_color_literal_sigma,
    marked_tower_physical_ENTIRE_ordered_numeric_child_color_rows,Bool.false_eq_true,ite_false,ite_true] at plain marked
  have ownPlain : selectionSize frame.vertices.elements (MarkedTowerPhysicalUnmarkedOwnSlots frame marks)=sing+1 := by
    simpa only [Option.isSome_some,bitValue,sing,Nat.add_comm] using own
  refine ⟨sing,sigma,rows,?_,marked,marked_tower_physical_ENTIRE_child_integer_profile_guards vertices frame marks indexing⟩
  exact (congrArg (fun n => n+(rows.map (fun row => row.1-row.2.1)).sum) ownPlain).symm.trans plain

noncomputable def markedTowerPhysicalReturnedExtractedFillerLabels :
    LabelIso (Fin (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing).sing)
      {q : frame.quotient // LevelOrdinaryFiller frame.root (markedTowerPhysicalSingletonSlots frame marks)
        (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)) q} :=
  (finLabelIso (subtypeListing_length frame.vertices _)).symm.trans
    (listingLabelIso (subtypeListing frame.vertices _)).symm

noncomputable def markedTowerPhysicalReturnedExtractedMarkLabels :
    LabelIso (Fin (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing).sigma)
      {q : frame.quotient // markedTowerPhysicalSingletonSlots frame marks q} :=
  (finLabelIso (subtypeListing_length frame.vertices _)).symm.trans
    (listingLabelIso (subtypeListing frame.vertices _)).symm

theorem marked_tower_physical_ENTIRE_extracted_child_row_length :
    (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing).children.length=
      selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame) := by
  change (markedTowerPhysicalOrderedNumericChildRows vertices frame marks indexing).length=_
  simp only [markedTowerPhysicalOrderedNumericChildRows,List.length_map,fin_listing_length]

noncomputable def markedTowerPhysicalReturnedExtractedChildLabels :
    LabelIso (Fin (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing).children.length)
      {q : frame.quotient // markedTowerPhysicalChildSlots frame q} :=
  (finLabelIso (marked_tower_physical_ENTIRE_extracted_child_row_length vertices frame marks fresh colors indexing)).trans indexing

noncomputable def markedTowerPhysicalReturnedExtractedSlotLabels :
    LabelIso (MarkedTowerNumericReturnedProfileSlot
      (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing)) frame.quotient :=
  by
  let typed := sumLabelIso (markedTowerPhysicalReturnedExtractedFillerLabels vertices frame marks fresh colors indexing)
    (sumLabelIso (markedTowerPhysicalReturnedExtractedMarkLabels vertices frame marks fresh colors indexing)
      (markedTowerPhysicalReturnedExtractedChildLabels vertices frame marks fresh colors indexing))
  exact (selfcoreIndependentOptionStockLabels (selfcoreIndependentOptionStockLabels typed)).trans
    (markedTowerReturnedSlotStrataLabels frame.root (frame.owner fresh)
      (markedTowerPhysicalSingletonSlots frame marks) (markedTowerPhysicalChildSlots frame) colors)

include colors in
theorem marked_tower_physical_ENTIRE_returned_root_profile :
    markedTowerPhysicalFreshSlotProfile vertices frame marks fresh frame.root=
      (false,(true,decide (marks (frame.entry frame.root)),0,0)) := by
  have proper := (colors.properReturn (frame.owner fresh) rfl).1
  unfold markedTowerPhysicalFreshSlotProfile markedTowerPhysicalSlotProfile markedTowerPhysicalOwnerEntryProfile
  change (decide (frame.root=frame.owner fresh),(decide (frame.root=frame.root),_,
    markedTowerPhysicalProperCellColorCount vertices frame marks false frame.root,
    markedTowerPhysicalProperCellColorCount vertices frame marks true frame.root))=_
  simp only [Ne.symm proper,decide_false,decide_true,
    marked_tower_physical_ENTIRE_root_proper_color_zero]

include colors in
theorem marked_tower_physical_ENTIRE_returned_fresh_profile :
    markedTowerPhysicalFreshSlotProfile vertices frame marks fresh (frame.owner fresh)=
      (true,(false,false,1,0)) := by
  have returned := colors.properReturn (frame.owner fresh) rfl
  have own : MarkedTowerPhysicalUnmarkedOwnSlots frame marks (frame.owner fresh) := returned
  have singleton := marked_tower_physical_native_ENTIRE_own_singleton_slots frame marks (frame.owner fresh) own
  have thin : ¬MarkedTowerPhysicalCellFat frame (frame.owner fresh) := fun fat => returned.2.2 ⟨returned.1,fat⟩
  unfold markedTowerPhysicalFreshSlotProfile markedTowerPhysicalSlotProfile markedTowerPhysicalOwnerEntryProfile
  change (decide (frame.owner fresh=frame.owner fresh),(decide (frame.owner fresh=frame.root),_,
    markedTowerPhysicalProperCellColorCount vertices frame marks false (frame.owner fresh),
    markedTowerPhysicalProperCellColorCount vertices frame marks true (frame.owner fresh)))=_
  simp only [returned.1,singleton.2,decide_false,decide_true,
    marked_tower_physical_ENTIRE_thin_proper_color_indicator vertices frame marks _ _ thin,
    ne_eq,not_false_eq_true,true_and,ite_true,Bool.false_eq_true,ite_false]

theorem marked_tower_physical_ENTIRE_returned_filler_profile (q : frame.quotient)
    (filler : LevelOrdinaryFiller frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh)) q) :
    markedTowerPhysicalFreshSlotProfile vertices frame marks fresh q=(false,(false,false,1,0)) := by
  have own : MarkedTowerPhysicalUnmarkedOwnSlots frame marks q := ⟨filler.1,filler.2.1,filler.2.2.1⟩
  have singleton := marked_tower_physical_native_ENTIRE_own_singleton_slots frame marks q own
  have thin : ¬MarkedTowerPhysicalCellFat frame q := fun fat => filler.2.2.1 ⟨filler.1,fat⟩
  have notReturn : q≠frame.owner fresh := fun same => filler.2.2.2 (congrArg some same.symm)
  unfold markedTowerPhysicalFreshSlotProfile markedTowerPhysicalSlotProfile markedTowerPhysicalOwnerEntryProfile
  change (decide (q=frame.owner fresh),(decide (q=frame.root),_,
    markedTowerPhysicalProperCellColorCount vertices frame marks false q,
    markedTowerPhysicalProperCellColorCount vertices frame marks true q))=_
  simp only [notReturn,filler.1,singleton.2,decide_false,
    marked_tower_physical_ENTIRE_thin_proper_color_indicator vertices frame marks _ _ thin,
    ne_eq,not_false_eq_true,true_and,ite_true,Bool.false_eq_true,ite_false]

include colors in
theorem marked_tower_physical_ENTIRE_returned_marked_slot_profile (q : frame.quotient)
    (single : markedTowerPhysicalSingletonSlots frame marks q) :
    markedTowerPhysicalFreshSlotProfile vertices frame marks fresh q=(false,(false,true,0,1)) := by
  obtain ⟨a,marked,member⟩ := single.2.1
  have point := marked_tower_physical_ENTIRE_thin_cell_entry_coordinate frame q single.2.2 ⟨a,member⟩
  have entryMark : marks (frame.entry q) := point ▸ marked
  have notReturn : q≠frame.owner fresh := fun same =>
    (colors.properReturn (frame.owner fresh) rfl).2.1 (same ▸ single)
  unfold markedTowerPhysicalFreshSlotProfile markedTowerPhysicalSlotProfile markedTowerPhysicalOwnerEntryProfile
  change (decide (q=frame.owner fresh),(decide (q=frame.root),_,
    markedTowerPhysicalProperCellColorCount vertices frame marks false q,
    markedTowerPhysicalProperCellColorCount vertices frame marks true q))=_
  simp only [notReturn,single.1,entryMark,decide_false,decide_true,
    marked_tower_physical_ENTIRE_thin_proper_color_indicator vertices frame marks _ _ single.2.2,
    ne_eq,not_false_eq_true,true_and,ite_true,Bool.true_eq_false,ite_false]

include colors in
theorem marked_tower_physical_ENTIRE_returned_child_slot_profile
    (i : Fin (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) :
    let q := (indexing.forward i).val
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    markedTowerPhysicalFreshSlotProfile vertices frame marks fresh q=
      (false,(false,decide (marks (frame.entry q)),
        cell.elements.length-selectionSize cell.elements (fun a => marks a.val),
        selectionSize cell.elements (fun a => marks a.val))) := by
  dsimp only
  let q := (indexing.forward i).val
  have notReturn : q≠frame.owner fresh := fun same =>
    (colors.properReturn (frame.owner fresh) rfl).2.2 (same ▸ (indexing.forward i).property)
  unfold markedTowerPhysicalFreshSlotProfile markedTowerPhysicalSlotProfile markedTowerPhysicalOwnerEntryProfile
  change (decide (q=frame.owner fresh),(decide (q=frame.root),_,
    markedTowerPhysicalProperCellColorCount vertices frame marks false q,
    markedTowerPhysicalProperCellColorCount vertices frame marks true q))=_
  have proper : q≠frame.root := (indexing.forward i).property.1
  rw [marked_tower_physical_ENTIRE_ordered_child_color_size_mark_parameters vertices frame marks indexing i false,
    marked_tower_physical_ENTIRE_ordered_child_color_size_mark_parameters vertices frame marks indexing i true]
  simp only [notReturn,proper,decide_false,Bool.false_eq_true,ite_false,ite_true]

theorem marked_tower_physical_ENTIRE_extracted_child_row_coordinates
    (i : Fin (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing).children.length) :
    let q := (markedTowerPhysicalReturnedExtractedChildLabels vertices frame marks fresh colors indexing).forward i
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    markedTowerNumericReturnedProfileRow
      (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing) i=
      (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val))) := by
  dsimp only
  let arity := selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)
  have count := marked_tower_physical_ENTIRE_extracted_child_row_length vertices frame marks fresh colors indexing
  have bounded : i.val<arity := Nat.lt_of_lt_of_eq i.isLt count
  let j := (finLabelIso count).forward i
  let read : Fin arity → MarkedTowerNumericChildRow := fun index =>
    let q := (indexing.forward index).val
    let cell := subtypeListing vertices (fun a => frame.owner a=q)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q)))
  have atIndex : (finListing arity).elements[i.val]'(by rw [fin_listing_length]; exact bounded)=j := by
    apply Fin.ext
    simp only [finListing,List.getElem_finRange,Fin.val_cast]
    rfl
  have mapped : ((finListing arity).elements.map read)[i.val]'(by rw [List.length_map,fin_listing_length]; exact bounded)=
      read ((finListing arity).elements[i.val]'(by rw [fin_listing_length]; exact bounded)) := by
    simp only [List.getElem_map]
  change ((finListing arity).elements.map read)[i.val]'(by rw [List.length_map,fin_listing_length]; exact bounded)=read j
  exact mapped.trans (congrArg read atIndex)

/-- Every coordinate of the original physical profile is retained by its
    recovered arithmetic slot word, including the distinct root and fresh tags. -/
theorem marked_tower_physical_ENTIRE_extracted_slot_profile_coordinates
    (q : MarkedTowerNumericReturnedProfileSlot
      (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing)) :
    markedTowerPhysicalFreshSlotProfile vertices frame marks fresh
      ((markedTowerPhysicalReturnedExtractedSlotLabels vertices frame marks fresh colors indexing).forward q)=
        markedTowerNumericReturnedArithmeticSlotProfile
          (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing)
          (decide (marks (frame.entry frame.root))) q := by
  cases q with
  | none =>
    change markedTowerPhysicalFreshSlotProfile vertices frame marks fresh frame.root=_
    simpa only [markedTowerNumericReturnedArithmeticSlotProfile,markedTowerNumericReturnedProfileEntryColor,
      markedTowerNumericReturnedProfileCount,reduceCtorEq,decide_false,decide_true,ite_false,Nat.add_zero] using
      marked_tower_physical_ENTIRE_returned_root_profile vertices frame marks fresh colors
  | some q =>
    cases q with
    | none =>
      change markedTowerPhysicalFreshSlotProfile vertices frame marks fresh (frame.owner fresh)=_
      simpa only [markedTowerNumericReturnedArithmeticSlotProfile,markedTowerNumericReturnedProfileEntryColor,
        markedTowerNumericReturnedProfileCount,reduceCtorEq,decide_false,decide_true,ite_true,Nat.zero_add] using
        marked_tower_physical_ENTIRE_returned_fresh_profile vertices frame marks fresh colors
    | some q =>
      cases q with
      | inl i =>
        let physical := (markedTowerPhysicalReturnedExtractedFillerLabels vertices frame marks fresh colors indexing).forward i
        change markedTowerPhysicalFreshSlotProfile vertices frame marks fresh physical.val=_
        simpa only [markedTowerNumericReturnedArithmeticSlotProfile,markedTowerNumericReturnedProfileEntryColor,
          markedTowerNumericReturnedProfileCount,reduceCtorEq,Option.some.injEq,decide_false,ite_false,ite_true,
          Bool.false_eq_true,Nat.add_zero] using
          marked_tower_physical_ENTIRE_returned_filler_profile vertices frame marks fresh physical.val physical.property
      | inr q =>
        cases q with
        | inl i =>
          let physical := (markedTowerPhysicalReturnedExtractedMarkLabels vertices frame marks fresh colors indexing).forward i
          change markedTowerPhysicalFreshSlotProfile vertices frame marks fresh physical.val=_
          simpa only [markedTowerNumericReturnedArithmeticSlotProfile,markedTowerNumericReturnedProfileEntryColor,
            markedTowerNumericReturnedProfileCount,reduceCtorEq,Option.some.injEq,decide_false,ite_false,ite_true,
            Bool.false_eq_true,Nat.add_zero] using
            marked_tower_physical_ENTIRE_returned_marked_slot_profile vertices frame marks fresh colors physical.val physical.property
        | inr i =>
          let index := (finLabelIso (marked_tower_physical_ENTIRE_extracted_child_row_length vertices frame marks fresh colors indexing)).forward i
          let physical := (indexing.forward index).val
          have row := marked_tower_physical_ENTIRE_extracted_child_row_coordinates vertices frame marks fresh colors indexing i
          dsimp only at row
          change markedTowerPhysicalFreshSlotProfile vertices frame marks fresh physical=_
          have profile := marked_tower_physical_ENTIRE_returned_child_slot_profile vertices frame marks fresh colors indexing index
          dsimp only at profile
          simp only [markedTowerNumericReturnedArithmeticSlotProfile,markedTowerNumericReturnedProfileEntryColor,
            markedTowerNumericReturnedProfileCount,reduceCtorEq,Option.some.injEq,decide_false,ite_false,ite_true,
            Bool.false_eq_true,Nat.add_zero,row]
          exact profile

/-- Full histogram equality follows from the BOTH slot maps, rather than from
    a supplied grammar or an arithmetic support assumption. -/
theorem marked_tower_physical_ENTIRE_extracted_arithmetic_profile_histogram :
    markedTowerNumericReturnedArithmeticProfileHistogram
      (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing)
      (decide (marks (frame.entry frame.root)))=
        markedTowerPhysicalFreshProfileHistogram vertices frame marks fresh := by
  let loop := markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh colors indexing
  let labels := markedTowerPhysicalReturnedExtractedSlotLabels vertices frame marks fresh colors indexing
  let colored : ColoredLabelIso (markedTowerNumericReturnedArithmeticSlotProfile loop (decide (marks (frame.entry frame.root))))
      (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh) :=
    ⟨labels,marked_tower_physical_ENTIRE_extracted_slot_profile_coordinates vertices frame marks fresh colors indexing⟩
  funext profile
  exact colored_label_fiber_sizes (markedTowerNumericReturnedProfileSlotListing loop) frame.vertices _ _ colored profile

end ExtractActualArithmeticLoop

theorem marked_tower_native_returned_ENTIRE_extracted_arithmetic_histogram
    {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
    (shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh))
    (indexing : MarkedTowerFiniteNativeChildIndexing (markedTowerFiniteEntryShapeFrame vertices shape.val)) :
    let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
    markedTowerNumericReturnedArithmeticProfileHistogram
      (markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh shape.property.2 indexing)
      (decide (marks header))=
        markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh shape := by
  dsimp only
  let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
  let profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh :=
    ⟨markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh shape,⟨shape,rfl⟩⟩
  have actual := marked_tower_original_ENTIRE_chosen_profile_frame_histogram vertices header marks fresh profile shape rfl
  have recovered := marked_tower_physical_ENTIRE_extracted_arithmetic_profile_histogram
    vertices frame marks fresh shape.property.2 indexing
  let loop := markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh shape.property.2 indexing
  have color := congrArg (fun a => decide (marks a)) shape.property.1
  have colors := congrArg (markedTowerNumericReturnedArithmeticProfileHistogram loop) color
  exact colors.symm.trans (recovered.trans actual)

/-- Exact support in BOTH directions: actual physical profiles are precisely
    the independent admissible integer-row histograms. Zero-mark fat cells are
    retained here; their accepted recursive coefficient is a separate gate. -/
theorem marked_tower_returned_ENTIRE_arithmetic_profile_support_iff
    {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
    (different : fresh≠header) (unmarked : ¬marks fresh)
    (profile : MarkedTowerNumericFreshPhysicalProfile) :
    (∃ shape : MarkedTowerFiniteNativeShape vertices header marks (some fresh),
      markedTowerFiniteNativeShapeFreshProfileHistogram vertices header marks fresh shape=profile) ↔
    (∃ loop : MarkedTowerNumericReturnedProfileLoop
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length,
      markedTowerNumericReturnedArithmeticProfileHistogram loop (decide (marks header))=profile) := by
  constructor
  · rintro ⟨shape,same⟩
    let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
    let indexing := markedTowerPhysicalActualNativeChildIndexing frame
    let loop := markedTowerPhysicalReturnedExtractedNumericLoop vertices frame marks fresh shape.property.2 indexing
    have recovered := marked_tower_native_returned_ENTIRE_extracted_arithmetic_histogram
      vertices header marks fresh shape indexing
    dsimp only at recovered
    have witness : ∃ arithmetic : MarkedTowerNumericReturnedProfileLoop
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length
        (markedTowerPhysicalLabelPool vertices frame marks true).elements.length,
      markedTowerNumericReturnedArithmeticProfileHistogram arithmetic (decide (marks header))=profile :=
      ⟨loop,recovered.trans same⟩
    have headerPin : frame.entry frame.root=header := shape.property.1
    have pools (color : Bool) : (markedTowerPhysicalLabelPool vertices frame marks color).elements.length=
        (markedTowerNumericProperColorPool vertices header marks color).elements.length :=
      congrArg (fun point : C => (subtypeListing vertices (fun a => a≠point ∧ decide (marks a)=color)).elements.length) headerPin
    have parameters :
        ((markedTowerPhysicalLabelPool vertices frame marks false).elements.length,
          (markedTowerPhysicalLabelPool vertices frame marks true).elements.length)=
        ((markedTowerNumericProperColorPool vertices header marks false).elements.length,
          (markedTowerNumericProperColorPool vertices header marks true).elements.length) :=
      Prod.ext (pools false) (pools true)
    have supported := congrArg (fun populations : Nat×Nat =>
      ∃ arithmetic : MarkedTowerNumericReturnedProfileLoop populations.1 populations.2,
        markedTowerNumericReturnedArithmeticProfileHistogram arithmetic (decide (marks header))=profile) parameters
    exact supported.mp witness
  · rintro ⟨loop,same⟩
    exact ⟨markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop,
      (marked_tower_numeric_returned_ENTIRE_arithmetic_profile_realized vertices header fresh marks different unmarked loop).trans same⟩

section WholeArithmeticProfileCensus
variable {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C)
variable (profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)

include profile in
theorem marked_tower_actual_returned_ENTIRE_profile_derived_fresh_pins :
    fresh≠header ∧ ¬marks fresh := by
  obtain ⟨shape,_⟩ := profile.property
  let frame := markedTowerFiniteEntryShapeFrame vertices shape.val
  have pins := marked_tower_physical_native_fresh_ENTIRE_derived_pins frame marks fresh shape.property.2
  exact ⟨fun same => pins.1 (same.trans shape.property.1.symm),pins.2.1⟩

theorem marked_tower_actual_returned_ENTIRE_profile_arithmetic_witness :
    ∃ loop : MarkedTowerNumericReturnedProfileLoop
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length,
      markedTowerNumericReturnedArithmeticProfileHistogram loop (decide (marks header))=profile.val := by
  have pins := marked_tower_actual_returned_ENTIRE_profile_derived_fresh_pins vertices header marks fresh profile
  exact (marked_tower_returned_ENTIRE_arithmetic_profile_support_iff vertices header fresh marks
    pins.1 pins.2 profile.val).mp profile.property

/-- Choose an arithmetic word from its proved complete support. Its independent
    realization is used by the scalar census; no physical reference is supplied. -/
noncomputable def markedTowerActualReturnedProfileArithmeticLoop :
    MarkedTowerNumericReturnedProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length :=
  Classical.choose (marked_tower_actual_returned_ENTIRE_profile_arithmetic_witness vertices header marks fresh profile)

theorem marked_tower_actual_returned_ENTIRE_chosen_arithmetic_profile_histogram :
    markedTowerNumericReturnedArithmeticProfileHistogram
      (markedTowerActualReturnedProfileArithmeticLoop vertices header marks fresh profile) (decide (marks header))=profile.val :=
  Classical.choose_spec (marked_tower_actual_returned_ENTIRE_profile_arithmetic_witness vertices header marks fresh profile)

noncomputable def markedTowerOriginalFullSignatureArithmeticLoopCensus
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  let pins := marked_tower_actual_returned_ENTIRE_profile_derived_fresh_pins vertices header marks fresh profile
  markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks pins.1 pins.2
    (markedTowerActualReturnedProfileArithmeticLoop vertices header marks fresh profile) depth hist

/-- Every original full-signature profile class uses the independent arithmetic
    realization, without any remaining chosen physical-profile reference. -/
theorem marked_tower_original_ENTIRE_arithmetic_loop_profile_count
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerOriginalFullSignatureArithmeticLoopCensus vertices header marks fresh profile depth hist := by
  let pins := marked_tower_actual_returned_ENTIRE_profile_derived_fresh_pins vertices header marks fresh profile
  let loop := markedTowerActualReturnedProfileArithmeticLoop vertices header marks fresh profile
  have same : markedTowerNumericReturnedRealizedProfile vertices header fresh marks pins.1 pins.2 loop=profile :=
    Subtype.ext (marked_tower_actual_returned_ENTIRE_chosen_arithmetic_profile_histogram vertices header marks fresh profile)
  have arithmetic := marked_tower_numeric_returned_ENTIRE_original_full_signature_census
    vertices header fresh marks pins.1 pins.2 loop depth hist
  have coordinate := congrArg (fun p : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh =>
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist p).elements.length) same
  exact coordinate.symm.trans arithmetic

/-- BOTH full recursive SOURCE maps and both original/SOURCE arithmetic counts
    on EVERY actual profile class, not only independently realized examples. -/
theorem marked_tower_original_ENTIRE_arithmetic_loop_profile_SOURCE_both_inverses_and_count
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureProfileSourceLabels vertices header marks fresh depth hist profile
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerOriginalFullSignatureArithmeticLoopCensus vertices header marks fresh profile depth hist ∧
    (markedTowerOriginalFullSignatureProfileSourceListing vertices header marks fresh depth hist profile).elements.length=
      markedTowerOriginalFullSignatureArithmeticLoopCensus vertices header marks fresh profile depth hist :=
  marked_tower_original_ENTIRE_profile_SOURCE_census_transport vertices header marks fresh depth hist profile
    (markedTowerOriginalFullSignatureArithmeticLoopCensus vertices header marks fresh profile depth hist)
    (marked_tower_original_ENTIRE_arithmetic_loop_profile_count vertices header marks fresh profile depth hist)

omit profile in
theorem marked_tower_original_ENTIRE_ALL_profiles_arithmetic_loop_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (fun profile => markedTowerOriginalFullSignatureArithmeticLoopCensus vertices header marks fresh profile depth hist)).sum := by
  rw [marked_tower_original_ENTIRE_full_signature_ALL_profiles_actual_child_census]
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_full_signature_profile_actual_child_census vertices header marks fresh depth hist profile).symm.trans
    (marked_tower_original_ENTIRE_arithmetic_loop_profile_count vertices header marks fresh profile depth hist)

omit profile in
theorem marked_tower_original_ENTIRE_ALL_profiles_arithmetic_loop_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (fun profile => markedTowerOriginalFullSignatureArithmeticLoopCensus vertices header marks fresh profile depth hist)).sum := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  have source := (marked_tower_original_ENTIRE_full_signature_ALL_profiles_SOURCE_both_inverses_and_count
    vertices header marks fresh depth hist).2.2
  refine source.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_full_signature_profile_both_actual_naming_divisions vertices header marks fresh depth hist profile).symm.trans
    (marked_tower_original_ENTIRE_arithmetic_loop_profile_count vertices header marks fresh profile depth hist)

end WholeArithmeticProfileCensus
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

public theorem fr484_row_sum_split (rows : List MarkedTowerNumericChildRow)
    (guards : ∀ row ∈ rows, row.2.1≤row.1) :
    (rows.map (fun row => row.1-row.2.1)).sum +
      (rows.map (fun row => row.2.1)).sum = (rows.map (fun row => row.1)).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have head := guards row List.mem_cons_self
    have tail := ih (fun q member => guards q (List.mem_cons_of_mem row member))
    simp only [List.map_cons,List.sum_cons]
    omega

public theorem fr484_row_length_bound (rows : List MarkedTowerNumericChildRow)
    (guards : ∀ row ∈ rows, 2≤row.1) :
    rows.length≤(rows.map (fun row => row.1)).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have head := guards row List.mem_cons_self
    have tail := ih (fun q member => guards q (List.mem_cons_of_mem row member))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- All loop bounds follow from the two entire physical color totals. -/
theorem marked_tower_returned_ENTIRE_arithmetic_loop_bounds {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    loop.sing≤plain ∧ loop.sigma≤marks ∧ loop.children.length≤plain+marks ∧
    ∀ row ∈ loop.children, row.1≤plain+marks ∧ row.2.1≤marks := by
  have split := fr484_row_sum_split loop.children (fun row member => by
    have guard := loop.guards row member; omega)
  have length := fr484_row_length_bound loop.children (fun row member => (loop.guards row member).1)
  have plainTotal := loop.plainTotal
  have markTotal := loop.markTotal
  refine ⟨by omega,by omega,by omega,?_⟩
  intro row member
  have size := nat_member_le_list_sum (List.mem_map.mpr ⟨row,member,rfl⟩ :
    row.1 ∈ loop.children.map (fun row => row.1))
  have marked := nat_member_le_list_sum (List.mem_map.mpr ⟨row,member,rfl⟩ :
    row.2.1 ∈ loop.children.map (fun row => row.2.1))
  exact ⟨by omega,by omega⟩

def markedTowerReturnedArithmeticChildCandidates (plain marks : Nat) : List MarkedTowerNumericChildRow :=
  (List.range (plain+marks+1)).flatMap (fun size =>
    (List.range (marks+1)).flatMap (fun marked => boolListing.elements.map (fun bit => (size,marked,bit))))

def markedTowerReturnedArithmeticLoopCandidates (plain marks : Nat) : List (Nat×Nat×List MarkedTowerNumericChildRow) :=
  (List.range (plain+1)).flatMap (fun sing =>
    (List.range (marks+1)).flatMap (fun sigma =>
      (List.range (plain+marks+1)).flatMap (fun arity =>
        (fixedWordCandidates (markedTowerReturnedArithmeticChildCandidates plain marks) arity).map
          (fun rows => (sing,sigma,rows)))))

def MarkedTowerReturnedArithmeticLoopCandidateValid (plain marks : Nat)
    (candidate : Nat×Nat×List MarkedTowerNumericChildRow) : Prop :=
  candidate.1+1+(candidate.2.2.map (fun row => row.1-row.2.1)).sum=plain ∧
  candidate.2.1+(candidate.2.2.map (fun row => row.2.1)).sum=marks ∧
  ∀ row ∈ candidate.2.2,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

public theorem fr484_word_supported {A : Type} (alphabet : List A) (word : List A)
    (supported : ∀ a ∈ word,a∈alphabet) : word∈fixedWordCandidates alphabet word.length := by
  induction word with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a word ih =>
    exact List.mem_flatMap.mpr ⟨a,supported a List.mem_cons_self,
      List.mem_map.mpr ⟨word,ih (fun b member => supported b (List.mem_cons_of_mem a member)),rfl⟩⟩

public theorem fr484_child_candidates_nodup (plain marks : Nat) :
    (markedTowerReturnedArithmeticChildCandidates plain marks).Nodup := by
  apply flatMap_nodup_on (List.nodup_range)
  · intro size
    apply flatMap_nodup_on (List.nodup_range)
    · intro marked
      exact nodup_map_on boolListing.nodup (fun a _ b _ same => congrArg (fun row : MarkedTowerNumericChildRow => row.2.2) same)
    · intro a _ b _ different x hx y hy same
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
      exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.2.1) same)
  · intro a _ b _ different x hx y hy same
    obtain ⟨xmark,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨ymark,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    exact different (congrArg (fun row : MarkedTowerNumericChildRow => row.1) same)

/-- The complete bounded arithmetic loop stock has no repeated integer words. -/
theorem marked_tower_returned_ENTIRE_arithmetic_loop_candidates_nodup (plain marks : Nat) :
    (markedTowerReturnedArithmeticLoopCandidates plain marks).Nodup := by
  apply flatMap_nodup_on (List.nodup_range)
  · intro sing
    apply flatMap_nodup_on (List.nodup_range)
    · intro sigma
      apply flatMap_nodup_on (List.nodup_range)
      · intro arity
        exact nodup_map_on (fixed_word_candidates_nodup (fr484_child_candidates_nodup plain marks) arity)
          (fun a _ b _ same => congrArg (fun code : Nat×Nat×List MarkedTowerNumericChildRow => code.2.2) same)
      · intro a _ b _ different x hx y hy same
        obtain ⟨xword,hxword,rfl⟩ := List.mem_map.mp hx
        obtain ⟨yword,hyword,rfl⟩ := List.mem_map.mp hy
        have words := congrArg (fun code : Nat×Nat×List MarkedTowerNumericChildRow => code.2.2) same
        exact different ((fixed_word_candidates_length hxword).symm.trans
          ((congrArg List.length words).trans (fixed_word_candidates_length hyword)))
    · intro a _ b _ different x hx y hy same
      obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact different (congrArg (fun code : Nat×Nat×List MarkedTowerNumericChildRow => code.2.1) same)
  · intro a _ b _ different x hx y hy same
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact different (congrArg (fun code : Nat×Nat×List MarkedTowerNumericChildRow => code.1) same)

def markedTowerReturnedArithmeticLoopRaw {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat×Nat×List MarkedTowerNumericChildRow :=
  (loop.sing,loop.sigma,loop.children)

def markedTowerReturnedArithmeticLoopFromRaw {plain marks : Nat}
    (code : {candidate : Nat×Nat×List MarkedTowerNumericChildRow //
      MarkedTowerReturnedArithmeticLoopCandidateValid plain marks candidate}) :
    MarkedTowerNumericReturnedProfileLoop plain marks :=
  ⟨code.val.1,code.val.2.1,code.val.2.2,code.property.1,code.property.2.1,code.property.2.2⟩

theorem marked_tower_returned_ENTIRE_arithmetic_loop_raw_injective {plain marks : Nat}
    (first second : MarkedTowerNumericReturnedProfileLoop plain marks)
    (same : markedTowerReturnedArithmeticLoopRaw first=markedTowerReturnedArithmeticLoopRaw second) :
    first=second := by
  obtain ⟨sing,sigma,rows,plainTotal,markTotal,guards⟩ := first
  obtain ⟨sing',sigma',rows',plainTotal',markTotal',guards'⟩ := second
  obtain ⟨rfl,h⟩ := Prod.mk.inj same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

theorem marked_tower_returned_ENTIRE_arithmetic_loop_raw_complete {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    markedTowerReturnedArithmeticLoopRaw loop ∈ markedTowerReturnedArithmeticLoopCandidates plain marks := by
  have bounds := marked_tower_returned_ENTIRE_arithmetic_loop_bounds loop
  apply List.mem_flatMap.mpr
  refine ⟨loop.sing,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨loop.sigma,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨loop.children.length,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨loop.children,fr484_word_supported _ _ ?_,rfl⟩
  intro row member
  have bounded := bounds.2.2.2 row member
  apply List.mem_flatMap.mpr
  refine ⟨row.1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨row.2.1,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨row.2.2,boolListing.complete _,rfl⟩

/-- An independently enumerated finite stock of ALL arithmetic returned loops. -/
noncomputable def markedTowerReturnedArithmeticLoopListing (plain marks : Nat) :
    FiniteListing (MarkedTowerNumericReturnedProfileLoop plain marks) where
  elements := (subtypeVertices (MarkedTowerReturnedArithmeticLoopCandidateValid plain marks)
    (markedTowerReturnedArithmeticLoopCandidates plain marks)).map markedTowerReturnedArithmeticLoopFromRaw
  nodup := by
    apply nodup_map_on (subtypeVertices_nodup _ (marked_tower_returned_ENTIRE_arithmetic_loop_candidates_nodup plain marks))
    intro first _ second _ same
    exact Subtype.ext (congrArg markedTowerReturnedArithmeticLoopRaw same)
  complete := by
    intro loop
    let raw : {candidate : Nat×Nat×List MarkedTowerNumericChildRow //
      MarkedTowerReturnedArithmeticLoopCandidateValid plain marks candidate} :=
      ⟨markedTowerReturnedArithmeticLoopRaw loop,loop.plainTotal,loop.markTotal,loop.guards⟩
    have member := subtypeVertices_complete (markedTowerReturnedArithmeticLoopCandidates plain marks)
      (fun code valid => marked_tower_returned_ENTIRE_arithmetic_loop_raw_complete
        (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩)) raw
    exact List.mem_map.mpr ⟨raw,member,marked_tower_returned_ENTIRE_arithmetic_loop_raw_injective _ _ rfl⟩

/-- The listing is exactly the guard-filtered bounded integer iteration,
    including every zero-mark fat row admitted by actual shape support. -/
theorem marked_tower_returned_ENTIRE_arithmetic_loop_listing_literal_rows (plain marks : Nat) :
    ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map markedTowerReturnedArithmeticLoopRaw)=
      (markedTowerReturnedArithmeticLoopCandidates plain marks).filter
        (fun code => decide (MarkedTowerReturnedArithmeticLoopCandidateValid plain marks code)) := by
  simp only [markedTowerReturnedArithmeticLoopListing,List.map_map]
  change (subtypeVertices (MarkedTowerReturnedArithmeticLoopCandidateValid plain marks)
    (markedTowerReturnedArithmeticLoopCandidates plain marks)).map Subtype.val=_
  exact subtypeVertices_values _ _

abbrev MarkedTowerReturnedArithmeticProfiles (plain marks : Nat) (rootColor : Bool) :=
  FiniteTagImage (fun loop : MarkedTowerNumericReturnedProfileLoop plain marks =>
    markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor)

noncomputable def markedTowerReturnedArithmeticProfilesListing (plain marks : Nat) (rootColor : Bool) :
    FiniteListing (MarkedTowerReturnedArithmeticProfiles plain marks rootColor) :=
  finiteTagImageListing (markedTowerReturnedArithmeticLoopListing plain marks)
    (fun loop => markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor)

section IndependentArithmeticWholeCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

/-- Any two admissible ordered words with the same complete fresh-tagged
    histogram have the same ENTIRE original full-signature census. -/
theorem marked_tower_original_ENTIRE_arithmetic_census_histogram_invariant
    (first second : MarkedTowerNumericReturnedProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (same : markedTowerNumericReturnedArithmeticProfileHistogram first (decide (marks header))=
      markedTowerNumericReturnedArithmeticProfileHistogram second (decide (marks header)))
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked first depth hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked second depth hist := by
  have profiles : markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked first=
      markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked second := Subtype.ext same
  have classes := congrArg (fun profile : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh =>
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length) profiles
  exact (marked_tower_numeric_returned_ENTIRE_original_full_signature_census
    vertices header fresh marks different unmarked first depth hist).symm.trans
      (classes.trans (marked_tower_numeric_returned_ENTIRE_original_full_signature_census
        vertices header fresh marks different unmarked second depth hist))

noncomputable def markedTowerOriginalReturnedArithmeticProfileLabels :
    LabelIso (MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh)
      (MarkedTowerReturnedArithmeticProfiles
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))) where
  forward profile := ⟨profile.val,(marked_tower_returned_ENTIRE_arithmetic_profile_support_iff
    vertices header fresh marks different unmarked profile.val).mp profile.property⟩
  backward profile := ⟨profile.val,(marked_tower_returned_ENTIRE_arithmetic_profile_support_iff
    vertices header fresh marks different unmarked profile.val).mpr profile.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

variable (profile : MarkedTowerReturnedArithmeticProfiles
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))

noncomputable def markedTowerIndependentArithmeticProfileLoop :
    MarkedTowerNumericReturnedProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length :=
  Classical.choose profile.property

theorem marked_tower_returned_ENTIRE_independent_profile_loop_histogram :
    markedTowerNumericReturnedArithmeticProfileHistogram
      (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) (decide (marks header))=profile.val :=
  Classical.choose_spec profile.property

noncomputable def markedTowerIndependentArithmeticProfileSignatureCensus
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist

/-- The arithmetic profile evaluation is independent of its chosen word. -/
theorem marked_tower_original_ENTIRE_independent_arithmetic_profile_any_word_census
    (loop : MarkedTowerNumericReturnedProfileLoop
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (represented : markedTowerNumericReturnedArithmeticProfileHistogram loop (decide (marks header))=profile.val)
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerIndependentArithmeticProfileSignatureCensus vertices header fresh marks different unmarked profile depth hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist :=
  marked_tower_original_ENTIRE_arithmetic_census_histogram_invariant vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) loop
    ((marked_tower_returned_ENTIRE_independent_profile_loop_histogram vertices header marks profile).trans represented.symm)
    depth hist

theorem marked_tower_original_ENTIRE_independent_arithmetic_profile_count
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist
      ((markedTowerOriginalReturnedArithmeticProfileLabels vertices header fresh marks different unmarked).backward profile)).elements.length=
        markedTowerIndependentArithmeticProfileSignatureCensus vertices header fresh marks different unmarked profile depth hist := by
  let loop := markedTowerIndependentArithmeticProfileLoop vertices header marks profile
  have same : markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop=
      (markedTowerOriginalReturnedArithmeticProfileLabels vertices header fresh marks different unmarked).backward profile :=
    Subtype.ext (marked_tower_returned_ENTIRE_independent_profile_loop_histogram vertices header marks profile)
  have counted := marked_tower_numeric_returned_ENTIRE_original_full_signature_census
    vertices header fresh marks different unmarked loop depth hist
  have classes := congrArg (fun p : MarkedTowerFiniteReturnedFreshNumericProfiles vertices header marks fresh =>
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist p).elements.length) same
  exact classes.symm.trans counted

omit profile in
theorem marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => markedTowerIndependentArithmeticProfileSignatureCensus vertices header fresh marks different unmarked profile depth hist)).sum := by
  have original := marked_tower_original_ENTIRE_full_signature_ALL_profiles_actual_child_census
    vertices header marks fresh depth hist
  refine original.trans ?_
  apply weighted_sum_relabel (markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh)
    (markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (markedTowerOriginalReturnedArithmeticProfileLabels vertices header fresh marks different unmarked)
  intro actual
  have counted := marked_tower_original_ENTIRE_independent_arithmetic_profile_count
    vertices header fresh marks different unmarked
    ((markedTowerOriginalReturnedArithmeticProfileLabels vertices header fresh marks different unmarked).forward actual) depth hist
  rw [LabelIso.left_inverse] at counted
  exact (marked_tower_original_ENTIRE_full_signature_profile_actual_child_census vertices header marks fresh depth hist actual).symm.trans counted

omit profile in
theorem marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => markedTowerIndependentArithmeticProfileSignatureCensus vertices header fresh marks different unmarked profile depth hist)).sum := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  have source := (marked_tower_original_ENTIRE_full_signature_ALL_profiles_SOURCE_both_inverses_and_count
    vertices header marks fresh depth hist).2.2
  have original := marked_tower_original_ENTIRE_full_signature_ALL_profiles_actual_child_census
    vertices header marks fresh depth hist
  have arithmetic := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_census
    vertices header fresh marks different unmarked depth hist
  have classes :
      ((markedTowerFiniteReturnedFreshNumericProfilesListing vertices header marks fresh).elements.map
        (markedTowerOriginalFullSignatureProfileBothNamingCensus vertices header marks fresh depth hist)).sum=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
    -- Use the already proved complete original profile partition.
    exact (marked_tower_original_ENTIRE_full_signature_ALL_profiles_both_actual_naming_divisions
      vertices header marks fresh depth hist).symm
  exact source.trans (classes.trans arithmetic)

end IndependentArithmeticWholeCensus
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

abbrev MarkedTowerReturnedArithmeticSlotTag := Bool×(Bool×Bool×Nat×Nat)

def markedTowerReturnedArithmeticChildTag (row : MarkedTowerNumericChildRow) :
    MarkedTowerReturnedArithmeticSlotTag := (false,false,row.2.2,row.1-row.2.1,row.2.1)

def markedTowerReturnedArithmeticChildRead (tag : MarkedTowerReturnedArithmeticSlotTag) :
    MarkedTowerNumericChildRow := (tag.2.2.2.1+tag.2.2.2.2,tag.2.2.2.2,tag.2.2.1)

def markedTowerReturnedArithmeticProfileWord {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    List MarkedTowerReturnedArithmeticSlotTag :=
  [(false,true,rootColor,0,0),(true,false,false,1,0)] ++
    List.replicate loop.sing (false,false,false,1,0) ++
    List.replicate loop.sigma (false,false,true,0,1) ++
    loop.children.map markedTowerReturnedArithmeticChildTag

public theorem fr485_option_elements {A : Type} (listing : FiniteListing A) :
    (optionListing listing).elements=none::listing.elements.map some := by
  change uniqueList (none::listing.elements.map some)=_
  apply uniqueList_eq_of_nodup
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · simp
  · exact nodup_map_on listing.nodup (fun _ _ _ _ same => Option.some.inj same)

public theorem fr485_map_constant {A B : Type} (word : List A) (b : B) :
    word.map (fun _ => b)=List.replicate word.length b := by
  induction word with
  | nil => rfl
  | cons a word ih => simp only [List.map_cons,List.length_cons,List.replicate_succ,ih]

public theorem fr485_ordinal_map {A B : Type} (word : List A) (read : A → B) :
    ((finListing word.length).elements.map (fun i => read (word[i.val]'i.isLt)))=word.map read := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length]
  · intro i first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]

theorem marked_tower_returned_ENTIRE_arithmetic_slot_profile_word {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    ((markedTowerNumericReturnedProfileSlotListing loop).elements.map
      (markedTowerNumericReturnedArithmeticSlotProfile loop rootColor))=
        markedTowerReturnedArithmeticProfileWord loop rootColor := by
  simp only [markedTowerNumericReturnedProfileSlotListing,fr485_option_elements,List.map_cons,List.map_map,
    sumListing,List.map_append]
  simp only [markedTowerNumericReturnedArithmeticSlotProfile,markedTowerNumericReturnedProfileEntryColor,
    markedTowerNumericReturnedProfileCount,reduceCtorEq,Option.some.injEq,decide_false,decide_true,
    ite_true,ite_false,Bool.false_eq_true,Nat.add_zero,Function.comp_def]
  rw [fr485_map_constant,fr485_map_constant,fin_listing_length,fin_listing_length]
  change [(false,true,rootColor,0,0),(true,false,false,1,0)] ++
    (List.replicate loop.sing (false,false,false,1,0) ++
      (List.replicate loop.sigma (false,false,true,0,1) ++
        ((finListing loop.children.length).elements.map (fun i =>
          markedTowerReturnedArithmeticChildTag (loop.children[i.val]'i.isLt)))))=_
  rw [fr485_ordinal_map]
  simp only [markedTowerReturnedArithmeticProfileWord,List.append_assoc]

public theorem fr485_count_filter {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A] (word : List A) (a : A) :
    word.count a=(word.filter (fun b => decide (b=a))).length := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    by_cases same : b=a <;> simp [same,ih]

public theorem fr485_map_filter_length {A B : Type} (word : List A) (tag : A → B) (p : B → Bool) :
    ((word.map tag).filter p).length=(word.filter (fun a => p (tag a))).length := by
  rw [List.filter_map,List.length_map]
  rfl

theorem marked_tower_returned_ENTIRE_arithmetic_histogram_word_count {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool)
    (tag : MarkedTowerReturnedArithmeticSlotTag) :
    markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor tag=
      (markedTowerReturnedArithmeticProfileWord loop rootColor).count tag := by
  change (subtypeListing (markedTowerNumericReturnedProfileSlotListing loop)
    (fun a => markedTowerNumericReturnedArithmeticSlotProfile loop rootColor a=tag)).elements.length=_
  rw [subtypeListing_length]
  have mapped := fr485_map_filter_length (markedTowerNumericReturnedProfileSlotListing loop).elements
    (markedTowerNumericReturnedArithmeticSlotProfile loop rootColor) (fun a => decide (a=tag))
  rw [marked_tower_returned_ENTIRE_arithmetic_slot_profile_word] at mapped
  exact mapped.symm.trans (fr485_count_filter (markedTowerReturnedArithmeticProfileWord loop rootColor) tag).symm

public theorem fr485_child_size (row : MarkedTowerNumericChildRow) (guard : row.2.1≤row.1) :
    (markedTowerReturnedArithmeticChildTag row).2.2.2.1+
      (markedTowerReturnedArithmeticChildTag row).2.2.2.2=row.1 := by
  change row.1-row.2.1+row.2.1=row.1
  omega

public theorem fr485_child_not_single (row : MarkedTowerNumericChildRow)
    (fat : 2≤row.1) (guard : row.2.1≤row.1) (entry : Bool) (plain marks : Nat) (size : plain+marks=1) :
    markedTowerReturnedArithmeticChildTag row≠(false,false,entry,plain,marks) := by
  intro same
  have mass := congrArg (fun tag : MarkedTowerReturnedArithmeticSlotTag => tag.2.2.2.1+tag.2.2.2.2) same
  have actual := fr485_child_size row guard
  change _=plain+marks at mass
  omega

theorem marked_tower_returned_ENTIRE_arithmetic_word_sing_filter {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    ((markedTowerReturnedArithmeticProfileWord loop rootColor).filter
      (fun tag => decide (tag=(false,false,false,1,0))))=
        List.replicate loop.sing (false,false,false,1,0) := by
  have children : (loop.children.map markedTowerReturnedArithmeticChildTag).filter
      (fun tag => decide (tag=(false,false,false,1,0)))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro tag selected
    obtain ⟨member, selected⟩ := List.mem_filter.mp selected
    obtain ⟨row,rowMember,rfl⟩ := List.mem_map.mp member
    have guard := loop.guards row rowMember
    exact fr485_child_not_single row guard.1 (by omega) false 1 0 rfl (of_decide_eq_true selected)
  simp [markedTowerReturnedArithmeticProfileWord,List.filter_append,children]

theorem marked_tower_returned_ENTIRE_arithmetic_word_sigma_filter {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    ((markedTowerReturnedArithmeticProfileWord loop rootColor).filter
      (fun tag => decide (tag=(false,false,true,0,1))))=
        List.replicate loop.sigma (false,false,true,0,1) := by
  have children : (loop.children.map markedTowerReturnedArithmeticChildTag).filter
      (fun tag => decide (tag=(false,false,true,0,1)))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro tag selected
    obtain ⟨member, selected⟩ := List.mem_filter.mp selected
    obtain ⟨row,rowMember,rfl⟩ := List.mem_map.mp member
    have guard := loop.guards row rowMember
    exact fr485_child_not_single row guard.1 (by omega) true 0 1 rfl (of_decide_eq_true selected)
  simp [markedTowerReturnedArithmeticProfileWord,List.filter_append,children]

def markedTowerReturnedArithmeticFatTag (tag : MarkedTowerReturnedArithmeticSlotTag) : Bool :=
  !tag.1 && !tag.2.1 && decide (2≤tag.2.2.2.1+tag.2.2.2.2)

theorem marked_tower_returned_ENTIRE_arithmetic_word_child_filter {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    (((markedTowerReturnedArithmeticProfileWord loop rootColor).filter markedTowerReturnedArithmeticFatTag).map
      markedTowerReturnedArithmeticChildRead)=loop.children := by
  have children : (loop.children.map markedTowerReturnedArithmeticChildTag).filter markedTowerReturnedArithmeticFatTag=
      loop.children.map markedTowerReturnedArithmeticChildTag := by
    apply List.filter_eq_self.mpr
    intro tag member
    obtain ⟨row,rowMember,rfl⟩ := List.mem_map.mp member
    have guard := loop.guards row rowMember
    simp only [markedTowerReturnedArithmeticFatTag,markedTowerReturnedArithmeticChildTag,Bool.not_false,Bool.true_and]
    apply decide_eq_true
    have size := fr485_child_size row (by omega)
    change 2≤row.1-row.2.1+row.2.1
    omega
  have reduced : (markedTowerReturnedArithmeticProfileWord loop rootColor).filter markedTowerReturnedArithmeticFatTag=
      loop.children.map markedTowerReturnedArithmeticChildTag := by
    simpa [markedTowerReturnedArithmeticProfileWord,List.filter_append,List.filter_replicate,
      markedTowerReturnedArithmeticFatTag] using children
  rw [reduced,List.map_map]
  calc
    _ = loop.children.map id := by
      apply List.map_congr_left
      intro row member
      have guard := loop.guards row member
      apply Prod.ext
      · exact fr485_child_size row (by omega)
      · rfl
    _ = _ := List.map_id loop.children

/-- Full fresh-tagged arithmetic profiles coincide exactly when singleton
    counts coincide and the actual ordered child rows differ by permutation. -/
theorem marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation {plain marks : Nat}
    (first second : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    markedTowerNumericReturnedArithmeticProfileHistogram first rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram second rootColor ↔
    first.sing=second.sing ∧ first.sigma=second.sigma ∧ first.children.Perm second.children := by
  constructor
  · intro same
    have words : (markedTowerReturnedArithmeticProfileWord first rootColor).Perm
        (markedTowerReturnedArithmeticProfileWord second rootColor) := by
      apply List.perm_iff_count.mpr
      intro tag
      exact (marked_tower_returned_ENTIRE_arithmetic_histogram_word_count first rootColor tag).symm.trans
        ((congrFun same tag).trans (marked_tower_returned_ENTIRE_arithmetic_histogram_word_count second rootColor tag))
    have sing := (words.filter (fun tag => decide (tag=(false,false,false,1,0)))).length_eq
    rw [marked_tower_returned_ENTIRE_arithmetic_word_sing_filter,
      marked_tower_returned_ENTIRE_arithmetic_word_sing_filter,List.length_replicate,List.length_replicate] at sing
    have sigma := (words.filter (fun tag => decide (tag=(false,false,true,0,1)))).length_eq
    rw [marked_tower_returned_ENTIRE_arithmetic_word_sigma_filter,
      marked_tower_returned_ENTIRE_arithmetic_word_sigma_filter,List.length_replicate,List.length_replicate] at sigma
    have children := (words.filter markedTowerReturnedArithmeticFatTag).map markedTowerReturnedArithmeticChildRead
    rw [marked_tower_returned_ENTIRE_arithmetic_word_child_filter,
      marked_tower_returned_ENTIRE_arithmetic_word_child_filter] at children
    exact ⟨sing,sigma,children⟩
  · rintro ⟨sing,sigma,children⟩
    have words : (markedTowerReturnedArithmeticProfileWord first rootColor).Perm
        (markedTowerReturnedArithmeticProfileWord second rootColor) := by
      unfold markedTowerReturnedArithmeticProfileWord
      rw [sing,sigma]
      exact (List.Perm.refl _).append (children.map markedTowerReturnedArithmeticChildTag)
    funext tag
    rw [marked_tower_returned_ENTIRE_arithmetic_histogram_word_count,
      marked_tower_returned_ENTIRE_arithmetic_histogram_word_count]
    exact (List.perm_iff_count.mp words) tag


public theorem fr485_fiber_map_count {A B : Type} [BEq B] [LawfulBEq B] (vertices : FiniteListing A) (tag : A → B) (b : B) :
    (tagFiberListing vertices tag b).elements.length=(vertices.elements.map tag).count b := by
  classical
  change (subtypeListing vertices (fun a => tag a=b)).elements.length=_
  rw [subtypeListing_length]
  have mapped := fr485_map_filter_length vertices.elements tag (fun a => decide (a=b))
  rw [←fr485_count_filter] at mapped
  exact mapped.symm

abbrev MarkedTowerReturnedArithmeticRowClass {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) := {row : MarkedTowerNumericChildRow // row∈loop.children}

noncomputable def markedTowerReturnedArithmeticRowClassesListing {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    FiniteListing (MarkedTowerReturnedArithmeticRowClass loop) :=
  listingFromCover loop.children.attach (fun row => by simp)

def markedTowerReturnedArithmeticRowTag {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (i : Fin loop.children.length) :
    MarkedTowerReturnedArithmeticRowClass loop := ⟨loop.children[i.val]'i.isLt,List.getElem_mem i.isLt⟩

abbrev MarkedTowerReturnedArithmeticRowAssignment {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :=
  ColorPopulationAssignment (finListing loop.children.length) (markedTowerReturnedArithmeticRowTag loop)

public theorem fr485_subtype_count {A : Type} [BEq A] [LawfulBEq A] (P : A → Prop) (word : List {a // P a}) (a : {a // P a}) :
    word.count a=(word.map Subtype.val).count a.val := by
  classical
  induction word with
  | nil => rfl
  | cons b word ih =>
    have same : b=a ↔ b.val=a.val := ⟨congrArg Subtype.val,Subtype.ext⟩
    by_cases equal : b=a
    · simp [equal,ih]
    · have different : b.val≠a.val := fun h => equal (Subtype.ext h)
      simp [equal,different,ih]

public theorem fr485_row_reference_count {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (row : MarkedTowerReturnedArithmeticRowClass loop) :
    (tagFiberListing (finListing loop.children.length) (markedTowerReturnedArithmeticRowTag loop) row).elements.length=
      loop.children.count row.val := by
  have fiber := fr485_fiber_map_count (finListing loop.children.length) (markedTowerReturnedArithmeticRowTag loop) row
  have projected := fr485_subtype_count (fun row => row∈loop.children)
    ((finListing loop.children.length).elements.map (markedTowerReturnedArithmeticRowTag loop)) row
  rw [List.map_map] at projected
  have original := fr485_ordinal_map loop.children id
  simp only [id_eq,List.map_id] at original
  exact fiber.trans (projected.trans (congrArg (List.count row.val) original))

noncomputable def markedTowerReturnedArithmeticAssignmentRows {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (assignment : MarkedTowerReturnedArithmeticRowAssignment loop) :
    List MarkedTowerNumericChildRow := (finListing loop.children.length).elements.map (fun i => (assignment.val i).val)

theorem marked_tower_returned_ENTIRE_assignment_rows_permutation {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (assignment : MarkedTowerReturnedArithmeticRowAssignment loop) :
    (markedTowerReturnedArithmeticAssignmentRows loop assignment).Perm loop.children := by
  have words : ((finListing loop.children.length).elements.map assignment.val).Perm
      ((finListing loop.children.length).elements.map (markedTowerReturnedArithmeticRowTag loop)) := by
    apply List.perm_iff_count.mpr
    intro row
    exact (fr485_fiber_map_count (finListing loop.children.length) assignment.val row).symm.trans
      ((assignment.property row).symm.trans
        (fr485_fiber_map_count (finListing loop.children.length) (markedTowerReturnedArithmeticRowTag loop) row))
  have projected := words.map Subtype.val
  simp only [List.map_map] at projected
  have original := fr485_ordinal_map loop.children id
  simp only [id_eq,List.map_id] at original
  simp only [Function.comp_def,markedTowerReturnedArithmeticRowTag] at projected
  rw [original] at projected
  simpa only [List.map_id,markedTowerReturnedArithmeticAssignmentRows] using projected

noncomputable def markedTowerReturnedArithmeticLoopFromAssignment {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (assignment : MarkedTowerReturnedArithmeticRowAssignment loop) :
    MarkedTowerNumericReturnedProfileLoop plain marks where
  sing := loop.sing
  sigma := loop.sigma
  children := markedTowerReturnedArithmeticAssignmentRows loop assignment
  plainTotal := by
    have perm := marked_tower_returned_ENTIRE_assignment_rows_permutation loop assignment
    have total := permutation_sum_nat (perm.map (fun row => row.1-row.2.1))
    exact (congrArg (fun n => loop.sing+1+n) total).trans loop.plainTotal
  markTotal := by
    have perm := marked_tower_returned_ENTIRE_assignment_rows_permutation loop assignment
    have total := permutation_sum_nat (perm.map (fun row => row.2.1))
    exact (congrArg (fun n => loop.sigma+n) total).trans loop.markTotal
  guards := fun row member => loop.guards row
    ((marked_tower_returned_ENTIRE_assignment_rows_permutation loop assignment).mem_iff.mp member)

abbrev MarkedTowerReturnedArithmeticHistogramFiber {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :=
  {other : MarkedTowerNumericReturnedProfileLoop plain marks //
    markedTowerNumericReturnedArithmeticProfileHistogram other rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor}

noncomputable def markedTowerReturnedArithmeticAssignmentForward {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool)
    (assignment : MarkedTowerReturnedArithmeticRowAssignment loop) :
    MarkedTowerReturnedArithmeticHistogramFiber loop rootColor :=
  ⟨markedTowerReturnedArithmeticLoopFromAssignment loop assignment,
    (marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation _ _ rootColor).mpr
      ⟨rfl,rfl,marked_tower_returned_ENTIRE_assignment_rows_permutation loop assignment⟩⟩

noncomputable def markedTowerReturnedArithmeticAssignmentBackward {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool)
    (other : MarkedTowerReturnedArithmeticHistogramFiber loop rootColor) :
    MarkedTowerReturnedArithmeticRowAssignment loop := by
  have data := (marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation _ _ rootColor).mp other.property
  let tag : Fin loop.children.length → MarkedTowerReturnedArithmeticRowClass loop := fun i =>
    ⟨other.val.children[i.val]'(by rw [data.2.2.length_eq]; exact i.isLt),
      data.2.2.mem_iff.mp (List.getElem_mem (by rw [data.2.2.length_eq]; exact i.isLt))⟩
  refine ⟨tag,?_⟩
  intro row
  have fiber := fr485_fiber_map_count (finListing loop.children.length) tag row
  have projected := fr485_subtype_count (fun row => row∈loop.children)
    ((finListing loop.children.length).elements.map tag) row
  rw [List.map_map] at projected
  have mapped : ((finListing loop.children.length).elements.map (fun i => (tag i).val))=other.val.children := by
    apply List.ext_getElem
    · simp only [List.length_map,fin_listing_length]; exact data.2.2.length_eq.symm
    · intro i first second
      simp only [List.getElem_map,finListing,List.getElem_finRange,Fin.val_cast,tag]
  have target : (tagFiberListing (finListing loop.children.length) tag row).elements.length=other.val.children.count row.val :=
    fiber.trans (projected.trans (congrArg (List.count row.val) mapped))
  exact (fr485_row_reference_count loop row).trans
    (((List.perm_iff_count.mp data.2.2) row.val).symm.trans target.symm)

theorem marked_tower_returned_ENTIRE_assignment_forward_backward {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool)
    (other : MarkedTowerReturnedArithmeticHistogramFiber loop rootColor) :
    markedTowerReturnedArithmeticAssignmentForward loop rootColor
      (markedTowerReturnedArithmeticAssignmentBackward loop rootColor other)=other := by
  apply Subtype.ext
  apply marked_tower_returned_ENTIRE_arithmetic_loop_raw_injective
  have data := (marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation _ _ rootColor).mp other.property
  apply Prod.ext
  · exact data.1.symm
  · apply Prod.ext
    · exact data.2.1.symm
    · apply List.ext_getElem
      · simp only [markedTowerReturnedArithmeticAssignmentForward,markedTowerReturnedArithmeticLoopFromAssignment,
          markedTowerReturnedArithmeticLoopRaw,markedTowerReturnedArithmeticAssignmentRows,List.length_map,fin_listing_length]
        exact data.2.2.length_eq.symm
      · intro i first second
        simp only [markedTowerReturnedArithmeticAssignmentForward,markedTowerReturnedArithmeticLoopFromAssignment,
          markedTowerReturnedArithmeticLoopRaw,markedTowerReturnedArithmeticAssignmentRows,List.getElem_map,
          markedTowerReturnedArithmeticAssignmentBackward,finListing,List.getElem_finRange,Fin.val_cast]

theorem marked_tower_returned_ENTIRE_assignment_backward_forward {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool)
    (assignment : MarkedTowerReturnedArithmeticRowAssignment loop) :
    markedTowerReturnedArithmeticAssignmentBackward loop rootColor
      (markedTowerReturnedArithmeticAssignmentForward loop rootColor assignment)=assignment := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  simp only [markedTowerReturnedArithmeticAssignmentBackward,markedTowerReturnedArithmeticAssignmentForward,
    markedTowerReturnedArithmeticLoopFromAssignment,markedTowerReturnedArithmeticAssignmentRows,
    List.getElem_map,finListing,List.getElem_finRange]
  exact congrArg (fun j => (assignment.val j).val) (Fin.ext rfl)

noncomputable def markedTowerReturnedArithmeticAssignmentLabels {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    LabelIso (MarkedTowerReturnedArithmeticRowAssignment loop) (MarkedTowerReturnedArithmeticHistogramFiber loop rootColor) where
  forward := markedTowerReturnedArithmeticAssignmentForward loop rootColor
  backward := markedTowerReturnedArithmeticAssignmentBackward loop rootColor
  left_inverse := marked_tower_returned_ENTIRE_assignment_backward_forward loop rootColor
  right_inverse := marked_tower_returned_ENTIRE_assignment_forward_backward loop rootColor

noncomputable def markedTowerReturnedArithmeticRowStabilizer {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat :=
  ((markedTowerReturnedArithmeticRowClassesListing loop).elements.map (fun row => Factorial (loop.children.count row.val))).prod

noncomputable def markedTowerReturnedArithmeticHistogramFiberListing {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    FiniteListing (MarkedTowerReturnedArithmeticHistogramFiber loop rootColor) :=
  subtypeListing (markedTowerReturnedArithmeticLoopListing plain marks) _

/-- This is the complete guard-filtered ordered integer-loop fiber, including
    repeated child rows, rather than a finite prefix of the recurrence. -/
theorem marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    (markedTowerReturnedArithmeticHistogramFiberListing loop rootColor).elements.length *
      markedTowerReturnedArithmeticRowStabilizer loop=Factorial loop.children.length := by
  let labels := markedTowerReturnedArithmeticAssignmentLabels loop rootColor
  have counted := bijection_listing_length
    (colorPopulationAssignmentListing (finListing loop.children.length)
      (markedTowerReturnedArithmeticRowClassesListing loop) (markedTowerReturnedArithmeticRowTag loop))
    (markedTowerReturnedArithmeticHistogramFiberListing loop rootColor)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [←counted]
  have result := color_population_assignment_scaled_count (finListing loop.children.length)
    (markedTowerReturnedArithmeticRowClassesListing loop) (markedTowerReturnedArithmeticRowTag loop)
  rw [fin_listing_length] at result
  have factors : ((markedTowerReturnedArithmeticRowClassesListing loop).elements.map (fun row =>
      Factorial (tagFiberListing (finListing loop.children.length) (markedTowerReturnedArithmeticRowTag loop) row).elements.length)).prod=
      markedTowerReturnedArithmeticRowStabilizer loop := by
    unfold markedTowerReturnedArithmeticRowStabilizer
    apply congrArg List.prod
    exact List.map_congr_left (fun row _ => congrArg Factorial (fr485_row_reference_count loop row))
  rw [factors] at result
  exact result


theorem marked_tower_returned_ENTIRE_arithmetic_row_stabilizer_positive {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    0<markedTowerReturnedArithmeticRowStabilizer loop := by
  have positive := color_population_factorial_product_positive (finListing loop.children.length)
    (markedTowerReturnedArithmeticRowClassesListing loop) (markedTowerReturnedArithmeticRowTag loop)
  have factors : ((markedTowerReturnedArithmeticRowClassesListing loop).elements.map (fun row =>
      Factorial (tagFiberListing (finListing loop.children.length) (markedTowerReturnedArithmeticRowTag loop) row).elements.length)).prod=
      markedTowerReturnedArithmeticRowStabilizer loop := by
    unfold markedTowerReturnedArithmeticRowStabilizer
    apply congrArg List.prod
    exact List.map_congr_left (fun row _ => congrArg Factorial (fr485_row_reference_count loop row))
  exact factors ▸ positive

theorem marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_factorial_quotient {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    (markedTowerReturnedArithmeticHistogramFiberListing loop rootColor).elements.length=
      Factorial loop.children.length / markedTowerReturnedArithmeticRowStabilizer loop := by
  rw [←marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count loop rootColor]
  exact (Nat.mul_div_cancel _ (marked_tower_returned_ENTIRE_arithmetic_row_stabilizer_positive loop)).symm

section WholeOriginalOrderedRowOrbitCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

/-- An independent arithmetic ordered-row orbit expands the original graph
    class by exactly J!, with repeated-row stabilizers counted explicitly. -/
theorem marked_tower_original_ENTIRE_ordered_row_orbit_scaled_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    ((markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun other =>
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked other.val depth hist *
        markedTowerReturnedArithmeticRowStabilizer loop)).sum=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist *
        Factorial loop.children.length := by
  have weights : ∀ other : MarkedTowerReturnedArithmeticHistogramFiber loop (decide (marks header)),
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked other.val depth hist=
        markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist :=
    fun other => marked_tower_original_ENTIRE_arithmetic_census_histogram_invariant
      vertices header fresh marks different unmarked other.val loop other.property depth hist
  calc
    _ = ((markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun _ =>
        markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist *
          markedTowerReturnedArithmeticRowStabilizer loop)).sum := by
      apply congrArg List.sum
      exact List.map_congr_left (fun other _ => congrArg (fun n => n*markedTowerReturnedArithmeticRowStabilizer loop) (weights other))
    _ = _ := by
      rw [sum_map_constant,←Nat.mul_assoc,Nat.mul_comm _ (markedTowerNumericReturnedOriginalSignatureCensus
        vertices header fresh marks different unmarked loop depth hist),Nat.mul_assoc,
        marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count]

noncomputable def markedTowerOriginalReturnedOrderedRowOrbitCensus
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  ((markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun other =>
    markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked other.val depth hist *
      markedTowerReturnedArithmeticRowStabilizer loop)).sum / Factorial loop.children.length

theorem marked_tower_original_ENTIRE_ordered_row_orbit_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerOriginalReturnedOrderedRowOrbitCensus vertices header fresh marks different unmarked loop depth hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist := by
  unfold markedTowerOriginalReturnedOrderedRowOrbitCensus
  rw [marked_tower_original_ENTIRE_ordered_row_orbit_scaled_census,
    Nat.mul_div_cancel _ (factorial_positive _)]

omit loop in
noncomputable def markedTowerOriginalIndependentArithmeticOrderedRowCensus
    (profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  markedTowerOriginalReturnedOrderedRowOrbitCensus vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist

omit loop in
theorem marked_tower_original_ENTIRE_ALL_ordered_row_orbits_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => markedTowerOriginalIndependentArithmeticOrderedRowCensus vertices header fresh marks different unmarked profile depth hist)).sum ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  have classes := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_census
    vertices header fresh marks different unmarked depth hist
  refine ⟨previous.1,previous.2.1,classes.trans ?_,previous.2.2.trans classes.symm⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_ordered_row_orbit_census vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist).symm

end WholeOriginalOrderedRowOrbitCensus

public noncomputable def fr485BagFactor {A : Type} [BEq A] (word : List A) : Nat :=
  ((uniqueList word).map (fun a => Factorial (word.count a))).prod

public theorem fr485_unique_replicate {A : Type} [DecidableEq A] (word : List A) (a : A)
    (fresh : a∉word) (n : Nat) :
    uniqueList (List.replicate n a ++word)=if n=0 then uniqueList word else a::uniqueList word := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,uniqueList_cons,ih]
    cases n with
    | zero => simp [mem_uniqueList,fresh]
    | succ n => simp

public theorem fr485_bag_replicate {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (word : List A) (a : A) (fresh : a∉word) (n : Nat) :
    fr485BagFactor (List.replicate n a ++word)=Factorial n * fr485BagFactor word := by
  cases n with
  | zero => simp only [List.replicate_zero,List.nil_append,Factorial,Nat.one_mul]
  | succ n =>
    unfold fr485BagFactor
    rw [fr485_unique_replicate word a fresh,ite_eq_right (Nat.succ_ne_zero n),List.map_cons,List.prod_cons]
    have empty : word.count a=0 := List.count_eq_zero.mpr fresh
    simp only [List.count_append,List.count_replicate_self,empty,Nat.add_zero]
    apply congrArg (fun m => Factorial (n+1)*m)
    apply congrArg List.prod
    apply List.map_congr_left
    intro b member
    have different : a≠b := fun same => fresh (same ▸ mem_uniqueList.mp member)
    simp [List.count_replicate,different]

public theorem fr485_bag_permutation {A : Type} [BEq A] [LawfulBEq A]
    {first second : List A} (perm : first.Perm second) : fr485BagFactor first=fr485BagFactor second := by
  have unique : (uniqueList first).Perm (uniqueList second) :=
    (List.perm_ext_iff_of_nodup (uniqueList_nodup first) (uniqueList_nodup second)).mpr
      (fun a => by simp only [mem_uniqueList]; exact perm.mem_iff)
  unfold fr485BagFactor
  have counts := List.perm_iff_count.mp perm
  have weighted := unique.map (fun a => Factorial (second.count a))
  have changed : ((uniqueList first).map (fun a => Factorial (first.count a)))=
      ((uniqueList first).map (fun a => Factorial (second.count a))) :=
    List.map_congr_left (fun a _ => congrArg Factorial (counts a))
  exact (congrArg List.prod changed).trans (permutation_product_nat weighted)

public theorem fr485_count_injective_map {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (word : List A) (f : A → B) (a : A) (member : a∈word)
    (injective : ∀ b∈word,∀ c∈word,f b=f c → b=c) :
    (word.map f).count (f a)=word.count a := by
  classical
  have mapped := fr485_map_filter_length word f (fun b => decide (b=f a))
  have filters : word.filter (fun b => decide (f b=f a))=word.filter (fun b => decide (b=a)) := by
    apply List.filter_congr
    intro b hb
    apply congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
    apply propext
    exact ⟨injective b hb a member,fun same => congrArg f same⟩
  rw [filters] at mapped
  exact (fr485_count_filter (word.map f) (f a)).trans
    (mapped.trans (fr485_count_filter word a).symm)

public theorem fr485_bag_injective_map {A B : Type} [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (word : List A) (f : A → B)
    (injective : ∀ b∈word,∀ c∈word,f b=f c → b=c) :
    fr485BagFactor (word.map f)=fr485BagFactor word := by
  have mappedNodup := nodup_map_on (uniqueList_nodup word)
    (fun b hb c hc same => injective b (mem_uniqueList.mp hb) c (mem_uniqueList.mp hc) same)
  have unique : ((uniqueList word).map f).Perm (uniqueList (word.map f)) := by
    apply (List.perm_ext_iff_of_nodup mappedNodup (uniqueList_nodup _)).mpr
    intro b
    simp only [mem_uniqueList,List.mem_map]
  unfold fr485BagFactor
  have weighted := permutation_product_nat (unique.map (fun b => Factorial ((word.map f).count b)))
  rw [List.map_map] at weighted
  refine weighted.symm.trans ?_
  apply congrArg List.prod
  exact List.map_congr_left (fun a ha => congrArg Factorial
    (fr485_count_injective_map word f a (mem_uniqueList.mp ha) injective))

public theorem fr485_row_stabilizer_bag {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    markedTowerReturnedArithmeticRowStabilizer loop=fr485BagFactor loop.children := by
  let classes := markedTowerReturnedArithmeticRowClassesListing loop
  have nodup := nodup_map_on classes.nodup (fun a _ b _ same => Subtype.ext same)
  have projected : (classes.elements.map Subtype.val).Perm (uniqueList loop.children) := by
    apply (List.perm_ext_iff_of_nodup nodup (uniqueList_nodup _)).mpr
    intro row
    rw [mem_uniqueList]
    constructor
    · intro member
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
      exact a.property
    · intro member
      exact List.mem_map.mpr ⟨⟨row,member⟩,classes.complete _,rfl⟩
  have weighted := permutation_product_nat (projected.map (fun row => Factorial (loop.children.count row)))
  simp only [List.map_map] at weighted
  exact weighted

noncomputable def markedTowerReturnedArithmeticProfileNamingFactor {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) : Nat :=
  fr485BagFactor (markedTowerReturnedArithmeticProfileWord loop rootColor)

theorem marked_tower_returned_ENTIRE_arithmetic_profile_factorial_product {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool) :
    markedTowerReturnedArithmeticProfileNamingFactor loop rootColor=
      Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop := by
  let rows := loop.children.map markedTowerReturnedArithmeticChildTag
  have filler : (false,false,false,1,0)∉rows := by
    intro member
    obtain ⟨row,member,same⟩ := List.mem_map.mp member
    have guard := loop.guards row member
    exact fr485_child_not_single row guard.1 (by omega) false 1 0 rfl same
  have single : (false,false,true,0,1)∉rows := by
    intro member
    obtain ⟨row,member,same⟩ := List.mem_map.mp member
    have guard := loop.guards row member
    exact fr485_child_not_single row guard.1 (by omega) true 0 1 rfl same
  have fillerFresh : (false,false,false,1,0)∉List.replicate loop.sigma (false,false,true,0,1)++rows := by
    simp [List.mem_append,List.mem_replicate,filler]
  have fresh : (true,false,false,1,0)∉List.replicate loop.sing (false,false,false,1,0)++
      List.replicate loop.sigma (false,false,true,0,1)++rows := by
    simp [List.mem_append,List.mem_replicate,rows,markedTowerReturnedArithmeticChildTag]
  have root : (false,true,rootColor,0,0)∉(true,false,false,1,0)::
      (List.replicate loop.sing (false,false,false,1,0)++List.replicate loop.sigma (false,false,true,0,1)++rows) := by
    simp [List.mem_append,List.mem_replicate,rows,markedTowerReturnedArithmeticChildTag]
  have children : fr485BagFactor rows=markedTowerReturnedArithmeticRowStabilizer loop := by
    refine (fr485_bag_injective_map loop.children markedTowerReturnedArithmeticChildTag ?_).trans
      (fr485_row_stabilizer_bag loop).symm
    intro a ha b hb same
    have aSize := fr485_child_size a (by have g := loop.guards a ha; omega)
    have bSize := fr485_child_size b (by have g := loop.guards b hb; omega)
    have recovered := congrArg markedTowerReturnedArithmeticChildRead same
    have left : markedTowerReturnedArithmeticChildRead (markedTowerReturnedArithmeticChildTag a)=a := by
      apply Prod.ext; exact aSize; rfl
    have right : markedTowerReturnedArithmeticChildRead (markedTowerReturnedArithmeticChildTag b)=b := by
      apply Prod.ext; exact bSize; rfl
    exact left.symm.trans (recovered.trans right)
  unfold markedTowerReturnedArithmeticProfileNamingFactor
  simp only [markedTowerReturnedArithmeticProfileWord,List.cons_append,List.nil_append,List.append_assoc]
  simp only [List.append_assoc] at root fresh
  calc
    _ = Factorial 1 * fr485BagFactor ((true,false,false,1,0)::
        (List.replicate loop.sing (false,false,false,1,0)++
          (List.replicate loop.sigma (false,false,true,0,1)++rows))) :=
      fr485_bag_replicate _ _ root 1
    _ = Factorial 1 * (Factorial 1 * fr485BagFactor
        (List.replicate loop.sing (false,false,false,1,0)++
          (List.replicate loop.sigma (false,false,true,0,1)++rows))) :=
      congrArg (fun n => Factorial 1*n) (fr485_bag_replicate _ _ fresh 1)
    _ = _ := by
      rw [fr485_bag_replicate _ _ fillerFresh,fr485_bag_replicate _ _ single,children]
      simp only [Factorial,Nat.zero_add,Nat.one_mul,Nat.mul_assoc]


public theorem fr485_image_word_factor {A B : Type} [BEq B] [LawfulBEq B]
    (vertices : FiniteListing A) (tag : A → B) :
    ((finiteTagImageListing vertices tag).elements.map (fun profile => Factorial
      (tagFiberListing vertices (finiteTagImageTag tag) profile).elements.length)).prod=
      fr485BagFactor (vertices.elements.map tag) := by
  let classes := finiteTagImageListing vertices tag
  have nodup := nodup_map_on classes.nodup (fun a _ b _ same => Subtype.ext same)
  have projected : (classes.elements.map Subtype.val).Perm (uniqueList (vertices.elements.map tag)) := by
    apply (List.perm_ext_iff_of_nodup nodup (uniqueList_nodup _)).mpr
    intro b
    rw [mem_uniqueList]
    constructor
    · intro member
      obtain ⟨profile,_,rfl⟩ := List.mem_map.mp member
      obtain ⟨a,same⟩ := profile.property
      exact List.mem_map.mpr ⟨a,vertices.complete a,same⟩
    · intro member
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
      exact List.mem_map.mpr ⟨finiteTagImageTag tag a,classes.complete _,rfl⟩
  have fibers : ∀ profile : FiniteTagImage tag,
      (tagFiberListing vertices (finiteTagImageTag tag) profile).elements.length=
        (vertices.elements.map tag).count profile.val := by
    intro profile
    have fiber := fr485_fiber_map_count vertices (finiteTagImageTag tag) profile
    have projected := fr485_subtype_count (fun b => ∃ a,tag a=b)
      (vertices.elements.map (finiteTagImageTag tag)) profile
    rw [List.map_map] at projected
    exact fiber.trans projected
  have changed : (classes.elements.map (fun profile => Factorial
      (tagFiberListing vertices (finiteTagImageTag tag) profile).elements.length))=
      classes.elements.map (fun profile => Factorial ((vertices.elements.map tag).count profile.val)) :=
    List.map_congr_left (fun profile _ => congrArg Factorial (fibers profile))
  have weighted := permutation_product_nat (projected.map (fun b => Factorial ((vertices.elements.map tag).count b)))
  rw [List.map_map] at weighted
  exact (congrArg List.prod changed).trans weighted

section OriginalArithmeticNamingFactor
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

/-- The independently allocated physical naming factor is the literal
    singleton factorials times the repeated ordered-child-row stabilizer. -/
theorem marked_tower_original_ENTIRE_physical_naming_factor_arithmetic :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh=
      Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop := by
  dsimp only
  let chosen := markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  let profile := markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop
  have actual := marked_tower_original_ENTIRE_chosen_profile_frame_histogram vertices header marks fresh profile chosen
    (marked_tower_numeric_returned_ENTIRE_arithmetic_profile_realized vertices header fresh marks different unmarked loop)
  have words : (frame.vertices.elements.map (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)).Perm
      (markedTowerReturnedArithmeticProfileWord loop (decide (marks header))) := by
    apply List.perm_iff_count.mpr
    intro tag
    exact (fr485_fiber_map_count frame.vertices (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh) tag).symm.trans
      ((congrFun actual tag).trans
        (marked_tower_returned_ENTIRE_arithmetic_histogram_word_count loop (decide (marks header)) tag))
  have factor := fr485_image_word_factor frame.vertices (markedTowerPhysicalFreshSlotProfile vertices frame marks fresh)
  change markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh=_ at factor
  exact factor.trans ((fr485_bag_permutation words).trans
    (marked_tower_returned_ENTIRE_arithmetic_profile_factorial_product loop (decide (marks header))))

/-- ENTIRE original full-signature census with no opaque physical naming
    factor: every naming denominator is now proved from the integer rows. -/
theorem marked_tower_original_ENTIRE_arithmetic_census_literal_naming_denominator
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist
      (markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop)).elements.length=
    (((markedTowerNumericOrderedChildBinomialFactor
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
      (loop.sing+1) loop.sigma loop.children *
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod) /
      (markedTowerNumericProperColorPool vertices header marks false).elements.length) *
      markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist) /
      (Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop *
        Factorial loop.children.length) := by
  have counted := marked_tower_numeric_returned_ENTIRE_original_full_signature_census
    vertices header fresh marks different unmarked loop depth hist
  unfold markedTowerNumericReturnedOriginalSignatureCensus at counted
  dsimp only at counted ⊢
  have names := marked_tower_original_ENTIRE_physical_naming_factor_arithmetic
    vertices header fresh marks different unmarked loop
  dsimp only at names
  exact counted.trans (congrArg (fun n : Nat =>
    (((markedTowerNumericOrderedChildBinomialFactor
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
      (loop.sing+1) loop.sigma loop.children *
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod) /
      (markedTowerNumericProperColorPool vertices header marks false).elements.length) *
      markedTowerOriginalParentHistogramALLKeyCoefficient vertices
        (markedTowerFiniteEntryShapeFrame vertices
          (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop))
        header marks fresh (depth+1) hist) / (n * Factorial loop.children.length)) names)



/-- The arithmetic numerator is independent of the physical profile naming
    denominator, while retaining the actual compatible FULL-key coefficient. -/
noncomputable def markedTowerReturnedArithmeticOriginalNumerator
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  (((markedTowerNumericOrderedChildBinomialFactor
    (markedTowerNumericProperColorPool vertices header marks false).elements.length
    (markedTowerNumericProperColorPool vertices header marks true).elements.length
    (loop.sing+1) loop.sigma loop.children *
    (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod) /
    (markedTowerNumericProperColorPool vertices header marks false).elements.length) *
    markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist)

/-- Exact scaled census proves divisibility; no flooring of an unproved
    arithmetic quotient is used to cancel the repeated-row stabilizer. -/
theorem marked_tower_original_ENTIRE_arithmetic_numerator_scaled_count
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticOriginalNumerator vertices header fresh marks different unmarked loop depth hist=
      (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist
        (markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop)).elements.length *
      (Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop *
        Factorial loop.children.length) := by
  let profile := markedTowerNumericReturnedRealizedProfile vertices header fresh marks different unmarked loop
  let chosen := markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  have realized := marked_tower_numeric_returned_ENTIRE_arithmetic_profile_realized
    vertices header fresh marks different unmarked loop
  have scaled := marked_tower_original_ENTIRE_chosen_profile_independent_allocation_scaled_count
    vertices header marks fresh profile chosen realized depth hist
  dsimp only at scaled
  have coefficient := (marked_tower_original_ENTIRE_ALL_keys_parent_histogram_coefficient
    vertices frame header marks fresh (depth+1) hist chosen.property.1 chosen.property.2).symm.trans
    (marked_tower_finite_ENTIRE_parent_histogram_ALL_key_indexing_before_J_division
      (2*vertices.elements.length) vertices frame header marks fresh (depth+1) hist)
  have physical :
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks /
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length) *
        markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist=
      (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length *
        (markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh *
          Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) := by
    rw [coefficient,←Nat.mul_assoc,←scaled,Nat.mul_assoc]
  have headerPin : frame.entry frame.root=header := chosen.property.1
  have pool : (markedTowerPhysicalLabelPool vertices frame marks false).elements.length=
      (markedTowerNumericProperColorPool vertices header marks false).elements.length := by
    unfold markedTowerPhysicalLabelPool
    rw [headerPin]
    rfl
  have weight := marked_tower_numeric_returned_ENTIRE_original_integer_row_label_factor
    vertices header fresh marks different unmarked loop
  have entries := marked_tower_numeric_returned_ENTIRE_actual_fat_entry_choice_product
    vertices header fresh marks different unmarked loop
  have allocation : markedTowerPhysicalSlotAllocationFactor vertices frame marks=
      markedTowerNumericOrderedChildBinomialFactor
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (loop.sing+1) loop.sigma loop.children *
        (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod :=
    (marked_tower_physical_ENTIRE_allocation_color_multinomial_fat_entries vertices frame marks).trans
      ((congrArg (fun n : Nat => n*((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
        (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod) weight).trans
        (congrArg (fun n : Nat => markedTowerNumericOrderedChildBinomialFactor
          (markedTowerNumericProperColorPool vertices header marks false).elements.length
          (markedTowerNumericProperColorPool vertices header marks true).elements.length
          (loop.sing+1) loop.sigma loop.children*n) entries))
  have arity := marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity
    vertices header fresh marks different unmarked loop
  have names := marked_tower_original_ENTIRE_physical_naming_factor_arithmetic
    vertices header fresh marks different unmarked loop
  dsimp only at names
  have parameters :
      (markedTowerPhysicalSlotAllocationFactor vertices frame marks,
        (markedTowerPhysicalLabelPool vertices frame marks false).elements.length,
        markedTowerPhysicalFreshProfileNamingFactor vertices frame marks fresh,
        selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))=
      (markedTowerNumericOrderedChildBinomialFactor
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length
        (loop.sing+1) loop.sigma loop.children *
          (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod,
        (markedTowerNumericProperColorPool vertices header marks false).elements.length,
        Factorial loop.sing * Factorial loop.sigma * markedTowerReturnedArithmeticRowStabilizer loop,
        loop.children.length) := Prod.ext allocation (Prod.ext pool (Prod.ext names arity))
  have carried := congrArg (fun parameters : Nat×Nat×Nat×Nat =>
    parameters.1/parameters.2.1 *
      markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh (depth+1) hist=
    (markedTowerOriginalReturnedFullSignatureProfileListing vertices header marks fresh depth hist profile).elements.length *
      (parameters.2.2.1 * Factorial parameters.2.2.2)) parameters
  exact Eq.mp carried physical

/-- An ordered-row term has no repeated-row stabilizer in its denominator. -/
noncomputable def markedTowerReturnedArithmeticOrderedTerm
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  markedTowerReturnedArithmeticOriginalNumerator vertices header fresh marks different unmarked loop depth hist /
    (Factorial loop.sing * Factorial loop.sigma * Factorial loop.children.length)

theorem marked_tower_original_ENTIRE_arithmetic_ordered_term_stabilizer_cancelled
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticOrderedTerm vertices header fresh marks different unmarked loop depth hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist *
        markedTowerReturnedArithmeticRowStabilizer loop := by
  unfold markedTowerReturnedArithmeticOrderedTerm
  have numerator := marked_tower_original_ENTIRE_arithmetic_numerator_scaled_count
    vertices header fresh marks different unmarked loop depth hist
  have count := marked_tower_numeric_returned_ENTIRE_original_full_signature_census
    vertices header fresh marks different unmarked loop depth hist
  rw [count] at numerator
  have regroup :
      markedTowerReturnedArithmeticOriginalNumerator vertices header fresh marks different unmarked loop depth hist=
      (markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist *
        markedTowerReturnedArithmeticRowStabilizer loop) *
      (Factorial loop.sing * Factorial loop.sigma * Factorial loop.children.length) :=
    numerator.trans (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
  rw [regroup,Nat.mul_div_cancel _ (Nat.mul_pos
    (Nat.mul_pos (factorial_positive _) (factorial_positive _)) (factorial_positive _))]

/-- The complete ordered-loop orbit census cancels its repeated-row naming
    factor, retaining the exact J! division after ALL ordered rows. -/
noncomputable def markedTowerReturnedArithmeticCancelledOrbitCensus
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  ((markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun other =>
    markedTowerReturnedArithmeticOrderedTerm vertices header fresh marks different unmarked other.val depth hist)).sum /
    Factorial loop.children.length

theorem marked_tower_original_ENTIRE_cancelled_ordered_row_orbit_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticCancelledOrbitCensus vertices header fresh marks different unmarked loop depth hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist := by
  have terms : ∀ other : MarkedTowerReturnedArithmeticHistogramFiber loop (decide (marks header)),
      markedTowerReturnedArithmeticOrderedTerm vertices header fresh marks different unmarked other.val depth hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked other.val depth hist *
        markedTowerReturnedArithmeticRowStabilizer loop := by
    intro other
    have perm := ((marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation
      other.val loop (decide (marks header))).mp other.property).2.2
    have stabilizer : markedTowerReturnedArithmeticRowStabilizer other.val=
        markedTowerReturnedArithmeticRowStabilizer loop :=
      (fr485_row_stabilizer_bag other.val).trans
        ((fr485_bag_permutation perm).trans (fr485_row_stabilizer_bag loop).symm)
    exact (marked_tower_original_ENTIRE_arithmetic_ordered_term_stabilizer_cancelled
      vertices header fresh marks different unmarked other.val depth hist).trans
      (congrArg (fun n => markedTowerNumericReturnedOriginalSignatureCensus
        vertices header fresh marks different unmarked other.val depth hist*n) stabilizer)
  unfold markedTowerReturnedArithmeticCancelledOrbitCensus
  have sums := congrArg List.sum (List.map_congr_left (fun other _ => terms other)
    (l := (markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements))
  exact (congrArg (fun n => n / Factorial loop.children.length) sums).trans
    (marked_tower_original_ENTIRE_ordered_row_orbit_census vertices header fresh marks different unmarked loop depth hist)

omit loop in
noncomputable def markedTowerOriginalArithmeticCancelledProfileCensus
    (profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  markedTowerReturnedArithmeticCancelledOrbitCensus vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist

omit loop in
/-- ENTIRE graph and genuine SOURCE census over ALL independent arithmetic
    profiles with the repeated-row stabilizers eliminated from ordered terms. -/
theorem marked_tower_original_ENTIRE_ALL_cancelled_ordered_rows_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => markedTowerOriginalArithmeticCancelledProfileCensus vertices header fresh marks different unmarked profile depth hist)).sum ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  have classes := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_census
    vertices header fresh marks different unmarked depth hist
  refine ⟨previous.1,previous.2.1,classes.trans ?_,previous.2.2.trans classes.symm⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_cancelled_ordered_row_orbit_census vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist).symm

end OriginalArithmeticNamingFactor
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical
universe u

section FixedIndexHistogram
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) (hist : Fin depth → Nat)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame)

noncomputable def markedTowerFiniteParentHistogramFixedIndexListing :=
  sigmaListing (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) (fun key =>
      markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks (some fresh) header indexing key depth fresh hist)

/-- For ANY actual child indexing, ALL FULL keys retain exactly the same
    complete physical parent histogram stock, with both independent maps. -/
noncomputable def markedTowerFiniteParentHistogramFixedIndexPhysicalLabels :
    LabelIso
      (Sigma fun key : MarkedTowerFiniteNativeFullKey frame =>
        {data : MarkedTowerFiniteWholeNativeParentTags fuel vertices frame marks (some fresh) header indexing key depth fresh //
          ∀ i,(tagFiberListing vertices data.fst (some i)).elements.length=hist i})
      (MarkedTowerFinitePhysicalParentHistogram fuel vertices frame header marks fresh depth hist) := by
  let nodes := markedTowerFiniteAcceptedNativeRecursiveNodeLabels fuel vertices frame header marks (some fresh)
  exact {
    forward := fun data =>
      ⟨data.snd.val.fst,⟨nodes.backward data.snd.val.snd.val.val,data.snd.val.snd.property,data.snd.property⟩⟩
    backward := fun data =>
      let node := nodes.forward data.snd.val
      ⟨levelActualNamedChildInputKey frame.vertices indexing node.val.fst,
        ⟨⟨data.fst,⟨⟨node,rfl⟩,by
          change ∀ a,markedTowerPhysicalTreeRelation
            (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks (some fresh)
              (nodes.backward (nodes.forward data.snd.val)).val) a fresh ↔ data.fst a≠none
          rw [nodes.left_inverse]
          exact data.snd.property.1⟩⟩,data.snd.property.2⟩⟩
    left_inverse := by
      rintro ⟨key,⟨⟨tag,⟨⟨node,same⟩,pattern⟩⟩,histogram⟩⟩
      dsimp only
      simp only [nodes.right_inverse]
      cases same
      rfl
    right_inverse := by
      rintro ⟨tag,⟨contents,pattern,histogram⟩⟩
      dsimp only
      simp only [nodes.left_inverse] }

theorem marked_tower_finite_ENTIRE_fixed_index_ALL_key_histogram_count :
    ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
      finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks
        (some fresh) header indexing key depth fresh hist⟩)).sum=
    finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing fuel vertices frame header marks fresh depth hist⟩ := by
  let labels := markedTowerFiniteParentHistogramFixedIndexPhysicalLabels fuel vertices frame header marks fresh depth hist indexing
  have counted := cardinality_bijection
    ⟨markedTowerFiniteParentHistogramFixedIndexListing fuel vertices frame header marks fresh depth hist indexing⟩
    ⟨markedTowerFinitePhysicalParentHistogramListing fuel vertices frame header marks fresh depth hist⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (cardinality_sigma
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
    (fun key => ⟨markedTowerFiniteWholeNativeParentHistogramListing fuel vertices frame marks
      (some fresh) header indexing key depth fresh hist⟩) _).symm.trans counted

end FixedIndexHistogram

section OriginalFixedIndexHistogram
variable {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
variable (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) (hist : Fin depth → Nat)
variable (indexing : MarkedTowerFiniteNativeChildIndexing frame)

noncomputable def markedTowerOriginalParentHistogramFixedIndexCoefficient
    (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (_header : C) (marks : C → Prop) (fresh : C) (depth : Nat) (hist : Fin depth → Nat)
    (indexing : MarkedTowerFiniteNativeChildIndexing frame) : Nat :=
  ((levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements.map (fun key =>
    ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks (some fresh) key : Int)*
      (if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
        markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist else 0)).toNat)).sum

/-- ANY fixed indexing has the ENTIRE original-child FULL-signature coefficient;
    both maps preserve every physical graph and histogram, not just its count. -/
theorem marked_tower_original_ENTIRE_fixed_index_ALL_keys_histogram_coefficient
    (root : frame.entry frame.root=header)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    let labels := markedTowerFiniteParentHistogramFixedIndexPhysicalLabels
      (2*vertices.elements.length) vertices frame header marks fresh depth hist indexing
    (∀ data,labels.backward (labels.forward data)=data) ∧
    (∀ physical,labels.forward (labels.backward physical)=physical) ∧
    markedTowerOriginalParentHistogramFixedIndexCoefficient vertices frame header marks fresh depth hist indexing=
      finiteCardinality ⟨markedTowerFinitePhysicalParentHistogramListing
        (2*vertices.elements.length) vertices frame header marks fresh depth hist⟩ := by
  refine ⟨LabelIso.left_inverse _,LabelIso.right_inverse _,?_⟩
  have weights : ∀ key : MarkedTowerFiniteNativeFullKey frame,
      ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks (some fresh) key : Int)*
        (if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
          markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist else 0)).toNat=
      finiteCardinality ⟨markedTowerFiniteWholeNativeParentHistogramListing
        (2*vertices.elements.length) vertices frame marks (some fresh) header indexing key depth fresh hist⟩ := by
    intro key
    have counted := (marked_tower_finite_ENTIRE_actual_parent_histogram_native_M_independent_signature_convolution
      (2*vertices.elements.length) vertices frame marks (some fresh) header root indexing key depth fresh rfl hist colors).2.2
    rw [marked_tower_finite_ENTIRE_child_signature_convolution_original_graphs _ vertices frame marks indexing key depth hist
      (marked_tower_physical_fresh_ENTIRE_ALL_child_original_fuel_bound vertices frame marks fresh colors)] at counted
    exact (congrArg Int.toNat counted).symm.trans (Int.toNat_natCast _)
  unfold markedTowerOriginalParentHistogramFixedIndexCoefficient
  exact (congrArg List.sum (List.map_congr_left (fun key _ => weights key))).trans
    (marked_tower_finite_ENTIRE_fixed_index_ALL_key_histogram_count
      (2*vertices.elements.length) vertices frame header marks fresh depth hist indexing)

theorem marked_tower_original_ENTIRE_ALL_indexings_fixed_index_factorial
    (root : frame.entry frame.root=header)
    (colors : LevelSlotColorSpec frame.root (markedTowerPhysicalSingletonSlots frame marks)
      (markedTowerPhysicalChildSlots frame) (some (frame.owner fresh))) :
    markedTowerOriginalParentHistogramALLKeyCoefficient vertices frame header marks fresh depth hist=
      markedTowerOriginalParentHistogramFixedIndexCoefficient vertices frame header marks fresh depth hist indexing *
        Factorial (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)) := by
  have all := (marked_tower_original_ENTIRE_ALL_keys_parent_histogram_coefficient
    vertices frame header marks fresh depth hist root colors).symm.trans
    (marked_tower_finite_ENTIRE_parent_histogram_ALL_key_indexing_before_J_division
      (2*vertices.elements.length) vertices frame header marks fresh depth hist)
  have fixed := (marked_tower_original_ENTIRE_fixed_index_ALL_keys_histogram_coefficient
    vertices frame header marks fresh depth hist indexing root colors).2.2
  exact all.trans (congrArg (fun n => n*Factorial
    (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))) fixed.symm)

end OriginalFixedIndexHistogram

public theorem fr486_choose_fixed_fresh (plain sing : Nat) (positive : 0<plain)
    (bounded : sing+1≤plain) :
    Binomial plain (sing+1)*Factorial (sing+1)=
      plain * (Binomial (plain-1) sing * Factorial sing) := by
  apply Nat.eq_of_mul_eq_mul_right (factorial_positive (plain-(sing+1)))
  have remaining : plain-1-sing=plain-(sing+1) := by omega
  have lower := binomial_factorial_identity (plain-1) sing (by omega)
  rw [remaining] at lower
  calc
    _ = Factorial plain := binomial_factorial_identity plain (sing+1) bounded
    _ = plain * Factorial (plain-1) := by
      have next : plain-1+1=plain := by omega
      exact (congrArg Factorial next).symm.trans (by rw [Factorial,next])
    _ = _ := by rw [←lower]; simp only [Nat.mul_assoc]

/-- Literal independent label allocations with the fixed fresh return removed
    from the plain pool. Every child entry color is retained in its own factor. -/
def markedTowerNumericReturnedFixedFreshOrderedLabelFactor {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat :=
  Binomial (plain-1) loop.sing *
    numericSequentialMultinomial (plain-(loop.sing+1)) (loop.children.map (fun row => row.1-row.2.1)) *
    (Binomial marks loop.sigma *
      numericSequentialMultinomial (marks-loop.sigma) (loop.children.map (fun row => row.2.1))) *
    (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod

theorem marked_tower_returned_ENTIRE_fixed_fresh_ordered_label_factor_scaled {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    markedTowerNumericOrderedChildBinomialFactor plain marks (loop.sing+1) loop.sigma loop.children *
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod=
    plain * (markedTowerNumericReturnedFixedFreshOrderedLabelFactor loop *
      (Factorial loop.sing * Factorial loop.sigma)) := by
  have bounded : loop.sing+1≤plain := by have total := loop.plainTotal; omega
  have positive : 0<plain := by omega
  unfold markedTowerNumericOrderedChildBinomialFactor markedTowerNumericReturnedFixedFreshOrderedLabelFactor
  rw [fr486_choose_fixed_fresh plain loop.sing positive bounded]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem marked_tower_returned_ENTIRE_fixed_fresh_ordered_label_factor_quotient {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    (markedTowerNumericOrderedChildBinomialFactor plain marks (loop.sing+1) loop.sigma loop.children *
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod) / plain=
    markedTowerNumericReturnedFixedFreshOrderedLabelFactor loop * (Factorial loop.sing * Factorial loop.sigma) := by
  have positive : 0<plain := by have total := loop.plainTotal; omega
  rw [marked_tower_returned_ENTIRE_fixed_fresh_ordered_label_factor_scaled,
    Nat.mul_div_cancel_left _ positive]

section ReturnedArithmeticFixedIndex
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

noncomputable def markedTowerReturnedArithmeticFixedIndexTerm
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  markedTowerNumericReturnedFixedFreshOrderedLabelFactor loop *
    markedTowerOriginalParentHistogramFixedIndexCoefficient vertices frame header marks fresh (depth+1) hist
      (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop)

/-- An actual arithmetic ordered term now has direct binomial label weights
    and one canonical FULL-key coefficient, with NO profile/indexing divisions. -/
theorem marked_tower_original_ENTIRE_arithmetic_ordered_term_fixed_index_binomial
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticOrderedTerm vertices header fresh marks different unmarked loop depth hist=
      markedTowerReturnedArithmeticFixedIndexTerm vertices header fresh marks different unmarked loop depth hist := by
  let chosen := markedTowerNumericReturnedNativeShape vertices header fresh marks different unmarked loop
  let frame := markedTowerFiniteEntryShapeFrame vertices chosen.val
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  have coefficient := marked_tower_original_ENTIRE_ALL_indexings_fixed_index_factorial
    vertices frame header marks fresh (depth+1) hist indexing chosen.property.1 chosen.property.2
  have arity := marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity
    vertices header fresh marks different unmarked loop
  have counts := congrArg (fun n =>
    markedTowerOriginalParentHistogramFixedIndexCoefficient vertices frame header marks fresh (depth+1) hist indexing *
      Factorial n) arity
  have all := coefficient.trans counts
  unfold markedTowerReturnedArithmeticOrderedTerm markedTowerReturnedArithmeticOriginalNumerator
    markedTowerReturnedArithmeticFixedIndexTerm
  dsimp only
  rw [marked_tower_returned_ENTIRE_fixed_fresh_ordered_label_factor_quotient]
  have swapped := congrArg (fun n : Nat =>
    (markedTowerNumericReturnedFixedFreshOrderedLabelFactor loop * (Factorial loop.sing * Factorial loop.sigma)) * n /
      (Factorial loop.sing * Factorial loop.sigma * Factorial loop.children.length)) all
  refine swapped.trans ?_
  have regroup :
      (markedTowerNumericReturnedFixedFreshOrderedLabelFactor loop * (Factorial loop.sing * Factorial loop.sigma)) *
        (markedTowerOriginalParentHistogramFixedIndexCoefficient vertices frame header marks fresh (depth+1) hist indexing *
          Factorial loop.children.length)=
      (markedTowerNumericReturnedFixedFreshOrderedLabelFactor loop *
        markedTowerOriginalParentHistogramFixedIndexCoefficient vertices frame header marks fresh (depth+1) hist indexing) *
      (Factorial loop.sing * Factorial loop.sigma * Factorial loop.children.length) := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  exact (congrArg (fun n => n /
      (Factorial loop.sing * Factorial loop.sigma * Factorial loop.children.length)) regroup).trans
    (Nat.mul_div_cancel _ (Nat.mul_pos
      (Nat.mul_pos (factorial_positive _) (factorial_positive _)) (factorial_positive _)))

noncomputable def markedTowerReturnedArithmeticFixedIndexOrbitCensus
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  ((markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements.map (fun other =>
    markedTowerReturnedArithmeticFixedIndexTerm vertices header fresh marks different unmarked other.val depth hist)).sum /
    Factorial loop.children.length

theorem marked_tower_original_ENTIRE_fixed_index_ordered_row_orbit_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticFixedIndexOrbitCensus vertices header fresh marks different unmarked loop depth hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist := by
  unfold markedTowerReturnedArithmeticFixedIndexOrbitCensus
  have sums := congrArg List.sum (List.map_congr_left (fun other _ =>
    (marked_tower_original_ENTIRE_arithmetic_ordered_term_fixed_index_binomial
      vertices header fresh marks different unmarked other.val depth hist).symm)
    (l := (markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements))
  exact (congrArg (fun n => n / Factorial loop.children.length) sums).trans
    (marked_tower_original_ENTIRE_cancelled_ordered_row_orbit_census vertices header fresh marks different unmarked loop depth hist)

omit loop in
noncomputable def markedTowerOriginalArithmeticFixedIndexProfileCensus
    (profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  markedTowerReturnedArithmeticFixedIndexOrbitCensus vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist

omit loop in
/-- ALL ordered rows with direct label-binomial weights and canonical FULL
    child indexing give the ENTIRE original graph/SOURCE census and BOTH maps. -/
theorem marked_tower_original_ENTIRE_ALL_fixed_index_binomial_rows_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => markedTowerOriginalArithmeticFixedIndexProfileCensus vertices header fresh marks different unmarked profile depth hist)).sum ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  have classes := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_census
    vertices header fresh marks different unmarked depth hist
  refine ⟨previous.1,previous.2.1,classes.trans ?_,previous.2.2.trans classes.symm⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_fixed_index_ordered_row_orbit_census vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist).symm

/-- The production requirement of a marked vertex in EVERY fat child is
    exactly the arithmetic positive-mark guard, derived from physical stocks. -/
theorem marked_tower_numeric_returned_ENTIRE_fat_mark_guard_iff_child_positive :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) ↔
      ∀ row ∈ loop.children,0<row.2.1 := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let labels := markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop
  constructor
  · intro populated row included
    obtain ⟨k,bounded,same⟩ := List.mem_iff_getElem.mp included
    let i : Fin loop.children.length := ⟨k,bounded⟩
    let slot := labels.forward i
    let cell := subtypeListing vertices (fun a => frame.owner a=slot.val)
    have count : selectionSize cell.elements (fun a => marks a.val)=
        (markedTowerNumericReturnedProfileRow loop i).2.1 :=
      congrArg (fun row : MarkedTowerNumericChildRow => row.2.1)
        (marked_tower_numeric_returned_ENTIRE_entry_shape_child_row_coordinates
          vertices header fresh marks different unmarked loop i)
    obtain ⟨a,marked,owned⟩ := populated slot.val slot.property.2
    have positive := (selection_size_positive_iff_exists cell (fun a => marks a.val)).mpr
      ⟨⟨a,owned⟩,marked⟩
    rw [count] at positive
    exact (congrArg (fun row : MarkedTowerNumericChildRow => 0<row.2.1) same) ▸ positive
  · intro positive q fat
    have nonroot : q≠frame.root := by
      intro same
      obtain ⟨a,b,aa,bb,different⟩ := fat
      rw [same] at aa bb
      exact different ((frame.singletonRoot a aa).trans (frame.singletonRoot b bb).symm)
    let slot : {q : frame.quotient // markedTowerPhysicalChildSlots frame q} := ⟨q,nonroot,fat⟩
    let i := labels.backward slot
    have coordinate : (labels.forward i).val=q := congrArg Subtype.val (labels.right_inverse slot)
    let cell := subtypeListing vertices (fun a => frame.owner a=(labels.forward i).val)
    have count : selectionSize cell.elements (fun a => marks a.val)=
        (markedTowerNumericReturnedProfileRow loop i).2.1 :=
      congrArg (fun row : MarkedTowerNumericChildRow => row.2.1)
        (marked_tower_numeric_returned_ENTIRE_entry_shape_child_row_coordinates
          vertices header fresh marks different unmarked loop i)
    have hit : 0<selectionSize cell.elements (fun a => marks a.val) :=
      count ▸ positive (markedTowerNumericReturnedProfileRow loop i) (List.getElem_mem i.isLt)
    obtain ⟨a,marked⟩ := (selection_size_positive_iff_exists cell (fun a => marks a.val)).mp hit
    exact ⟨a.val,marked,a.property.trans coordinate⟩

/-- Zero-mark fat rows remain in the complete arithmetic domain, and their
    original-child FULL-key coefficient vanishes for a proved physical reason. -/
theorem marked_tower_original_ENTIRE_zero_mark_fat_child_fixed_index_coefficient
    (absent : ∃ row ∈ loop.children,row.2.1=0) (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerOriginalParentHistogramFixedIndexCoefficient vertices frame header marks fresh (depth+1) hist
      (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop)=0 := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  have missing : ¬(∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) := by
    intro populated
    obtain ⟨row,included,zero⟩ := absent
    have positive := (marked_tower_numeric_returned_ENTIRE_fat_mark_guard_iff_child_positive
      vertices header fresh marks different unmarked loop).mp populated row included
    omega
  unfold markedTowerOriginalParentHistogramFixedIndexCoefficient
  have weights : ∀ key : MarkedTowerFiniteNativeFullKey frame,
      ((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks (some fresh) key : Int)*
        (if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
          markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks
            (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop)
            key (depth+1) hist else 0)).toNat=0 := by
    intro key
    rw [ite_eq_right missing,Int.mul_zero]
    rfl
  exact (congrArg List.sum (List.map_congr_left (fun key _ => weights key))).trans
    (sum_map_zero_weights _)

theorem marked_tower_original_ENTIRE_zero_mark_fat_child_arithmetic_term
    (absent : ∃ row ∈ loop.children,row.2.1=0) (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticFixedIndexTerm vertices header fresh marks different unmarked loop depth hist=0 ∧
    markedTowerReturnedArithmeticOrderedTerm vertices header fresh marks different unmarked loop depth hist=0 := by
  have zero : markedTowerReturnedArithmeticFixedIndexTerm vertices header fresh marks different unmarked loop depth hist=0 := by
    unfold markedTowerReturnedArithmeticFixedIndexTerm
    dsimp only
    rw [marked_tower_original_ENTIRE_zero_mark_fat_child_fixed_index_coefficient
      vertices header fresh marks different unmarked loop absent depth hist,Nat.mul_zero]
  exact ⟨zero,(marked_tower_original_ENTIRE_arithmetic_ordered_term_fixed_index_binomial
    vertices header fresh marks different unmarked loop depth hist).trans zero⟩

public theorem fr486_sum_filter_zero {A : Type} (rows : List A) (guard : A → Prop)
    [DecidablePred guard] (weight : A → Nat) (zero : ∀ a ∈ rows,¬guard a → weight a=0) :
    ((rows.filter (fun a => decide (guard a))).map weight).sum=(rows.map weight).sum := by
  induction rows with
  | nil => rfl
  | cons a tail ih =>
    have remaining := ih (fun b included => zero b (List.mem_cons_of_mem a included))
    by_cases hit : guard a
    · simp [hit,remaining]
    · have first := zero a (List.mem_cons_self) hit
      simp [hit,first,remaining]

/-- Every positive-mark ordered row, with the J! division only after its
    entire orbit, gives the same genuine graph census; rejected rows vanish. -/
noncomputable def markedTowerReturnedArithmeticPositiveFixedIndexOrbitCensus
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  (((markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements.filter
    (fun other => decide (∀ row ∈ other.val.children,0<row.2.1))).map (fun other =>
      markedTowerReturnedArithmeticFixedIndexTerm vertices header fresh marks different unmarked other.val depth hist)).sum /
    Factorial loop.children.length

theorem marked_tower_original_ENTIRE_positive_child_fixed_index_orbit_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticPositiveFixedIndexOrbitCensus vertices header fresh marks different unmarked loop depth hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist := by
  have sums := fr486_sum_filter_zero
    (markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements
    (fun other => ∀ row ∈ other.val.children,0<row.2.1)
    (fun other => markedTowerReturnedArithmeticFixedIndexTerm vertices header fresh marks different unmarked other.val depth hist)
    (by
      intro other _ missing
      have absent : ∃ row ∈ other.val.children,row.2.1=0 := by
        apply Classical.byContradiction
        intro none
        apply missing
        intro row included
        have nonzero : row.2.1≠0 := fun zero => none ⟨row,included,zero⟩
        omega
      exact (marked_tower_original_ENTIRE_zero_mark_fat_child_arithmetic_term
        vertices header fresh marks different unmarked other.val absent depth hist).1)
  unfold markedTowerReturnedArithmeticPositiveFixedIndexOrbitCensus
  exact (congrArg (fun n => n / Factorial loop.children.length) sums).trans
    (marked_tower_original_ENTIRE_fixed_index_ordered_row_orbit_census
      vertices header fresh marks different unmarked loop depth hist)

omit loop in
noncomputable def markedTowerOriginalArithmeticPositiveFixedIndexProfileCensus
    (profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (depth : Nat) (hist : Fin (depth+1) → Nat) : Nat :=
  markedTowerReturnedArithmeticPositiveFixedIndexOrbitCensus vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist

omit loop in
/-- BOTH complete recursive SOURCE maps and the ENTIRE original count retain
    ALL positive-mark ordered child rows, direct binomial allocations, ALL FULL
    keys and every minimum-exit histogram, with exact final J! division. -/
theorem marked_tower_original_ENTIRE_ALL_positive_child_binomial_rows_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => markedTowerOriginalArithmeticPositiveFixedIndexProfileCensus vertices header fresh marks different unmarked profile depth hist)).sum ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  have classes := marked_tower_original_ENTIRE_independent_arithmetic_ALL_profiles_census
    vertices header fresh marks different unmarked depth hist
  refine ⟨previous.1,previous.2.1,classes.trans ?_,previous.2.2.trans classes.symm⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact (marked_tower_original_ENTIRE_positive_child_fixed_index_orbit_census vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist).symm

end ReturnedArithmeticFixedIndex
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Independently ordered numeric FULL child signatures, including the last
    mandatory stratum and every preceding minimum-exit stratum. -/
abbrev MarkedTowerOrderedNumericChildFullSignatures {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) :=
  ∀ i : Fin loop.children.length,Fin (depth+1) → Fin ((markedTowerNumericReturnedProfileRow loop i).1+2)

noncomputable def markedTowerOrderedNumericChildFullSignaturesListing {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) :
    FiniteListing (MarkedTowerOrderedNumericChildFullSignatures loop depth) :=
  generalPiListing (finListing loop.children.length) (fun i => generalPiListing (finListing (depth+1))
    (fun _ => finListing ((markedTowerNumericReturnedProfileRow loop i).1+2)))

noncomputable def markedTowerOrderedNumericSignatureHardResidual {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) : Nat :=
  let prefixCount := fun j : Fin depth => ((finListing loop.children.length).elements.map
    (fun i => (signatures i j.castSucc).val)).sum
  if ∀ j,prefixCount j≤hist j then
    numericColorPopulationCoefficient hard (finListing depth).elements (fun j => hist j-prefixCount j)
  else 0

noncomputable def markedTowerOrderedNumericSignatureLiftProduct {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat)
    (inputs : Fin loop.children.length → Nat×Bool)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) : Int :=
  ((finListing loop.children.length).elements.map (fun i =>
    let signature := fun j => (signatures i j).val
    let inherited := markedTowerFullExitSignaturePrefix depth signature
    if (0<inherited ↔ (inputs i).2=true) then
      standaloneSelfcoreLift (inputs i).1 inherited (signature (Fin.last depth)) else 0)).prod

noncomputable def markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (inputs : Fin loop.children.length → Nat×Bool) : Int :=
  ((markedTowerOrderedNumericChildFullSignaturesListing loop depth).elements.map (fun signatures =>
    ((finListing loop.children.length).elements.map (fun i =>
      let row := markedTowerNumericReturnedProfileRow loop i
      ((if row.2.2 then row.2.1 else 1)*
        markedTowerNumericMixedEntryReturnedSignatureCount row.1 row.2.1 row.2.2 depth
          (fun j => (signatures i j).val) : Int))).prod *
    ((markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
      markedTowerOrderedNumericSignatureLiftProduct loop depth inputs signatures))).sum

def markedTowerOrderedNumericParentSize {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat :=
  loop.sing+loop.sigma+loop.children.length+1

abbrev MarkedTowerOrderedNumericFullKey {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :=
  LevelChildDegreeWord (markedTowerOrderedNumericParentSize loop) loop.children.length ×
    Fin (markedTowerOrderedNumericParentSize loop+1)

def markedTowerOrderedNumericFullKeyListing {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : FiniteListing (MarkedTowerOrderedNumericFullKey loop) :=
  levelReturnNativeNamedKeyListing (markedTowerOrderedNumericParentSize loop) loop.children.length

def markedTowerOrderedNumericFullKeyNativeCoefficient {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (key : MarkedTowerOrderedNumericFullKey loop) : Nat :=
  levelRefinedNativeNamedChildCoefficient (markedTowerOrderedNumericParentSize loop) loop.sigma loop.children.length true key.1 key.2.val

def markedTowerOrderedNumericFullKeySourceInputs {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (key : MarkedTowerOrderedNumericFullKey loop)
    (i : Fin loop.children.length) : Nat×Bool :=
  ((key.1 i).1.val-bitValue (key.1 i).2,(key.1 i).2)

/-- Equality of dimensions transports literal FULL words without changing any
    degree, shot bit or total fresh-return column count. -/
def markedTowerFullKeyEqualDimensionsLabels (first second children otherChildren : Nat)
    (size : first=second) (arity : children=otherChildren) :
    LabelIso (LevelChildDegreeWord first children × Fin (first+1))
      (LevelChildDegreeWord second otherChildren × Fin (second+1)) := by
  cases size
  cases arity
  exact LabelIso.identity _

theorem marked_tower_FULL_key_equal_dimensions_entry_coordinates
    (first second children otherChildren : Nat) (size : first=second) (arity : children=otherChildren)
    (key : LevelChildDegreeWord first children × Fin (first+1)) (i : Fin otherChildren) :
    let target := (markedTowerFullKeyEqualDimensionsLabels first second children otherChildren size arity).forward key
    ((target.1 i).1.val,(target.1 i).2)=
      ((key.1 ((finLabelIso arity.symm).forward i)).1.val,(key.1 ((finLabelIso arity.symm).forward i)).2) := by
  cases size
  cases arity
  rfl

theorem marked_tower_FULL_key_equal_dimensions_hard_return_population
    (first second children otherChildren : Nat) (size : first=second) (arity : children=otherChildren)
    (key : LevelChildDegreeWord first children × Fin (first+1)) :
    let target := (markedTowerFullKeyEqualDimensionsLabels first second children otherChildren size arity).forward key
    target.2.val-levelChildDegreeWordShots target.1=key.2.val-levelChildDegreeWordShots key.1 := by
  cases size
  cases arity
  rfl

theorem marked_tower_FULL_key_equal_dimensions_native_M_coefficient
    (first second children otherChildren mu otherMu : Nat)
    (size : first=second) (arity : children=otherChildren) (marked : mu=otherMu)
    (key : LevelChildDegreeWord first children × Fin (first+1)) :
    levelRefinedNativeNamedChildCoefficient first mu children true key.1 key.2.val=
      let target := (markedTowerFullKeyEqualDimensionsLabels first second children otherChildren size arity).forward key
      levelRefinedNativeNamedChildCoefficient second otherMu otherChildren true target.1 target.2.val := by
  cases size
  cases arity
  cases marked
  rfl

section ActualOrderedSignatures
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

noncomputable def markedTowerNumericReturnedFatChildLabels :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    LabelIso (Fin loop.children.length) {q : frame.quotient // MarkedTowerPhysicalCellFat frame q} := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let slots := markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop
  exact {
    forward := fun i => ⟨(slots.forward i).val,(slots.forward i).property.2⟩
    backward := fun q => slots.backward ⟨q.val,
      marked_tower_physical_ENTIRE_fat_cell_nonroot frame q.val q.property,q.property⟩
    left_inverse := slots.left_inverse
    right_inverse := fun q => Subtype.ext (congrArg
      (fun r : {q : frame.quotient // markedTowerPhysicalChildSlots frame q} => r.val) (slots.right_inverse _)) }

theorem marked_tower_numeric_returned_ENTIRE_fat_child_row_coordinates
    (i : Fin loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let q := (markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop).forward i
    let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
    (cell.elements.length,selectionSize cell.elements (fun a => marks a.val),decide (marks (frame.entry q.val)))=
      markedTowerNumericReturnedProfileRow loop i :=
  marked_tower_numeric_returned_ENTIRE_entry_shape_child_row_coordinates vertices header fresh marks different unmarked loop i

public theorem fr487_option_length {A : Type} (vertices : FiniteListing A) :
    (optionListing vertices).elements.length=vertices.elements.length+1 := by
  change (uniqueList (none::vertices.elements.map some)).length=_
  have nodup : (none::vertices.elements.map some).Nodup :=
    List.nodup_cons.mpr ⟨by simp,nodup_map_on vertices.nodup (fun _ _ _ _ same => Option.some.inj same)⟩
  rw [uniqueList_eq_of_nodup nodup,List.length_cons,List.length_map]

theorem marked_tower_numeric_returned_ENTIRE_child_signature_bound
    (i : Fin loop.children.length) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let q := (markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop).forward i
    (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val))).elements.length+1=
      (markedTowerNumericReturnedProfileRow loop i).1+2 := by
  dsimp only
  rw [fr487_option_length]
  have size := congrArg (fun row : MarkedTowerNumericChildRow => row.1)
    (marked_tower_numeric_returned_ENTIRE_fat_child_row_coordinates vertices header fresh marks different unmarked loop i)
  dsimp only at size
  rw [size]

noncomputable def markedTowerNumericReturnedOrderedFullSignatureLabels (depth : Nat) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    LabelIso (MarkedTowerFiniteIndependentALLChildFullSignatures vertices frame depth)
      (MarkedTowerOrderedNumericChildFullSignatures loop depth) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let slots := markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop
  exact (dependentPiReindexLabels slots
    (fun q => MarkedTowerFiniteIndependentChildFullSignature vertices frame depth q)).trans
    (dependentPiFiberwiseLabels
      (fun i => MarkedTowerFiniteIndependentChildFullSignature vertices frame depth (slots.forward i))
      (fun i => Fin (depth+1) → Fin ((markedTowerNumericReturnedProfileRow loop i).1+2))
      (fun i => dependentPiFiberwiseLabels _ _ (fun _ => finLabelIso
        (marked_tower_numeric_returned_ENTIRE_child_signature_bound vertices header fresh marks different unmarked loop i))))

theorem marked_tower_numeric_returned_ENTIRE_ordered_signature_forward_coordinates
    (depth : Nat)
    (signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices
      (markedTowerFiniteEntryShapeFrame vertices
        (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)) depth)
    (i : Fin loop.children.length) (j : Fin (depth+1)) :
    ((markedTowerNumericReturnedOrderedFullSignatureLabels vertices header fresh marks different unmarked loop depth).forward signatures i j).val=
      (signatures ((markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop).forward i) j).val := rfl

noncomputable def markedTowerNumericReturnedOrderedSourceInputs :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    MarkedTowerFiniteNativeFullKey frame → Fin loop.children.length → Nat×Bool :=
  fun key i =>
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    let q := (markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop).forward i
    let index := (markedTowerPhysicalNativeFatChildIndexLabels frame
      (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop)).backward q
    ((key.1 index).1.val-bitValue (key.1 index).2,(key.1 index).2)

theorem marked_tower_numeric_returned_ENTIRE_ordered_signature_hard_residual
    (depth : Nat) (hist : Fin depth → Nat)
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)))
    (signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices
      (markedTowerFiniteEntryShapeFrame vertices
        (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)) depth) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerFiniteIndependentSignatureHardResidual vertices frame key depth hist signatures=
      markedTowerOrderedNumericSignatureHardResidual loop depth hist (key.2.val-levelChildDegreeWordShots key.1)
        ((markedTowerNumericReturnedOrderedFullSignatureLabels vertices header fresh marks different unmarked loop depth).forward signatures) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let slots := markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop
  let labels := markedTowerNumericReturnedOrderedFullSignatureLabels vertices header fresh marks different unmarked loop depth
  have sums : (fun j : Fin depth => ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => (signatures q j.castSucc).val)).sum)=
      (fun j : Fin depth => ((finListing loop.children.length).elements.map
        (fun i => (labels.forward signatures i j.castSucc).val)).sum) := by
    funext j
    exact (weighted_sum_relabel (finListing loop.children.length)
      (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) slots
      (fun i => (labels.forward signatures i j.castSucc).val) (fun q => (signatures q j.castSucc).val)
      (fun _ => rfl)).symm
  unfold markedTowerFiniteIndependentSignatureHardResidual markedTowerOrderedNumericSignatureHardResidual
  dsimp only
  have guards := congrArg (fun f : Fin depth → Nat => ∀ j,f j≤hist j) sums
  by_cases populated : ∀ j : Fin depth,
      ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
        (fun q => (signatures q j.castSucc).val)).sum≤hist j
  · rw [ite_eq_left populated,ite_eq_left (Eq.mp guards populated)]
    exact congrArg (fun f : Fin depth → Nat =>
      numericColorPopulationCoefficient (key.2.val-levelChildDegreeWordShots key.1)
        (finListing depth).elements (fun j => hist j-f j)) sums
  · rw [ite_eq_right populated,ite_eq_right (fun hit => populated (Eq.mpr guards hit))]

theorem marked_tower_numeric_returned_ENTIRE_ordered_signature_lift_product
    (depth : Nat)
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)))
    (signatures : MarkedTowerFiniteIndependentALLChildFullSignatures vertices
      (markedTowerFiniteEntryShapeFrame vertices
        (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)) depth) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerFiniteIndependentSignatureLiftProduct vertices frame
      (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop) key depth signatures=
      markedTowerOrderedNumericSignatureLiftProduct loop depth
        (markedTowerNumericReturnedOrderedSourceInputs vertices header fresh marks different unmarked loop key)
        ((markedTowerNumericReturnedOrderedFullSignatureLabels vertices header fresh marks different unmarked loop depth).forward signatures) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let slots := markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop
  unfold markedTowerFiniteIndependentSignatureLiftProduct markedTowerOrderedNumericSignatureLiftProduct
  exact (weighted_product_relabel_integer (finListing loop.children.length)
    (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) slots _ _ (fun _ => rfl)).symm

/-- The FULL physical child convolution is the independently enumerated
    ordered numeric signature convolution, with the actual production entry
    convention, hard histogram residual and every prefix/last scalar lift. -/
theorem marked_tower_original_ENTIRE_mixed_entry_convolution_ordered_numeric_signatures
    (depth : Nat) (hist : Fin depth → Nat)
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop))) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerNumericMixedEntryChildSignatureHistogramConvolution vertices frame marks
      (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop) key depth hist=
      markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution loop depth hist
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerNumericReturnedOrderedSourceInputs vertices header fresh marks different unmarked loop key) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let slots := markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop
  let labels := markedTowerNumericReturnedOrderedFullSignatureLabels vertices header fresh marks different unmarked loop depth
  unfold markedTowerNumericMixedEntryChildSignatureHistogramConvolution markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution
  apply weighted_sum_relabel_integer
    (markedTowerFiniteIndependentALLChildFullSignaturesListing vertices frame depth)
    (markedTowerOrderedNumericChildFullSignaturesListing loop depth) labels
  intro signatures
  have products :
      ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map (fun q =>
        let cell := subtypeListing vertices (fun a => frame.owner a=q.val)
        ((if decide (marks (frame.entry q.val)) then selectionSize cell.elements (fun a => marks a.val) else 1)*
          markedTowerNumericMixedEntryReturnedSignatureCount cell.elements.length
            (selectionSize cell.elements (fun a => marks a.val)) (decide (marks (frame.entry q.val))) depth
            (fun j => (signatures q j).val) : Int))).prod=
      ((finListing loop.children.length).elements.map (fun i =>
        let row := markedTowerNumericReturnedProfileRow loop i
        ((if row.2.2 then row.2.1 else 1)*
          markedTowerNumericMixedEntryReturnedSignatureCount row.1 row.2.1 row.2.2 depth
            (fun j => (labels.forward signatures i j).val) : Int))).prod := by
    apply Eq.symm
    apply weighted_product_relabel_integer (finListing loop.children.length)
      (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) slots
    intro i
    exact (congrArg (fun row : MarkedTowerNumericChildRow =>
      ((if row.2.2 then row.2.1 else 1)*
        markedTowerNumericMixedEntryReturnedSignatureCount row.1 row.2.1 row.2.2 depth
          (fun j => (signatures (slots.forward i) j).val) : Int))
      (marked_tower_numeric_returned_ENTIRE_fat_child_row_coordinates vertices header fresh marks different unmarked loop i)).symm
  rw [products,
    marked_tower_numeric_returned_ENTIRE_ordered_signature_hard_residual vertices header fresh marks different unmarked loop,
    marked_tower_numeric_returned_ENTIRE_ordered_signature_lift_product vertices header fresh marks different unmarked loop]

public theorem fr487_ordinal_row_map {A B : Type} (rows : List A) (read : A → B) :
    ((finListing rows.length).elements.map (fun i => read (rows[i.val]'i.isLt)))=rows.map read := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length]
  · intro k first second
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast]

theorem marked_tower_numeric_returned_ENTIRE_ordered_entry_population_product :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    ((subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)).elements.map
      (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)).prod=
      (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let slots := markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop
  have products := weighted_product_relabel (finListing loop.children.length)
    (subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)) slots
    (fun i => let row := markedTowerNumericReturnedProfileRow loop i
      if row.2.2 then row.2.1 else row.1-row.2.1)
    (fun q => markedTowerPhysicalEntryColorChoiceCount vertices frame marks q.val)
    (by
      intro i
      have params := congrArg (fun row : MarkedTowerNumericChildRow =>
        if row.2.2 then row.2.1 else row.1-row.2.1)
        (marked_tower_numeric_returned_ENTIRE_fat_child_row_coordinates vertices header fresh marks different unmarked loop i)
      exact params.symm.trans
        (marked_tower_physical_ENTIRE_entry_color_choice_state_parameters vertices frame marks (slots.forward i).val).symm)
  have rows := fr487_ordinal_row_map loop.children (fun row : MarkedTowerNumericChildRow =>
    if row.2.2 then row.2.1 else row.1-row.2.1)
  exact products.symm.trans (congrArg List.prod rows)

theorem marked_tower_original_ENTIRE_child_entry_population_scaled_ordered_numeric_convolution
    (depth : Nat) (hist : Fin depth → Nat)
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop))) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    (((loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod : Nat) : Int)*
      markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks
        (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop) key depth hist=
      markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution loop depth hist
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerNumericReturnedOrderedSourceInputs vertices header fresh marks different unmarked loop key) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  have mixed := marked_tower_original_ENTIRE_child_signature_convolution_mixed_entry_product vertices frame marks
    (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop) key depth hist
  have entries := marked_tower_numeric_returned_ENTIRE_ordered_entry_population_product vertices header fresh marks different unmarked loop
  have scaled := congrArg (fun n : Nat => (n : Int)*markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks
    (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop) key depth hist) entries.symm
  exact scaled.trans (mixed.trans (marked_tower_original_ENTIRE_mixed_entry_convolution_ordered_numeric_signatures
    vertices header fresh marks different unmarked loop depth hist key))

theorem marked_tower_numeric_returned_ENTIRE_parent_FULL_key_dimensions :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    frame.vertices.elements.length-1=markedTowerOrderedNumericParentSize loop ∧
    selectionSize frame.vertices.elements (markedTowerPhysicalSingletonSlots frame marks)=loop.sigma ∧
    selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)=loop.children.length := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let slots := markedTowerNumericReturnedEntrySlotLabels vertices header fresh marks different unmarked loop
  have lengths := bijection_listing_length (markedTowerNumericReturnedProfileSlotListing loop) frame.vertices
    slots.forward slots.backward slots.left_inverse slots.right_inverse
  have rowlength : (markedTowerNumericReturnedProfileSlotListing loop).elements.length=
      loop.sing+loop.sigma+loop.children.length+2 := by
    unfold markedTowerNumericReturnedProfileSlotListing
    rw [fr487_option_length,fr487_option_length]
    simp only [sumListing,List.length_append,List.length_map,fin_listing_length]
    omega
  refine ⟨?_,?_,marked_tower_numeric_returned_ENTIRE_entry_shape_child_arity vertices header fresh marks different unmarked loop⟩
  · unfold markedTowerOrderedNumericParentSize
    rw [←lengths,rowlength]
    omega
  · apply (marked_tower_physical_ENTIRE_own_mark_color_literal_sigma vertices frame marks).symm.trans
    exact marked_tower_numeric_returned_ENTIRE_entry_shape_own_color_populations vertices header fresh marks different unmarked loop true

noncomputable def markedTowerNumericReturnedOrderedFullKeyLabels :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    LabelIso (MarkedTowerFiniteNativeFullKey frame) (MarkedTowerOrderedNumericFullKey loop) :=
  let dims := marked_tower_numeric_returned_ENTIRE_parent_FULL_key_dimensions vertices header fresh marks different unmarked loop
  markedTowerFullKeyEqualDimensionsLabels _ _ _ _ dims.1 dims.2.2

theorem marked_tower_numeric_returned_ENTIRE_ordered_native_M_coefficient
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop))) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks (some fresh) key=
      markedTowerOrderedNumericFullKeyNativeCoefficient loop
        ((markedTowerNumericReturnedOrderedFullKeyLabels vertices header fresh marks different unmarked loop).forward key) := by
  have dims := marked_tower_numeric_returned_ENTIRE_parent_FULL_key_dimensions vertices header fresh marks different unmarked loop
  exact marked_tower_FULL_key_equal_dimensions_native_M_coefficient _ _ _ _ _ _ dims.1 dims.2.2 dims.2.1 key


theorem marked_tower_numeric_returned_ENTIRE_ordered_source_inputs
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop))) :
    markedTowerNumericReturnedOrderedSourceInputs vertices header fresh marks different unmarked loop key=
      markedTowerOrderedNumericFullKeySourceInputs loop
        ((markedTowerNumericReturnedOrderedFullKeyLabels vertices header fresh marks different unmarked loop).forward key) := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let dims := marked_tower_numeric_returned_ENTIRE_parent_FULL_key_dimensions vertices header fresh marks different unmarked loop
  let slots := markedTowerNumericReturnedChildSlotLabels vertices header fresh marks different unmarked loop
  funext i
  have index :
      (markedTowerPhysicalNativeFatChildIndexLabels frame
        (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop)).backward
          ((markedTowerNumericReturnedFatChildLabels vertices header fresh marks different unmarked loop).forward i)=
      (finLabelIso dims.2.2.symm).forward i := by
    change (finLabelIso dims.2.2).backward (slots.backward (slots.forward i))=_
    rw [slots.left_inverse]
    rfl
  have coords := marked_tower_FULL_key_equal_dimensions_entry_coordinates _ _ _ _ dims.1 dims.2.2 key i
  have inputs := congrArg (fun pair : Nat×Bool => (pair.1-bitValue pair.2,pair.2)) coords
  unfold markedTowerNumericReturnedOrderedSourceInputs
  dsimp only
  rw [index]
  exact inputs.symm

theorem marked_tower_numeric_returned_ENTIRE_ordered_hard_return_population
    (key : MarkedTowerFiniteNativeFullKey (markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop))) :
    let target := (markedTowerNumericReturnedOrderedFullKeyLabels vertices header fresh marks different unmarked loop).forward key
    key.2.val-levelChildDegreeWordShots key.1=target.2.val-levelChildDegreeWordShots target.1 := by
  have dims := marked_tower_numeric_returned_ENTIRE_parent_FULL_key_dimensions vertices header fresh marks different unmarked loop
  exact (marked_tower_FULL_key_equal_dimensions_hard_return_population _ _ _ _ dims.1 dims.2.2 key).symm

end ActualOrderedSignatures

/-- Natural label allocation only; entry designation is inside the actual
    mixed-entry child signature coefficient. -/
def markedTowerNumericReturnedOrderedAllocationFactor {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat :=
  Binomial (plain-1) loop.sing *
    numericSequentialMultinomial (plain-(loop.sing+1)) (loop.children.map (fun row => row.1-row.2.1)) *
    (Binomial marks loop.sigma *
      numericSequentialMultinomial (marks-loop.sigma) (loop.children.map (fun row => row.2.1)))

def markedTowerNumericReturnedOrderedEntryPopulation {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat :=
  (loop.children.map (fun row => if row.2.2 then row.2.1 else row.1-row.2.1)).prod

theorem marked_tower_numeric_returned_ENTIRE_label_factor_allocation_entry_split {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :
    markedTowerNumericReturnedFixedFreshOrderedLabelFactor loop=
      markedTowerNumericReturnedOrderedAllocationFactor loop*markedTowerNumericReturnedOrderedEntryPopulation loop := rfl

noncomputable def markedTowerOrderedNumericFULLKeySignatureCoefficient {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((markedTowerOrderedNumericFullKeyListing loop).elements.map (fun key =>
    ((markedTowerOrderedNumericFullKeyNativeCoefficient loop key : Int)*
      (if ∀ row ∈ loop.children,0<row.2.1 then
        markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution loop depth hist
          (key.2.val-levelChildDegreeWordShots key.1)
          (markedTowerOrderedNumericFullKeySourceInputs loop key) else 0)).toNat)).sum

noncomputable def markedTowerReturnedNumericFULLKeySignatureTerm {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  markedTowerNumericReturnedOrderedAllocationFactor loop*markedTowerOrderedNumericFULLKeySignatureCoefficient loop depth hist

public theorem fr487_nat_scale_integer_toNat (n : Nat) (z : Int) :
    ((n : Int)*z).toNat=n*z.toNat := by
  cases z with
  | ofNat k =>
    change ((n : Int)*(k : Int)).toNat=n*k
    rw [←Int.natCast_mul,Int.toNat_natCast]
  | negSucc k =>
    change ((n : Int)*(-(k+1 : Nat) : Int)).toNat=n*0
    rw [Int.mul_neg,←Int.natCast_mul,Int.toNat_neg_natCast,Nat.mul_zero]


section NumericFULLKeyCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_original_ENTIRE_entry_scaled_fixed_coefficient_numeric_FULL_keys
    (depth : Nat) (hist : Fin depth → Nat) :
    let frame := markedTowerFiniteEntryShapeFrame vertices
      (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
    markedTowerNumericReturnedOrderedEntryPopulation loop*
      markedTowerOriginalParentHistogramFixedIndexCoefficient vertices frame header marks fresh depth hist
        (markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop)=
      markedTowerOrderedNumericFULLKeySignatureCoefficient loop depth hist := by
  let frame := markedTowerFiniteEntryShapeFrame vertices
    (markedTowerNumericReturnedEntryShape vertices header fresh marks different unmarked loop)
  let indexing := markedTowerNumericReturnedChildIndexing vertices header fresh marks different unmarked loop
  let labels := markedTowerNumericReturnedOrderedFullKeyLabels vertices header fresh marks different unmarked loop
  let entry := markedTowerNumericReturnedOrderedEntryPopulation loop
  have guards : (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q)=
      (∀ row ∈ loop.children,0<row.2.1) :=
    propext (marked_tower_numeric_returned_ENTIRE_fat_mark_guard_iff_child_positive vertices header fresh marks different unmarked loop)
  have weights : ∀ key : MarkedTowerFiniteNativeFullKey frame,
      entry*((markedTowerFiniteReturnedFULLKeyNativeCoefficient frame marks (some fresh) key : Int)*
        (if (∀ q,MarkedTowerPhysicalCellFat frame q → ∃ a,marks a ∧ frame.owner a=q) then
          markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist else 0)).toNat=
      ((markedTowerOrderedNumericFullKeyNativeCoefficient loop (labels.forward key) : Int)*
        (if ∀ row ∈ loop.children,0<row.2.1 then
          markedTowerOrderedNumericMixedEntrySignatureHistogramConvolution loop depth hist
            ((labels.forward key).2.val-levelChildDegreeWordShots (labels.forward key).1)
            (markedTowerOrderedNumericFullKeySourceInputs loop (labels.forward key)) else 0)).toNat := by
    intro key
    have scaled := marked_tower_original_ENTIRE_child_entry_population_scaled_ordered_numeric_convolution
      vertices header fresh marks different unmarked loop depth hist key
    change (entry : Int)*markedTowerOriginalChildSignatureHistogramConvolution vertices frame marks indexing key depth hist=_ at scaled
    rw [marked_tower_numeric_returned_ENTIRE_ordered_hard_return_population vertices header fresh marks different unmarked loop key,
      marked_tower_numeric_returned_ENTIRE_ordered_source_inputs vertices header fresh marks different unmarked loop key] at scaled
    rw [←fr487_nat_scale_integer_toNat]
    apply congrArg Int.toNat
    rw [guards]
    by_cases positive : ∀ row ∈ loop.children,0<row.2.1
    · rw [ite_eq_left positive,ite_eq_left positive,Int.mul_left_comm,scaled,
        marked_tower_numeric_returned_ENTIRE_ordered_native_M_coefficient vertices header fresh marks different unmarked loop key]
    · rw [ite_eq_right positive,ite_eq_right positive,Int.mul_zero,Int.mul_zero,Int.mul_zero]
  unfold markedTowerOriginalParentHistogramFixedIndexCoefficient markedTowerOrderedNumericFULLKeySignatureCoefficient
  exact (sum_map_mul_left_nat
    (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
      (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame))).elements entry _).symm.trans
    (weighted_sum_relabel
      (levelReturnNativeNamedKeyListing (frame.vertices.elements.length-1)
        (selectionSize frame.vertices.elements (markedTowerPhysicalChildSlots frame)))
      (markedTowerOrderedNumericFullKeyListing loop) labels _ _ weights)

/-- The entire returned arithmetic term has numeric ALL FULL keys, independently
    ordered FULL signatures and the literal mixed-entry child counts. -/
theorem marked_tower_original_ENTIRE_fixed_index_term_ordered_numeric_FULL_signatures
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticFixedIndexTerm vertices header fresh marks different unmarked loop depth hist=
      markedTowerReturnedNumericFULLKeySignatureTerm loop (depth+1) hist := by
  unfold markedTowerReturnedArithmeticFixedIndexTerm markedTowerReturnedNumericFULLKeySignatureTerm
  dsimp only
  rw [marked_tower_numeric_returned_ENTIRE_label_factor_allocation_entry_split,Nat.mul_assoc,
    marked_tower_original_ENTIRE_entry_scaled_fixed_coefficient_numeric_FULL_keys vertices header fresh marks different unmarked loop]


noncomputable def markedTowerReturnedNumericFULLSignatureOrbitCensus {plain count : Nat}
    (word : MarkedTowerNumericReturnedProfileLoop plain count) (rootColor : Bool)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  (((markedTowerReturnedArithmeticHistogramFiberListing word rootColor).elements.filter
    (fun other => decide (∀ row ∈ other.val.children,0<row.2.1))).map (fun other =>
      markedTowerReturnedNumericFULLKeySignatureTerm other.val depth hist)).sum / Factorial word.children.length

noncomputable def markedTowerReturnedNumericFULLSignatureProfileCensus {plain count : Nat} {rootColor : Bool}
    (profile : MarkedTowerReturnedArithmeticProfiles plain count rootColor)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  markedTowerReturnedNumericFULLSignatureOrbitCensus (Classical.choose profile.property) rootColor depth hist

theorem marked_tower_original_ENTIRE_ordered_numeric_FULL_signature_orbit_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedArithmeticPositiveFixedIndexOrbitCensus vertices header fresh marks different unmarked loop depth hist=
      markedTowerReturnedNumericFULLSignatureOrbitCensus loop (decide (marks header)) (depth+1) hist := by
  unfold markedTowerReturnedArithmeticPositiveFixedIndexOrbitCensus markedTowerReturnedNumericFULLSignatureOrbitCensus
  apply congrArg (fun n => n / Factorial loop.children.length)
  apply congrArg List.sum
  apply List.map_congr_left
  intro other _
  exact marked_tower_original_ENTIRE_fixed_index_term_ordered_numeric_FULL_signatures
    vertices header fresh marks different unmarked other.val depth hist

omit loop in
include different unmarked in
/-- BOTH protected recursive graph/SOURCE maps now have the ENTIRE scalar
    census in numeric ALL FULL keys and ordered FULL child signatures. No
    physical frame, entry allocation or signature occurs in the right census. -/
theorem marked_tower_original_ENTIRE_ALL_numeric_FULL_key_signatures_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist)).sum ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_ALL_positive_child_binomial_rows_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  refine ⟨previous.1,previous.2.1,previous.2.2.1.trans ?_,previous.2.2.2⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact marked_tower_original_ENTIRE_ordered_numeric_FULL_signature_orbit_census
    vertices header fresh marks different unmarked
    (markedTowerIndependentArithmeticProfileLoop vertices header marks profile) depth hist

end NumericFULLKeyCensus
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

/-- Literal positive-fat-child term of the independent ordered integer loop.
    Rejected rows stay in that loop and contribute zero. -/
noncomputable def markedTowerReturnedNumericPositiveFULLSignatureTerm {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if ∀ row ∈ loop.children,0<row.2.1 then
    markedTowerReturnedNumericFULLKeySignatureTerm loop depth hist else 0

noncomputable def markedTowerReturnedNumericProfileChildArity {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerReturnedArithmeticProfiles plain marks rootColor) : Nat :=
  (Classical.choose profile.property).children.length

noncomputable def markedTowerReturnedNumericFULLSignatureProfileNumerator {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerReturnedArithmeticProfiles plain marks rootColor)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
    (fun other => markedTowerReturnedNumericPositiveFULLSignatureTerm other.val depth hist)).sum

/-- Every entire J-row group is summed before its child-naming division.
    There are no histogram-class representatives in this arithmetic census. -/
noncomputable def markedTowerReturnedNumericWholeIntegerLoopCensus
    (plain marks : Nat) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((finListing (plain+marks+1)).elements.map (fun j =>
    ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
      if loop.children.length=j.val then
        markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist else 0)).sum / Factorial j.val)).sum

public theorem fr488_sum_tag_nat {A B : Type} (rows : List A) (tags : FiniteListing B)
    (tag : A → B) (weight : A → Nat) :
    (rows.map weight).sum=(tags.elements.map (fun b =>
      (rows.map (fun a => if tag a=b then weight a else 0)).sum)).sum := by
  have points : ∀ a,weight a=(tags.elements.map (fun b => if tag a=b then weight a else 0)).sum := by
    intro a
    have weights : (fun b => if tag a=b then weight a else 0)=
        (fun b => if b=tag a then weight a else 0) := by
      funext b
      by_cases same : tag a=b
      · subst b; rfl
      · rw [ite_eq_right same,ite_eq_right (Ne.symm same)]
    rw [weights]
    exact (sum_map_single_weight tags.nodup (tag a) (tags.complete _) _).symm
  exact (congrArg List.sum (List.map_congr_left (fun a _ => points a))).trans
    (sum_map_exchange rows tags.elements _)

theorem marked_tower_returned_ENTIRE_numeric_profile_arity_coordinates {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerReturnedArithmeticProfiles plain marks rootColor)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (same : markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=profile.val) :
    loop.children.length=markedTowerReturnedNumericProfileChildArity profile := by
  have histogram := same.trans (Classical.choose_spec profile.property).symm
  exact ((marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation
    loop (Classical.choose profile.property) rootColor).mp histogram).2.2.length_eq

public theorem fr488_stabilizer_histogram {plain marks : Nat}
    (first second : MarkedTowerNumericReturnedProfileLoop plain marks) (rootColor : Bool)
    (same : markedTowerNumericReturnedArithmeticProfileHistogram first rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram second rootColor) :
    markedTowerReturnedArithmeticRowStabilizer first=markedTowerReturnedArithmeticRowStabilizer second := by
  have arity := ((marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation first second rootColor).mp same).2.2.length_eq
  have lengths : (markedTowerReturnedArithmeticHistogramFiberListing first rootColor).elements.length=
      (markedTowerReturnedArithmeticHistogramFiberListing second rootColor).elements.length := by
    unfold markedTowerReturnedArithmeticHistogramFiberListing
    rw [subtypeListing_length,subtypeListing_length]
    change selectionSize _ (fun loop => markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram first rootColor)=_
    rw [same]
    rfl
  have positive := List.length_pos_of_mem
    ((markedTowerReturnedArithmeticHistogramFiberListing second rootColor).complete ⟨second,rfl⟩)
  have firstCount := marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count first rootColor
  have secondCount := marked_tower_returned_ENTIRE_arithmetic_histogram_fiber_scaled_count second rootColor
  rw [lengths,arity] at firstCount
  exact Nat.eq_of_mul_eq_mul_left positive (firstCount.trans secondCount.symm)

section ActualIntegerLoop
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)
variable (loop : MarkedTowerNumericReturnedProfileLoop
  (markedTowerNumericProperColorPool vertices header marks false).elements.length
  (markedTowerNumericProperColorPool vertices header marks true).elements.length)

theorem marked_tower_original_ENTIRE_numeric_FULL_signature_term_scaled_class
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedNumericFULLKeySignatureTerm loop (depth+1) hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist *
        markedTowerReturnedArithmeticRowStabilizer loop :=
  (marked_tower_original_ENTIRE_fixed_index_term_ordered_numeric_FULL_signatures
    vertices header fresh marks different unmarked loop depth hist).symm.trans
    ((marked_tower_original_ENTIRE_arithmetic_ordered_term_fixed_index_binomial
      vertices header fresh marks different unmarked loop depth hist).symm.trans
      (marked_tower_original_ENTIRE_arithmetic_ordered_term_stabilizer_cancelled
        vertices header fresh marks different unmarked loop depth hist))

include different unmarked in
theorem marked_tower_original_ENTIRE_numeric_positive_term_preserves_rejected_rows
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedNumericPositiveFULLSignatureTerm loop (depth+1) hist=
      markedTowerReturnedNumericFULLKeySignatureTerm loop (depth+1) hist := by
  unfold markedTowerReturnedNumericPositiveFULLSignatureTerm
  by_cases positive : ∀ row ∈ loop.children,0<row.2.1
  · rw [ite_eq_left positive]
  · have absent : ∃ row ∈ loop.children,row.2.1=0 := by
      apply Classical.byContradiction
      intro none
      apply positive
      intro row member
      have nonzero : row.2.1≠0 := fun zero => none ⟨row,member,zero⟩
      omega
    rw [ite_eq_right positive]
    exact ((marked_tower_original_ENTIRE_fixed_index_term_ordered_numeric_FULL_signatures
      vertices header fresh marks different unmarked loop depth hist).symm.trans
      (marked_tower_original_ENTIRE_zero_mark_fat_child_arithmetic_term
        vertices header fresh marks different unmarked loop absent depth hist).1).symm

theorem marked_tower_original_ENTIRE_numeric_FULL_signature_ordered_orbit_scaled
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    ((markedTowerReturnedArithmeticHistogramFiberListing loop (decide (marks header))).elements.map
      (fun other => markedTowerReturnedNumericPositiveFULLSignatureTerm other.val (depth+1) hist)).sum=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked loop depth hist *
        Factorial loop.children.length := by
  have weights : ∀ other : MarkedTowerReturnedArithmeticHistogramFiber loop (decide (marks header)),
      markedTowerReturnedNumericPositiveFULLSignatureTerm other.val (depth+1) hist=
      markedTowerNumericReturnedOriginalSignatureCensus vertices header fresh marks different unmarked other.val depth hist *
        markedTowerReturnedArithmeticRowStabilizer loop := by
    intro other
    have scaled := (marked_tower_original_ENTIRE_numeric_positive_term_preserves_rejected_rows
      vertices header fresh marks different unmarked other.val depth hist).trans
      (marked_tower_original_ENTIRE_numeric_FULL_signature_term_scaled_class
        vertices header fresh marks different unmarked other.val depth hist)
    rw [fr488_stabilizer_histogram other.val loop (decide (marks header)) other.property] at scaled
    exact scaled
  exact (congrArg List.sum (List.map_congr_left (fun other _ => weights other))).trans
    (marked_tower_original_ENTIRE_ordered_row_orbit_scaled_census
      vertices header fresh marks different unmarked loop depth hist)

omit loop in
include different unmarked in
theorem marked_tower_original_ENTIRE_numeric_FULL_signature_profile_exact_J_divisibility
    (profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)))
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    markedTowerReturnedNumericFULLSignatureProfileNumerator profile (depth+1) hist=
      markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist *
        Factorial (markedTowerReturnedNumericProfileChildArity profile) := by
  let word := markedTowerIndependentArithmeticProfileLoop vertices header marks profile
  have count := (marked_tower_original_ENTIRE_ordered_numeric_FULL_signature_orbit_census
    vertices header fresh marks different unmarked word depth hist).symm.trans
    (marked_tower_original_ENTIRE_positive_child_fixed_index_orbit_census
      vertices header fresh marks different unmarked word depth hist)
  change markedTowerReturnedNumericFULLSignatureProfileNumerator profile (depth+1) hist=
    markedTowerReturnedNumericFULLSignatureOrbitCensus word (decide (marks header)) (depth+1) hist * Factorial word.children.length
  rw [count]
  exact marked_tower_original_ENTIRE_numeric_FULL_signature_ordered_orbit_scaled
    vertices header fresh marks different unmarked word depth hist


end ActualIntegerLoop

public theorem fr488_profile_weight_fiber {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerReturnedArithmeticProfiles plain marks rootColor)
    (weight : MarkedTowerNumericReturnedProfileLoop plain marks → Nat) :
    ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
      if finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
        markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile then weight loop else 0)).sum=
    ((markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
      (fun other => weight other.val)).sum := by
  have guards : ∀ loop : MarkedTowerNumericReturnedProfileLoop plain marks,
      finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
        markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile ↔
      markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
        markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor := by
    intro loop
    exact ⟨fun same => (congrArg Subtype.val same).trans (Classical.choose_spec profile.property).symm,
      fun same => Subtype.ext (same.trans (Classical.choose_spec profile.property))⟩
  have changed :
      ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
        if finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
          markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile then weight loop else 0)).sum=
      ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
        if markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
          markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor then weight loop else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    exact ite_cond_congr (propext (guards loop))
  exact changed.trans (weighted_subtype_sum (markedTowerReturnedArithmeticLoopListing plain marks)
    (fun loop => markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor) weight).symm

/-- Every complete J-row group is the sum of its complete numeric profile
    numerators; all ordered words and repeated rows are retained. -/
theorem marked_tower_returned_ENTIRE_numeric_integer_J_group_profile_numerators {plain marks : Nat}
    (rootColor : Bool) (j depth : Nat) (hist : Fin depth → Nat) :
    ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
      if loop.children.length=j then markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist else 0)).sum=
    ((markedTowerReturnedArithmeticProfilesListing plain marks rootColor).elements.map (fun profile =>
      if markedTowerReturnedNumericProfileChildArity profile=j then
        markedTowerReturnedNumericFULLSignatureProfileNumerator profile depth hist else 0)).sum := by
  have grouped := fr488_sum_tag_nat (markedTowerReturnedArithmeticLoopListing plain marks).elements
    (markedTowerReturnedArithmeticProfilesListing plain marks rootColor)
    (finiteTagImageTag (fun loop : MarkedTowerNumericReturnedProfileLoop plain marks =>
      markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor))
    (fun loop => if loop.children.length=j then markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist else 0)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  have fiber := fr488_profile_weight_fiber profile
    (fun loop => if loop.children.length=j then markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist else 0)
  refine (Eq.trans ?_ fiber).trans ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    exact ite_cond_congr rfl
  · have arity : ∀ other : MarkedTowerReturnedArithmeticHistogramFiber (Classical.choose profile.property) rootColor,
        other.val.children.length=markedTowerReturnedNumericProfileChildArity profile := by
      intro other
      exact marked_tower_returned_ENTIRE_numeric_profile_arity_coordinates profile other.val
        (other.property.trans (Classical.choose_spec profile.property))
    by_cases same : markedTowerReturnedNumericProfileChildArity profile=j
    · rw [ite_eq_left same]
      unfold markedTowerReturnedNumericFULLSignatureProfileNumerator
      apply congrArg List.sum
      exact List.map_congr_left (fun other _ => by rw [arity other,ite_eq_left same])
    · rw [ite_eq_right same]
      have weights :
          ((markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
            (fun other => if other.val.children.length=j then markedTowerReturnedNumericPositiveFULLSignatureTerm other.val depth hist else 0)).sum=
          ((markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
            (fun _ => (0 : Nat))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro other _
        rw [arity other,ite_eq_right same]
      exact weights.trans (sum_map_zero_weights _)

noncomputable def markedTowerReturnedNumericProfileChildArityLabel {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerReturnedArithmeticProfiles plain marks rootColor) : Fin (plain+marks+1) :=
  ⟨markedTowerReturnedNumericProfileChildArity profile,by
    have bound := (marked_tower_returned_ENTIRE_arithmetic_loop_bounds (Classical.choose profile.property)).2.2.1
    change (Classical.choose profile.property).children.length<plain+marks+1
    omega⟩

section ActualWholeIntegerCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

include different unmarked in
theorem marked_tower_original_ENTIRE_numeric_integer_J_group_exact_factorial_division
    (j depth : Nat) (hist : Fin (depth+1) → Nat) :
    ((markedTowerReturnedArithmeticLoopListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length).elements.map (fun loop =>
      if loop.children.length=j then markedTowerReturnedNumericPositiveFULLSignatureTerm loop (depth+1) hist else 0)).sum / Factorial j=
    ((markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map (fun profile =>
      if markedTowerReturnedNumericProfileChildArity profile=j then
        markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist else 0)).sum := by
  have grouped := marked_tower_returned_ENTIRE_numeric_integer_J_group_profile_numerators
    (plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length)
    (marks := (markedTowerNumericProperColorPool vertices header marks true).elements.length)
    (decide (marks header)) j (depth+1) hist
  have weights : ∀ profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)),
      (if markedTowerReturnedNumericProfileChildArity profile=j then
        markedTowerReturnedNumericFULLSignatureProfileNumerator profile (depth+1) hist else 0)=
      (if markedTowerReturnedNumericProfileChildArity profile=j then
        markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist else 0)*Factorial j := by
    intro profile
    by_cases same : markedTowerReturnedNumericProfileChildArity profile=j
    · rw [ite_eq_left same,ite_eq_left same,
        marked_tower_original_ENTIRE_numeric_FULL_signature_profile_exact_J_divisibility vertices header fresh marks different unmarked,same]
    · rw [ite_eq_right same,ite_eq_right same,Nat.zero_mul]
  have scaled := grouped.trans ((congrArg List.sum (List.map_congr_left (fun profile _ => weights profile))).trans
    (sum_map_mul_right_nat
      (markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements
      (Factorial j) _))
  rw [scaled,Nat.mul_div_cancel _ (factorial_positive _)]

include different unmarked in
theorem marked_tower_original_ENTIRE_numeric_ALL_profiles_whole_integer_loop
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    ((markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
      (fun profile => markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist)).sum=
    markedTowerReturnedNumericWholeIntegerLoopCensus
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (depth+1) hist := by
  have grouped := fr488_sum_tag_nat
    (markedTowerReturnedArithmeticProfilesListing
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements
    (finListing ((markedTowerNumericProperColorPool vertices header marks false).elements.length+
      (markedTowerNumericProperColorPool vertices header marks true).elements.length+1))
    markedTowerReturnedNumericProfileChildArityLabel
    (fun profile => markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist)
  refine grouped.trans ?_
  unfold markedTowerReturnedNumericWholeIntegerLoopCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have guards : ∀ profile : MarkedTowerReturnedArithmeticProfiles
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header)),
      (markedTowerReturnedNumericProfileChildArityLabel profile=j)=
      (markedTowerReturnedNumericProfileChildArity profile=j.val) := by
    intro profile
    exact propext Fin.ext_iff
  have changed :
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => if markedTowerReturnedNumericProfileChildArityLabel profile=j then
          markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist else 0)).sum=
      ((markedTowerReturnedArithmeticProfilesListing
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (decide (marks header))).elements.map
        (fun profile => if markedTowerReturnedNumericProfileChildArity profile=j.val then
          markedTowerReturnedNumericFULLSignatureProfileCensus profile (depth+1) hist else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro profile _
    exact ite_cond_congr (guards profile)
  refine (Eq.trans ?_ changed).trans
    (marked_tower_original_ENTIRE_numeric_integer_J_group_exact_factorial_division
      vertices header fresh marks different unmarked j.val depth hist).symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  exact ite_cond_congr rfl

include different unmarked in
/-- BOTH complete original graph/SOURCE maps now have the ENTIRE independent
    bounded integer-loop census, with each complete J group divided exactly
    once after ALL ordered child rows, ALL FULL keys and ALL FULL signatures. -/
theorem marked_tower_original_ENTIRE_whole_integer_loop_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      markedTowerReturnedNumericWholeIntegerLoopCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (depth+1) hist ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_ALL_numeric_FULL_key_signatures_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1.trans
    (marked_tower_original_ENTIRE_numeric_ALL_profiles_whole_integer_loop
      vertices header fresh marks different unmarked depth hist),previous.2.2.2⟩

end ActualWholeIntegerCensus

/-- The literal bounded candidate loop keeps invalid candidates with weight zero. -/
noncomputable def markedTowerReturnedNumericRawFULLSignatureTerm
    (plain marks : Nat) (code : Nat×Nat×List MarkedTowerNumericChildRow)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if valid : MarkedTowerReturnedArithmeticLoopCandidateValid plain marks code then
    markedTowerReturnedNumericPositiveFULLSignatureTerm
      (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩) depth hist else 0

noncomputable def markedTowerReturnedNumericWholeRawIntegerLoopCensus
    (plain marks : Nat) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((finListing (plain+marks+1)).elements.map (fun j =>
    ((markedTowerReturnedArithmeticLoopCandidates plain marks).map (fun code =>
      if code.2.2.length=j.val then
        markedTowerReturnedNumericRawFULLSignatureTerm plain marks code depth hist else 0)).sum / Factorial j.val)).sum

public theorem fr488_selected_weight {A : Type} (rows : List A) (P : A → Prop)
    (weight : {a // P a} → Nat) :
    ((subtypeVertices P rows).map weight).sum=
      (rows.map (fun a => if h : P a then weight ⟨a,h⟩ else 0)).sum := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    by_cases hit : P a
    · simpa only [subtypeVertices,List.filterMap_cons,dite_eq_left hit,List.map_cons,List.sum_cons] using
        congrArg (fun total => weight ⟨a,hit⟩+total) ih
    · simpa only [subtypeVertices,List.filterMap_cons,dite_eq_right hit,List.map_cons,List.sum_cons,Nat.zero_add] using ih

theorem marked_tower_returned_ENTIRE_numeric_integer_loop_literal_candidates
    (plain marks depth : Nat) (hist : Fin depth → Nat) :
    markedTowerReturnedNumericWholeIntegerLoopCensus plain marks depth hist=
      markedTowerReturnedNumericWholeRawIntegerLoopCensus plain marks depth hist := by
  unfold markedTowerReturnedNumericWholeIntegerLoopCensus markedTowerReturnedNumericWholeRawIntegerLoopCensus
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg (fun total => total / Factorial j.val)
  simp only [markedTowerReturnedArithmeticLoopListing,List.map_map]
  have selected := fr488_selected_weight (markedTowerReturnedArithmeticLoopCandidates plain marks)
    (MarkedTowerReturnedArithmeticLoopCandidateValid plain marks)
    (fun raw => if (markedTowerReturnedArithmeticLoopFromRaw raw).children.length=j.val then
      markedTowerReturnedNumericPositiveFULLSignatureTerm (markedTowerReturnedArithmeticLoopFromRaw raw) depth hist else 0)
  refine selected.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  by_cases valid : MarkedTowerReturnedArithmeticLoopCandidateValid plain marks code
  · simp only [dite_eq_left valid,markedTowerReturnedNumericRawFULLSignatureTerm,
      markedTowerReturnedArithmeticLoopFromRaw]
    exact ite_cond_congr rfl
  · by_cases arity : code.2.2.length=j.val
    · simp only [dite_eq_right valid,ite_eq_left arity,markedTowerReturnedNumericRawFULLSignatureTerm]
    · simp only [dite_eq_right valid,ite_eq_right arity]

section ActualWholeRawIntegerCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

include different unmarked in
/-- The ENTIRE original graph/SOURCE census uses the actual bounded integer
    ranges and ALL ordered child words, with literal guards and whole J groups. -/
theorem marked_tower_original_ENTIRE_whole_raw_integer_loop_SOURCE_both_inverses_and_census
    (depth : Nat) (hist : Fin (depth+1) → Nat) :
    let labels := markedTowerOriginalFullSignatureALLProfilesSourceLabels vertices header marks fresh depth hist
    (∀ graph,labels.backward (labels.forward graph)=graph) ∧
    (∀ source,labels.forward (labels.backward source)=source) ∧
    markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist=
      markedTowerReturnedNumericWholeRawIntegerLoopCensus
        (markedTowerNumericProperColorPool vertices header marks false).elements.length
        (markedTowerNumericProperColorPool vertices header marks true).elements.length (depth+1) hist ∧
    finiteCardinality ⟨markedTowerOriginalFullSignatureALLProfilesSourceListing vertices header marks fresh depth hist⟩=
      markedTowerOriginalReturnedFullSignatureCount vertices header marks fresh depth hist := by
  have previous := marked_tower_original_ENTIRE_whole_integer_loop_SOURCE_both_inverses_and_census
    vertices header fresh marks different unmarked depth hist
  exact ⟨previous.1,previous.2.1,previous.2.2.1.trans
    (marked_tower_returned_ENTIRE_numeric_integer_loop_literal_candidates _ _ _ hist),previous.2.2.2⟩

end ActualWholeRawIntegerCensus
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
open Classical

public theorem fr489_sum_tag_nat {A B : Type} (rows : List A) (tags : FiniteListing B)
    (tag : A → B) (weight : A → Nat) :
    (rows.map weight).sum=(tags.elements.map (fun b =>
      (rows.map (fun a => if tag a=b then weight a else 0)).sum)).sum := by
  have points : ∀ a,weight a=(tags.elements.map (fun b => if tag a=b then weight a else 0)).sum := by
    intro a
    have weights : (fun b => if tag a=b then weight a else 0)=
        (fun b => if b=tag a then weight a else 0) := by
      funext b
      by_cases same : tag a=b
      · subst b; rfl
      · rw [ite_eq_right same,ite_eq_right (Ne.symm same)]
    rw [weights]
    exact (sum_map_single_weight tags.nodup (tag a) (tags.complete _) _).symm
  exact (congrArg List.sum (List.map_congr_left (fun a _ => points a))).trans
    (sum_map_exchange rows tags.elements _)

public theorem fr489_profile_weight_fiber {plain marks : Nat} {rootColor : Bool}
    (profile : MarkedTowerReturnedArithmeticProfiles plain marks rootColor)
    (weight : MarkedTowerNumericReturnedProfileLoop plain marks → Nat) :
    ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
      if finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
        markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile then weight loop else 0)).sum=
    ((markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
      (fun other => weight other.val)).sum := by
  have guards : ∀ loop : MarkedTowerNumericReturnedProfileLoop plain marks,
      finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
        markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile ↔
      markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
        markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor := by
    intro loop
    exact ⟨fun same => (congrArg Subtype.val same).trans (Classical.choose_spec profile.property).symm,
      fun same => Subtype.ext (same.trans (Classical.choose_spec profile.property))⟩
  have changed :
      ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
        if finiteTagImageTag (fun word : MarkedTowerNumericReturnedProfileLoop plain marks =>
          markedTowerNumericReturnedArithmeticProfileHistogram word rootColor) loop=profile then weight loop else 0)).sum=
      ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
        if markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
          markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor then weight loop else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    exact ite_cond_congr (propext (guards loop))
  exact changed.trans (weighted_subtype_sum (markedTowerReturnedArithmeticLoopListing plain marks)
    (fun loop => markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram (Classical.choose profile.property) rootColor) weight).symm

public theorem fr489_invariant_group_numerators {plain marks : Nat} (rootColor : Bool)
    (select : MarkedTowerNumericReturnedProfileLoop plain marks → Prop)
    (invariant : ∀ first second,
      markedTowerNumericReturnedArithmeticProfileHistogram first rootColor=
        markedTowerNumericReturnedArithmeticProfileHistogram second rootColor →
      (select first ↔ select second)) (depth : Nat) (hist : Fin depth → Nat) :
    ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
      if select loop then markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist else 0)).sum=
    ((markedTowerReturnedArithmeticProfilesListing plain marks rootColor).elements.map (fun profile =>
      if select (Classical.choose profile.property) then
        markedTowerReturnedNumericFULLSignatureProfileNumerator profile depth hist else 0)).sum := by
  have grouped := fr489_sum_tag_nat (markedTowerReturnedArithmeticLoopListing plain marks).elements
    (markedTowerReturnedArithmeticProfilesListing plain marks rootColor)
    (finiteTagImageTag (fun loop : MarkedTowerNumericReturnedProfileLoop plain marks =>
      markedTowerNumericReturnedArithmeticProfileHistogram loop rootColor))
    (fun loop => if select loop then markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist else 0)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  have fiber := fr489_profile_weight_fiber profile
    (fun loop => if select loop then markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist else 0)
  refine (Eq.trans ?_ fiber).trans ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro loop _
    exact ite_cond_congr rfl
  · have guards : ∀ other : MarkedTowerReturnedArithmeticHistogramFiber (Classical.choose profile.property) rootColor,
        select other.val ↔ select (Classical.choose profile.property) := by
      intro other
      exact invariant _ _ other.property
    by_cases selected : select (Classical.choose profile.property)
    · rw [ite_eq_left selected]
      unfold markedTowerReturnedNumericFULLSignatureProfileNumerator
      apply congrArg List.sum
      exact List.map_congr_left (fun other _ => by rw [ite_eq_left ((guards other).mpr selected)])
    · rw [ite_eq_right selected]
      have weights :
          ((markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
            (fun other => if select other.val then markedTowerReturnedNumericPositiveFULLSignatureTerm other.val depth hist else 0)).sum=
          ((markedTowerReturnedArithmeticHistogramFiberListing (Classical.choose profile.property) rootColor).elements.map
            (fun _ => (0 : Nat))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro other _
        rw [ite_eq_right (fun hit => selected ((guards other).mp hit))]
      exact weights.trans (sum_map_zero_weights _)

def MarkedTowerReturnedNumericDimensionSelect {plain marks : Nat} (sigma j sing : Nat)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Prop :=
  loop.sigma=sigma ∧ loop.children.length=j ∧ loop.sing=sing

noncomputable def markedTowerReturnedNumericDimensionNumerator
    (plain marks sigma j sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((markedTowerReturnedArithmeticLoopListing plain marks).elements.map (fun loop =>
    if MarkedTowerReturnedNumericDimensionSelect sigma j sing loop then
      markedTowerReturnedNumericPositiveFULLSignatureTerm loop depth hist else 0)).sum

public theorem fr489_dimension_invariant {plain marks : Nat} (rootColor : Bool) (sigma j sing : Nat)
    (first second : MarkedTowerNumericReturnedProfileLoop plain marks)
    (same : markedTowerNumericReturnedArithmeticProfileHistogram first rootColor=
      markedTowerNumericReturnedArithmeticProfileHistogram second rootColor) :
    MarkedTowerReturnedNumericDimensionSelect sigma j sing first ↔
      MarkedTowerReturnedNumericDimensionSelect sigma j sing second := by
  have data := (marked_tower_returned_ENTIRE_arithmetic_histogram_iff_child_row_permutation first second rootColor).mp same
  unfold MarkedTowerReturnedNumericDimensionSelect
  rw [data.1,data.2.1,data.2.2.length_eq]

section ActualWDimensionCensus
variable {C : Type} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
variable (different : fresh≠header) (unmarked : ¬marks fresh)

end ActualWDimensionCensus
end ReducibleFlow.Formal
