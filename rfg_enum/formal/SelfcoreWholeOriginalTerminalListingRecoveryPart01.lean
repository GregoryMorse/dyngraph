module
public import MarkedPermutationRestriction
public import FixedRootPermutationRestriction
public import TowerAncestorHistogramPrefix
public import MarkedTowerPlacementCoreShape
public import WeightedIntegerPiSums
public import StandaloneSelfcoreLift
public import MarkedTowerPlacementRootValidity
public import ComputablePopulationMatrices
public import OeisLabeledElectionExports
public import OeisStrongNoHeaderExports
public import PhysicalCoreInflationNativeWords
public import SelfcoreChainFixedProfileCount
public import ColoredLabelIsomorphisms
public import DoublyPointedLabels
public import SelfcoreLiteralNativeOwnerCoordinates
public import SelfcoreLiteralRecoveredTerminalData
public import SelfcoreChainLabelBijection
public import SelfcoreLiteralNativeWholeCodeInjectivity
public import SelfcoreWholeNativeOriginalBodyOrder
public import SelfcoreWholeChainOriginalBodyRecovery
public import SelfcoreWholeChainCanonicalReturnRecovery
public import SelfcoreWholeChainSourceMinimumRecovery
public import SelfcoreOriginalAncestorChainLevels
public import SelfcoreNativeChainCorePreservation
public import SelfcoreOriginalTerminalTaggedStateIso
public import SelfcoreOriginalCanonicalSourceOrderUnique
public import SelfcoreNativeAncestorPrefixStability
public import SelfcoreOriginalOuterACompletePinned
public import SelfcoreLiteralOuterAWholeRecovery
public import SelfcoreOriginalCanonicalNativeStepFactorization
public import SelfcoreOriginalCanonicalPhysicalPrefixUnique
public import SelfcoreOriginalCanonicalWholeRecoveryUnique
public import SelfcoreOriginalCanonicalCompleteSeedIsoUnique
public import SelfcoreOriginalOuterACompleteMatrixUnique
import all SelfcoreWholeMarkedMExtractionReadiness

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_literal_WHOLE_original_decoder_eq_protected
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    selfcoreLiteralWholeOriginalBodyDecode levels state code=selfcoreWholeChainOriginalDecode levels state code := by
  induction levels with
  | nil => rfl
  | cons level remaining ih =>
    funext a
    change (selfcoreLiteralWholeOriginalBodyDecode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd a).bind
        (selfcoreLiteralActualAdvanceOldDecode level remaining state code.fst)=_
    rw [ih]
    change (selfcoreWholeChainOriginalDecode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd a).bind _=
      (match selfcoreWholeChainOriginalDecode remaining
        (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd a with
      | none => none
      | some physical => match physical.val with | .inl _ => none | .inr old => some old)
    cases selfcoreWholeChainOriginalDecode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd a with
    | none => rfl
    | some physical =>
      rcases physical with ⟨value,survives⟩
      cases value <;> rfl

theorem selfcore_ordered_option_decode_subtype_listing {A B : Type}
    (vertices : FiniteListing A) (decode : A → Option B)
    (recover : {a : A // ∃ b,decode a=some b} → B)
    (coordinates : ∀ a,some (recover a)=decode a.val) :
    (subtypeListing vertices (fun a => ∃ b,decode a=some b)).elements.map recover=vertices.elements.filterMap decode := by
  rw [show (subtypeListing vertices (fun a => ∃ b,decode a=some b)).elements=
      subtypeVertices (fun a => ∃ b,decode a=some b) vertices.elements from
      uniqueList_eq_of_nodup (subtypeVertices_nodup _ vertices.nodup)]
  have all : ∀ xs : List A,(subtypeVertices (fun a => ∃ b,decode a=some b) xs).map recover=xs.filterMap decode := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases decoded : decode a with
      | none =>
        have absent : ¬ ∃ b,decode a=some b := by
          rintro ⟨b,same⟩
          rw [decoded] at same
          cases same
        simp only [subtypeVertices,List.filterMap_cons,dite_eq_right absent]
        rw [decoded]
        exact ih
      | some b =>
        have member : ∃ b,decode a=some b := ⟨b,decoded⟩
        have recovered : recover ⟨a,member⟩=b := Option.some.inj ((coordinates ⟨a,member⟩).trans decoded)
        simp only [subtypeVertices,List.filterMap_cons,dite_eq_left member,List.map_cons]
        rw [recovered]
        rw [decoded]
        exact congrArg (List.cons b) ih
  exact all vertices.elements

theorem selfcore_WHOLE_original_terminal_listing_ENTIRE_backward_order
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    (subtypeListing (selfcoreLiteralNativeChainProduce levels state code).vertices
      (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a)).elements.map
        (selfcoreWholeChainOriginalBodyLabels levels state code).backward=state.vertices.elements := by
  have order := selfcore_ordered_option_decode_subtype_listing
    (selfcoreLiteralNativeChainProduce levels state code).vertices (selfcoreWholeChainOriginalDecode levels state code)
    (selfcoreWholeChainOriginalBodyLabels levels state code).backward (by
      intro a
      exact (Classical.choose_spec a.property).symm)
  have words := congrArg (fun decode => (selfcoreLiteralNativeChainProduce levels state code).vertices.elements.filterMap decode)
    (selfcore_literal_WHOLE_original_decoder_eq_protected levels state code)
  exact order.trans (words.symm.trans (selfcore_literal_WHOLE_ENTIRE_original_body_order levels state code))

theorem selfcore_WHOLE_original_terminal_listing_ENTIRE_forward_order
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    state.vertices.elements.map (selfcoreWholeChainOriginalBodyLabels levels state code).forward=
    (subtypeListing (selfcoreLiteralNativeChainProduce levels state code).vertices
      (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a)).elements := by
  have mapped := congrArg (fun xs => xs.map (selfcoreWholeChainOriginalBodyLabels levels state code).forward)
    (selfcore_WHOLE_original_terminal_listing_ENTIRE_backward_order levels state code)
  simp only [List.map_map,Function.comp_def,LabelIso.right_inverse,List.map_id] at mapped
  simpa using mapped.symm

theorem selfcore_WHOLE_original_terminal_listing_ALL_native_indices
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (a : state.carrier) :
    ((listingLabelIso (subtypeListing (selfcoreLiteralNativeChainProduce levels state code).vertices
      (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a))).forward
        ((selfcoreWholeChainOriginalBodyLabels levels state code).forward a)).val=
    ((listingLabelIso state.vertices).forward a).val :=
  selfcore_ordered_listing_ALL_numeric_coordinates state.vertices
    (subtypeListing (selfcoreLiteralNativeChainProduce levels state code).vertices
      (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a))
    (selfcoreWholeChainOriginalBodyLabels levels state code)
    (selfcore_WHOLE_original_terminal_listing_ENTIRE_forward_order levels state code) a

theorem selfcore_WHOLE_original_terminal_listing_bound_exact
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) :
    (subtypeListing (selfcoreLiteralNativeChainProduce levels state code).vertices
      (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a)).elements.length=
    state.vertices.elements.length := by
  have counts := congrArg List.length (selfcore_WHOLE_original_terminal_listing_ENTIRE_backward_order levels state code)
  simpa only [List.length_map] using counts

theorem selfcore_WHOLE_original_terminal_listing_ALL_Fin_coordinates
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (a : state.carrier) :
    Fin.cast (selfcore_WHOLE_original_terminal_listing_bound_exact levels state code)
      ((listingLabelIso (subtypeListing (selfcoreLiteralNativeChainProduce levels state code).vertices
        (fun v => ∃ a : state.carrier,selfcoreWholeChainOriginalDecode levels state code v=some a))).forward
          ((selfcoreWholeChainOriginalBodyLabels levels state code).forward a))=
    (listingLabelIso state.vertices).forward a := by
  exact selfcore_pin_Fin_cast_coordinate_from_numeric _ _ _ _
    (selfcore_WHOLE_original_terminal_listing_ALL_native_indices levels state code a) rfl

noncomputable def selfcoreActualOrderedDeletedIso (first second : MarkedStrongState.{0})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header=second.header) :
    GraphIso (deleteVertex first.relation first.header) (deleteVertex second.relation second.header) where
  forward := iso.forward
  backward := iso.backward
  left_inverse := iso.left_inverse
  right_inverse := iso.right_inverse
  edge_iff := by
    intro a b
    constructor
    · rintro ⟨notA,notB,edge⟩
      exact ⟨fun same => notA (iso_injective iso (same.trans roots.symm)),
        fun same => notB (iso_injective iso (same.trans roots.symm)),(iso.edge_iff a b).mp edge⟩
    · rintro ⟨notA,notB,edge⟩
      exact ⟨fun same => notA ((congrArg iso.forward same).trans roots),
        fun same => notB ((congrArg iso.forward same).trans roots),(iso.edge_iff a b).mpr edge⟩

noncomputable def selfcoreActualOrderedComponentLabels (first second : MarkedStrongState.{0})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header=second.header) :
    LabelIso (MarkedLevelVertex first) (MarkedLevelVertex second) :=
  (selfcoreActualOrderedDeletedIso first second iso roots).componentLabels

theorem selfcore_actual_ordered_component_ALL_physical_coordinates (first second : MarkedStrongState.{0})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header=second.header) (a : first.carrier) :
    (selfcoreActualOrderedComponentLabels first second iso roots).forward (markedLevelLabel first a)=
      markedLevelLabel second (iso.forward a) := rfl

theorem selfcore_actual_ordered_component_ENTIRE_quotient_order (first second : MarkedStrongState.{0})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header=second.header)
    (order : first.vertices.elements.map iso.forward=second.vertices.elements) :
    (markedLevelVertices first).elements.map (selfcoreActualOrderedComponentLabels first second iso roots).forward=
      (markedLevelVertices second).elements := by
  change (uniqueList (first.vertices.elements.map (markedLevelLabel first))).map _=
    uniqueList (second.vertices.elements.map (markedLevelLabel second))
  rw [selfcore_ordered_uniqueList_map _ (label_iso_injective (selfcoreActualOrderedComponentLabels first second iso roots))]
  have coordinates : (fun a => (selfcoreActualOrderedComponentLabels first second iso roots).forward (markedLevelLabel first a))=
      (fun a => markedLevelLabel second (iso.forward a)) := rfl
  simp only [List.map_map,Function.comp_def]
  rw [coordinates]
  have words := congrArg (fun xs => uniqueList (xs.map (markedLevelLabel second))) order
  simpa only [List.map_map,Function.comp_def] using words


theorem selfcore_actual_ordered_option_listing_transport {A B : Type}
    (source : FiniteListing A) (target : FiniteListing B) (f : A → B) (g : Option A → Option B)
    (fresh : g none=none) (physical : ∀ a,g (some a)=some (f a))
    (order : source.elements.map f=target.elements) :
    (optionListing source).elements.map g=(optionListing target).elements := by
  rw [selfcore_ordered_option_listing_exact,selfcore_ordered_option_listing_exact]
  simp only [List.map_cons,List.map_map,Function.comp_def,fresh]
  have coordinates : (fun a => g (some a))=(fun a => some (f a)) := funext physical
  rw [coordinates]
  have mapped := congrArg (fun xs => none::xs.map some) order
  simpa only [List.map_map,Function.comp_def] using mapped

theorem selfcore_actual_ordered_listing_ext {A : Type} (first second : FiniteListing A)
    (elements : first.elements=second.elements) : first=second := by
  cases first
  cases second
  cases elements
  rfl

theorem selfcore_M_finite_primitive_package_HEq_from_cast {n k : Nat} (sizes : n=k)
    (first : FlatMarkedWholeIsGraph (Fin (n+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩)
    (second : FlatMarkedWholeIsGraph (Fin (k+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩)
    (edges : ∀ a b,first.val.val.val a b ↔ second.val.val.val
      (Fin.cast (congrArg (fun n => n+3) sizes) a) (Fin.cast (congrArg (fun n => n+3) sizes) b)) : HEq first second := by
  cases sizes
  apply heq_of_eq
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  exact propext (edges a b)

theorem selfcore_M_ordered_pin_ENTIRE_primitive_package
    {A B : Type} (source : FiniteListing A) (target : FiniteListing B) (labels : LabelIso A B)
    (order : source.elements.map labels.forward=target.elements)
    (h child r : A) (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (first : FlatMarkedWholeIsGraph A h child r)
    (second : FlatMarkedWholeIsGraph B (labels.forward h) (labels.forward child) (labels.forward r))
    (edges : ∀ a b,first.val.val.val a b ↔ second.val.val.val (labels.forward a) (labels.forward b)) :
    HEq (selfcoreMSourcePinnedFinPrimitive source h child r childDifferent returnDifferent returnNotChild first)
      (selfcoreMSourcePinnedFinPrimitive target (labels.forward h) (labels.forward child) (labels.forward r)
        (fun same => childDifferent (label_iso_injective labels same))
        (fun same => returnDifferent (label_iso_injective labels same))
        (fun same => returnNotChild (label_iso_injective labels same)) second) := by
  let P := fun a : A => a≠h ∧ a≠child ∧ a≠r
  let R := fun b : B => b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r
  have membership : ∀ a,R (labels.forward a) ↔ P a := by
    intro a
    have equal : ∀ x y : A,labels.forward x=labels.forward y ↔ x=y :=
      fun x y => ⟨label_iso_injective labels,congrArg labels.forward⟩
    simp only [P,R,Ne,equal]
  let rows := markedSubtypeLabels labels P R membership
  have ordinary := selfcore_ordered_subtype_listing_map source target labels order P R membership
  have count := congrArg List.length ordinary
  simp only [List.length_map] at count
  let sourcePin := selfcoreMSourcePinnedFinLabels source h child r childDifferent returnDifferent returnNotChild
  let targetPin := selfcoreMSourcePinnedFinLabels target (labels.forward h) (labels.forward child) (labels.forward r)
    (fun same => childDifferent (label_iso_injective labels same))
    (fun same => returnDifferent (label_iso_injective labels same))
    (fun same => returnNotChild (label_iso_injective labels same))
  have listing : selfcoreOrderedListingRelabel source labels=target :=
    selfcore_actual_ordered_listing_ext _ _ order
  have coordinates : ∀ a,Fin.cast (congrArg (fun n => n+3) count) (sourcePin.forward a)=targetPin.forward (labels.forward a) := by
    intro a
    have numeric := selfcore_M_source_pinned_ALL_ordered_numeric_coordinates source labels h child r
      childDifferent returnDifferent returnNotChild a
    rw [listing] at numeric
    apply Fin.ext
    exact numeric.symm
  have backwards : ∀ a,targetPin.backward (Fin.cast (congrArg (fun n => n+3) count) a)=labels.forward (sourcePin.backward a) := by
    intro a
    have forward := coordinates (sourcePin.backward a)
    rw [sourcePin.right_inverse] at forward
    have back := congrArg targetPin.backward forward
    rw [targetPin.left_inverse] at back
    exact back
  apply selfcore_M_finite_primitive_package_HEq_from_cast count
  intro a b
  change first.val.val.val (sourcePin.backward a) (sourcePin.backward b) ↔
    second.val.val.val (targetPin.backward (Fin.cast (congrArg (fun n => n+3) count) a))
      (targetPin.backward (Fin.cast (congrArg (fun n => n+3) count) b))
  rw [backwards a,backwards b]
  exact edges _ _

theorem selfcore_literal_M_level_eq_from_cast_edges (first second : SelfcoreLiteralMLevel)
    (sizes : first.size=second.size)
    (edges : ∀ a b,first.graph.val.val.val a b ↔ second.graph.val.val.val
      (Fin.cast (congrArg (fun n => n+3) sizes) a) (Fin.cast (congrArg (fun n => n+3) sizes) b)) : first=second := by
  cases first with
  | mk firstSize firstGraph =>
    cases second with
    | mk secondSize secondGraph =>
      change firstSize=secondSize at sizes
      cases sizes
      have same : firstGraph=secondGraph := eq_of_heq (selfcore_M_finite_primitive_package_HEq_from_cast rfl firstGraph secondGraph edges)
      cases same
      rfl

theorem selfcore_M_source_level_ENTIRE_finite_normalization {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (level : SelfcoreLiteralMLevel)
    (labels : LabelIso Q (Fin (level.size+3)))
    (header : labels.forward h=⟨0,by omega⟩) (childRole : labels.forward child=⟨1,by omega⟩)
    (returnRole : labels.forward r=⟨2,by omega⟩)
    (order : (vertices.elements.map labels.forward).filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩))=
      (finListing (level.size+3)).elements.filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩)))
    (edges : ∀ a b,primitive.val.val.val a b ↔ level.graph.val.val.val (labels.forward a) (labels.forward b)) :
    (⟨(subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length,
      selfcoreMSourcePinnedFinPrimitive vertices h child r childDifferent returnDifferent returnNotChild primitive⟩ :
      SelfcoreLiteralMLevel)=level := by
  let pin := selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild
  have pinSize := bijection_listing_length vertices (finListing _) pin.forward pin.backward pin.left_inverse pin.right_inverse
  have sourceSize := bijection_listing_length vertices (finListing (level.size+3)) labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length] at pinSize sourceSize
  have sizes : (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length=level.size := by
    have counts := pinSize.symm.trans sourceSize
    omega
  have predicate : (fun b : Fin (level.size+3) => decide (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r))=
      (fun b => decide (b≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ b≠⟨1,by omega⟩ ∧ b≠⟨2,by omega⟩)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,header,childRole,returnRole]
  have ordered : (vertices.elements.map labels.forward).filter
      (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r))=
    (finListing (level.size+3)).elements.filter
      (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r)) := by
    rw [predicate]
    exact order
  have coordinates : ∀ a,Fin.cast (congrArg (fun n => n+3) sizes) (pin.forward a)=labels.forward a := by
    intro a
    have numeric := selfcore_M_source_pinned_ALL_ordinary_order_numeric_coordinates vertices (finListing (level.size+3)) labels
      h child r childDifferent returnDifferent returnNotChild ordered a
    have roles := selfcore_M_pin_ALL_numeric_role_congruence (finListing (level.size+3))
      (labels.forward h) (⟨0,by omega⟩ : Fin (level.size+3))
      (labels.forward child) (⟨1,by omega⟩ : Fin (level.size+3))
      (labels.forward r) (⟨2,by omega⟩ : Fin (level.size+3)) header childRole returnRole
      (fun same => childDifferent (label_iso_injective labels same))
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (fun same => returnDifferent (label_iso_injective labels same))
      (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
      (fun same => returnNotChild (label_iso_injective labels same))
      (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (labels.forward a)
    apply Fin.ext
    exact numeric.symm.trans (roles.trans (selfcore_standard_M_source_pin_ALL_numeric_identity level.size (labels.forward a)))
  have backwards : ∀ a,labels.forward (pin.backward a)=Fin.cast (congrArg (fun n => n+3) sizes) a := by
    intro a
    have coordinate := coordinates (pin.backward a)
    rw [pin.right_inverse] at coordinate
    exact coordinate.symm
  apply selfcore_literal_M_level_eq_from_cast_edges _ level sizes
  intro a b
  change primitive.val.val.val (pin.backward a) (pin.backward b) ↔ level.graph.val.val.val _ _
  have actual := edges (pin.backward a) (pin.backward b)
  rw [backwards a,backwards b] at actual
  exact actual

theorem selfcore_quotient_ALL_physical_iso_backward_edges {V W Q R : Type}
    (E : V → V → Prop) (F : W → W → Prop) (iso : GraphIso E F)
    (source : V → Q) (target : W → R) (labels : LabelIso Q R)
    (coordinates : ∀ a,target (iso.forward a)=labels.forward (source a)) (a b : R) :
    quotientRelation F target a b ↔ quotientRelation E source (labels.backward a) (labels.backward b) := by
  have backward : ∀ a,source (iso.backward a)=labels.backward (target a) := by
    intro a
    have coordinate := congrArg labels.backward (coordinates (iso.backward a))
    simp only [iso.right_inverse,labels.left_inverse] at coordinate
    exact coordinate.symm
  constructor
  · rintro ⟨different,x,y,atX,atY,edge⟩
    refine ⟨fun same => different (label_iso_backward_injective labels same),iso.backward x,iso.backward y,?_,?_,?_⟩
    · exact (backward x).trans (congrArg labels.backward atX)
    · exact (backward y).trans (congrArg labels.backward atY)
    · exact (iso.edge_iff (iso.backward x) (iso.backward y)).mpr (by simpa only [iso.right_inverse] using edge)
  · rintro ⟨different,x,y,atX,atY,edge⟩
    refine ⟨fun same => different (congrArg labels.backward same),iso.forward x,iso.forward y,?_,?_,(iso.edge_iff x y).mp edge⟩
    · exact (coordinates x).trans ((congrArg labels.forward atX).trans (labels.right_inverse a))
    · exact (coordinates y).trans ((congrArg labels.forward atY).trans (labels.right_inverse b))

theorem selfcore_actual_ordered_component_transport_child_exact (first second : MarkedStrongState.{0})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header=second.header)
    (q : MarkedLevelVertex first) :
    markedLevelTransportChild first second iso q=(selfcoreActualOrderedComponentLabels first second iso roots).forward q := by
  have physical := selfcore_actual_ordered_component_ALL_physical_coordinates first second iso roots (markedLevelEntry first q)
  exact physical.symm.trans (congrArg (selfcoreActualOrderedComponentLabels first second iso roots).forward (marked_level_entry_spec first q).1)

noncomputable def selfcoreTerminalRegionCastLabels {V : Type} (P S : V → Prop) (regions : P=S) :
    LabelIso {v // P v} {v // S v} := by
  cases regions
  exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem selfcore_terminal_region_cast_ALL_physical_coordinates {V : Type} (P S : V → Prop) (regions : P=S)
    (a : {v // P v}) : ((selfcoreTerminalRegionCastLabels P S regions).forward a).val=a.val := by
  cases regions
  rfl

noncomputable def selfcoreTerminalRegionReturnGraphIso {V : Type} (E : V → V → Prop)
    (P S : V → Prop) (regions : P=S) (root : {v // P v}) (target : {v // S v}) (entries : root.val=target.val) :
    GraphIso (returnRelation E P root) (returnRelation E S target) := by
  cases regions
  have roots : root=target := Subtype.ext entries
  cases roots
  exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem selfcore_terminal_region_return_iso_fresh {V : Type} (E : V → V → Prop)
    (P S : V → Prop) (regions : P=S) (root : {v // P v}) (target : {v // S v}) (entries : root.val=target.val) :
    (selfcoreTerminalRegionReturnGraphIso E P S regions root target entries).forward none=none := by
  cases regions
  have roots : root=target := Subtype.ext entries
  cases roots
  rfl

theorem selfcore_terminal_region_return_iso_ALL_original_coordinates {V : Type} (E : V → V → Prop)
    (P S : V → Prop) (regions : P=S) (root : {v // P v}) (target : {v // S v}) (entries : root.val=target.val)
    (a : {v // P v}) :
    (selfcoreTerminalRegionReturnGraphIso E P S regions root target entries).forward (some a)=
      some ((selfcoreTerminalRegionCastLabels P S regions).forward a) := by
  cases regions
  have roots : root=target := Subtype.ext entries
  cases roots
  rfl

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))

noncomputable def selfcoreWholeCanonicalTerminalRealization :=
  selfcoreWholeChainFinalAPhysicalReturnRealization (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
    (finListing (size+2)) primitive
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) levels state code matrix

noncomputable def selfcoreWholeCanonicalTerminalNode :
    OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) :=
  selfcoreOriginalAncestorNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix) (levels.length+1) (by omega) (by omega)

theorem selfcore_whole_canonical_terminal_regions_exact :
    (selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).region=
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region :=
  selfcore_WHOLE_final_A_original_return_region_is_canonical_terminal levels state code size primitive matrix

theorem selfcore_whole_canonical_terminal_entries_exact :
    (((selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).labels.forward state.point)).val=
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).entry.val := by
  have physical := selfcore_WHOLE_final_A_return_realization_ALL_original_physical_vertices
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) primitive
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) levels state code matrix state.point
  exact physical.trans (selfcore_literal_WHOLE_final_A_frame_exact_source_length_terminal_and_entry levels state code size primitive matrix).2.symm

noncomputable def selfcoreWholeCanonicalTerminalBodyLabels :
    LabelIso state.carrier {v // (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region v} :=
  (selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).labels.trans
    (selfcoreTerminalRegionCastLabels _ _ (selfcore_whole_canonical_terminal_regions_exact levels state code size primitive matrix))

noncomputable def selfcoreWholeCanonicalTerminalReturnGraphIso :
    GraphIso state.returned.graph.val
      ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)).relation :=
  (selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).graphIso.trans
    (selfcoreTerminalRegionReturnGraphIso
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).relation _ _
      (selfcore_whole_canonical_terminal_regions_exact levels state code size primitive matrix)
      ((selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).labels.forward state.point)
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).entry
      (selfcore_whole_canonical_terminal_entries_exact levels state code size primitive matrix))

theorem selfcore_whole_canonical_terminal_return_fresh :
    (selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix).forward none=none := by
  change (selfcoreTerminalRegionReturnGraphIso _ _ _ _ _ _ _).forward
    ((selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).graphIso.forward none)=none
  rw [(selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).fresh]
  exact selfcore_terminal_region_return_iso_fresh _ _ _ _ _ _ _

theorem selfcore_whole_canonical_terminal_return_ALL_original_coordinates (a : state.carrier) :
    (selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix).forward (some a)=
      some ((selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a) := by
  change (selfcoreTerminalRegionReturnGraphIso _ _ _ _ _ _ _).forward
    ((selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).graphIso.forward (some a))=_
  rw [(selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).physical]
  exact selfcore_terminal_region_return_iso_ALL_original_coordinates _ _ _ _ _ _ _ _

noncomputable def selfcoreWholeCanonicalTerminalOuterDecode :
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).carrier → Option state.carrier
  | .inl _ => none
  | .inr a => selfcoreWholeChainOriginalDecode levels state code a

theorem selfcore_whole_canonical_terminal_outer_decode_exact
    (v : (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).carrier) (a : state.carrier) :
    selfcoreWholeCanonicalTerminalOuterDecode levels state code size primitive matrix v=some a ↔
      v=Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a) := by
  cases v with
  | inl q => constructor <;> intro same <;> cases same
  | inr v =>
    exact (selfcore_WHOLE_chain_original_decode_exact_inverse levels state code v a).trans
      ⟨congrArg Sum.inr,Sum.inr.inj⟩

theorem selfcore_whole_canonical_terminal_body_ALL_physical_coordinates (a : state.carrier) :
    ((selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a).val=
      Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code a) := by
  have cast := selfcore_terminal_region_cast_ALL_physical_coordinates _ _
    (selfcore_whole_canonical_terminal_regions_exact levels state code size primitive matrix)
    ((selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).labels.forward a)
  exact cast.trans (selfcore_WHOLE_final_A_return_realization_ALL_original_physical_vertices
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) primitive
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) levels state code matrix a)

theorem selfcore_whole_canonical_terminal_region_decode_iff
    (v : (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).carrier) :
    (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region v ↔
      ∃ a : state.carrier,selfcoreWholeCanonicalTerminalOuterDecode levels state code size primitive matrix v=some a := by
  have original := selfcore_WHOLE_final_A_return_realization_ENTIRE_original_carrier_exact
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) primitive
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) levels state code matrix v
  change (selfcoreWholeCanonicalTerminalRealization levels state code size primitive matrix).region v ↔ _ at original
  rw [selfcore_whole_canonical_terminal_regions_exact] at original
  exact original.trans ⟨fun ⟨a,same⟩ => ⟨a,(selfcore_whole_canonical_terminal_outer_decode_exact levels state code size primitive matrix v a).mpr same⟩,
    fun ⟨a,decoded⟩ => ⟨a,(selfcore_whole_canonical_terminal_outer_decode_exact levels state code size primitive matrix v a).mp decoded⟩⟩

theorem selfcore_whole_canonical_terminal_outer_ENTIRE_seed_word :
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).vertices.elements.filterMap
      (selfcoreWholeCanonicalTerminalOuterDecode levels state code size primitive matrix)=state.vertices.elements := by
  have decoder : (fun a => (selfcoreNativeOneChildOldDecode (⟨1,by omega⟩ : Fin (size+2)) a).bind
      (selfcoreLiteralWholeOriginalBodyDecode levels state code))=
      selfcoreWholeCanonicalTerminalOuterDecode levels state code size primitive matrix := by
    funext a
    cases a with
    | inl q => rfl
    | inr a => exact congrFun (selfcore_literal_WHOLE_original_decoder_eq_protected levels state code) a
  have words := congrArg (fun decode =>
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).vertices.elements.filterMap decode) decoder
  exact words.symm.trans (selfcore_literal_WHOLE_outer_ENTIRE_original_body_order levels state code size)

end

theorem selfcore_ordered_region_decode_listing {A B : Type} (vertices : FiniteListing A) (P : A → Prop)
    (decode : A → Option B) (support : ∀ a,P a ↔ ∃ b,decode a=some b)
    (recover : {a // P a} → B) (coordinates : ∀ a,some (recover a)=decode a.val) :
    (subtypeListing vertices P).elements.map recover=vertices.elements.filterMap decode := by
  have regions : P=(fun a => ∃ b,decode a=some b) := funext (fun a => propext (support a))
  cases regions
  exact selfcore_ordered_option_decode_subtype_listing vertices decode recover coordinates

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))

theorem selfcore_whole_canonical_terminal_ENTIRE_backward_order :
    (subtypeListing (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).vertices
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region).elements.map
      (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).backward=state.vertices.elements := by
  have order := selfcore_ordered_region_decode_listing
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).vertices
    (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region
    (selfcoreWholeCanonicalTerminalOuterDecode levels state code size primitive matrix)
    (selfcore_whole_canonical_terminal_region_decode_iff levels state code size primitive matrix)
    (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).backward (by
      intro a
      apply Eq.symm
      apply (selfcore_whole_canonical_terminal_outer_decode_exact levels state code size primitive matrix a.val _).mpr
      have inverse := congrArg Subtype.val
        ((selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).right_inverse a)
      exact inverse.symm.trans (selfcore_whole_canonical_terminal_body_ALL_physical_coordinates levels state code size primitive matrix _))
  exact order.trans (selfcore_whole_canonical_terminal_outer_ENTIRE_seed_word levels state code size primitive matrix)

theorem selfcore_whole_canonical_terminal_ENTIRE_forward_order :
    state.vertices.elements.map (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward=
    (subtypeListing (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).vertices
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region).elements := by
  have mapped := congrArg (fun xs => xs.map (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward)
    (selfcore_whole_canonical_terminal_ENTIRE_backward_order levels state code size primitive matrix)
  simp only [List.map_map,Function.comp_def,LabelIso.right_inverse] at mapped
  simpa using mapped.symm

theorem selfcore_whole_canonical_terminal_ALL_initial_assignments
    (a : {a : state.carrier // state.returned.graph.val (some a) none}) :
    selfcoreOriginalNodeFrameMinimumAssignment
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix)
      (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix)
      (levels.length+1) (by omega) rfl
      ((selfcoreReturnIsoShooterLabels (selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix)
        (selfcore_whole_canonical_terminal_return_fresh levels state code size primitive matrix)).forward a)=state.assignment a := by
  let graph := selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix
  let fresh := selfcore_whole_canonical_terminal_return_fresh levels state code size primitive matrix
  let source := (selfcoreReturnIsoShooterLabels graph fresh).forward a
  have shooter := selfcore_return_iso_shooter_ALL_forward_physical_coordinates graph fresh a
  have physical := selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix a.val
  have body : source.val=(selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a.val :=
    Option.some.inj (shooter.symm.trans physical)
  have coordinates := (congrArg Subtype.val body).trans
    (selfcore_whole_canonical_terminal_body_ALL_physical_coordinates levels state code size primitive matrix a.val)
  have recovered := selfcore_original_node_frame_minimum_RECOVERS_entire_signature
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
    (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix)
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix)
    (levels.length+1) (by omega) rfl source
  rw [coordinates] at recovered
  have original := selfcore_WHOLE_actual_ORIGINAL_minimum_getter_equals_source_tag levels state code size primitive matrix a
  apply Fin.ext
  exact congrArg Fin.val (Option.some.inj (recovered.symm.trans original))

theorem selfcore_whole_canonical_terminal_body_root_exact :
    (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.point=
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).entry := by
  apply Subtype.ext
  exact (selfcore_terminal_region_cast_ALL_physical_coordinates _ _
    (selfcore_whole_canonical_terminal_regions_exact levels state code size primitive matrix) _).trans
    (selfcore_whole_canonical_terminal_entries_exact levels state code size primitive matrix)


noncomputable def selfcoreWholeCanonicalReturnComponentLabels :
    LabelIso (MarkedLevelVertex (selfcoreMarkedReturnState state.vertices state.point state.returned (fun a => a=state.mark)))
      (MarkedLevelVertex ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))) :=
  selfcoreActualOrderedComponentLabels
    (selfcoreMarkedReturnState state.vertices state.point state.returned (fun a => a=state.mark))
    ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix)
    (by
      have point : (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.point=
          (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).entry := by
        apply Subtype.ext
        exact (selfcore_terminal_region_cast_ALL_physical_coordinates _ _
          (selfcore_whole_canonical_terminal_regions_exact levels state code size primitive matrix) _).trans
          (selfcore_whole_canonical_terminal_entries_exact levels state code size primitive matrix)
      exact (selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix state.point).trans
        (congrArg some point))

theorem selfcore_whole_canonical_return_ENTIRE_option_listing_order :
    (optionListing state.vertices).elements.map
      (selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix).forward=
    ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)).vertices.elements := by
  exact selfcore_actual_ordered_option_listing_transport state.vertices
    (subtypeListing (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).vertices
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region)
    (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward
    (selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix).forward
    (selfcore_whole_canonical_terminal_return_fresh levels state code size primitive matrix)
    (selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix)
    (selfcore_whole_canonical_terminal_ENTIRE_forward_order levels state code size primitive matrix)

theorem selfcore_whole_canonical_return_ENTIRE_quotient_listing_order :
    (markedLevelVertices (selfcoreMarkedReturnState state.vertices state.point state.returned (fun a => a=state.mark))).elements.map
      (selfcoreWholeCanonicalReturnComponentLabels levels state code size primitive matrix).forward=
    (markedLevelVertices ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))).elements :=
  selfcore_actual_ordered_component_ENTIRE_quotient_order _ _ _ _
    (selfcore_whole_canonical_return_ENTIRE_option_listing_order levels state code size primitive matrix)


noncomputable def selfcoreWholeCanonicalTerminalPhysicalSeed : SelfcoreNativeChainState (levels.length+1) :=
  selfcoreOriginalNodePhysicalChainState
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix)
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix)
    (levels.length+1) (by omega) rfl
    ((selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.mark)

noncomputable def selfcoreWholeCanonicalTerminalSeedIso :
    SelfcoreNativeChainStateIso state (selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix) := by
  let graph := selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix
  let labels := selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix
  refine ⟨graph,selfcore_whole_canonical_terminal_return_fresh levels state code size primitive matrix,?_,?_,?_⟩
  · have point : labels.forward state.point=(selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).entry := by
      apply Subtype.ext
      exact (selfcore_terminal_region_cast_ALL_physical_coordinates _ _
        (selfcore_whole_canonical_terminal_regions_exact levels state code size primitive matrix) _).trans
        (selfcore_whole_canonical_terminal_entries_exact levels state code size primitive matrix)
    exact (selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix state.point).trans
      (congrArg some point)
  · exact selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix state.mark
  · exact selfcore_whole_canonical_terminal_ALL_initial_assignments levels state code size primitive matrix

theorem selfcore_whole_canonical_terminal_seed_ENTIRE_order :
    state.vertices.elements.map (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward=
      (selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix).vertices.elements :=
  selfcore_whole_canonical_terminal_ENTIRE_forward_order levels state code size primitive matrix

theorem selfcore_whole_canonical_terminal_seed_ENTIRE_least_node
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (fat : ∃ a : state.carrier,a≠state.mark) :
    OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark)
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).entry.val := by
  let final := selfcoreLiteralNativeChainProduce levels state code
  have bodyLeast := selfcore_WHOLE_chain_literal_flat_fat_terminal_ORIGINAL_least_node levels state code flat fat
  have bodyFlat := selfcore_WHOLE_chain_decoded_body_internal_flat levels state code flat
  have least := selfcore_counted_A_original_flat_fat_region_is_least_marked_node
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point primitive final.returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
    (fun a => ∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old)
    (selfcoreWholeChainOriginalEmbedding levels state code state.point) final.mark
    bodyLeast.1 bodyFlat bodyLeast.2.1 bodyLeast.2.2.1
  have regionEq : (fun v => ∃ a : final.carrier,
      (∃ old : state.carrier,selfcoreWholeChainOriginalDecode levels state code a=some old) ∧ v=Sum.inr a)=
      (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region := by
    funext v
    apply propext
    have decode := selfcore_whole_canonical_terminal_region_decode_iff levels state code size primitive matrix v
    constructor
    · rintro ⟨a,⟨old,decoded⟩,same⟩
      apply decode.mpr
      exact ⟨old,by rw [same]; exact decoded⟩
    · intro member
      obtain ⟨old,decoded⟩ := decode.mp member
      have physical := (selfcore_whole_canonical_terminal_outer_decode_exact levels state code size primitive matrix v old).mp decoded
      exact ⟨selfcoreWholeChainOriginalEmbedding levels state code old,
        ⟨old,selfcore_WHOLE_chain_original_decode_embedding levels state code old⟩,physical⟩
  have regionTransport := congrArg (fun region => OriginalLeastFatMarkNode
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) (Sum.inr final.mark) region
    (Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code state.point))) regionEq
  have moved := Eq.mp regionTransport least
  have entry := (selfcore_literal_WHOLE_final_A_frame_exact_source_length_terminal_and_entry levels state code size primitive matrix).2
  change (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).entry.val=
    Sum.inr (selfcoreWholeChainOriginalEmbedding levels state code state.point) at entry
  exact Eq.mp (congrArg (fun point => OriginalLeastFatMarkNode
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) (Sum.inr final.mark)
    (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).region point) entry.symm) moved

theorem selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates :
    ((selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.mark).val=
      Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark := by
  exact (selfcore_whole_canonical_terminal_body_ALL_physical_coordinates levels state code size primitive matrix state.mark).trans
    (congrArg Sum.inr (selfcore_WHOLE_chain_original_mark_forward_and_inverse levels state code).1)

theorem selfcore_whole_canonical_terminal_node_ALL_marks_valid
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) :
    ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)).AllMarksValid := by
  intro a marked
  cases a with
  | none => exact False.elim marked
  | some a =>
    have image : a=(selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.mark := by
      apply Subtype.ext
      exact marked.1.trans (selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates levels state code size primitive matrix).symm
    have transported := (finite_graph_iso_collapse_iff (optionListing state.vertices)
      ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)).vertices
      (selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix) (some state.mark)
      (state.returned.graph.property.1 (some state.mark))).mp valid
    have coordinate := (selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix state.mark).trans
      (congrArg some image.symm)
    exact Eq.mp (congrArg (fun root => T1T2Collapse
      ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)).relation root) coordinate) transported

theorem selfcore_whole_canonical_return_ALL_mark_coordinates (a : Option state.carrier) :
    (selfcoreMarkedReturnState state.vertices state.point state.returned (fun a => a=state.mark)).marks a ↔
    ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)).marks
      ((selfcoreWholeCanonicalTerminalReturnGraphIso levels state code size primitive matrix).forward a) := by
  cases a with
  | none =>
    rw [selfcore_whole_canonical_terminal_return_fresh]
    exact Iff.rfl
  | some a =>
    have physical := selfcore_whole_canonical_terminal_return_ALL_original_coordinates levels state code size primitive matrix a
    have marks : ((selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a).val=
        Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark ↔ a=state.mark := by
      constructor
      · intro same
        apply label_iso_injective (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix)
        exact Subtype.ext (same.trans (selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates levels state code size primitive matrix).symm)
      · intro same
        exact (congrArg (fun a => ((selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a).val) same).trans
          (selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates levels state code size primitive matrix)
    have roots : (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a≠
        (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).entry ↔ a≠state.point := by
      rw [← selfcore_whole_canonical_terminal_body_root_exact]
      exact ⟨fun different same => different (congrArg _ same),fun different same => different (label_iso_injective _ same)⟩
    have targetMarks : ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)).marks
        (some ((selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward a)) ↔
        a=state.mark ∧ a≠state.point := and_congr marks roots
    have moved := congrArg (fun v => ((selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)).marks v) physical
    exact targetMarks.symm.trans (Iff.of_eq moved).symm

variable (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
  (fat : ∃ a : state.carrier,a≠state.mark) (valid : T1T2Collapse state.returned.graph.val (some state.mark))
  (core : SelfcoreNativeChainStateCore state)

noncomputable def selfcoreWholeCanonicalRecoveredTerminalSeed : SelfcoreNativeChainState (levels.length+1) :=
  selfcoreOriginalTerminalCompleteNativeSeed
    (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    (selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix)
    (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark)
    (fun _ marked => Or.inr marked)
    (selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix)
    (selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat)
    (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix) rfl
    (selfcore_whole_canonical_terminal_node_ALL_marks_valid levels state code size primitive matrix valid) rfl

noncomputable def selfcoreWholeCanonicalRecoveredTerminalSeedIso :
    SelfcoreNativeChainStateIso state
      (selfcoreWholeCanonicalRecoveredTerminalSeed levels state code size primitive matrix flat fat valid core) := by
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let node := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  let least := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
  let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
  have sameMark : (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.mark=
      (⟨m,least.2.1⟩ : {v // node.region v}) :=
    Subtype.ext (selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates levels state code size primitive matrix)
  have physical := congrArg (fun mark => selfcoreOriginalNodePhysicalChainState actual
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1 node frame
    (levels.length+1) (by omega) rfl mark) sameMark
  have initial : SelfcoreNativeChainStateIso state
      (selfcoreOriginalNodePhysicalChainState actual
        (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1 node frame
        (levels.length+1) (by omega) rfl ⟨m,least.2.1⟩) :=
    Eq.mp (congrArg (fun target => SelfcoreNativeChainStateIso state target) physical)
      (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix)
  exact initial.trans (selfcoreOriginalTerminalCompleteNativeSeedIso actual
    (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    (selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix)
    m (fun _ marked => Or.inr marked) node least frame rfl
    (selfcore_whole_canonical_terminal_node_ALL_marks_valid levels state code size primitive matrix valid) rfl)

end

theorem selfcore_terminal_listing_real_body_fat {C : Type} (vertices : FiniteListing C) (mark : C)
    (large : 2≤vertices.elements.length) : ∃ a : C,a≠mark := by
  cases same : vertices.elements with
  | nil => simp [same] at large
  | cons a tail =>
    cases tailEq : tail with
    | nil => simp [same,tailEq] at large
    | cons b rest =>
      have nodup := vertices.nodup
      rw [same,tailEq] at nodup
      have different : a≠b := by
        intro equal
        exact (List.pairwise_cons.mp nodup).1 b List.mem_cons_self equal
      by_cases atMark : a=mark
      · exact ⟨b,fun equal => different (atMark.trans equal.symm)⟩
      · exact ⟨a,atMark⟩

noncomputable def selfcoreLiteralFSCompleteCanonicalTerminalRecovery
    {C : Type} (levels : List SelfcoreLiteralMLevel) (vertices : FiniteListing C) (point : C)
    (terminal : FlatStrongGraph C point) (selected : C → Prop) (nonempty : ∃ a,selected a)
    (assignment : {a : C // selected a} → Fin (levels.length+1)) (large : 2≤vertices.elements.length)
    (code : SelfcoreLiteralNativeChainCode levels
      (selfcoreLiteralFSChainStart (levels.length+1) vertices point terminal selected nonempty assignment))
    (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels
        (selfcoreLiteralFSChainStart (levels.length+1) vertices point terminal selected nonempty assignment) code).carrier //
        (selfcoreLiteralNativeChainProduce levels
          (selfcoreLiteralFSChainStart (levels.length+1) vertices point terminal selected nonempty assignment) code).returned.graph.val (some a) none} (fun _ => True)) :=
  selfcoreWholeCanonicalRecoveredTerminalSeedIso levels
    (selfcoreLiteralFSChainStart (levels.length+1) vertices point terminal selected nonempty assignment) code size primitive matrix
    (selfcore_literal_FS_terminal_body_flat (levels.length+1) vertices point terminal selected nonempty assignment)
    (selfcore_terminal_listing_real_body_fat vertices point large)
    (selfcore_literal_FS_seed_actual_mark_validity (levels.length+1) vertices point terminal selected nonempty assignment)
    (selfcore_literal_FS_seed_original_core_acceptance (levels.length+1) vertices point terminal selected nonempty assignment)

noncomputable def selfcoreLiteralIsCompleteCanonicalTerminalRecovery
    {Q : Type} (levels : List SelfcoreLiteralMLevel) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (terminal : FlatMarkedWholeIsGraph Q h child r)
    (assignment : {a : Q // terminal.val.val.val a r} → Fin (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels
      (selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment))
    (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels
        (selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment) code).carrier //
        (selfcoreLiteralNativeChainProduce levels
          (selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment) code).returned.graph.val (some a) none} (fun _ => True)) :=
  selfcoreWholeCanonicalRecoveredTerminalSeedIso levels
    (selfcoreLiteralIsChainStart (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment)
    code size primitive matrix
    (selfcore_literal_Is_terminal_body_flat (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment)
    (by
      refine ⟨⟨h,returnDifferent⟩,?_⟩
      intro same
      exact childDifferent (congrArg Subtype.val same).symm)
    (selfcore_literal_Is_seed_actual_mark_validity (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment)
    (selfcore_literal_Is_seed_original_core_acceptance (levels.length+1) h child r childDifferent returnDifferent returnNotChild vertices terminal assignment)

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))

noncomputable def selfcoreMWholeOrderedOriginalComponentSourceLabels :=
  (selfcoreWholeCanonicalReturnComponentLabels remaining
    (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).symm.trans
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice)

theorem selfcore_M_whole_original_component_ALL_source_coordinates
    (a : MarkedLevelVertex (selfcoreLiteralActualMarkedReturnState level remaining state choice)) :
    (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward
      ((selfcoreWholeCanonicalReturnComponentLabels remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).forward a)=
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward a := by
  change (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
    ((selfcoreWholeCanonicalReturnComponentLabels remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).backward
      ((selfcoreWholeCanonicalReturnComponentLabels remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).forward a))=_
  exact congrArg (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
    ((selfcoreWholeCanonicalReturnComponentLabels remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).left_inverse a)

theorem selfcore_M_whole_original_component_ENTIRE_source_word :
    (markedLevelVertices ((selfcoreWholeCanonicalTerminalNode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))).elements.map
      (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward=
    (selfcoreLiteralActualComponentVertices level remaining state choice).elements.map
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward := by
  have mapped := congrArg (fun xs => xs.map
    (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward)
    (selfcore_whole_canonical_return_ENTIRE_quotient_listing_order remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
  simp only [List.map_map,Function.comp_def] at mapped
  apply Eq.trans mapped.symm
  apply List.map_congr_left
  intro a _
  exact selfcore_M_whole_original_component_ALL_source_coordinates level remaining state choice tail size primitive matrix a

theorem selfcore_M_whole_original_component_ENTIRE_ordinary_source_order :
    ((markedLevelVertices ((selfcoreWholeCanonicalTerminalNode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))).elements.map
      (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward).filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩))=
    (finListing (level.size+3)).elements.filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩)) := by
  have words := selfcore_M_whole_original_component_ENTIRE_source_word level remaining state choice tail size primitive matrix
  have filtered := congrArg (fun xs => xs.filter
    (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩))) words
  exact filtered.trans (selfcore_literal_actual_component_ENTIRE_ordinary_source_order level remaining state choice)

theorem selfcore_M_whole_original_node_ALL_primitive_edges
    (a b : MarkedLevelVertex ((selfcoreWholeCanonicalTerminalNode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))) :
    markedLevelRelation ((selfcoreWholeCanonicalTerminalNode remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)) a b ↔
    level.graph.val.val.val
      ((selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward a)
      ((selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward b) := by
  have actual := selfcore_quotient_ALL_physical_iso_backward_edges
    (selfcoreLiteralNativeChainAdvance level remaining state choice).returned.graph.val
    ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)).relation
    (selfcoreWholeCanonicalTerminalReturnGraphIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice))
    (markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)))
    (selfcoreWholeCanonicalReturnComponentLabels remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (fun _ => rfl) a b
  exact actual.trans (selfcore_literal_actual_M_ALL_canonical_quotient_edges level remaining state choice _ _)

noncomputable def selfcoreActualOriginalMSelectedChild :=
  (selfcoreWholeCanonicalReturnComponentLabels remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).forward
    (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
      (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark))

theorem selfcore_M_whole_original_node_source_after_iso
    (a : (selfcoreLiteralActualMarkedReturnState level remaining state choice).carrier) :
    (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward
      (markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState remaining
          (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
        ((selfcoreWholeCanonicalTerminalReturnGraphIso remaining
          (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).forward a))=
      (selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
        (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) a) := by
  have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
    (selfcoreLiteralActualMarkedReturnState level remaining state choice)
    ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
    (selfcoreWholeCanonicalTerminalReturnGraphIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (selfcoreWholeCanonicalTerminalSeedIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).root a
  exact (congrArg (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward physical.symm).trans
    (selfcore_M_whole_original_component_ALL_source_coordinates level remaining state choice tail size primitive matrix _)

theorem selfcore_M_whole_original_node_child_source_coordinate :
    (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward
      (selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix)=⟨1,by omega⟩ :=
  selfcore_M_whole_original_component_ALL_source_coordinates level remaining state choice tail size primitive matrix _

theorem selfcore_M_whole_original_node_header_source_coordinate :
    (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward
      (markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
        ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
          (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)).header)=⟨0,by omega⟩ := by
  have coordinate := selfcore_M_whole_original_node_source_after_iso level remaining state choice tail size primitive matrix
    (some (selfcoreLiteralNativeChainAdvance level remaining state choice).point)
  have root := (selfcoreWholeCanonicalTerminalSeedIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).root
  have converted := congrArg (fun v => (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward
    (markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)) v)) root
  exact converted.symm.trans (coordinate.trans (selfcore_actual_marked_M_header_source_coordinate level remaining state choice))

theorem selfcore_M_whole_original_node_return_source_coordinate :
    (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward
      (markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)) none)=⟨2,by omega⟩ := by
  have coordinate := selfcore_M_whole_original_node_source_after_iso level remaining state choice tail size primitive matrix none
  have fresh := selfcore_whole_canonical_terminal_return_fresh remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
  have converted := congrArg (fun v => (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward
    (markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)) v)) fresh
  exact converted.symm.trans (coordinate.trans (selfcore_actual_marked_M_return_source_coordinate level remaining state choice))

theorem selfcore_M_whole_original_node_child_proper :
    selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix≠
    markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
      ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)).header := by
  intro same
  have values := congrArg (fun q => ((selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward q).val) same
  have left := congrArg Fin.val (selfcore_M_whole_original_node_child_source_coordinate level remaining state choice tail size primitive matrix)
  have right := congrArg Fin.val (selfcore_M_whole_original_node_header_source_coordinate level remaining state choice tail size primitive matrix)
  have impossible := left.symm.trans (values.trans right)
  change 1=0 at impossible
  omega

theorem selfcore_M_whole_original_node_child_fat (fat : ∃ a : state.carrier,a≠state.mark) :
    MarkedLevelFatChild ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
      (selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix) := by
  have transport := (marked_level_transport_child_fat
    (selfcoreLiteralActualMarkedReturnState level remaining state choice)
    ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
    (selfcoreWholeCanonicalTerminalReturnGraphIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (selfcoreWholeCanonicalTerminalSeedIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).root
    (selfcore_whole_canonical_return_ALL_mark_coordinates remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark))
    (selfcore_actual_marked_M_ALL_role_distinctness level remaining state choice).1).mp
      (selfcore_actual_marked_M_child_fat level remaining state choice fat)
  have selected := selfcore_actual_ordered_component_transport_child_exact _ _
    (selfcoreWholeCanonicalTerminalReturnGraphIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (selfcoreWholeCanonicalTerminalSeedIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).root
    (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark))
  exact Eq.mp (congrArg (MarkedLevelFatChild _) selected) transport

noncomputable def selfcoreMActualWholeOriginalLiteralLevel
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    SelfcoreLiteralMLevel :=
  selfcoreOriginalNodeMSourceLiteralLevel
    (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid))
    (selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat)

theorem selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    selfcoreMActualWholeOriginalLiteralLevel level remaining state choice tail size primitive matrix valid fat=level := by
  let ambient := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
  let node := selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
  let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
  let selected := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
  let selectedFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
  let selectedProper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
  let h := markedLevelLabel (node.returnState ambient) (node.returnState ambient).header
  let r := markedLevelLabel (node.returnState ambient) none
  have noFresh : r≠selected := by
    intro same
    obtain ⟨a,marked,member⟩ := selectedFat.2
    have fresh := (original_tower_return_fresh_fiber ambient node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  exact selfcore_M_source_level_ENTIRE_finite_normalization (markedLevelVertices (node.returnState ambient)) h selected r
    selectedProper (selfcore_original_node_physical_return_header_different ambient node) noFresh
    (selfcoreOriginalNodeMPhysicalPrimitive ambient node nodeValid selected selectedFat) level
    (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_header_source_coordinate level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_child_source_coordinate level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_return_source_coordinate level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_component_ENTIRE_ordinary_source_order level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_ALL_primitive_edges level remaining state choice tail size primitive matrix)

end

noncomputable def selfcoreActualWholeOriginalOrderedMLevels :
    (levels : List SelfcoreLiteralMLevel) → (state : SelfcoreNativeChainState (levels.length+1)) →
    (code : SelfcoreLiteralNativeChainCode levels state) → (size : Nat) →
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) →
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) →
    T1T2Collapse state.returned.graph.val (some state.mark) →
    (∃ a : state.carrier,a≠state.mark) → List SelfcoreLiteralMLevel
  | [],_,_,_,_,_,_,_ => []
  | level::remaining,state,code,size,primitive,matrix,valid,fat =>
    selfcoreMActualWholeOriginalLiteralLevel level remaining state code.fst code.snd size primitive matrix valid fat ::
    selfcoreActualWholeOriginalOrderedMLevels remaining (selfcoreLiteralNativeChainAdvance level remaining state code.fst)
      code.snd size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state code.fst).mp valid)
      (selfcore_literal_actual_advance_preserves_body_fat level remaining state code.fst fat)
termination_by structural levels => levels

theorem selfcore_actual_WHOLE_original_ENTIRE_ordered_M_roster_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    selfcoreActualWholeOriginalOrderedMLevels levels state code size primitive matrix valid fat=levels := by
  induction levels with
  | nil => rfl
  | cons level remaining ih =>
    change selfcoreMActualWholeOriginalLiteralLevel level remaining state code.fst code.snd size primitive matrix valid fat ::
      selfcoreActualWholeOriginalOrderedMLevels remaining (selfcoreLiteralNativeChainAdvance level remaining state code.fst)
        code.snd size primitive matrix
        ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state code.fst).mp valid)
        (selfcore_literal_actual_advance_preserves_body_fat level remaining state code.fst fat)=level::remaining
    have first := selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state code.fst code.snd size primitive matrix valid fat
    have after := ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state code.fst).mp valid)
      (selfcore_literal_actual_advance_preserves_body_fat level remaining state code.fst fat)
    exact (congrArg (fun head => head::_) first).trans (congrArg (List.cons level) after)

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2))
  (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))

theorem selfcore_M_whole_original_selected_child_is_actual_mark
    (member : (selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).region
      (Sum.inr (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).mark)) :
    selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix=
      markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
        (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
        (some ⟨Sum.inr (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).mark,member⟩) := by
  have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
    (selfcoreLiteralActualMarkedReturnState level remaining state choice)
    ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
    (selfcoreWholeCanonicalTerminalReturnGraphIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (selfcoreWholeCanonicalTerminalSeedIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).root
    (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark)
  have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining
    (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    (selfcoreLiteralNativeChainAdvance level remaining state choice).mark
  have marked : (selfcoreWholeCanonicalTerminalBodyLabels remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).forward
      (selfcoreLiteralNativeChainAdvance level remaining state choice).mark=
      ⟨Sum.inr (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).mark,member⟩ :=
    Subtype.ext (selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
  exact physical.trans (congrArg (markedLevelLabel _) (coordinates.trans (congrArg some marked)))

theorem selfcore_M_actual_original_marked_source_level_on_same_node
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (node : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))
    (same : node=selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (member : node.region (Sum.inr (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).mark))
    (nodeValid : (node.returnState (selfcoreLiteralWholeActualMarkedOuterState remaining
      (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)).AllMarksValid)
    (proper : markedLevelLabel (node.returnState _) (some ⟨Sum.inr (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).mark,member⟩)≠
      markedLevelLabel (node.returnState _) (node.returnState _).header)
    (selectedFat : MarkedLevelFatChild (node.returnState _)
      (markedLevelLabel (node.returnState _) (some ⟨Sum.inr (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).mark,member⟩))) :
    selfcoreOriginalNodeMSourceLiteralLevel _ node nodeValid
      (markedLevelLabel (node.returnState _) (some ⟨Sum.inr (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).mark,member⟩))
      proper selectedFat=level := by
  cases same
  have selected := selfcore_M_whole_original_selected_child_is_actual_mark level remaining state choice tail size primitive matrix member
  have recovered := selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state choice tail size primitive matrix valid fat
  unfold selfcoreMActualWholeOriginalLiteralLevel at recovered
  simpa only [selected] using recovered

end

theorem selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (ambientValid : (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).AllMarksValid)
    (marked : (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).marks
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark))
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) (before : levels.length<depth)
    (agreement : ∀ i,i≤levels.length → frame.region i=
      (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region i)
    (j : Nat) (bound : j<levels.length) :
    selfcoreOriginalAncestorLiteralMLevel (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      ambientValid (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) marked
      terminal least frame finalRegion (levels.length-j) (by omega) (by omega)=levels[j] := by
  induction levels generalizing j with
  | nil => simp only [List.length_nil] at bound; omega
  | cons level remaining ih =>
    cases j with
    | zero =>
      let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
      let suffixNode := selfcoreWholeCanonicalTerminalNode remaining next code.snd size primitive matrix
      let node := selfcoreOriginalAncestorNode
        (selfcoreLiteralWholeActualMarkedOuterState (level::remaining) state code size primitive matrix)
        frame (remaining.length+1) (by omega) (by simp only [List.length_cons] at before; omega)
      have same : node=suffixNode := by
        apply selfcore_original_source_node_region_unique _ _ _
        exact (agreement (remaining.length+1) (by simp only [List.length_cons]; omega)).trans
          (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state code size primitive matrix
            (remaining.length+1) (by omega)).1
      unfold selfcoreOriginalAncestorLiteralMLevel
      simp only [List.length_cons,Nat.sub_zero,List.getElem_cons_zero]
      exact selfcore_M_actual_original_marked_source_level_on_same_node level remaining state code.fst code.snd size primitive matrix
        valid fat node same _ _ _ _
    | succ j =>
      have suffixPrefix : ∀ i,i≤remaining.length → frame.region i=
          (selfcoreLiteralWholeFinalAAncestorFrame remaining
            (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd size primitive matrix).region i := by
        intro i bounded
        exact (agreement i (by simp only [List.length_cons]; omega)).trans
          (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state code size primitive matrix i (by omega)).1
      have recovered := ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd matrix
        ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state code.fst).mp valid)
        (selfcore_literal_actual_advance_preserves_body_fat level remaining state code.fst fat)
        ambientValid marked terminal least frame finalRegion (by simp only [List.length_cons] at before; omega)
        suffixPrefix j (by simp only [List.length_cons] at bound; omega)
      simp only [List.length_cons,List.getElem_cons_succ,Nat.succ_eq_add_one,Nat.add_sub_add_right]
      exact recovered


theorem selfcore_WHOLE_independent_original_canonical_M_schedule_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let terminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let least := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    selfcoreOriginalAncestorNativeMLevels actual ambientValid
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) rfl terminal least frame rfl=levels := by
  dsimp only
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
  let terminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
  let least := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
  let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  apply List.ext_getElem
  · have length := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual ambientValid
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) rfl terminal least frame rfl
    simpa only [Nat.add_sub_cancel] using length
  · intro j before beforeNative
    have order := selfcore_original_ancestor_NATIVE_M_list_ALL_exact_source_order actual ambientValid
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) rfl terminal least frame rfl j (by omega)
    have recovered := selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix valid fat
      ambientValid rfl terminal least frame rfl (by omega) (fun _ _ => rfl) j beforeNative
    simp only [Nat.add_sub_cancel] at order
    exact order.trans recovered


theorem selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (ambientValid : (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).AllMarksValid)
    (marked : (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).marks
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark))
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) :
    depth=levels.length+1 ∧
      selfcoreOriginalAncestorNativeMLevels (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
        ambientValid (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) marked terminal least frame finalRegion=levels := by
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
  let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
  let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  have depths := selfcore_original_least_terminal_source_depth_unique actual
    (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal nativeTerminal least nativeLeast frame nativeFrame finalRegion rfl
  have schedules := selfcore_original_WHOLE_canonical_source_native_schedule_unique actual ambientValid
    (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) marked terminal nativeTerminal least nativeLeast frame nativeFrame finalRegion rfl
  exact ⟨depths,schedules.trans
    (selfcore_WHOLE_independent_original_canonical_M_schedule_recovered levels state code size primitive matrix flat valid fat)⟩


theorem selfcore_A_finite_primitive_package_HEq_from_cast {n k : Nat} (sizes : n=k)
    (first : FlatMarkedWholeValidGraph (Fin (n+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (second : FlatMarkedWholeValidGraph (Fin (k+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (edges : ∀ a b,first.val.val a b ↔ second.val.val
      (Fin.cast (congrArg (fun i => i+2) sizes) a) (Fin.cast (congrArg (fun i => i+2) sizes) b)) : HEq first second := by
  cases sizes
  apply heq_of_eq
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  exact propext (edges a b)

theorem selfcore_A_original_source_pin_ALL_numeric_coordinates {Q : Type}
    (vertices : FiniteListing Q) (h child : Q) (different : child≠h) (n : Nat)
    (labels : LabelIso Q (Fin (n+2)))
    (header : labels.forward h=⟨0,by omega⟩) (childRole : labels.forward child=⟨1,by omega⟩)
    (order : (vertices.elements.map labels.forward).filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (n+2)) ∧ q≠⟨1,by omega⟩))=
      (finListing (n+2)).elements.filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (n+2)) ∧ q≠⟨1,by omega⟩))) (a : Q) :
    ((selfcoreASourcePinnedFinLabels vertices h child different).forward a).val=(labels.forward a).val := by
  have predicate : (fun b : Fin (n+2) => decide (b≠labels.forward h ∧ b≠labels.forward child))=
      (fun b => decide (b≠(⟨0,by omega⟩ : Fin (n+2)) ∧ b≠⟨1,by omega⟩)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,header,childRole]
  have ordered : (vertices.elements.map labels.forward).filter
      (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child))=
      (finListing (n+2)).elements.filter
      (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child)) := by
    rw [predicate]
    exact order
  have numeric := selfcore_A_source_pinned_ALL_ordinary_order_numeric_coordinates vertices (finListing (n+2)) labels h child different ordered a
  have roles := selfcore_A_pin_ALL_numeric_role_congruence (finListing (n+2))
    (labels.forward h) (⟨0,by omega⟩ : Fin (n+2)) (labels.forward child) (⟨1,by omega⟩ : Fin (n+2)) header childRole
    (fun same => different (label_iso_injective labels same))
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (labels.forward a)
  exact numeric.symm.trans (roles.trans (selfcore_standard_A_source_pin_ALL_numeric_identity n (labels.forward a)))

theorem selfcore_A_original_source_ENTIRE_finite_primitive_normalization {Q : Type}
    (vertices : FiniteListing Q) (h child : Q) (different : child≠h)
    (primitive : FlatMarkedWholeValidGraph Q h child) (n : Nat)
    (target : FlatMarkedWholeValidGraph (Fin (n+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
    (labels : LabelIso Q (Fin (n+2)))
    (header : labels.forward h=⟨0,by omega⟩) (childRole : labels.forward child=⟨1,by omega⟩)
    (order : (vertices.elements.map labels.forward).filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (n+2)) ∧ q≠⟨1,by omega⟩))=
      (finListing (n+2)).elements.filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (n+2)) ∧ q≠⟨1,by omega⟩)))
    (edges : ∀ a b,primitive.val.val a b ↔ target.val.val (labels.forward a) (labels.forward b)) :
    HEq ((selfcoreASourcePinnedFinGraphLabels vertices h child different).forward primitive) target := by
  let pin := selfcoreASourcePinnedFinLabels vertices h child different
  have pinSize := bijection_listing_length vertices (finListing _) pin.forward pin.backward pin.left_inverse pin.right_inverse
  have sourceSize := bijection_listing_length vertices (finListing (n+2)) labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [fin_listing_length] at pinSize sourceSize
  have sizes : (subtypeListing vertices (fun a => a≠h ∧ a≠child)).elements.length=n := by omega
  have coordinates : ∀ a,Fin.cast (congrArg (fun k => k+2) sizes) (pin.forward a)=labels.forward a := by
    intro a
    apply Fin.ext
    exact selfcore_A_original_source_pin_ALL_numeric_coordinates vertices h child different n labels header childRole order a
  have backwards : ∀ a,labels.forward (pin.backward a)=Fin.cast (congrArg (fun k => k+2) sizes) a := by
    intro a
    have coordinate := coordinates (pin.backward a)
    rw [pin.right_inverse] at coordinate
    exact coordinate.symm
  apply selfcore_A_finite_primitive_package_HEq_from_cast sizes
  intro a b
  change primitive.val.val (pin.backward a) (pin.backward b) ↔ target.val.val _ _
  have actual := edges (pin.backward a) (pin.backward b)
  rw [backwards a,backwards b] at actual
  exact actual


theorem selfcore_native_original_recovery_iso_preserves_body_fat {parts : Nat}
    {first second : SelfcoreNativeChainState parts} (iso : SelfcoreNativeChainStateIso first second)
    (fat : ∃ a : first.carrier,a≠first.mark) : ∃ a : second.carrier,a≠second.mark := by
  let body := selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh
  have marked : body.forward first.mark=second.mark :=
    Option.some.inj ((selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso.graph iso.fresh first.mark).symm.trans iso.mark)
  obtain ⟨a,different⟩ := fat
  refine ⟨body.forward a,?_⟩
  intro same
  exact different (label_iso_injective body (same.trans marked.symm))

theorem selfcore_original_COMPLETE_canonical_seed_actual_flat_AND_fat
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
    (m : actual.carrier) (marked : actual.marks m)
    (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
    (terminal : OriginalTowerReturnNode actual)
    (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth)
    (finalRegion : frame.region depth=terminal.region) :
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    Acyclic (deleteVertex (fun a b => seed.returned.graph.val (some a) (some b)) seed.point) ∧
      (∃ a : seed.carrier,a≠seed.mark) := by
  let levels := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual valid m marked terminal least frame finalRegion
  have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
  have arity : levels.length+1=depth := by
    change (selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion).length+1=depth
    rw [count]
    omega
  let node := selfcoreOriginalAncestorNode actual frame (levels.length+1) (by omega) (by omega)
  let physical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) (by omega)
  have nodes : node=terminal := by
    apply selfcore_original_source_node_region_unique actual
    change frame.region (levels.length+1)=terminal.region
    exact (congrArg frame.region arity).trans finalRegion
  have flat : Acyclic (deleteVertex (inducedRelation actual.relation node.region) node.entry) := by
    have terminalFlat := (selfcoreOriginalTerminalBodyFlat actual loopless shape m marks terminal least).property.2.1
    exact Eq.mp (congrArg (fun n : OriginalTowerReturnNode actual =>
      Acyclic (deleteVertex (inducedRelation actual.relation n.region) n.entry)) nodes.symm) terminalFlat
  have physicalFlat : Acyclic (deleteVertex (fun a b => physical.returned.graph.val (some a) (some b)) physical.point) := flat
  have physicalFat : ∃ a : physical.carrier,a≠physical.mark := by
    obtain ⟨a,inside,different⟩ := least.2.2.1
    have member : node.region a := Eq.mp (congrArg (fun n : OriginalTowerReturnNode actual => n.region a) nodes.symm) inside
    refine ⟨⟨a,member⟩,?_⟩
    intro same
    exact different (congrArg Subtype.val same)
  let iso := selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape valid m marked marks terminal least frame finalRegion
  exact ⟨(selfcore_native_chain_tagged_iso_actual_body_flat_iff iso).mp physicalFlat,
    selfcore_native_original_recovery_iso_preserves_body_fat iso physicalFat⟩

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
  (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)

theorem selfcore_WHOLE_original_outer_getter_ENTIRE_primitive_recovered :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let final := selfcoreLiteralNativeChainProduce levels state code
    let actualValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let different := selfcore_actual_marked_A_child_different size final.vertices final.point primitive final.returned matrix final.mark
    HEq ((selfcoreASourcePinnedFinGraphLabels (markedLevelVertices actual)
      (markedLevelLabel actual actual.header) (markedLevelLabel actual (Sum.inr final.mark)) different).forward
      (selfcoreOriginalOuterAPhysicalPrimitive actual actualValid (Sum.inr final.mark) rfl)) primitive := by
  dsimp only
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let final := selfcoreLiteralNativeChainProduce levels state code
  let actualValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
  let different := selfcore_actual_marked_A_child_different size final.vertices final.point primitive final.returned matrix final.mark
  let labels := selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
    final.vertices final.point primitive final.returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
  have ordinary := selfcore_actual_A_component_ENTIRE_ordinary_source_order
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point primitive final.returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
    (fun q => q≠(⟨0,by omega⟩ : Fin (size+2)) ∧ q≠⟨1,by omega⟩) (fun member => member.2 rfl)
  have decisions : (fun b : Fin (size+2) => @decide (b≠(⟨0,by omega⟩ : Fin (size+2)) ∧ b≠⟨1,by omega⟩)
      (Classical.propDecidable _))=(fun b => decide (b≠(⟨0,by omega⟩ : Fin (size+2)) ∧ b≠⟨1,by omega⟩)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
  rw [decisions] at ordinary
  exact selfcore_A_original_source_ENTIRE_finite_primitive_normalization (markedLevelVertices actual)
    (markedLevelLabel actual actual.header) (markedLevelLabel actual (Sum.inr final.mark)) different
    (selfcoreOriginalOuterAPhysicalPrimitive actual actualValid (Sum.inr final.mark) rfl) size primitive labels
    (selfcore_actual_marked_A_header_source_coordinate size final.vertices final.point primitive final.returned matrix final.mark)
    (selfcore_actual_marked_A_ALL_body_source_coordinates size final.vertices final.point primitive final.returned matrix final.mark final.mark)
    ordinary
    (selfcore_actual_A_component_ALL_original_primitive_edges (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
      final.vertices final.point primitive final.returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix)

theorem selfcore_WHOLE_original_complete_pinned_code_ENTIRE_outer_primitive_recovered
    (core : SelfcoreNativeChainStateCore state)
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) :
    HEq (selfcoreOriginalOuterACompletePinnedLiteralCode
      (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
      (selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix)
      (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) rfl (fun _ marked => Or.inr marked)
      terminal least frame finalRegion).fst primitive := by
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let actualValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
  change HEq ((selfcoreASourcePinnedFinGraphLabels (markedLevelVertices actual)
    (markedLevelLabel actual actual.header) (markedLevelLabel actual (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark))
    (selfcore_original_outer_A_marked_child_proper actual (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal least)).forward
    (selfcoreOriginalOuterAPhysicalPrimitive actual actualValid (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) rfl)) primitive
  exact selfcore_WHOLE_original_outer_getter_ENTIRE_primitive_recovered levels state code size primitive matrix valid fat

theorem selfcore_WHOLE_original_complete_pinned_code_ENTIRE_outer_primitive_AND_matrix_recovered
    (core : SelfcoreNativeChainStateCore state)
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let actualValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ marked => Or.inr marked
    let recoveredLevels := selfcoreOriginalAncestorNativeMLevels actual actualValid m rfl terminal least frame finalRegion
    let recoveredSeed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape actualValid m rfl marks terminal least frame finalRegion
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape actualValid m rfl marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun a => a≠markedLevelLabel actual actual.header ∧ a≠markedLevelLabel actual m)).elements.length
    let iso : GraphIso (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).val
      (selfcoreLiteralNativeChainOuterGraph recoveredLevels recoveredSeed recovered.snd.fst recoveredSize recovered.fst recovered.snd.snd).val :=
      selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape actualValid m rfl marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape actualValid m rfl marks terminal least frame finalRegion
    HEq recovered.fst primitive ∧
      (selfcoreLiteralOuterAWholeMatrixLabels levels recoveredLevels state recoveredSeed code recovered.snd.fst
        size recoveredSize primitive recovered.fst matrix recovered.snd.snd iso coordinates.1 coordinates.2).forward matrix=recovered.snd.snd := by
  dsimp only
  constructor
  · exact selfcore_WHOLE_original_complete_pinned_code_ENTIRE_outer_primitive_recovered levels state code size primitive matrix valid fat core terminal least frame finalRegion
  · exact selfcore_literal_outer_A_WHOLE_ENTIRE_matrix_recovered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem selfcore_WHOLE_independent_original_complete_reverse_extraction_join
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (core : SelfcoreNativeChainStateCore state)
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let actualValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ marked => Or.inr marked
    let recoveredLevels := selfcoreOriginalAncestorNativeMLevels actual actualValid m rfl terminal least frame finalRegion
    let recoveredSeed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape actualValid m rfl marks terminal least frame finalRegion
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape actualValid m rfl marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun a => a≠markedLevelLabel actual actual.header ∧ a≠markedLevelLabel actual m)).elements.length
    let iso : GraphIso (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).val
      (selfcoreLiteralNativeChainOuterGraph recoveredLevels recoveredSeed recovered.snd.fst recoveredSize recovered.fst recovered.snd.snd).val :=
      selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape actualValid m rfl marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape actualValid m rfl marks terminal least frame finalRegion
    recoveredLevels=levels ∧ HEq recovered.fst primitive ∧
      (selfcoreLiteralOuterAWholeMatrixLabels levels recoveredLevels state recoveredSeed code recovered.snd.fst
        size recoveredSize primitive recovered.fst matrix recovered.snd.snd iso coordinates.1 coordinates.2).forward matrix=recovered.snd.snd ∧
      SelfcoreLiteralWholeNativeReverseChoiceTrace levels recoveredLevels state recoveredSeed code recovered.snd.fst
        (selfcoreLiteralOuterAWholeChildTaggedIso levels recoveredLevels state recoveredSeed code recovered.snd.fst
          size recoveredSize primitive recovered.fst matrix recovered.snd.snd iso coordinates.1 coordinates.2) := by
  dsimp only
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let loopless := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
  let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
  let actualValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
  let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
  let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ marked => Or.inr marked
  have roster := selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix flat valid fat
    actualValid rfl terminal least frame finalRegion
  have outer := selfcore_WHOLE_original_complete_pinned_code_ENTIRE_outer_primitive_AND_matrix_recovered levels state code size primitive matrix valid fat core terminal least frame finalRegion
  refine ⟨roster.2,outer.1,outer.2,?_⟩
  have seedProps := selfcore_original_COMPLETE_canonical_seed_actual_flat_AND_fat actual loopless shape actualValid m rfl marks terminal least frame finalRegion
  exact selfcore_literal_WHOLE_arbitrary_chain_ALL_actual_primitive_choices_recovered _ _ _ _ _ _ flat seedProps.1 fat seedProps.2 _

end

section
variable {Q C : Type} (vertices : FiniteListing Q) (h child r : Q)
  (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child) (point : C)

theorem selfcore_M_source_expanded_ALL_quotient_coordinates
    (a : SelfcoreNativeOneChildCarrier Q child C) :
    selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3))
      ((selfcoreMSourceExpandedCarrierLabels vertices h child r childDifferent returnDifferent returnNotChild).forward a)=
      (selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward
        (selfcoreNativeOneChildLabel child a) := by
  cases a with
  | inl a => rfl
  | inr a => exact (selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild).2.1.symm

theorem selfcore_M_source_expanded_return_ALL_decoded_quotient_coordinates
    (a : Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}) :
    selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3))
      (levelReturnDecode (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3)) point ⟨2,by omega⟩)
        ((selfcoreMSourceExpandedReturnLabels vertices h child r childDifferent returnDifferent returnNotChild point).forward a))=
      (selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward
        (selfcoreNativeOneChildLabel child (levelReturnDecode (selfcoreNativeOneChildEntry child point r) a)) := by
  cases a with
  | none =>
    change selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3))
      (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin ((subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3)) point ⟨2,by omega⟩)=_
    simp only [levelReturnDecode,selfcore_native_one_child_ALL_entries_exact]
    exact (selfcore_M_source_pinned_Fin_ALL_role_coordinates vertices h child r childDifferent returnDifferent returnNotChild).2.2.symm
  | some a => exact selfcore_M_source_expanded_ALL_quotient_coordinates vertices h child r childDifferent returnDifferent returnNotChild a.val

end

section
variable (actual : MarkedStrongState.{0}) (node : OriginalTowerReturnNode actual)
  (valid : (node.returnState actual).AllMarksValid) (loopless : Loopless actual.relation)
  (localLoopless : Loopless (node.returnState actual).relation)
  (q : MarkedLevelVertex (node.returnState actual))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState actual) a=r → a=markedLevelEntry (node.returnState actual) r)
  (different : q≠markedLevelLabel (node.returnState actual) (node.returnState actual).header)
  (fat : MarkedLevelFatChild (node.returnState actual) q)
  (remaining : List SelfcoreLiteralMLevel) (frame : TowerPhysicalAncestorFrame actual (remaining.length+2))
  (parentRegion : frame.region (remaining.length+1)=node.region)
  (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q)
  (mark : {a : actual.carrier // node.region a}) (member : markedLevelLabel (node.returnState actual) (some mark)=q)

theorem selfcore_original_M_parent_actual_advance_ALL_source_pin_coordinates
    (noFresh : markedLevelLabel (node.returnState actual) none≠q)
    (a : (node.returnState actual).carrier) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (level.size+3))
      (levelReturnDecode (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (level.size+3)) child.point ⟨2,by omega⟩)
        ((selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).forward a))=
      (selfcoreMSourcePinnedFinLabels (markedLevelVertices (node.returnState actual))
        (markedLevelLabel (node.returnState actual) (node.returnState actual).header) q (markedLevelLabel (node.returnState actual) none)
        different (selfcore_original_node_physical_return_header_different actual node) noFresh).forward
        (markedLevelLabel (node.returnState actual) a) := by
  dsimp only
  let targets := markedLevelVertices (node.returnState actual)
  let h := markedLevelLabel (node.returnState actual) (node.returnState actual).header
  let r := markedLevelLabel (node.returnState actual) none
  let point : SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
    ⟨markedLevelEntry (node.returnState actual) q,(marked_level_entry_spec (node.returnState actual) q).1⟩
  let pin := selfcoreMSourcePinnedFinLabels targets h q r different (selfcore_original_node_physical_return_header_different actual node) noFresh
  let old := selfcoreOriginalNodeMNativeReturnGraphIso actual node valid localLoopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  have raw := selfcore_M_source_expanded_return_ALL_decoded_quotient_coordinates targets h q r different
    (selfcore_original_node_physical_return_header_different actual node) noFresh point (old.forward a)
  have encoded := selfcore_original_node_M_return_reconstruction_ALL_physical_coordinates actual node valid localLoopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) a
  have decoded := congrArg (fun v => selfcoreNativeOneChildLabel q (levelReturnDecode (selfcoreNativeOneChildEntry q point r) v)) encoded
  have inverse := congrArg (selfcoreNativeOneChildLabel q) (level_return_decode_encode (selfcoreNativeOneChildEntry q point r)
    ((selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel (node.returnState actual))
      (markedLevelEntry (node.returnState actual)) (fun z => (marked_level_entry_spec (node.returnState actual) z).1) q singleton).forward a))
  have physical := selfcore_canonical_one_child_physical_ALL_original_labels_exact (markedLevelLabel (node.returnState actual))
    (markedLevelEntry (node.returnState actual)) (fun z => (marked_level_entry_spec (node.returnState actual) z).1) q singleton a
  exact raw.trans (congrArg pin.forward (decoded.trans (inverse.trans physical)))

end
theorem selfcore_M_original_source_pin_ALL_numeric_coordinates {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (level : SelfcoreLiteralMLevel)
    (labels : LabelIso Q (Fin (level.size+3)))
    (header : labels.forward h=⟨0,by omega⟩) (childRole : labels.forward child=⟨1,by omega⟩)
    (returnRole : labels.forward r=⟨2,by omega⟩)
    (order : (vertices.elements.map labels.forward).filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩))=
      (finListing (level.size+3)).elements.filter
      (fun q => decide (q≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ q≠⟨1,by omega⟩ ∧ q≠⟨2,by omega⟩)))
    (a : Q) :
    ((selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward a).val=(labels.forward a).val := by
  have predicate : (fun b : Fin (level.size+3) => decide (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r))=
      (fun b => decide (b≠(⟨0,by omega⟩ : Fin (level.size+3)) ∧ b≠⟨1,by omega⟩ ∧ b≠⟨2,by omega⟩)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,header,childRole,returnRole]
  have ordered : (vertices.elements.map labels.forward).filter
      (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r))=
    (finListing (level.size+3)).elements.filter
      (fun b => decide (b≠labels.forward h ∧ b≠labels.forward child ∧ b≠labels.forward r)) := by
    rw [predicate]
    exact order
  have numeric := selfcore_M_source_pinned_ALL_ordinary_order_numeric_coordinates vertices (finListing (level.size+3)) labels
    h child r childDifferent returnDifferent returnNotChild ordered a
  have roles := selfcore_M_pin_ALL_numeric_role_congruence (finListing (level.size+3))
      (labels.forward h) (⟨0,by omega⟩ : Fin (level.size+3))
      (labels.forward child) (⟨1,by omega⟩ : Fin (level.size+3))
      (labels.forward r) (⟨2,by omega⟩ : Fin (level.size+3)) header childRole returnRole
      (fun same => childDifferent (label_iso_injective labels same))
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (fun same => returnDifferent (label_iso_injective labels same))
      (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega)
      (fun same => returnNotChild (label_iso_injective labels same))
      (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (labels.forward a)
  exact numeric.symm.trans (roles.trans (selfcore_standard_M_source_pin_ALL_numeric_identity level.size (labels.forward a)))


section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))

theorem selfcore_M_WHOLE_canonical_parent_actual_original_node :
    selfcoreOriginalAncestorNode (selfcoreLiteralWholeActualMarkedOuterState (level::remaining) state ⟨choice,tail⟩ size primitive matrix)
      (selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix)
      (remaining.length+1) (by omega) (by simp only [List.length_cons]; omega)=
      selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix := by
  apply selfcore_original_source_node_region_unique _ _ _
  exact (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix
    (remaining.length+1) (by omega)).1

theorem selfcore_M_whole_original_ALL_source_pin_numeric_coordinates
    (noFresh : markedLevelLabel ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)) none≠
      selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix)
    (a : MarkedLevelVertex ((selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).returnState
      (selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix))) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let node := selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    ((selfcoreMSourcePinnedFinLabels (markedLevelVertices (node.returnState actual))
      (markedLevelLabel (node.returnState actual) (node.returnState actual).header) q (markedLevelLabel (node.returnState actual) none)
      (selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix)
      (selfcore_original_node_physical_return_header_different actual node) noFresh).forward a).val=
      ((selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix).forward a).val := by
  dsimp only
  exact selfcore_M_original_source_pin_ALL_numeric_coordinates _ _ _ _
    (selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix)
    (selfcore_original_node_physical_return_header_different _ _) noFresh level
    (selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_header_source_coordinate level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_child_source_coordinate level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_node_return_source_coordinate level remaining state choice tail size primitive matrix)
    (selfcore_M_whole_original_component_ENTIRE_ordinary_source_order level remaining state choice tail size primitive matrix) a

theorem selfcore_M_whole_original_ALL_other_components_singleton :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let node := selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let selected := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    ∀ q,q≠selected → ∀ a,markedLevelLabel (node.returnState actual) a=q → a=markedLevelEntry (node.returnState actual) q := by
  dsimp only
  let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
  let node := selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
  let iso := selfcoreWholeCanonicalTerminalReturnGraphIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
  let labels := selfcoreMWholeOrderedOriginalComponentSourceLabels level remaining state choice tail size primitive matrix
  have coordinates : ∀ a, selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point (iso.backward a)=
      labels.forward (markedLevelLabel (node.returnState actual) a) := by
    intro a
    have physical := selfcore_M_whole_original_node_source_after_iso level remaining state choice tail size primitive matrix (iso.backward a)
    have inverse := congrArg (fun a => labels.forward (markedLevelLabel (node.returnState actual) a)) (iso.right_inverse a)
    exact physical.symm.trans inverse
  intro q different a member
  let entry := markedLevelEntry (node.returnState actual) q
  have entryMember := (marked_level_entry_spec (node.returnState actual) q).1
  have sourceA := (coordinates a).trans (congrArg labels.forward member)
  have sourceEntry := (coordinates entry).trans (congrArg labels.forward entryMember)
  have notChild : labels.forward q≠(⟨1,by omega⟩ : Fin (level.size+3)) := by
    intro same
    exact different (label_iso_injective labels (same.trans
      (selfcore_M_whole_original_node_child_source_coordinate level remaining state choice tail size primitive matrix).symm))
  have same := selfcore_return_source_ALL_nonchild_fibers_singleton (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point
    (iso.backward a) (iso.backward entry) (sourceA.trans sourceEntry.symm) (fun equality => notChild (sourceA.symm.trans equality))
  exact (iso.right_inverse a).symm.trans ((congrArg iso.forward same).trans (iso.right_inverse entry))

end

theorem selfcore_original_M_child_region_same_node (actual : MarkedStrongState.{0})
    (first second : OriginalTowerReturnNode actual) (same : first=second)
    (m : actual.carrier) (memberFirst : first.region m) (memberSecond : second.region m) :
    originalTowerChildRegion actual first (markedLevelLabel (first.returnState actual) (some ⟨m,memberFirst⟩))=
      originalTowerChildRegion actual second (markedLevelLabel (second.returnState actual) (some ⟨m,memberSecond⟩)) := by
  cases same
  rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))


theorem selfcore_M_whole_original_child_ALL_actual_body_coordinates
    (a : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let node := selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    markedLevelLabel (node.returnState actual)
      (some ((selfcoreWholeCanonicalTerminalBodyLabels remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).forward a))=
      selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix ↔
      markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) (some a)=
        markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice)
          (some (selfcoreLiteralNativeChainAdvance level remaining state choice).mark) := by
  intro actual node
  let component := selfcoreWholeCanonicalReturnComponentLabels remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
  have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
    (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
    (selfcoreWholeCanonicalTerminalReturnGraphIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
    (selfcoreWholeCanonicalTerminalSeedIso remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix).root (some a)
  have body := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining
    (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix a
  have target := physical.trans (congrArg (markedLevelLabel (node.returnState actual)) body)
  have moved := congrArg (fun label => label=selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix) target
  exact (Iff.of_eq moved).symm.trans
    ⟨fun same => label_iso_injective component same,fun same => congrArg component.forward same⟩

theorem selfcore_M_WHOLE_actual_original_child_region_binding :
    (selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix).region (remaining.length+2)=
      originalTowerChildRegion (selfcoreLiteralWholeActualMarkedOuterState remaining
        (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalNode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix)
        (selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix) := by
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let actual := selfcoreLiteralWholeActualMarkedOuterState remaining next tail size primitive matrix
  let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
  let labels := selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix
  have terminal := (selfcore_literal_WHOLE_final_A_frame_exact_source_length_terminal_and_entry (level::remaining) state ⟨choice,tail⟩ size primitive matrix).1
  apply funext
  intro v
  apply propext
  have region := Iff.of_eq (congrFun terminal v)
  refine region.trans ⟨?_,?_⟩
  · rintro ⟨old,embedding⟩
    let a := selfcoreLiteralNativeChainOldEmbedding level remaining state choice old
    refine ⟨labels.forward a,?_,?_⟩
    · exact embedding.trans (selfcore_whole_canonical_terminal_body_ALL_physical_coordinates remaining next tail size primitive matrix a).symm
    · apply (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix a).mpr
      exact selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice old
  · rintro ⟨a,physical,member⟩
    let before := labels.backward a
    have coordinates := selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix before
    have returned : labels.forward before=a := labels.right_inverse a
    have moved := Eq.mp (congrArg (fun a => markedLevelLabel (node.returnState actual) (some a)=
      selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix) returned.symm) member
    have child := coordinates.mp moved
    obtain ⟨old,embedded,_⟩ := (selfcore_actual_marked_M_ENTIRE_child_fiber level remaining state choice (some before)).mp child
    have oldBody := Option.some.inj embedded
    refine ⟨old,?_⟩
    have all := selfcore_whole_canonical_terminal_body_ALL_physical_coordinates remaining next tail size primitive matrix before
    have labelPhysical := congrArg Subtype.val returned
    have oldPhysical := congrArg (fun a => (Sum.inr (selfcoreWholeChainOriginalEmbedding remaining next tail a) : actual.carrier)) oldBody
    exact physical.trans (labelPhysical.symm.trans (all.trans oldPhysical))

end

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_parent_extraction_ALL_input_finite_coordinates
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked
    ∀ a : (selfcoreLiteralActualMarkedReturnState level remaining state choice).carrier,
      (selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (sourceLevel.size+3))
        (levelReturnDecode (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) child.point ⟨2,by omega⟩)
          ((selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node nodeValid localLoopless q singleton proper qFat
            remaining frame parentRegion childRegion mark member).forward
            ((selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix).forward a)))).val=
        ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
          (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) a)).val := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh a
  have extracted := selfcore_original_M_parent_actual_advance_ALL_source_pin_coordinates actual node nodeValid localLoopless q singleton proper qFat
    remaining frame parentRegion childRegion mark member noFresh
    ((selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix).forward a)
  have pin := selfcore_M_whole_original_ALL_source_pin_numeric_coordinates level remaining state choice tail size primitive matrix noFresh
    (markedLevelLabel (node.returnState actual) ((selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix).forward a))
  have physical := selfcore_M_whole_original_node_source_after_iso level remaining state choice tail size primitive matrix a
  exact (congrArg Fin.val extracted).trans (pin.trans (congrArg Fin.val physical))

theorem selfcore_M_WHOLE_original_parent_extraction_tagged_iso_AND_ALL_input_finite_coordinates
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked
    ∃ iso : SelfcoreNativeChainStateIso next
      (selfcoreOriginalNodeMActualAdvance actual node nodeValid localLoopless q singleton proper qFat remaining frame parentRegion childRegion mark member),
    ∀ a : (selfcoreLiteralActualMarkedReturnState level remaining state choice).carrier,
      (selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (sourceLevel.size+3))
        (levelReturnDecode (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) child.point ⟨2,by omega⟩)
          (iso.graph.forward a))).val=
        ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
          (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) a)).val := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh
  let ambientLoopless := (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1
  let suffixFrame := selfcoreLiteralWholeFinalAAncestorFrame remaining next tail size primitive matrix
  let canonical := selfcoreOriginalNodeMParentActualAdvanceTaggedIso actual ambientLoopless node nodeValid localLoopless q singleton proper qFat
    remaining frame parentRegion childRegion mark member
  let suffixIso : SelfcoreNativeChainStateIso
      (selfcoreWholeCanonicalTerminalPhysicalSeed remaining next tail size primitive matrix)
      (selfcoreOriginalNodeMActualAdvance actual node nodeValid localLoopless q singleton proper qFat remaining frame parentRegion childRegion mark member) := by
    refine ⟨canonical.graph,canonical.fresh,canonical.root,canonical.mark,?_⟩
    intro row
    have assignments := selfcore_original_node_frame_minimum_ALL_common_prefixes actual node frame suffixFrame
      (remaining.length+1) (by omega) (by omega) parentRegion rfl
      (fun j bounded => (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix j bounded).1) row
    exact (canonical.minimum row).trans assignments
  let iso := (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).trans suffixIso
  refine ⟨iso,?_⟩
  intro a
  exact selfcore_M_WHOLE_original_parent_extraction_ALL_input_finite_coordinates level remaining state choice tail size primitive matrix valid fat a

end

theorem selfcore_native_return_decoded_quotient_equals_physical_source {Q C : Type}
    (child r : Q) (point : C)
    (a : Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}) :
    selfcoreNativeOneChildLabel child (levelReturnDecode (selfcoreNativeOneChildEntry child point r) a)=
      selfcoreNativeReturnPhysicalSourceLabel child r point a := by
  cases a with
  | none => exact selfcore_native_one_child_ALL_entries_exact child point r
  | some a => rfl

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))

theorem selfcore_literal_actual_primitive_ALL_physical_source_coordinates
    (a : Option (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first).carrier) :
    (selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (firstLevel.size+3)) ⟨2,by omega⟩ firstState.point a)=
      selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (secondLevel.size+3)) ⟨2,by omega⟩ secondState.point (iso.graph.forward a) :=
  selfcore_counted_M_cross_frame_ALL_physical_quotient_coordinates (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) a

theorem selfcore_literal_actual_primitive_ALL_numeric_identity_from_physical_coordinates
    (coordinates : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (secondLevel.size+3)) ⟨2,by omega⟩ secondState.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (firstLevel.size+3)) ⟨2,by omega⟩ firstState.point a).val)
    (q : Fin (firstLevel.size+3)) :
    ((selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward q).val=q.val := by
  let a := selfcoreLiteralActualReturnSourceEntry firstLevel remaining firstState first q
  let labels := selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso
  have entry := selfcore_literal_actual_return_source_ENTIRE_entry_coordinates firstLevel remaining firstState first q
  have physical := selfcore_literal_actual_primitive_ALL_physical_source_coordinates firstLevel secondLevel remaining firstState secondState first second iso a
  exact (congrArg Fin.val ((congrArg labels.forward entry).symm.trans physical)).trans
    ((coordinates a).trans (congrArg Fin.val entry))

end

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))


theorem selfcore_literal_actual_current_ALL_primitive_source_coordinates
    (source : Fin (selfcoreLiteralMLevelKey firstLevel).1) :
    ((selfcorePrimitiveMCurrentShooterLabels (finListing (secondLevel.size+3)) secondLevel.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).forward
      ((selfcoreLiteralCrossFrameActualCurrentCoordinates firstLevel secondLevel remaining firstState secondState first second iso).forward source)).val=
      (selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward
        ((selfcorePrimitiveMCurrentShooterLabels (finListing (firstLevel.size+3)) firstLevel.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).forward source).val :=
  selfcore_counted_M_cross_frame_ALL_actual_current_coordinates (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark) source

theorem selfcore_literal_actual_current_ALL_index_identity_from_ordered_primitive
    (levels : firstLevel=secondLevel)
    (numeric : ∀ q,((selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward q).val=q.val)
    (source : Fin (selfcoreLiteralMLevelKey firstLevel).1) :
    HEq ((selfcoreLiteralCrossFrameActualCurrentCoordinates firstLevel secondLevel remaining firstState secondState first second iso).forward source) source := by
  cases levels
  apply heq_of_eq
  let shooters := selfcorePrimitiveMCurrentShooterLabels (finListing (firstLevel.size+3)) firstLevel.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩
  apply label_iso_injective shooters
  apply Subtype.ext
  apply Fin.ext
  have physical := selfcore_literal_actual_current_ALL_primitive_source_coordinates firstLevel firstLevel remaining firstState secondState first second iso source
  exact (congrArg Fin.val physical).trans (numeric (shooters.forward source).val)

theorem selfcore_literal_actual_ENTIRE_current_tags_recovered_from_ordered_primitive
    (levels : firstLevel=secondLevel)
    (numeric : ∀ q,((selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward q).val=q.val) :
    HEq second.fst first.fst := by
  cases levels
  apply heq_of_eq
  funext a
  have index := eq_of_heq (selfcore_literal_actual_current_ALL_index_identity_from_ordered_primitive firstLevel firstLevel remaining firstState secondState first second iso rfl numeric a)
  have tags := selfcore_literal_cross_frame_actual_ALL_current_tags_recovered firstLevel firstLevel remaining firstState secondState first second iso a
  exact (congrArg second.fst index).symm.trans tags.symm

end

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_ENTIRE_actual_current_tag_getter_recovered
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    HEq extracted.fst choice.fst := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted
  have levels : level=sourceLevel :=
    (selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state choice tail size primitive matrix valid fat).symm
  obtain ⟨iso,coordinates⟩ := selfcore_M_WHOLE_original_parent_extraction_tagged_iso_AND_ALL_input_finite_coordinates level remaining state choice tail size primitive matrix valid fat
  have native : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point a).val := by
    intro a
    have decoded := selfcore_native_return_decoded_quotient_equals_physical_source (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)
    exact (congrArg Fin.val decoded).symm.trans (coordinates a)
  have numeric := selfcore_literal_actual_primitive_ALL_numeric_identity_from_physical_coordinates level sourceLevel remaining state child choice extracted iso native
  exact selfcore_literal_actual_ENTIRE_current_tags_recovered_from_ordered_primitive level sourceLevel remaining state child choice extracted iso levels numeric

end

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))



noncomputable def selfcoreLiteralCrossFrameActualTargetCoordinates :=
  selfcoreCountedMCrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark)

theorem selfcore_literal_actual_target_ALL_primitive_source_coordinates
    (target : Fin (selfcoreLiteralMLevelKey firstLevel).2.2) :
    ((selfcorePrimitiveMOutgoingTargetLabels (finListing (secondLevel.size+3)) secondLevel.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).forward
      ((selfcoreLiteralCrossFrameActualTargetCoordinates firstLevel secondLevel remaining firstState secondState first second iso).forward target)).val=
      (selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward
        ((selfcorePrimitiveMOutgoingTargetLabels (finListing (firstLevel.size+3)) firstLevel.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩).forward target).val :=
  selfcore_counted_M_cross_frame_ALL_actual_target_coordinates (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark) target

theorem selfcore_literal_actual_target_ALL_index_identity_from_ordered_primitive
    (levels : firstLevel=secondLevel)
    (numeric : ∀ q,((selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward q).val=q.val)
    (target : Fin (selfcoreLiteralMLevelKey firstLevel).2.2) :
    HEq ((selfcoreLiteralCrossFrameActualTargetCoordinates firstLevel secondLevel remaining firstState secondState first second iso).forward target) target := by
  cases levels
  apply heq_of_eq
  let targets := selfcorePrimitiveMOutgoingTargetLabels (finListing (firstLevel.size+3)) firstLevel.graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩
  apply label_iso_injective targets
  apply Subtype.ext
  apply Fin.ext
  have physical := selfcore_literal_actual_target_ALL_primitive_source_coordinates firstLevel firstLevel remaining firstState secondState first second iso target
  exact (congrArg Fin.val physical).trans (numeric (targets.forward target).val)

theorem selfcore_literal_actual_matrix_ALL_child_shooter_coordinates
    (row : {a : firstState.carrier // firstState.returned.graph.val (some a) none}) :
    let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso
    (selfcoreReturnIsoShooterLabels childIso.graph childIso.fresh).forward row=
      (selfcoreCountedMCrossFrameShooterLabels (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (secondLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (secondLevel.size+3)) secondState.vertices secondState.point secondLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard secondLevel remaining secondState second) second.snd.val iso.graph (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark)).forward row := by
  dsimp only
  let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso
  have physical := selfcore_return_iso_shooter_ALL_forward_physical_coordinates childIso.graph childIso.fresh row
  apply Subtype.ext
  apply Option.some.inj
  exact physical.symm

theorem selfcore_literal_actual_ENTIRE_matrix_cells_recovered_from_ordered_primitive
    (levels : firstLevel=secondLevel)
    (numeric : ∀ q,((selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward q).val=q.val)
    (row : {a : firstState.carrier // firstState.returned.graph.val (some a) none})
    (target : Fin (selfcoreLiteralMLevelKey firstLevel).2.2) :
    let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso
    first.snd.val.val row target ↔ second.snd.val.val
      ((selfcoreReturnIsoShooterLabels childIso.graph childIso.fresh).forward row)
      (Fin.cast (congrArg (fun l => (selfcoreLiteralMLevelKey l).2.2) levels) target) := by
  cases levels
  dsimp only
  have cells :=
  selfcore_counted_M_cross_frame_ALL_actual_raw_matrix_cells (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) firstState.vertices firstState.point firstLevel.graph firstState.returned (remaining.length+1) firstState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining firstState first) first.snd.val (⟨0,by omega⟩ : Fin (firstLevel.size+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) (by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega) (by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega) (finListing (firstLevel.size+3)) secondState.vertices secondState.point firstLevel.graph secondState.returned (remaining.length+1) secondState.assignment (remaining.map selfcoreLiteralMLevelFrame) (selfcoreLiteralCrossFrameActualGuard firstLevel remaining secondState second) second.snd.val iso.graph (by rw [selfcore_literal_cross_frame_actual_FULL_header_encode,selfcore_literal_cross_frame_actual_FULL_header_encode]; exact iso.root) iso.fresh firstState.mark secondState.mark (by rw [selfcore_literal_cross_frame_actual_FULL_body_encode,selfcore_literal_cross_frame_actual_FULL_body_encode]; exact iso.mark) row target
  have rows := selfcore_literal_actual_matrix_ALL_child_shooter_coordinates firstLevel firstLevel remaining firstState secondState first second iso row
  have targets := eq_of_heq (selfcore_literal_actual_target_ALL_index_identity_from_ordered_primitive firstLevel firstLevel remaining firstState secondState first second iso rfl numeric target)
  rw [← rows] at cells
  have moved := congrArg (fun t => second.snd.val.val
    ((selfcoreReturnIsoShooterLabels (selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel firstLevel remaining firstState secondState first second iso).graph
      (selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel firstLevel remaining firstState secondState first second iso).fresh).forward row) t) targets
  exact cells.trans (Iff.of_eq moved)

end

theorem selfcore_native_iso_choice_ENTIRE_current_AND_matrix_transport
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2))
    (iso : SelfcoreNativeChainStateIso first second)
    (choice : selfcoreLiteralNativeChainChoice level remaining first) :
    let moved := (selfcoreNativeChainIsoChoiceLabels level remaining first second iso).forward choice
    moved.fst=choice.fst ∧ ∀ row target,choice.snd.val.val row target ↔ moved.snd.val.val
      ((selfcoreReturnIsoShooterLabels iso.graph iso.fresh).forward row) target := by
  cases second with
  | mk carrier vertices point mark returned assignment =>
    rcases iso with ⟨graph,fresh,root,marks,minimum⟩
    change GraphIso first.returned.graph.val returned.graph.val at graph
    change graph.forward none=none at fresh
    change graph.forward (some first.point)=some point at root
    change graph.forward (some first.mark)=some mark at marks
    change ∀ a,assignment ((selfcoreReturnIsoShooterLabels graph fresh).forward a)=first.assignment a at minimum
    let body := selfcoreReturnIsoWholeBodyLabels graph fresh
    let rows := selfcoreReturnIsoShooterLabels graph fresh
    have markEq : body.forward first.mark=mark :=
      Option.some.inj ((selfcore_return_iso_WHOLE_body_ALL_forward_coordinates graph fresh first.mark).symm.trans marks)
    have assignments : (fun a => first.assignment (rows.backward a))=assignment := by
      funext a
      have tags := minimum (rows.backward a)
      have targets := congrArg assignment (rows.right_inverse a)
      exact (targets.symm.trans tags).symm
    subst mark
    subst assignment
    constructor
    · rfl
    · intro row target
      exact (selfcore_counted_M_child_incidence_ALL_row_target_cells rows
        (fun a => ¬ (first.assignment a).val<remaining.length+1) choice.snd.val row target).symm


section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))




theorem selfcore_literal_ENTIRE_choice_recovered_from_ordered_primitive
    (levels : firstLevel=secondLevel)
    (numeric : ∀ q,((selfcoreLiteralActualLevelPrimitiveGraphIso firstLevel secondLevel remaining firstState secondState first second iso).forward q).val=q.val) :
    let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso
    HEq ((selfcoreNativeChainIsoChoiceLabels firstLevel remaining firstState secondState childIso).forward first) second := by
  cases levels
  dsimp only
  let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel firstLevel remaining firstState secondState first second iso
  let rows := selfcoreReturnIsoShooterLabels childIso.graph childIso.fresh
  let moved := (selfcoreNativeChainIsoChoiceLabels firstLevel remaining firstState secondState childIso).forward first
  have fields := selfcore_native_iso_choice_ENTIRE_current_AND_matrix_transport firstLevel remaining firstState secondState childIso first
  have tags := eq_of_heq (selfcore_literal_actual_ENTIRE_current_tags_recovered_from_ordered_primitive firstLevel firstLevel remaining firstState secondState first second iso rfl numeric)
  apply heq_of_eq
  apply Sigma.ext
  · exact fields.1.trans tags.symm
  · apply heq_of_eq
    apply Subtype.ext
    apply Subtype.ext
    funext row target
    apply propext
    have old := fields.2 (rows.backward row) target
    have recovered := selfcore_literal_actual_ENTIRE_matrix_cells_recovered_from_ordered_primitive firstLevel firstLevel remaining firstState secondState first second iso rfl numeric (rows.backward row) target
    have movedImage := congrArg (fun r => moved.snd.val.val r target) (rows.right_inverse row)
    have recoveredImage := congrArg (fun r => second.snd.val.val r target) (rows.right_inverse row)
    exact (Iff.of_eq movedImage).symm.trans (old.symm.trans (recovered.trans (Iff.of_eq recoveredImage)))

end

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_ENTIRE_actual_literal_choice_getter_recovered
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    ∃ childIso : SelfcoreNativeChainStateIso state child,
      HEq ((selfcoreNativeChainIsoChoiceLabels level remaining state child childIso).forward choice) extracted := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted
  have levels : level=sourceLevel :=
    (selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state choice tail size primitive matrix valid fat).symm
  obtain ⟨iso,coordinates⟩ := selfcore_M_WHOLE_original_parent_extraction_tagged_iso_AND_ALL_input_finite_coordinates level remaining state choice tail size primitive matrix valid fat
  have native : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point a).val := by
    intro a
    have decoded := selfcore_native_return_decoded_quotient_equals_physical_source (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)
    exact (congrArg Fin.val decoded).symm.trans (coordinates a)
  have numeric := selfcore_literal_actual_primitive_ALL_numeric_identity_from_physical_coordinates level sourceLevel remaining state child choice extracted iso native
  let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso level sourceLevel remaining state child choice extracted iso
  refine ⟨childIso,?_⟩
  exact selfcore_literal_ENTIRE_choice_recovered_from_ordered_primitive level sourceLevel remaining state child choice extracted iso levels numeric

end

theorem selfcore_native_tagged_iso_ALL_composed_shooter_coordinates {parts : Nat}
    {first second third : SelfcoreNativeChainState parts}
    (one : SelfcoreNativeChainStateIso first second) (two : SelfcoreNativeChainStateIso second third)
    (row : {a : first.carrier // first.returned.graph.val (some a) none}) :
    (selfcoreReturnIsoShooterLabels (one.trans two).graph (one.trans two).fresh).forward row=
      (selfcoreReturnIsoShooterLabels two.graph two.fresh).forward
        ((selfcoreReturnIsoShooterLabels one.graph one.fresh).forward row) := by
  have all := selfcore_return_iso_shooter_ALL_forward_physical_coordinates (one.trans two).graph (one.trans two).fresh row
  have first := selfcore_return_iso_shooter_ALL_forward_physical_coordinates one.graph one.fresh row
  have second := selfcore_return_iso_shooter_ALL_forward_physical_coordinates two.graph two.fresh
    ((selfcoreReturnIsoShooterLabels one.graph one.fresh).forward row)
  apply Subtype.ext
  apply Option.some.inj
  exact all.symm.trans ((congrArg two.graph.forward first).trans second)

theorem selfcore_native_ENTIRE_choice_transport_composition
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second third : SelfcoreNativeChainState (remaining.length+2))
    (one : SelfcoreNativeChainStateIso first second) (two : SelfcoreNativeChainStateIso second third)
    (choice : selfcoreLiteralNativeChainChoice level remaining first) :
    (selfcoreNativeChainIsoChoiceLabels level remaining second third two).forward
      ((selfcoreNativeChainIsoChoiceLabels level remaining first second one).forward choice)=
      (selfcoreNativeChainIsoChoiceLabels level remaining first third (one.trans two)).forward choice := by
  let middle := (selfcoreNativeChainIsoChoiceLabels level remaining first second one).forward choice
  let composed := (selfcoreNativeChainIsoChoiceLabels level remaining second third two).forward middle
  let direct := (selfcoreNativeChainIsoChoiceLabels level remaining first third (one.trans two)).forward choice
  let rowsOne := selfcoreReturnIsoShooterLabels one.graph one.fresh
  let rowsTwo := selfcoreReturnIsoShooterLabels two.graph two.fresh
  let rowsAll := selfcoreReturnIsoShooterLabels (one.trans two).graph (one.trans two).fresh
  have oneFields := selfcore_native_iso_choice_ENTIRE_current_AND_matrix_transport level remaining first second one choice
  have twoFields := selfcore_native_iso_choice_ENTIRE_current_AND_matrix_transport level remaining second third two middle
  have allFields := selfcore_native_iso_choice_ENTIRE_current_AND_matrix_transport level remaining first third (one.trans two) choice
  apply Sigma.ext
  · exact twoFields.1.trans (oneFields.1.trans allFields.1.symm)
  · apply heq_of_eq
    apply Subtype.ext
    apply Subtype.ext
    funext row target
    apply propext
    let old := rowsAll.backward row
    have oneCell := oneFields.2 old target
    have twoCell := twoFields.2 (rowsOne.forward old) target
    have allCell := allFields.2 old target
    have rowEq := (selfcore_native_tagged_iso_ALL_composed_shooter_coordinates one two old).symm.trans (rowsAll.right_inverse row)
    have composedAt := congrArg (fun r => composed.snd.val.val r target) rowEq
    have directAt := congrArg (fun r => direct.snd.val.val r target) (rowsAll.right_inverse row)
    exact (Iff.of_eq composedAt).symm.trans
      (twoCell.symm.trans (oneCell.symm.trans (allCell.trans (Iff.of_eq directAt))))


section
variable (actual : MarkedStrongState.{0}) (node : OriginalTowerReturnNode actual)
  (valid : (node.returnState actual).AllMarksValid) (loopless : Loopless actual.relation)
  (localLoopless : Loopless (node.returnState actual).relation)
  (q : MarkedLevelVertex (node.returnState actual))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState actual) a=r → a=markedLevelEntry (node.returnState actual) r)
  (different : q≠markedLevelLabel (node.returnState actual) (node.returnState actual).header)
  (fat : MarkedLevelFatChild (node.returnState actual) q)
  (remaining : List SelfcoreLiteralMLevel) (frame : TowerPhysicalAncestorFrame actual (remaining.length+2))
  (parentRegion : frame.region (remaining.length+1)=node.region)
  (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q)
  (mark : {a : actual.carrier // node.region a}) (member : markedLevelLabel (node.returnState actual) (some mark)=q)


theorem selfcore_original_M_parent_actual_advance_ALL_selected_body_coordinates
    (v : SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    (selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).forward v.val=
      some (selfcoreLiteralNativeChainOldEmbedding level remaining child extracted v) := by
  intro level child extracted
  let h := markedLevelLabel (node.returnState actual) (node.returnState actual).header
  let r := markedLevelLabel (node.returnState actual) none
  let targets := markedLevelVertices (node.returnState actual)
  let point : SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
    ⟨markedLevelEntry (node.returnState actual) q,(marked_level_entry_spec (node.returnState actual) q).1⟩
  have noFresh : r≠q := by
    intro same
    obtain ⟨a,marked,inside⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
    rw [fresh] at marked
    exact marked
  let body : {a : SelfcoreNativeOneChildCarrier (MarkedLevelVertex (node.returnState actual)) q
      (SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q) // a≠selfcoreNativeOneChildEntry q point r} :=
    ⟨.inr v,by simp only [selfcoreNativeOneChildEntry,dite_eq_right noFresh,ne_eq,Sum.inr_ne_inl,not_false_eq_true]⟩
  let old := selfcoreOriginalNodeMNativeReturnGraphIso actual node valid localLoopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)
  have canonical : (selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel (node.returnState actual))
      (markedLevelEntry (node.returnState actual)) (fun a => (marked_level_entry_spec (node.returnState actual) a).1) q singleton).forward v.val=.inr v := by
    simp only [selfcoreCanonicalOneChildPhysicalLabels,dite_eq_left v.property]
  have encoded := selfcore_original_node_M_return_reconstruction_ALL_physical_coordinates actual node valid localLoopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) v.val
  have native := encoded.trans (congrArg (levelReturnEncode (selfcoreNativeOneChildEntry q point r)) canonical)
  have survivor := level_return_encode_survivor (selfcoreNativeOneChildEntry q point r) body
  have original : old.forward v.val=some body := native.trans survivor
  let pinned := selfcoreMSourceExpandedReturnLabels targets h q r different (selfcore_original_node_physical_return_header_different actual node) noFresh point
  exact congrArg pinned.forward original

end

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))


theorem selfcore_literal_derived_child_iso_ALL_physical_coordinates
    (a : firstState.carrier) (b : secondState.carrier)
    (image : iso.graph.forward (some (selfcoreLiteralNativeChainOldEmbedding firstLevel remaining firstState first a))=
      some (selfcoreLiteralNativeChainOldEmbedding secondLevel remaining secondState second b)) :
    (selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso).graph.forward (some a)=some b := by
  let body := selfcoreLiteralCrossFrameActualBodyLabels firstLevel secondLevel remaining firstState secondState first second iso
  have physical := selfcore_literal_cross_frame_actual_ALL_old_embedded_body_coordinates firstLevel secondLevel remaining firstState secondState first second iso a
  have embedded := Option.some.inj (physical.symm.trans image)
  have values := congrArg Subtype.val embedded
  have names : body.forward a=b := Sum.inr.inj values
  exact congrArg some names

end

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_parent_extraction_tagged_iso_ALL_finite_AND_physical_coordinates
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked
    ∃ iso : SelfcoreNativeChainStateIso next
      (selfcoreOriginalNodeMActualAdvance actual node nodeValid localLoopless q singleton proper qFat remaining frame parentRegion childRegion mark member),
    (∀ a : (selfcoreLiteralActualMarkedReturnState level remaining state choice).carrier,
      (selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (sourceLevel.size+3))
        (levelReturnDecode (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) child.point ⟨2,by omega⟩)
          (iso.graph.forward a))).val=
        ((selfcoreLiteralActualComponentSourceLabels level remaining state choice).forward
          (markedLevelLabel (selfcoreLiteralActualMarkedReturnState level remaining state choice) a)).val) ∧
      ∀ a,iso.graph.forward a=
        (selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node nodeValid localLoopless q singleton proper qFat
          remaining frame parentRegion childRegion mark member).forward
          ((selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix).forward a) := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh
  let ambientLoopless := (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1
  let suffixFrame := selfcoreLiteralWholeFinalAAncestorFrame remaining next tail size primitive matrix
  let canonical := selfcoreOriginalNodeMParentActualAdvanceTaggedIso actual ambientLoopless node nodeValid localLoopless q singleton proper qFat
    remaining frame parentRegion childRegion mark member
  let suffixIso : SelfcoreNativeChainStateIso
      (selfcoreWholeCanonicalTerminalPhysicalSeed remaining next tail size primitive matrix)
      (selfcoreOriginalNodeMActualAdvance actual node nodeValid localLoopless q singleton proper qFat remaining frame parentRegion childRegion mark member) := by
    refine ⟨canonical.graph,canonical.fresh,canonical.root,canonical.mark,?_⟩
    intro row
    have assignments := selfcore_original_node_frame_minimum_ALL_common_prefixes actual node frame suffixFrame
      (remaining.length+1) (by omega) (by omega) parentRegion rfl
      (fun j bounded => (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix j bounded).1) row
    exact (canonical.minimum row).trans assignments
  let iso := (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).trans suffixIso
  refine ⟨iso,?_,?_⟩
  · intro a
    exact selfcore_M_WHOLE_original_parent_extraction_ALL_input_finite_coordinates level remaining state choice tail size primitive matrix valid fat a
  · intro a
    rfl

end

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_ENTIRE_literal_choice_AND_canonical_child_physical_coordinates
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    ∃ childIso : SelfcoreNativeChainStateIso state child,
      HEq ((selfcoreNativeChainIsoChoiceLabels level remaining state child childIso).forward choice) extracted ∧
        ∀ a,childIso.graph.forward (some a)=some (bodyCell a) := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell
  have levels : level=sourceLevel :=
    (selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state choice tail size primitive matrix valid fat).symm
  obtain ⟨iso,coordinates,parentPhysical⟩ := selfcore_M_WHOLE_original_parent_extraction_tagged_iso_ALL_finite_AND_physical_coordinates level remaining state choice tail size primitive matrix valid fat
  have native : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point a).val := by
    intro a
    have decoded := selfcore_native_return_decoded_quotient_equals_physical_source (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)
    exact (congrArg Fin.val decoded).symm.trans (coordinates a)
  have numeric := selfcore_literal_actual_primitive_ALL_numeric_identity_from_physical_coordinates level sourceLevel remaining state child choice extracted iso native
  let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso level sourceLevel remaining state child choice extracted iso
  refine ⟨childIso,?_,?_⟩
  · exact selfcore_literal_ENTIRE_choice_recovered_from_ordered_primitive level sourceLevel remaining state child choice extracted iso levels numeric
  · intro a
    have original := parentPhysical (some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a))
    have body := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix
      (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)
    have actual := selfcore_original_M_parent_actual_advance_ALL_selected_body_coordinates actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion mark member (bodyCell a)
    have image := original.trans ((congrArg
      (selfcoreOriginalNodeMParentActualAdvanceGraphIso _ node nodeValid localLoopless q singleton proper qFat remaining frame parentRegion childRegion mark member).forward body).trans actual)
    exact selfcore_literal_derived_child_iso_ALL_physical_coordinates level sourceLevel remaining state child choice extracted iso a (bodyCell a) image

end

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_ENTIRE_choice_AND_adjacent_terminal_return_map
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    let oldNode := selfcoreWholeCanonicalTerminalNode (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let region : oldNode.region=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let adjacent := selfcoreOriginalNodeMAdjacentReturnGraphIso actual node localLoopless q proper qFat oldNode region
    ∃ childIso : SelfcoreNativeChainStateIso state child,
      HEq ((selfcoreNativeChainIsoChoiceLabels level remaining state child childIso).forward choice) extracted ∧
        ∀ a,adjacent.forward (childIso.graph.forward a)=
          (selfcoreWholeCanonicalTerminalReturnGraphIso (level::remaining) state ⟨choice,tail⟩ size primitive matrix).forward a := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell oldNode region adjacent
  obtain ⟨childIso,chosen,physical⟩ := selfcore_M_WHOLE_original_ENTIRE_literal_choice_AND_canonical_child_physical_coordinates level remaining state choice tail size primitive matrix valid fat
  refine ⟨childIso,chosen,?_⟩
  intro a
  cases a with
  | none =>
    exact (congrArg adjacent.forward childIso.fresh).trans
      ((selfcore_original_node_M_adjacent_return_fresh actual node localLoopless q proper qFat oldNode region).trans
        (selfcore_whole_canonical_terminal_return_fresh (level::remaining) state ⟨choice,tail⟩ size primitive matrix).symm)
  | some a =>
    let before := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
      (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)
    have moved := congrArg adjacent.forward (physical a)
    have old := selfcore_original_node_M_adjacent_return_ALL_body_coordinates actual node localLoopless q proper qFat oldNode region before (bodyCell a).property
    have suffix := selfcore_whole_canonical_terminal_body_ALL_physical_coordinates remaining next tail size primitive matrix
      (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)
    have terminal := selfcore_whole_canonical_terminal_body_ALL_physical_coordinates (level::remaining) state ⟨choice,tail⟩ size primitive matrix a
    have returned := selfcore_whole_canonical_terminal_return_ALL_original_coordinates (level::remaining) state ⟨choice,tail⟩ size primitive matrix a
    have bodyEq : (⟨before.val,region.symm ▸ (show originalTowerChildRegion actual node q before.val from ⟨before,rfl,(bodyCell a).property⟩)⟩ : {v // oldNode.region v})=
        (selfcoreWholeCanonicalTerminalBodyLabels (level::remaining) state ⟨choice,tail⟩ size primitive matrix).forward a :=
      Subtype.ext (suffix.trans terminal.symm)
    exact moved.trans (old.trans ((congrArg some bodyEq).trans returned.symm))

end

theorem selfcore_recovery_graph_iso_ext_ALL_forward {A B : Type}
    {E : A → A → Prop} {F : B → B → Prop} (first second : GraphIso E F)
    (forward : ∀ a,first.forward a=second.forward a) : first=second := by
  have forwards : first.forward=second.forward := funext forward
  have backwards : first.backward=second.backward := by
    funext b
    have image := (forward (second.backward b)).trans (second.right_inverse b)
    exact (congrArg first.backward image).symm.trans (first.left_inverse (second.backward b))
  cases first
  cases second
  cases forwards
  cases backwards
  rfl

theorem selfcore_recovery_tagged_iso_ext_ALL_forward {parts : Nat}
    {first second : SelfcoreNativeChainState parts}
    (one two : SelfcoreNativeChainStateIso first second)
    (forward : ∀ a,one.graph.forward a=two.graph.forward a) : one=two := by
  have graphs := selfcore_recovery_graph_iso_ext_ALL_forward one.graph two.graph forward
  cases one
  cases two
  cases graphs
  rfl


section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_adjacent_state_ENTIRE_terminal_physical_seed
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    let oldNode := selfcoreWholeCanonicalTerminalNode (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let region : oldNode.region=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let adjacent := selfcoreOriginalNodeMAdjacentReturnGraphIso actual node localLoopless q proper qFat oldNode region
    selfcoreOriginalNodeMAdjacentPhysicalChainState actual node localLoopless q proper qFat oldNode region
      (remaining.length+1) frame childRegion ⟨some mark,member⟩=
      selfcoreWholeCanonicalTerminalPhysicalSeed (level::remaining) state ⟨choice,tail⟩ size primitive matrix := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell oldNode region adjacent
  let ambientLoopless := (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1
  have canonical := selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state actual ambientLoopless node localLoopless q proper qFat oldNode region
    (remaining.length+1) frame childRegion frame (by omega) rfl (fun _ _ => rfl) ⟨some mark,member⟩
  have markEq : selfcoreOriginalNodeMAdjacentOriginalMark actual node q qFat oldNode region ⟨some mark,member⟩=
      (selfcoreWholeCanonicalTerminalBodyLabels (level::remaining) state ⟨choice,tail⟩ size primitive matrix).forward state.mark := by
    apply Subtype.ext
    have suffix := selfcore_whole_canonical_terminal_body_ALL_physical_coordinates remaining next tail size primitive matrix next.mark
    have terminal := selfcore_whole_canonical_terminal_body_ALL_physical_coordinates (level::remaining) state ⟨choice,tail⟩ size primitive matrix state.mark
    exact suffix.trans terminal.symm
  have marks := congrArg (fun m => selfcoreOriginalNodePhysicalChainState actual ambientLoopless oldNode frame (remaining.length+2) (by omega) rfl m) markEq
  exact canonical.trans marks

end

theorem selfcore_recovery_target_state_cast_ALL_forward {parts : Nat}
    (source first second : SelfcoreNativeChainState parts) (same : first=second)
    (iso : SelfcoreNativeChainStateIso source first) :
    HEq (selfcoreReconstructionCastTarget source first second same iso).graph.forward iso.graph.forward := by
  cases same
  rfl


section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_ENTIRE_choice_AND_complete_tagged_terminal_map
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    let oldNode := selfcoreWholeCanonicalTerminalNode (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let region : oldNode.region=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let adjacent := selfcoreOriginalNodeMAdjacentReturnGraphIso actual node localLoopless q proper qFat oldNode region
    let adjacentState := selfcoreOriginalNodeMAdjacentPhysicalChainState actual node localLoopless q proper qFat oldNode region
      (remaining.length+1) frame childRegion ⟨some mark,member⟩
    let terminalState := selfcoreWholeCanonicalTerminalPhysicalSeed (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let states : adjacentState=terminalState :=
      selfcore_M_WHOLE_original_adjacent_state_ENTIRE_terminal_physical_seed level remaining state choice tail size primitive matrix valid fat
    let rawAdjacent := selfcoreOriginalNodeMAdjacentTaggedStateIso actual node localLoopless q proper qFat oldNode region
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let adjacentIso := selfcoreReconstructionCastTarget child adjacentState terminalState states rawAdjacent
    ∃ childIso : SelfcoreNativeChainStateIso state child,
      HEq ((selfcoreNativeChainIsoChoiceLabels level remaining state child childIso).forward choice) extracted ∧
        childIso.trans adjacentIso=selfcoreWholeCanonicalTerminalSeedIso (level::remaining) state ⟨choice,tail⟩ size primitive matrix := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell oldNode region adjacent adjacentState terminalState states rawAdjacent adjacentIso
  obtain ⟨childIso,chosen,physical⟩ := selfcore_M_WHOLE_original_ENTIRE_choice_AND_adjacent_terminal_return_map level remaining state choice tail size primitive matrix valid fat
  refine ⟨childIso,chosen,?_⟩
  apply selfcore_recovery_tagged_iso_ext_ALL_forward
  intro a
  have forwards := eq_of_heq (selfcore_recovery_target_state_cast_ALL_forward child adjacentState terminalState states rawAdjacent)
  have cast := congrArg (fun f => f (childIso.graph.forward a)) forwards
  exact cast.trans (physical a)

end

theorem selfcore_recovery_cast_target_then_source_trans {parts : Nat}
    (child adjacent physical terminal inner : SelfcoreNativeChainState parts)
    (nextEq : adjacent=physical) (states : adjacent=terminal)
    (raw : SelfcoreNativeChainStateIso child adjacent)
    (recovered : SelfcoreNativeChainStateIso terminal inner) :
    (selfcoreReconstructionCastTarget child adjacent physical nextEq raw).trans
      (selfcoreReconstructionCastSource terminal physical inner (states.symm.trans nextEq) recovered)=
    (selfcoreReconstructionCastTarget child adjacent terminal states raw).trans recovered := by
  cases nextEq
  cases states
  rfl

theorem selfcore_recovery_choice_transport_level_HEq
    (firstLevel secondLevel : SelfcoreLiteralMLevel) (same : firstLevel=secondLevel)
    (remaining : List SelfcoreLiteralMLevel) (child inner : SelfcoreNativeChainState (remaining.length+2))
    (iso : SelfcoreNativeChainStateIso child inner)
    (first : selfcoreLiteralNativeChainChoice firstLevel remaining child)
    (second : selfcoreLiteralNativeChainChoice secondLevel remaining child) (choices : HEq first second) :
    HEq ((selfcoreNativeChainIsoChoiceLabels firstLevel remaining child inner iso).forward first)
      ((selfcoreNativeChainIsoChoiceLabels secondLevel remaining child inner iso).forward second) := by
  cases same
  cases eq_of_heq choices
  rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_ENTIRE_canonical_native_step_choice_recovered
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    let oldNode := selfcoreWholeCanonicalTerminalNode (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let region : oldNode.region=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let adjacent := selfcoreOriginalNodeMAdjacentReturnGraphIso actual node localLoopless q proper qFat oldNode region
    let adjacentState := selfcoreOriginalNodeMAdjacentPhysicalChainState actual node localLoopless q proper qFat oldNode region
      (remaining.length+1) frame childRegion ⟨some mark,member⟩
    let terminalState := selfcoreWholeCanonicalTerminalPhysicalSeed (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let states : adjacentState=terminalState :=
      selfcore_M_WHOLE_original_adjacent_state_ENTIRE_terminal_physical_seed level remaining state choice tail size primitive matrix valid fat
    let rawAdjacent := selfcoreOriginalNodeMAdjacentTaggedStateIso actual node localLoopless q proper qFat oldNode region
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let adjacentIso := selfcoreReconstructionCastTarget child adjacentState terminalState states rawAdjacent
    let ambientLoopless : Loopless actual.relation := by
      intro a edge
      exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a edge
    let physicalNext := selfcoreOriginalCanonicalNextState actual ambientLoopless node q qFat oldNode region
      remaining frame (by omega) childRegion mark member
    let nextEq : adjacentState=physicalNext :=
      selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state actual ambientLoopless node localLoopless
        q proper qFat oldNode region (remaining.length+1) frame childRegion frame (by omega)
        (childRegion.trans region.symm) (by intro j before; rfl) ⟨some mark,member⟩
    ∀ (inner : SelfcoreNativeChainState (remaining.length+2))
      (recovered : SelfcoreNativeChainStateIso terminalState inner),
    let canonicalRecovered := selfcoreReconstructionCastSource terminalState physicalNext inner (states.symm.trans nextEq) recovered
    HEq (selfcoreOriginalCanonicalNativeStep actual ambientLoopless node nodeValid localLoopless q singleton proper qFat
      oldNode region remaining frame (by omega) parentRegion childRegion mark member inner canonicalRecovered).fst
      ((selfcoreNativeChainIsoChoiceLabels level remaining state inner
        ((selfcoreWholeCanonicalTerminalSeedIso (level::remaining) state ⟨choice,tail⟩ size primitive matrix).trans recovered)).forward choice) := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell oldNode region adjacent adjacentState terminalState states rawAdjacent adjacentIso ambientLoopless physicalNext nextEq inner recovered canonicalRecovered
  obtain ⟨childIso,chosen,joined⟩ := selfcore_M_WHOLE_original_ENTIRE_choice_AND_complete_tagged_terminal_map level remaining state choice tail size primitive matrix valid fat
  have childToInner : selfcoreOriginalCanonicalChildToInnerIso actual ambientLoopless node localLoopless q proper qFat
      oldNode region remaining frame (by omega) parentRegion childRegion mark member inner canonicalRecovered=
      adjacentIso.trans recovered := by
    change (selfcoreReconstructionCastTarget child adjacentState physicalNext nextEq rawAdjacent).trans canonicalRecovered=adjacentIso.trans recovered
    exact selfcore_recovery_cast_target_then_source_trans child adjacentState physicalNext terminalState inner nextEq states rawAdjacent recovered
  have levels : level=sourceLevel :=
    (selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state choice tail size primitive matrix valid fat).symm
  have factorization := selfcore_original_canonical_ENTIRE_native_step_transport_factorization actual ambientLoopless node
    nodeValid localLoopless q singleton proper qFat oldNode region remaining frame (by omega) parentRegion childRegion
    mark member inner canonicalRecovered
  apply HEq.trans (heq_of_eq (congrArg (fun step => step.fst) factorization))
  change HEq ((selfcoreNativeChainIsoChoiceLabels sourceLevel remaining child inner
    (selfcoreOriginalCanonicalChildToInnerIso actual ambientLoopless node localLoopless q proper qFat oldNode region
      remaining frame (by omega) parentRegion childRegion mark member inner canonicalRecovered)).forward extracted) _
  rw [childToInner]
  have transported := selfcore_recovery_choice_transport_level_HEq level sourceLevel levels remaining child inner
    (adjacentIso.trans recovered) ((selfcoreNativeChainIsoChoiceLabels level remaining state child childIso).forward choice) extracted chosen
  apply transported.symm.trans
  apply heq_of_eq
  rw [selfcore_native_ENTIRE_choice_transport_composition]
  have composed : childIso.trans (adjacentIso.trans recovered)=
      (selfcoreWholeCanonicalTerminalSeedIso (level::remaining) state ⟨choice,tail⟩ size primitive matrix).trans recovered := by
    apply selfcore_recovery_tagged_iso_ext_ALL_forward
    intro a
    exact congrArg recovered.graph.forward (congrArg (fun iso => iso.graph.forward a) joined)
  rw [composed]

end

theorem selfcore_native_iso_advance_ALL_physical_sum_coordinates
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2))
    (iso : SelfcoreNativeChainStateIso first second)
    (choice : selfcoreLiteralNativeChainChoice level remaining first)
    (a : Option (selfcoreLiteralNativeChainAdvance level remaining first choice).carrier) :
    Option.map Subtype.val ((selfcoreNativeChainIsoAdvance level remaining first second iso choice).graph.forward a)=
      Option.map (Sum.map id (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward)
        (Option.map Subtype.val a) := by
  cases second with
  | mk carrier vertices point mark returned assignment =>
    rcases iso with ⟨graph,fresh,root,marks,minimum⟩
    change GraphIso first.returned.graph.val returned.graph.val at graph
    change graph.forward none=none at fresh
    change graph.forward (some first.point)=some point at root
    change graph.forward (some first.mark)=some mark at marks
    change ∀ a,assignment ((selfcoreReturnIsoShooterLabels graph fresh).forward a)=first.assignment a at minimum
    let body := selfcoreReturnIsoWholeBodyLabels graph fresh
    let rows := selfcoreReturnIsoShooterLabels graph fresh
    have markEq : body.forward first.mark=mark :=
      Option.some.inj ((selfcore_return_iso_WHOLE_body_ALL_forward_coordinates graph fresh first.mark).symm.trans marks)
    have assignments : (fun a => first.assignment (rows.backward a))=assignment := by
      funext a
      have tags := minimum (rows.backward a)
      have targets := congrArg assignment (rows.right_inverse a)
      exact (targets.symm.trans tags).symm
    subst mark
    subst assignment
    cases a with
    | none => rfl
    | some a =>
      rcases a with ⟨a,proper⟩
      cases a with
      | inl q => rfl
      | inr a => rfl


section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))

theorem selfcore_literal_actual_parent_iso_ALL_physical_sum_coordinates
    (levels : firstLevel=secondLevel)
    (coordinates : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (secondLevel.size+3))
      ⟨2,by omega⟩ secondState.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (firstLevel.size+3)) ⟨2,by omega⟩ firstState.point a).val) :
    let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso
    ∀ a, HEq (Option.map Subtype.val (iso.graph.forward a))
      (Option.map (Sum.map id (selfcoreReturnIsoWholeBodyLabels childIso.graph childIso.fresh).forward)
        (Option.map Subtype.val a)) := by
  cases levels
  intro childIso a
  apply heq_of_eq
  cases a with
  | none =>
    exact congrArg (Option.map Subtype.val) iso.fresh
  | some a =>
    rcases a with ⟨a,proper⟩
    cases a with
    | inr body =>
      have old := selfcore_literal_cross_frame_actual_ALL_old_embedded_body_coordinates firstLevel firstLevel remaining
        firstState secondState first second iso body
      have names : (selfcoreReturnIsoWholeBodyLabels childIso.graph childIso.fresh).forward body=
          (selfcoreLiteralCrossFrameActualBodyLabels firstLevel firstLevel remaining firstState secondState first second iso).forward body := by
        apply Option.some.inj
        exact (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates childIso.graph childIso.fresh body).symm
      have physical := congrArg (Option.map Subtype.val) old
      change Option.map Subtype.val (iso.graph.forward (some ⟨Sum.inr body,proper⟩))=
        some (Sum.inr ((selfcoreLiteralCrossFrameActualBodyLabels firstLevel firstLevel remaining firstState secondState first second iso).forward body)) at physical
      exact physical.trans (congrArg (fun b => some (Sum.inr b)) names.symm)
    | inl q =>
      have numeric := coordinates (some ⟨Sum.inl q,proper⟩)
      change (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (firstLevel.size+3))
        ⟨2,by omega⟩ secondState.point (iso.graph.forward (some ⟨Sum.inl q,proper⟩))).val=q.val.val at numeric
      cases image : iso.graph.forward (some ⟨Sum.inl q,proper⟩) with
      | none =>
        rw [image] at numeric
        have returnEq : q.val=(⟨2,by omega⟩ : Fin (firstLevel.size+3)) := Fin.ext numeric.symm
        have excluded := proper
        change Sum.inl q≠selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (firstLevel.size+3)) firstState.point ⟨2,by omega⟩ at excluded
        apply False.elim
        apply excluded
        have qEq : q=(⟨⟨2,by omega⟩,by intro same; have n := congrArg Fin.val same; change 2=1 at n; omega⟩ : {q : Fin (firstLevel.size+3) // q≠⟨1,by omega⟩}) := Subtype.ext returnEq
        have singleton : (Sum.inl (⟨⟨2,by omega⟩,by intro same; have n := congrArg Fin.val same; change 2=1 at n; omega⟩ : {q : Fin (firstLevel.size+3) // q≠⟨1,by omega⟩}) : SelfcoreNativeOneChildCarrier (Fin (firstLevel.size+3)) ⟨1,by omega⟩ firstState.carrier)=
            selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (firstLevel.size+3)) firstState.point ⟨2,by omega⟩ := by
          have different : (⟨2,by omega⟩ : Fin (firstLevel.size+3))≠⟨1,by omega⟩ := by
            intro same
            have values := congrArg Fin.val same
            change 2=1 at values
            omega
          simp only [selfcoreNativeOneChildEntry,dite_eq_right different]
        exact (congrArg (fun t => (Sum.inl t : SelfcoreNativeOneChildCarrier (Fin (firstLevel.size+3)) ⟨1,by omega⟩ firstState.carrier)) qEq).trans singleton
      | some b =>
        rcases b with ⟨b,allowed⟩
        cases b with
        | inr body =>
          rw [image] at numeric
          exact False.elim (q.property (Fin.ext numeric.symm))
        | inl target =>
          rw [image] at numeric
          have same : target=q := Subtype.ext (Fin.ext numeric)
          change some (Sum.inl target)=some (Sum.inl q)
          exact congrArg (fun q => some (Sum.inl q)) same

end

theorem selfcore_recovery_option_subtype_values_injective {V : Type} {p : V → Prop}
    (first second : Option {a : V // p a})
    (same : Option.map Subtype.val first=Option.map Subtype.val second) : first=second := by
  cases first with
  | none => cases second with
    | none => rfl
    | some b => cases same
  | some a => cases second with
    | none => cases same
    | some b => exact congrArg some (Subtype.ext (Option.some.inj same))

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))

theorem selfcore_literal_actual_ENTIRE_parent_iso_native_advance_recovered
    (levels : firstLevel=secondLevel)
    (coordinates : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (secondLevel.size+3))
      ⟨2,by omega⟩ secondState.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (firstLevel.size+3)) ⟨2,by omega⟩ firstState.point a).val) :
    let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso
    let moved := (selfcoreNativeChainIsoChoiceLabels firstLevel remaining firstState secondState childIso).forward first
    ∃ same : selfcoreLiteralNativeChainAdvance firstLevel remaining secondState moved=
        selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second,
      HEq iso (selfcoreReconstructionCastTarget
        (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
        (selfcoreLiteralNativeChainAdvance firstLevel remaining secondState moved)
        (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second) same
        (selfcoreNativeChainIsoAdvance firstLevel remaining firstState secondState childIso first)) := by
  cases levels
  intro childIso moved
  have numeric := selfcore_literal_actual_primitive_ALL_numeric_identity_from_physical_coordinates firstLevel firstLevel
    remaining firstState secondState first second iso coordinates
  have choices := selfcore_literal_ENTIRE_choice_recovered_from_ordered_primitive firstLevel firstLevel
    remaining firstState secondState first second iso rfl numeric
  have states := selfcore_reconstruction_literal_advance_state_choice_congruence firstLevel remaining secondState secondState rfl moved second choices
  refine ⟨states,?_⟩
  apply heq_of_eq
  apply selfcore_recovery_tagged_iso_ext_ALL_forward
  intro a
  let advance := selfcoreNativeChainIsoAdvance firstLevel remaining firstState secondState childIso first
  have casts := eq_of_heq (selfcore_recovery_target_state_cast_ALL_forward
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance firstLevel remaining secondState moved)
    (selfcoreLiteralNativeChainAdvance firstLevel remaining secondState second) states advance)
  have castPoint := congrArg (fun f => f a) casts
  apply Eq.trans ?_ castPoint.symm
  apply selfcore_recovery_option_subtype_values_injective
  have original := eq_of_heq (selfcore_literal_actual_parent_iso_ALL_physical_sum_coordinates firstLevel firstLevel
    remaining firstState secondState first second iso rfl coordinates a)
  have transported := selfcore_native_iso_advance_ALL_physical_sum_coordinates firstLevel remaining firstState secondState childIso first a
  exact original.trans transported.symm

end
section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_ENTIRE_parent_native_advance_AND_terminal_tagged_recovery
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    let oldNode := selfcoreWholeCanonicalTerminalNode (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let region : oldNode.region=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let adjacent := selfcoreOriginalNodeMAdjacentReturnGraphIso actual node localLoopless q proper qFat oldNode region
    let adjacentState := selfcoreOriginalNodeMAdjacentPhysicalChainState actual node localLoopless q proper qFat oldNode region
      (remaining.length+1) frame childRegion ⟨some mark,member⟩
    let terminalState := selfcoreWholeCanonicalTerminalPhysicalSeed (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let states : adjacentState=terminalState :=
      selfcore_M_WHOLE_original_adjacent_state_ENTIRE_terminal_physical_seed level remaining state choice tail size primitive matrix valid fat
    let rawAdjacent := selfcoreOriginalNodeMAdjacentTaggedStateIso actual node localLoopless q proper qFat oldNode region
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let adjacentIso := selfcoreReconstructionCastTarget child adjacentState terminalState states rawAdjacent
    ∃ iso : SelfcoreNativeChainStateIso next
        (selfcoreOriginalNodeMActualAdvance actual node nodeValid localLoopless q singleton proper qFat
          remaining frame parentRegion childRegion mark member),
    let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso level sourceLevel remaining state child choice extracted iso
    let moved := (selfcoreNativeChainIsoChoiceLabels level remaining state child childIso).forward choice
    ∃ same : selfcoreLiteralNativeChainAdvance level remaining child moved=
        selfcoreOriginalNodeMActualAdvance actual node nodeValid localLoopless q singleton proper qFat
          remaining frame parentRegion childRegion mark member,
      HEq iso (selfcoreReconstructionCastTarget next
        (selfcoreLiteralNativeChainAdvance level remaining child moved)
        (selfcoreOriginalNodeMActualAdvance actual node nodeValid localLoopless q singleton proper qFat
          remaining frame parentRegion childRegion mark member) same
        (selfcoreNativeChainIsoAdvance level remaining state child childIso choice)) ∧
      HEq moved extracted ∧
      childIso.trans adjacentIso=selfcoreWholeCanonicalTerminalSeedIso (level::remaining) state ⟨choice,tail⟩ size primitive matrix ∧
      ∀ a,iso.graph.forward a=
        (selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node nodeValid localLoopless q singleton proper qFat
          remaining frame parentRegion childRegion mark member).forward
          ((selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix).forward a) := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell oldNode region adjacent adjacentState terminalState states rawAdjacent adjacentIso
  have levels : level=sourceLevel :=
    (selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state choice tail size primitive matrix valid fat).symm
  obtain ⟨iso,coordinates,parentPhysical⟩ := selfcore_M_WHOLE_original_parent_extraction_tagged_iso_ALL_finite_AND_physical_coordinates level remaining state choice tail size primitive matrix valid fat
  have native : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point a).val := by
    intro a
    have decoded := selfcore_native_return_decoded_quotient_equals_physical_source (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)
    exact (congrArg Fin.val decoded).symm.trans (coordinates a)
  let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso level sourceLevel remaining state child choice extracted iso
  let moved := (selfcoreNativeChainIsoChoiceLabels level remaining state child childIso).forward choice
  obtain ⟨same,parentRecovered⟩ := selfcore_literal_actual_ENTIRE_parent_iso_native_advance_recovered level sourceLevel
    remaining state child choice extracted iso levels native
  have numeric := selfcore_literal_actual_primitive_ALL_numeric_identity_from_physical_coordinates level sourceLevel remaining state child choice extracted iso native
  have chosen := selfcore_literal_ENTIRE_choice_recovered_from_ordered_primitive level sourceLevel remaining state child choice extracted iso levels numeric
  have physical : ∀ a,childIso.graph.forward (some a)=some (bodyCell a) := by
    intro a
    have original := parentPhysical (some (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a))
    have body := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix
      (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)
    have actual := selfcore_original_M_parent_actual_advance_ALL_selected_body_coordinates actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion mark member (bodyCell a)
    have image := original.trans ((congrArg
      (selfcoreOriginalNodeMParentActualAdvanceGraphIso _ node nodeValid localLoopless q singleton proper qFat remaining frame parentRegion childRegion mark member).forward body).trans actual)
    exact selfcore_literal_derived_child_iso_ALL_physical_coordinates level sourceLevel remaining state child choice extracted iso a (bodyCell a) image
  refine ⟨iso,same,parentRecovered,chosen,?_,parentPhysical⟩
  apply selfcore_recovery_tagged_iso_ext_ALL_forward
  intro a
  have forwards := eq_of_heq (selfcore_recovery_target_state_cast_ALL_forward child adjacentState terminalState states rawAdjacent)
  have cast := congrArg (fun f => f (childIso.graph.forward a)) forwards
  apply cast.trans
  cases a with
  | none =>
    exact (congrArg adjacent.forward childIso.fresh).trans
      ((selfcore_original_node_M_adjacent_return_fresh actual node localLoopless q proper qFat oldNode region).trans
        (selfcore_whole_canonical_terminal_return_fresh (level::remaining) state ⟨choice,tail⟩ size primitive matrix).symm)
  | some a =>
    let before := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
      (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)
    have moved := congrArg adjacent.forward (physical a)
    have old := selfcore_original_node_M_adjacent_return_ALL_body_coordinates actual node localLoopless q proper qFat oldNode region before (bodyCell a).property
    have suffix := selfcore_whole_canonical_terminal_body_ALL_physical_coordinates remaining next tail size primitive matrix
      (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)
    have terminal := selfcore_whole_canonical_terminal_body_ALL_physical_coordinates (level::remaining) state ⟨choice,tail⟩ size primitive matrix a
    have returned := selfcore_whole_canonical_terminal_return_ALL_original_coordinates (level::remaining) state ⟨choice,tail⟩ size primitive matrix a
    have bodyEq : (⟨before.val,region.symm ▸ (show originalTowerChildRegion actual node q before.val from ⟨before,rfl,(bodyCell a).property⟩)⟩ : {v // oldNode.region v})=
        (selfcoreWholeCanonicalTerminalBodyLabels (level::remaining) state ⟨choice,tail⟩ size primitive matrix).forward a :=
      Subtype.ext (suffix.trans terminal.symm)
    exact moved.trans (old.trans ((congrArg some bodyEq).trans returned.symm))

end

theorem selfcore_native_tagged_iso_ALL_composed_body_coordinates {parts : Nat}
    {first second third : SelfcoreNativeChainState parts}
    (one : SelfcoreNativeChainStateIso first second) (two : SelfcoreNativeChainStateIso second third)
    (a : first.carrier) :
    (selfcoreReturnIsoWholeBodyLabels (one.trans two).graph (one.trans two).fresh).forward a=
      (selfcoreReturnIsoWholeBodyLabels two.graph two.fresh).forward
        ((selfcoreReturnIsoWholeBodyLabels one.graph one.fresh).forward a) := by
  apply Option.some.inj
  have all := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates (one.trans two).graph (one.trans two).fresh a
  have first := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates one.graph one.fresh a
  have second := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates two.graph two.fresh
    ((selfcoreReturnIsoWholeBodyLabels one.graph one.fresh).forward a)
  exact all.symm.trans ((congrArg two.graph.forward first).trans second)

section
variable (firstLevel secondLevel : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice firstLevel remaining firstState)
  (second : selfcoreLiteralNativeChainChoice secondLevel remaining secondState)
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance secondLevel remaining secondState second))

theorem selfcore_literal_actual_ENTIRE_parent_followed_by_native_advance_recovered
    (levels : firstLevel=secondLevel)
    (coordinates : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (secondLevel.size+3))
      ⟨2,by omega⟩ secondState.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (firstLevel.size+3)) ⟨2,by omega⟩ firstState.point a).val) :
    let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso firstLevel secondLevel remaining firstState secondState first second iso
    ∀ (inner : SelfcoreNativeChainState (remaining.length+2)) (childToInner : SelfcoreNativeChainStateIso secondState inner),
    let direct := (selfcoreNativeChainIsoChoiceLabels firstLevel remaining firstState inner (childIso.trans childToInner)).forward first
    let extracted := (selfcoreNativeChainIsoChoiceLabels secondLevel remaining secondState inner childToInner).forward second
    ∃ same : selfcoreLiteralNativeChainAdvance firstLevel remaining inner direct=
        selfcoreLiteralNativeChainAdvance secondLevel remaining inner extracted,
      HEq (iso.trans (selfcoreNativeChainIsoAdvance secondLevel remaining secondState inner childToInner second))
        (selfcoreReconstructionCastTarget
          (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
          (selfcoreLiteralNativeChainAdvance firstLevel remaining inner direct)
          (selfcoreLiteralNativeChainAdvance secondLevel remaining inner extracted) same
          (selfcoreNativeChainIsoAdvance firstLevel remaining firstState inner (childIso.trans childToInner) first)) := by
  cases levels
  intro childIso inner childToInner direct extracted
  have numeric := selfcore_literal_actual_primitive_ALL_numeric_identity_from_physical_coordinates firstLevel firstLevel
    remaining firstState secondState first second iso coordinates
  have choices := eq_of_heq (selfcore_literal_ENTIRE_choice_recovered_from_ordered_primitive firstLevel firstLevel
    remaining firstState secondState first second iso rfl numeric)
  have transported := congrArg (selfcoreNativeChainIsoChoiceLabels firstLevel remaining secondState inner childToInner).forward choices
  have composed := selfcore_native_ENTIRE_choice_transport_composition firstLevel remaining firstState secondState inner childIso childToInner first
  have choiceEq : direct=extracted := composed.symm.trans transported
  have states := congrArg (selfcoreLiteralNativeChainAdvance firstLevel remaining inner) choiceEq
  refine ⟨states,?_⟩
  apply heq_of_eq
  apply selfcore_recovery_tagged_iso_ext_ALL_forward
  intro a
  let advance := selfcoreNativeChainIsoAdvance firstLevel remaining firstState inner (childIso.trans childToInner) first
  have casts := eq_of_heq (selfcore_recovery_target_state_cast_ALL_forward
    (selfcoreLiteralNativeChainAdvance firstLevel remaining firstState first)
    (selfcoreLiteralNativeChainAdvance firstLevel remaining inner direct)
    (selfcoreLiteralNativeChainAdvance firstLevel remaining inner extracted) states advance)
  have castPoint := congrArg (fun f => f a) casts
  apply Eq.trans ?_ castPoint.symm
  apply selfcore_recovery_option_subtype_values_injective
  let bodyOne := selfcoreReturnIsoWholeBodyLabels childIso.graph childIso.fresh
  let bodyTwo := selfcoreReturnIsoWholeBodyLabels childToInner.graph childToInner.fresh
  let bodyAll := selfcoreReturnIsoWholeBodyLabels (childIso.trans childToInner).graph (childIso.trans childToInner).fresh
  have original := eq_of_heq (selfcore_literal_actual_parent_iso_ALL_physical_sum_coordinates firstLevel firstLevel
    remaining firstState secondState first second iso rfl coordinates a)
  have next := selfcore_native_iso_advance_ALL_physical_sum_coordinates firstLevel remaining secondState inner childToInner second (iso.graph.forward a)
  have all := selfcore_native_iso_advance_ALL_physical_sum_coordinates firstLevel remaining firstState inner (childIso.trans childToInner) first a
  have mapped := congrArg (Option.map (Sum.map id bodyTwo.forward)) original
  have sums : ∀ b : SelfcoreNativeOneChildCarrier (Fin (firstLevel.size+3)) ⟨1,by omega⟩ firstState.carrier,
      Sum.map id bodyTwo.forward (Sum.map id bodyOne.forward b)=Sum.map id bodyAll.forward b := by
    intro b
    cases b with
    | inl q => rfl
    | inr b => exact congrArg Sum.inr (selfcore_native_tagged_iso_ALL_composed_body_coordinates childIso childToInner b).symm
  have maps : Option.map (Sum.map id bodyTwo.forward)
      (Option.map (Sum.map id bodyOne.forward) (Option.map Subtype.val a))=
      Option.map (Sum.map id bodyAll.forward) (Option.map Subtype.val a) := by
    cases a with
    | none => rfl
    | some a => exact congrArg some (sums a.val)
  exact next.trans (mapped.trans (maps.trans all.symm))

end

theorem selfcore_native_tagged_iso_trans_associative {parts : Nat}
    {first second third fourth : SelfcoreNativeChainState parts}
    (one : SelfcoreNativeChainStateIso first second) (two : SelfcoreNativeChainStateIso second third)
    (three : SelfcoreNativeChainStateIso third fourth) :
    one.trans (two.trans three)=(one.trans two).trans three := by
  apply selfcore_recovery_tagged_iso_ext_ALL_forward
  intro a
  rfl

theorem selfcore_recovery_source_state_cast_ALL_forward {parts : Nat}
    (first second target : SelfcoreNativeChainState parts) (same : first=second)
    (iso : SelfcoreNativeChainStateIso first target) :
    HEq (selfcoreReconstructionCastSource first second target same iso).graph.forward iso.graph.forward := by
  cases same
  rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



set_option maxHeartbeats 1000000 in
theorem selfcore_M_WHOLE_original_ENTIRE_canonical_native_step_parent_recovered
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    let oldNode := selfcoreWholeCanonicalTerminalNode (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let region : oldNode.region=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let adjacent := selfcoreOriginalNodeMAdjacentReturnGraphIso actual node localLoopless q proper qFat oldNode region
    let adjacentState := selfcoreOriginalNodeMAdjacentPhysicalChainState actual node localLoopless q proper qFat oldNode region
      (remaining.length+1) frame childRegion ⟨some mark,member⟩
    let terminalState := selfcoreWholeCanonicalTerminalPhysicalSeed (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let states : adjacentState=terminalState :=
      selfcore_M_WHOLE_original_adjacent_state_ENTIRE_terminal_physical_seed level remaining state choice tail size primitive matrix valid fat
    let rawAdjacent := selfcoreOriginalNodeMAdjacentTaggedStateIso actual node localLoopless q proper qFat oldNode region
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let adjacentIso := selfcoreReconstructionCastTarget child adjacentState terminalState states rawAdjacent
    let ambientLoopless : Loopless actual.relation := by
      intro a edge
      exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a edge
    let physicalNext := selfcoreOriginalCanonicalNextState actual ambientLoopless node q qFat oldNode region
      remaining frame (by omega) childRegion mark member
    let nextEq : adjacentState=physicalNext :=
      selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state actual ambientLoopless node localLoopless
        q proper qFat oldNode region (remaining.length+1) frame childRegion frame (by omega)
        (childRegion.trans region.symm) (by intro j before; rfl) ⟨some mark,member⟩
    let suffixFrame := selfcoreLiteralWholeFinalAAncestorFrame remaining next tail size primitive matrix
    let parentState := selfcoreOriginalNodePhysicalChainState actual ambientLoopless node frame (remaining.length+1) (by omega) parentRegion mark
    let suffixState := selfcoreWholeCanonicalTerminalPhysicalSeed remaining next tail size primitive matrix
    let parentStates : parentState=suffixState :=
      selfcore_original_node_physical_state_common_frame_prefix_exact actual ambientLoopless node frame suffixFrame
        (remaining.length+1) (by omega) (by omega) parentRegion rfl
        (fun j bounded => (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix j bounded).1) mark
    let sourceIso := selfcoreReconstructionCastTarget next suffixState parentState parentStates.symm
      (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix)
    ∀ (inner : SelfcoreNativeChainState (remaining.length+2))
      (recovered : SelfcoreNativeChainStateIso terminalState inner),
    let canonicalRecovered := selfcoreReconstructionCastSource terminalState physicalNext inner (states.symm.trans nextEq) recovered
    let step := selfcoreOriginalCanonicalNativeStep actual ambientLoopless node nodeValid localLoopless q singleton proper qFat
      oldNode region remaining frame (by omega) parentRegion childRegion mark member inner canonicalRecovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso (level::remaining) state ⟨choice,tail⟩ size primitive matrix).trans recovered
    let direct := (selfcoreNativeChainIsoChoiceLabels level remaining state inner joinedIso).forward choice
    ∃ same : selfcoreLiteralNativeChainAdvance level remaining inner direct=
        selfcoreLiteralNativeChainAdvance sourceLevel remaining inner step.fst,
      HEq (sourceIso.trans step.snd)
        (selfcoreReconstructionCastTarget next
          (selfcoreLiteralNativeChainAdvance level remaining inner direct)
          (selfcoreLiteralNativeChainAdvance sourceLevel remaining inner step.fst) same
          (selfcoreNativeChainIsoAdvance level remaining state inner joinedIso choice)) := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell oldNode region adjacent adjacentState terminalState states rawAdjacent adjacentIso ambientLoopless physicalNext nextEq suffixFrame parentState suffixState parentStates sourceIso inner recovered canonicalRecovered step joinedIso direct
  obtain ⟨iso,coordinates,parentPhysical⟩ := selfcore_M_WHOLE_original_parent_extraction_tagged_iso_ALL_finite_AND_physical_coordinates level remaining state choice tail size primitive matrix valid fat
  have levels : level=sourceLevel :=
    (selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state choice tail size primitive matrix valid fat).symm
  have native : ∀ a,(selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)).val=
      (selfcoreNativeReturnPhysicalSourceLabel (⟨1,by omega⟩ : Fin (level.size+3)) ⟨2,by omega⟩ state.point a).val := by
    intro a
    have decoded := selfcore_native_return_decoded_quotient_equals_physical_source (⟨1,by omega⟩ : Fin (sourceLevel.size+3)) ⟨2,by omega⟩ child.point (iso.graph.forward a)
    exact (congrArg Fin.val decoded).symm.trans (coordinates a)
  let childIso := selfcoreLiteralCrossFrameActualRecoveredChildTaggedIso level sourceLevel remaining state child choice extracted iso
  let childToInner := selfcoreOriginalCanonicalChildToInnerIso actual ambientLoopless node localLoopless q proper qFat
    oldNode region remaining frame (by omega) parentRegion childRegion mark member inner canonicalRecovered
  have childTransport : childToInner=adjacentIso.trans recovered := by
    change (selfcoreReconstructionCastTarget child adjacentState physicalNext nextEq rawAdjacent).trans canonicalRecovered=adjacentIso.trans recovered
    exact selfcore_recovery_cast_target_then_source_trans child adjacentState physicalNext terminalState inner nextEq states rawAdjacent recovered
  obtain ⟨parentWitness,same,parentRecovered,chosen,terminalJoined,parentCoords⟩ :=
    selfcore_M_WHOLE_original_ENTIRE_parent_native_advance_AND_terminal_tagged_recovery level remaining state choice tail size primitive matrix valid fat
  have witnesses : parentWitness=iso := by
    apply selfcore_recovery_tagged_iso_ext_ALL_forward
    intro a
    exact (parentCoords a).trans (parentPhysical a).symm
  have terminal : childIso.trans adjacentIso=selfcoreWholeCanonicalTerminalSeedIso (level::remaining) state ⟨choice,tail⟩ size primitive matrix := by
    simpa only [witnesses] using terminalJoined
  have childJoined : childIso.trans childToInner=joinedIso := by
    rw [childTransport]
    apply selfcore_recovery_tagged_iso_ext_ALL_forward
    intro a
    exact congrArg recovered.graph.forward (congrArg (fun iso => iso.graph.forward a) terminal)
  let parentToRaw := selfcoreOriginalCanonicalParentToRawAdvanceIso actual ambientLoopless node nodeValid localLoopless q singleton proper qFat
    remaining frame (by omega) parentRegion childRegion mark member
  have rawForwards : HEq parentToRaw.graph.forward
      (selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node nodeValid localLoopless q singleton proper qFat
        remaining frame parentRegion childRegion mark member).forward := by
    unfold parentToRaw selfcoreOriginalCanonicalParentToRawAdvanceIso
    dsimp only
    exact selfcore_recovery_source_state_cast_ALL_forward _ _ _ _ _
  have sourceForwards := eq_of_heq (selfcore_recovery_target_state_cast_ALL_forward next suffixState parentState parentStates.symm
    (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix))
  have parentJoined : sourceIso.trans parentToRaw=iso := by
    apply selfcore_recovery_tagged_iso_ext_ALL_forward
    intro a
    have first := congrArg parentToRaw.graph.forward (congrArg (fun f => f a) sourceForwards)
    have second := congrArg (fun f => f ((selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix).forward a)) (eq_of_heq rawForwards)
    exact first.trans (second.trans (parentPhysical a).symm)
  have followed := selfcore_literal_actual_ENTIRE_parent_followed_by_native_advance_recovered level sourceLevel
    remaining state child choice extracted iso levels native inner childToInner
  rw [childJoined] at followed
  obtain ⟨finalStates,finalIso⟩ := followed
  refine ⟨finalStates,?_⟩
  have stepIso : HEq step.snd (parentToRaw.trans (selfcoreNativeChainIsoAdvance sourceLevel remaining child inner childToInner extracted)) := by rfl
  have stepEq := eq_of_heq stepIso
  have factor : sourceIso.trans step.snd=iso.trans (selfcoreNativeChainIsoAdvance sourceLevel remaining child inner childToInner extracted) := by
    rw [stepEq]
    exact (selfcore_native_tagged_iso_trans_associative sourceIso parentToRaw
      (selfcoreNativeChainIsoAdvance sourceLevel remaining child inner childToInner extracted)).trans
        (congrArg (fun p => p.trans (selfcoreNativeChainIsoAdvance sourceLevel remaining child inner childToInner extracted)) parentJoined)
  exact (heq_of_eq factor).trans finalIso

end

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))

theorem selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) (bounded : levels.length+1≤depth)
    (agreement : ∀ j,j≤levels.length+1 → frame.region j=
      (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region j) :
    selfcoreOriginalCanonicalRecoveryPhysicalState (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal least frame finalRegion
      (levels.length+1) (by omega) bounded=
    selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix := by
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let loopless := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
  let native := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
  let node := selfcoreOriginalAncestorNode actual frame (levels.length+1) (by omega) bounded
  let sourceNode := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
  let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
  have nodes : node=sourceNode := by
    apply selfcore_original_source_node_region_unique actual node sourceNode
    exact agreement (levels.length+1) (by omega)
  have marked := selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates levels state code size primitive matrix
  let physicalMark := (selfcoreWholeCanonicalTerminalBodyLabels levels state code size primitive matrix).forward state.mark
  have inside : sourceNode.region m := by
    exact Eq.mp (congrArg sourceNode.region marked) physicalMark.property
  have common := selfcore_original_physical_state_node_prefix_congruence actual loopless node sourceNode nodes frame native
    (levels.length+1) bounded (by omega) rfl rfl agreement m
    (tower_ancestor_frame_nested actual frame (levels.length+1) depth bounded (by omega) m (finalRegion.symm ▸ least.2.1)) inside
  have names : (⟨m,inside⟩ : {a : actual.carrier // sourceNode.region a})=physicalMark := Subtype.ext marked.symm
  exact common.trans (congrArg (fun mark => selfcoreOriginalNodePhysicalChainState actual loopless sourceNode native
    (levels.length+1) (by omega) rfl mark) names)

end

theorem selfcore_recovery_source_state_cast_ENTIRE_HEq {parts : Nat}
    (first second target : SelfcoreNativeChainState parts) (same : first=second)
    (iso : SelfcoreNativeChainStateIso first target) :
    HEq (selfcoreReconstructionCastSource first second target same iso) iso := by
  cases same
  rfl

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_independent_frame_ENTIRE_recovery_step_join
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    let oldNode := selfcoreWholeCanonicalTerminalNode (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let region : oldNode.region=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let adjacent := selfcoreOriginalNodeMAdjacentReturnGraphIso actual node localLoopless q proper qFat oldNode region
    let adjacentState := selfcoreOriginalNodeMAdjacentPhysicalChainState actual node localLoopless q proper qFat oldNode region
      (remaining.length+1) frame childRegion ⟨some mark,member⟩
    let terminalState := selfcoreWholeCanonicalTerminalPhysicalSeed (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let states : adjacentState=terminalState :=
      selfcore_M_WHOLE_original_adjacent_state_ENTIRE_terminal_physical_seed level remaining state choice tail size primitive matrix valid fat
    let rawAdjacent := selfcoreOriginalNodeMAdjacentTaggedStateIso actual node localLoopless q proper qFat oldNode region
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let adjacentIso := selfcoreReconstructionCastTarget child adjacentState terminalState states rawAdjacent
    let ambientLoopless : Loopless actual.relation := by
      intro a edge
      exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a edge
    let physicalNext := selfcoreOriginalCanonicalNextState actual ambientLoopless node q qFat oldNode region
      remaining frame (by omega) childRegion mark member
    let nextEq : adjacentState=physicalNext :=
      selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state actual ambientLoopless node localLoopless
        q proper qFat oldNode region (remaining.length+1) frame childRegion frame (by omega)
        (childRegion.trans region.symm) (by intro j before; rfl) ⟨some mark,member⟩
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce remaining next tail).mark
    ∀ (shape : CoreSelfcoreShape actual) (ambientValid : actual.AllMarksValid) (marked : actual.marks m)
      (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
      (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (originalFrame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : originalFrame.region depth=terminal.region) (bounded : remaining.length+2≤depth)
      (agreement : ∀ j,j≤remaining.length+2 → originalFrame.region j=frame.region j)
      (inner : SelfcoreNativeChainState (remaining.length+2))
      (recovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState actual ambientLoopless m terminal least originalFrame finalRegion
          (remaining.length+2) (by omega) bounded) inner),
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual ambientLoopless m terminal least originalFrame finalRegion
      (remaining.length+2) (by omega) bounded
    let physicalEq : originalPhysical=terminalState :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered (level::remaining) state ⟨choice,tail⟩
        size primitive matrix terminal least originalFrame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical terminalState inner physicalEq recovered
    let canonicalRecovered := selfcoreReconstructionCastSource terminalState physicalNext inner (states.symm.trans nextEq) nativeRecovered
    HEq (selfcoreOriginalCanonicalRecoveryStep actual ambientLoopless shape ambientValid m marked marks terminal least
      originalFrame finalRegion remaining bounded inner recovered)
      (selfcoreOriginalCanonicalNativeStep actual ambientLoopless node nodeValid localLoopless q singleton proper qFat oldNode region
        remaining frame (by omega) parentRegion childRegion mark member inner canonicalRecovered) := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell oldNode region adjacent adjacentState terminalState states rawAdjacent adjacentIso ambientLoopless physicalNext nextEq m shape ambientValid marked marks terminal least depth originalFrame finalRegion bounded agreement inner recovered originalPhysical physicalEq nativeRecovered canonicalRecovered
  let originalNode := selfcoreOriginalAncestorNode actual originalFrame (remaining.length+1) (by omega) (by omega)
  let originalNext := selfcoreOriginalAncestorNode actual originalFrame (remaining.length+2) (by omega) bounded
  have nodes : originalNode=node := by
    apply selfcore_original_source_node_region_unique actual originalNode node
    exact (agreement (remaining.length+1) (by omega)).trans parentRegion
  have nexts : originalNext=oldNode := by
    apply selfcore_original_source_node_region_unique actual originalNext oldNode
    exact agreement (remaining.length+2) (by omega)
  have physicalMark : mark.val=m := selfcore_whole_canonical_terminal_mark_ALL_physical_coordinates remaining next tail size primitive matrix
  have inside : node.region m := Eq.mp (congrArg node.region physicalMark) mark.property
  have markNames : (⟨m,inside⟩ : {a : actual.carrier // node.region a})=mark := Subtype.ext physicalMark.symm
  have recoveredHEq : HEq canonicalRecovered recovered :=
    (selfcore_recovery_source_state_cast_ENTIRE_HEq terminalState physicalNext inner (states.symm.trans nextEq) nativeRecovered).trans
      (selfcore_recovery_source_state_cast_ENTIRE_HEq originalPhysical terminalState inner physicalEq recovered)
  unfold selfcoreOriginalCanonicalRecoveryStep
  dsimp only
  apply selfcore_original_canonical_actual_native_step_node_congruence
  · exact nodes
  · exact nexts
  · exact (selfcore_original_reconstruction_mark_subtype_HEq actual originalNode node nodes m _ inside).trans (heq_of_eq markNames)
  · exact agreement
  · rfl
  · exact recoveredHEq.symm

end

theorem selfcore_recovery_target_state_cast_ENTIRE_HEq {parts : Nat}
    (source first second : SelfcoreNativeChainState parts) (same : first=second)
    (iso : SelfcoreNativeChainStateIso source first) :
    HEq (selfcoreReconstructionCastTarget source first second same iso) iso := by
  cases same
  rfl

theorem selfcore_recovery_level_cast_preserves_ENTIRE_step_inverse
    (firstLevel level : SelfcoreLiteralMLevel) (levels : firstLevel=level)
    (remaining : List SelfcoreLiteralMLevel) (inner : SelfcoreNativeChainState (remaining.length+2))
    (parent source : SelfcoreNativeChainState (remaining.length+1))
    (step : (choice : selfcoreLiteralNativeChainChoice firstLevel remaining inner) ×
      SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainAdvance firstLevel remaining inner choice))
    (sourceIso : SelfcoreNativeChainStateIso source parent)
    (choice : selfcoreLiteralNativeChainChoice level remaining inner)
    (transport : SelfcoreNativeChainStateIso source (selfcoreLiteralNativeChainAdvance level remaining inner choice))
    (choices : HEq step.fst choice) (parents : HEq (sourceIso.trans step.snd) transport) :
    let written := selfcoreRecoveryStepLevelCast firstLevel level levels remaining inner parent step
    written.fst=choice ∧ HEq (sourceIso.trans written.snd) transport := by
  cases levels
  exact ⟨eq_of_heq choices,parents⟩

section
variable (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (state : SelfcoreNativeChainState (remaining.length+2)) (choice : selfcoreLiteralNativeChainChoice level remaining state)
  (tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state choice))
  (size : Nat) (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).carrier //
      (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail).returned.graph.val (some a) none} (fun _ => True))



theorem selfcore_M_WHOLE_original_independent_frame_ENTIRE_cast_step_BOTH_outputs_recovered
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState remaining (selfcoreLiteralNativeChainAdvance level remaining state choice) tail size primitive matrix
    let next := selfcoreLiteralNativeChainAdvance level remaining state choice
    let node := selfcoreWholeCanonicalTerminalNode remaining next tail size primitive matrix
    let q := selfcoreActualOriginalMSelectedChild level remaining state choice tail size primitive matrix
    let frame : TowerPhysicalAncestorFrame actual (remaining.length+2) :=
      selfcoreLiteralWholeFinalAAncestorFrame (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let parentRegion : frame.region (remaining.length+1)=node.region :=
      (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix (remaining.length+1) (by omega)).1
    let childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let nodeValid := selfcore_whole_canonical_terminal_node_ALL_marks_valid remaining next tail size primitive matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice).mp valid)
    let proper := selfcore_M_whole_original_node_child_proper level remaining state choice tail size primitive matrix
    let qFat := selfcore_M_whole_original_node_child_fat level remaining state choice tail size primitive matrix fat
    let singleton := selfcore_M_whole_original_ALL_other_components_singleton level remaining state choice tail size primitive matrix
    let localLoopless : Loopless (node.returnState actual).relation := by
      intro a edge
      cases a with
      | none => exact edge
      | some a => exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a.val edge
    let sourceLevel := selfcoreOriginalNodeMSourceLiteralLevel actual node nodeValid q proper qFat
    let mark := (selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward next.mark
    let member : markedLevelLabel (node.returnState actual) (some mark)=q := by
      have physical := selfcore_actual_ordered_component_ALL_physical_coordinates
        (selfcoreLiteralActualMarkedReturnState level remaining state choice) (node.returnState actual)
        (selfcoreWholeCanonicalTerminalReturnGraphIso remaining next tail size primitive matrix)
        (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix).root (some next.mark)
      have coordinates := selfcore_whole_canonical_terminal_return_ALL_original_coordinates remaining next tail size primitive matrix next.mark
      exact (physical.trans (congrArg (markedLevelLabel (node.returnState actual)) coordinates)).symm
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q proper qFat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let noFresh : markedLevelLabel (node.returnState actual) none≠q := by
      intro same
      obtain ⟨a,marked,inside⟩ := qFat.2
      have fresh := (original_tower_return_fresh_fiber actual node a).mp (inside.trans same.symm)
      rw [fresh] at marked
      exact marked

    let extracted := selfcoreOriginalNodeMLiteralExtractedChoice actual node nodeValid localLoopless q singleton proper qFat
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let bodyCell : state.carrier → SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q :=
      fun a => ⟨some ((selfcoreWholeCanonicalTerminalBodyLabels remaining next tail size primitive matrix).forward
        (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)),
        (selfcore_M_whole_original_child_ALL_actual_body_coordinates level remaining state choice tail size primitive matrix
          (selfcoreLiteralNativeChainOldEmbedding level remaining state choice a)).mpr
          (selfcore_actual_marked_M_ENTIRE_body_component level remaining state choice a)⟩
    let oldNode := selfcoreWholeCanonicalTerminalNode (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let region : oldNode.region=originalTowerChildRegion actual node q :=
      selfcore_M_WHOLE_actual_original_child_region_binding level remaining state choice tail size primitive matrix
    let adjacent := selfcoreOriginalNodeMAdjacentReturnGraphIso actual node localLoopless q proper qFat oldNode region
    let adjacentState := selfcoreOriginalNodeMAdjacentPhysicalChainState actual node localLoopless q proper qFat oldNode region
      (remaining.length+1) frame childRegion ⟨some mark,member⟩
    let terminalState := selfcoreWholeCanonicalTerminalPhysicalSeed (level::remaining) state ⟨choice,tail⟩ size primitive matrix
    let states : adjacentState=terminalState :=
      selfcore_M_WHOLE_original_adjacent_state_ENTIRE_terminal_physical_seed level remaining state choice tail size primitive matrix valid fat
    let rawAdjacent := selfcoreOriginalNodeMAdjacentTaggedStateIso actual node localLoopless q proper qFat oldNode region
      remaining frame parentRegion childRegion ⟨some mark,member⟩
    let adjacentIso := selfcoreReconstructionCastTarget child adjacentState terminalState states rawAdjacent
    let ambientLoopless : Loopless actual.relation := by
      intro a edge
      exact (selfcoreLiteralNativeChainOuterGraph remaining next tail size primitive matrix).property.2.1 a edge
    let physicalNext := selfcoreOriginalCanonicalNextState actual ambientLoopless node q qFat oldNode region
      remaining frame (by omega) childRegion mark member
    let nextEq : adjacentState=physicalNext :=
      selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state actual ambientLoopless node localLoopless
        q proper qFat oldNode region (remaining.length+1) frame childRegion frame (by omega)
        (childRegion.trans region.symm) (by intro j before; rfl) ⟨some mark,member⟩
    let suffixFrame := selfcoreLiteralWholeFinalAAncestorFrame remaining next tail size primitive matrix
    let parentState := selfcoreOriginalNodePhysicalChainState actual ambientLoopless node frame (remaining.length+1) (by omega) parentRegion mark
    let suffixState := selfcoreWholeCanonicalTerminalPhysicalSeed remaining next tail size primitive matrix
    let parentStates : parentState=suffixState :=
      selfcore_original_node_physical_state_common_frame_prefix_exact actual ambientLoopless node frame suffixFrame
        (remaining.length+1) (by omega) (by omega) parentRegion rfl
        (fun j bounded => (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix j bounded).1) mark
    let sourceIso := selfcoreReconstructionCastTarget next suffixState parentState parentStates.symm
      (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix)
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce remaining next tail).mark
    ∀ (shape : CoreSelfcoreShape actual) (ambientValid : actual.AllMarksValid) (marked : actual.marks m)
      (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
      (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (originalFrame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : originalFrame.region depth=terminal.region) (bounded : remaining.length+2≤depth)
      (agreement : ∀ j,j≤remaining.length+2 → originalFrame.region j=frame.region j)
      (inner : SelfcoreNativeChainState (remaining.length+2))
      (recovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState actual ambientLoopless m terminal least originalFrame finalRegion
          (remaining.length+2) (by omega) bounded) inner),
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual ambientLoopless m terminal least originalFrame finalRegion
      (remaining.length+2) (by omega) bounded
    let physicalEq : originalPhysical=terminalState :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered (level::remaining) state ⟨choice,tail⟩
        size primitive matrix terminal least originalFrame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical terminalState inner physicalEq recovered
    let canonicalRecovered := selfcoreReconstructionCastSource terminalState physicalNext inner (states.symm.trans nextEq) nativeRecovered
    let originalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual ambientLoopless m terminal least originalFrame finalRegion
      (remaining.length+1) (by omega) (by omega)
    let suffixAgreement : ∀ j,j≤remaining.length+1 → originalFrame.region j=suffixFrame.region j :=
      fun j before => (agreement j (by omega)).trans
        (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state ⟨choice,tail⟩ size primitive matrix j (by omega)).1
    let originalParentEq : originalParent=suffixState :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered remaining next tail size primitive matrix
        terminal least originalFrame finalRegion (by omega) suffixAgreement
    let originalSourceIso := selfcoreReconstructionCastTarget next suffixState originalParent originalParentEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix)
    let originalLevel := selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least originalFrame finalRegion
      (remaining.length+1) (by omega) (by omega)
    let headEq : originalLevel=level := by
      dsimp only [originalLevel]
      have recoveredLevel := selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels (level::remaining) state ⟨choice,tail⟩
        size primitive matrix valid fat ambientValid marked terminal least originalFrame finalRegion (by simp only [List.length_cons]; omega)
        (fun j before => agreement j (by simp only [List.length_cons] at before; omega)) 0 (by simp)
      simp only [List.length_cons,Nat.sub_zero,List.getElem_cons_zero] at recoveredLevel
      exact recoveredLevel
    let originalStep := selfcoreOriginalCanonicalRecoveryStep actual ambientLoopless shape ambientValid m marked marks terminal least
      originalFrame finalRegion remaining bounded inner recovered
    let written := selfcoreRecoveryStepLevelCast originalLevel level headEq remaining inner originalParent originalStep
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso (level::remaining) state ⟨choice,tail⟩ size primitive matrix).trans nativeRecovered
    let direct := (selfcoreNativeChainIsoChoiceLabels level remaining state inner joinedIso).forward choice
    written.fst=direct ∧ HEq (originalSourceIso.trans written.snd)
      (selfcoreNativeChainIsoAdvance level remaining state inner joinedIso choice) := by
  intro actual next node q frame parentRegion childRegion nodeValid proper qFat singleton localLoopless sourceLevel mark member child noFresh extracted bodyCell oldNode region adjacent adjacentState terminalState states rawAdjacent adjacentIso ambientLoopless physicalNext nextEq suffixFrame parentState suffixState parentStates sourceIso m shape ambientValid marked marks terminal least depth originalFrame finalRegion bounded agreement inner recovered originalPhysical physicalEq nativeRecovered canonicalRecovered originalParent suffixAgreement originalParentEq originalSourceIso originalLevel headEq originalStep written joinedIso direct
  let nativeStep := selfcoreOriginalCanonicalNativeStep actual ambientLoopless node nodeValid localLoopless q singleton proper qFat oldNode region
    remaining frame (by omega) parentRegion childRegion mark member inner canonicalRecovered
  have nativeLevel : sourceLevel=level := selfcore_M_actual_whole_original_ENTIRE_literal_level_recovered level remaining state choice tail size primitive matrix valid fat
  let nativeWritten := selfcoreRecoveryStepLevelCast sourceLevel level nativeLevel remaining inner parentState nativeStep
  have nativeChoices := selfcore_M_WHOLE_original_ENTIRE_canonical_native_step_choice_recovered level remaining state choice tail size primitive matrix valid fat inner nativeRecovered
  obtain ⟨same,nativeParents⟩ := selfcore_M_WHOLE_original_ENTIRE_canonical_native_step_parent_recovered level remaining state choice tail size primitive matrix valid fat inner nativeRecovered
  have entireParent := nativeParents.trans (selfcore_recovery_target_state_cast_ENTIRE_HEq next
    (selfcoreLiteralNativeChainAdvance level remaining inner direct)
    (selfcoreLiteralNativeChainAdvance sourceLevel remaining inner nativeStep.fst) same
    (selfcoreNativeChainIsoAdvance level remaining state inner joinedIso choice))
  have nativeInverse := selfcore_recovery_level_cast_preserves_ENTIRE_step_inverse sourceLevel level nativeLevel remaining inner parentState next
    nativeStep sourceIso direct (selfcoreNativeChainIsoAdvance level remaining state inner joinedIso choice) nativeChoices entireParent
  have parentEquality : originalParent=parentState := originalParentEq.trans parentStates.symm
  have joined := selfcore_M_WHOLE_original_independent_frame_ENTIRE_recovery_step_join level remaining state choice tail size primitive matrix valid fat
    shape ambientValid marked marks terminal least depth originalFrame finalRegion bounded agreement inner recovered
  have castJoined := selfcore_recovery_level_cast_ENTIRE_congruence originalLevel sourceLevel level
    (headEq.trans nativeLevel.symm) headEq nativeLevel remaining inner originalParent parentState parentEquality originalStep nativeStep joined
  have components := selfcore_recovery_step_ENTIRE_head_and_tail_congruence level remaining inner originalParent parentState parentEquality
    written nativeWritten castJoined
  refine ⟨components.1.trans nativeInverse.1,?_⟩
  have sources : HEq originalSourceIso sourceIso :=
    (selfcore_recovery_target_state_cast_ENTIRE_HEq next suffixState originalParent originalParentEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix)).trans
    (selfcore_recovery_target_state_cast_ENTIRE_HEq next suffixState parentState parentStates.symm
      (selfcoreWholeCanonicalTerminalSeedIso remaining next tail size primitive matrix)).symm
  have outputs := selfcore_reconstruction_literal_advance_state_choice_congruence level remaining inner inner rfl
    written.fst nativeWritten.fst (heq_of_eq components.1)
  exact (selfcore_reconstruction_tagged_iso_trans_congruence next next originalParent parentState
    (selfcoreLiteralNativeChainAdvance level remaining inner written.fst)
    (selfcoreLiteralNativeChainAdvance level remaining inner nativeWritten.fst) rfl parentEquality outputs
    originalSourceIso sourceIso sources written.snd nativeWritten.snd components.2).trans nativeInverse.2

end

theorem selfcore_recovery_target_cast_source_cast_trans {parts : Nat}
    (source native original inner : SelfcoreNativeChainState parts) (same : original=native)
    (seed : SelfcoreNativeChainStateIso source native) (recovered : SelfcoreNativeChainStateIso original inner) :
    seed.trans (selfcoreReconstructionCastSource original native inner same recovered)=
      (selfcoreReconstructionCastTarget source native original same.symm seed).trans recovered := by
  cases same
  rfl

theorem selfcore_native_WHOLE_tagged_transport_code_HEq
    (levels : List SelfcoreLiteralMLevel) (source first second : SelfcoreNativeChainState (levels.length+1))
    (states : first=second) (one : SelfcoreNativeChainStateIso source first) (two : SelfcoreNativeChainStateIso source second)
    (isos : HEq one two) (code : SelfcoreLiteralNativeChainCode levels source) :
    HEq (selfcoreNativeChainWholeTaggedTransport levels source first one code).fst
      (selfcoreNativeChainWholeTaggedTransport levels source second two code).fst := by
  cases states
  cases eq_of_heq isos
  rfl

theorem selfcore_native_WHOLE_recursive_code_transport_join
    (levels : List SelfcoreLiteralMLevel)
    (source native original first second : SelfcoreNativeChainState (levels.length+1))
    (same : original=native) (targets : first=second)
    (seed : SelfcoreNativeChainStateIso source native) (recovered : SelfcoreNativeChainStateIso original first)
    (expected : SelfcoreNativeChainStateIso source second)
    (parents : HEq ((selfcoreReconstructionCastTarget source native original same.symm seed).trans recovered) expected)
    (code : SelfcoreLiteralNativeChainCode levels source) (result : SelfcoreLiteralNativeChainCode levels first)
    (recursive : result=(selfcoreNativeChainWholeTaggedTransport levels source first
      (seed.trans (selfcoreReconstructionCastSource original native first same recovered)) code).fst) :
    HEq result (selfcoreNativeChainWholeTaggedTransport levels source second expected code).fst := by
  have join := selfcore_recovery_target_cast_source_cast_trans source native original first same seed recovered
  have codes := congrArg (fun iso : SelfcoreNativeChainStateIso source first =>
    (selfcoreNativeChainWholeTaggedTransport levels source first iso code).fst) join
  have next := selfcore_native_WHOLE_tagged_transport_code_HEq levels source first second targets
    ((selfcoreReconstructionCastTarget source native original same.symm seed).trans recovered) expected parents code
  exact (heq_of_eq (recursive.trans codes)).trans next

theorem selfcore_literal_native_cons_code_eq
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (first second : selfcoreLiteralNativeChainChoice level remaining state)
    (firstTail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state first))
    (secondTail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining state second))
    (heads : first=second) (tails : HEq firstTail secondTail) :
    (⟨first,firstTail⟩ : SelfcoreLiteralNativeChainCode (level::remaining) state)=⟨second,secondTail⟩ := by
  exact Sigma.ext heads tails

theorem selfcore_original_recover_cons_ENTIRE_code_factorization
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid) (m : actual.carrier) (marked : actual.marks m)
    (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
    (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region)
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)
    (support : ∀ j,(before : j<(level::remaining).length) → (level::remaining)[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual valid m marked terminal least frame finalRegion
        ((level::remaining).length-j) (by omega) (by simp only [List.length_cons] at before ⊢; omega))
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (remaining.length+2) (by omega) bounded) inner) :
    let originalLevel := selfcoreOriginalAncestorLiteralMLevel actual valid m marked terminal least frame finalRegion (remaining.length+1) (by omega) (by omega)
    let head : originalLevel=level := by have h := support 0 (by simp); exact h.symm
    let parent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (remaining.length+1) (by omega) (by omega)
    let step := selfcoreOriginalCanonicalRecoveryStep actual loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    let written := selfcoreRecoveryStepLevelCast originalLevel level head remaining inner parent step
    let tailSupport : ∀ j,(before : j<remaining.length) → remaining[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual valid m marked terminal least frame finalRegion (remaining.length-j) (by omega) (by omega) := by
      intro j before
      have h := support (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using h
    (selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
      (level::remaining) bounded support inner recovered).fst=
      ⟨written.fst,(selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
        remaining (by omega) tailSupport (selfcoreLiteralNativeChainAdvance level remaining inner written.fst) written.snd).fst⟩ := by
  rfl

theorem selfcore_native_WHOLE_transport_cons_ENTIRE_code_factorization
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2)) (iso : SelfcoreNativeChainStateIso first second)
    (code : SelfcoreLiteralNativeChainCode (level::remaining) first) :
    (selfcoreNativeChainWholeTaggedTransport (level::remaining) first second iso code).fst=
      ⟨(selfcoreNativeChainIsoChoiceLabels level remaining first second iso).forward code.fst,
        (selfcoreNativeChainWholeTaggedTransport remaining (selfcoreLiteralNativeChainAdvance level remaining first code.fst)
          (selfcoreLiteralNativeChainAdvance level remaining second ((selfcoreNativeChainIsoChoiceLabels level remaining first second iso).forward code.fst))
          (selfcoreNativeChainIsoAdvance level remaining first second iso code.fst) code.snd).fst⟩ := by
  rfl

theorem selfcore_WHOLE_original_independent_frame_ENTIRE_literal_code_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    ∀ (shape : CoreSelfcoreShape actual) (ambientValid : actual.AllMarksValid) (marked : actual.marks m)
      (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
      (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region) (bounded : levels.length+1≤depth)
      (agreement : ∀ j,j≤levels.length+1 → frame.region j=
        (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region j)
      (support : ∀ j,(before : j<levels.length) → levels[j]'before=
        selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
          (levels.length-j) (by omega) (by omega))
      (inner : SelfcoreNativeChainState (levels.length+1))
      (recovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
          (levels.length+1) (by omega) bounded) inner),
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered levels state code size primitive matrix
        terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical inner physicalEq recovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    (selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
      levels bounded support inner recovered).fst=
    (selfcoreNativeChainWholeTaggedTransport levels state inner joinedIso code).fst := by
  induction levels with
  | nil =>
    intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement support inner recovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso
    rfl
  | cons level remaining ih =>
    intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement support inner recovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let parent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (remaining.length+1) (by omega) (by simp only [List.length_cons] at bounded; omega)
    let originalLevel := selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
      (remaining.length+1) (by omega) (by simp only [List.length_cons] at bounded; omega)
    have headEq : originalLevel=level := by
      have actualHead := support 0 (by simp)
      change level=originalLevel at actualHead
      exact actualHead.symm
    let step := selfcoreOriginalCanonicalRecoveryStep actual loopless shape ambientValid m marked marks terminal least frame finalRegion
      remaining bounded inner recovered
    let written := selfcoreRecoveryStepLevelCast originalLevel level headEq remaining inner parent step
    let direct := (selfcoreNativeChainIsoChoiceLabels level remaining state inner joinedIso).forward code.fst
    let advanceIso := selfcoreNativeChainIsoAdvance level remaining state inner joinedIso code.fst
    have suffixAgreement : ∀ j,j≤remaining.length+1 → frame.region j=
        (selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix).region j := by
      intro j before
      exact (agreement j (by simp only [List.length_cons]; omega)).trans
        (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state code size primitive matrix j (by omega)).1
    have parentEq : parent=selfcoreWholeCanonicalTerminalPhysicalSeed remaining next code.snd size primitive matrix :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered remaining next code.snd size primitive matrix
        terminal least frame finalRegion (by simp only [List.length_cons] at bounded; omega) suffixAgreement
    let sourceIso := selfcoreReconstructionCastTarget next
      (selfcoreWholeCanonicalTerminalPhysicalSeed remaining next code.snd size primitive matrix) parent parentEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso remaining next code.snd size primitive matrix)
    have components := selfcore_M_WHOLE_original_independent_frame_ENTIRE_cast_step_BOTH_outputs_recovered level remaining state code.fst code.snd
      size primitive matrix valid fat shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement inner recovered
    have choices : written.fst=direct := components.1
    have parents : HEq (sourceIso.trans written.snd) advanceIso := components.2
    have tailSupport : ∀ j,(before : j<remaining.length) → remaining[j]'before=
        selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
          (remaining.length-j) (by omega) (by simp only [List.length_cons] at bounded; omega) := by
      intro j before
      have suffix := support (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using suffix
    have recursive := ih next code.snd matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state code.fst).mp valid)
      (selfcore_literal_actual_advance_preserves_body_fat level remaining state code.fst fat)
      shape ambientValid marked marks terminal least depth frame finalRegion
      (by simp only [List.length_cons] at bounded; omega) suffixAgreement tailSupport
      (selfcoreLiteralNativeChainAdvance level remaining inner written.fst) written.snd
    have outputs := selfcore_reconstruction_literal_advance_state_choice_congruence level remaining inner inner rfl
      written.fst direct (heq_of_eq choices)
    have tailMatch := selfcore_native_WHOLE_recursive_code_transport_join remaining next
      (selfcoreWholeCanonicalTerminalPhysicalSeed remaining next code.snd size primitive matrix) parent
      (selfcoreLiteralNativeChainAdvance level remaining inner written.fst)
      (selfcoreLiteralNativeChainAdvance level remaining inner direct) parentEq outputs
      (selfcoreWholeCanonicalTerminalSeedIso remaining next code.snd size primitive matrix) written.snd advanceIso parents code.snd _ recursive
    have originalCons := selfcore_original_recover_cons_ENTIRE_code_factorization actual loopless shape ambientValid m marked marks terminal least
      frame finalRegion level remaining bounded support inner recovered
    have nativeCons := selfcore_native_WHOLE_transport_cons_ENTIRE_code_factorization level remaining state inner joinedIso code
    exact originalCons.trans ((selfcore_literal_native_cons_code_eq level remaining inner written.fst direct _ _ choices tailMatch).trans nativeCons.symm)

theorem selfcore_WHOLE_original_independent_frame_ENTIRE_actual_roster_code_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    ∀ (shape : CoreSelfcoreShape actual) (ambientValid : actual.AllMarksValid) (marked : actual.marks m)
      (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
      (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region) (bounded : levels.length+1≤depth)
      (agreement : ∀ j,j≤levels.length+1 → frame.region j=
        (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region j)
      ,
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
        selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
          (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega)
        (fun k bound => agreement k (by omega)) j before).symm
    ∀ (inner : SelfcoreNativeChainState (levels.length+1))
      (recovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
          (levels.length+1) (by omega) bounded) inner),
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered levels state code size primitive matrix
        terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical inner physicalEq recovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    (selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
      levels bounded support inner recovered).fst=
    (selfcoreNativeChainWholeTaggedTransport levels state inner joinedIso code).fst := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement support inner recovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso
  exact selfcore_WHOLE_original_independent_frame_ENTIRE_literal_code_recovered levels state code size primitive matrix valid fat
    shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement support inner recovered


theorem selfcore_WHOLE_native_final_A_frame_ALL_outer_prefix_regions
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True)) :
    ∀ j,j≤1 → (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region j=
      (selfcoreLiteralWholeFinalAAncestorFrame [] (selfcoreLiteralNativeChainProduce levels state code) () size primitive matrix).region j := by
  induction levels with
  | nil => intro j bounded; rfl
  | cons level remaining ih =>
    intro j bounded
    have prefixEq := (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state code size primitive matrix j (by omega)).1
    exact prefixEq.trans (ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd matrix j bounded)


theorem selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) (bounded : levels.length+1≤depth)
    (agreement : ∀ j,j≤levels.length+1 → frame.region j=
      (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region j) :
    selfcoreOriginalCanonicalRecoveryPhysicalState (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal least frame finalRegion 1 (by omega) (by omega)=
      selfcoreWholeCanonicalTerminalPhysicalSeed [] (selfcoreLiteralNativeChainProduce levels state code) () size primitive matrix := by
  have common : ∀ j,j≤1 → frame.region j=
      (selfcoreLiteralWholeFinalAAncestorFrame [] (selfcoreLiteralNativeChainProduce levels state code) () size primitive matrix).region j := by
    intro j before
    exact (agreement j (by omega)).trans
      (selfcore_WHOLE_native_final_A_frame_ALL_outer_prefix_regions levels state code size primitive matrix j before)
  exact selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered []
    (selfcoreLiteralNativeChainProduce levels state code) () size primitive matrix terminal least frame finalRegion (by simp only [List.length_nil]; omega) common

theorem selfcore_native_WHOLE_tagged_transport_ENTIRE_package_HEq
    (levels : List SelfcoreLiteralMLevel) (source first second : SelfcoreNativeChainState (levels.length+1))
    (states : first=second) (one : SelfcoreNativeChainStateIso source first) (two : SelfcoreNativeChainStateIso source second)
    (isos : HEq one two) (code : SelfcoreLiteralNativeChainCode levels source) :
    HEq (selfcoreNativeChainWholeTaggedTransport levels source first one code)
      (selfcoreNativeChainWholeTaggedTransport levels source second two code) := by
  cases states
  cases eq_of_heq isos
  rfl

theorem selfcore_native_WHOLE_recursive_ENTIRE_package_transport_join
    (levels : List SelfcoreLiteralMLevel)
    (source native original first second : SelfcoreNativeChainState (levels.length+1))
    (same : original=native) (targets : first=second)
    (seed : SelfcoreNativeChainStateIso source native) (recovered : SelfcoreNativeChainStateIso original first)
    (expected : SelfcoreNativeChainStateIso source second)
    (parents : HEq ((selfcoreReconstructionCastTarget source native original same.symm seed).trans recovered) expected)
    (code : SelfcoreLiteralNativeChainCode levels source)
    (result : (newCode : SelfcoreLiteralNativeChainCode levels first) ×
      SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce levels source code) (selfcoreLiteralNativeChainProduce levels first newCode))
    (recursive : result=selfcoreNativeChainWholeTaggedTransport levels source first
      (seed.trans (selfcoreReconstructionCastSource original native first same recovered)) code) :
    HEq result (selfcoreNativeChainWholeTaggedTransport levels source second expected code) := by
  have join := selfcore_recovery_target_cast_source_cast_trans source native original first same seed recovered
  have packages := congrArg (fun iso : SelfcoreNativeChainStateIso source first =>
    selfcoreNativeChainWholeTaggedTransport levels source first iso code) join
  have next := selfcore_native_WHOLE_tagged_transport_ENTIRE_package_HEq levels source first second targets
    ((selfcoreReconstructionCastTarget source native original same.symm seed).trans recovered) expected parents code
  exact (heq_of_eq (recursive.trans packages)).trans next

theorem selfcore_original_recover_cons_ENTIRE_adjusted_package_factorization
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid) (m : actual.carrier) (marked : actual.marks m)
    (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
    (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region)
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)
    (support : ∀ j,(before : j<(level::remaining).length) → (level::remaining)[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual valid m marked terminal least frame finalRegion
        ((level::remaining).length-j) (by omega) (by simp only [List.length_cons] at before ⊢; omega))
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (remaining.length+2) (by omega) bounded) inner) :
    let originalLevel := selfcoreOriginalAncestorLiteralMLevel actual valid m marked terminal least frame finalRegion (remaining.length+1) (by omega) (by omega)
    let head : originalLevel=level := by have h := support 0 (by simp); exact h.symm
    let parent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (remaining.length+1) (by omega) (by omega)
    let step := selfcoreOriginalCanonicalRecoveryStep actual loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    let written := selfcoreRecoveryStepLevelCast originalLevel level head remaining inner parent step
    let tailSupport : ∀ j,(before : j<remaining.length) → remaining[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual valid m marked terminal least frame finalRegion (remaining.length-j) (by omega) (by omega) := by
      intro j before
      have h := support (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using h
    ∀ (source : SelfcoreNativeChainState 1)
      (sourceIso : SelfcoreNativeChainStateIso source
        (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega))),
    let original := selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
      (level::remaining) bounded support inner recovered
    let recursive := selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
      remaining (by omega) tailSupport (selfcoreLiteralNativeChainAdvance level remaining inner written.fst) written.snd
    (⟨original.fst,sourceIso.trans original.snd⟩ : (newCode : SelfcoreLiteralNativeChainCode (level::remaining) inner) ×
      SelfcoreNativeChainStateIso source (selfcoreLiteralNativeChainProduce (level::remaining) inner newCode))=
      ⟨⟨written.fst,recursive.fst⟩,sourceIso.trans recursive.snd⟩ := by
  intro originalLevel head parent step written tailSupport source sourceIso original recursive
  rfl

theorem selfcore_native_WHOLE_transport_cons_ENTIRE_package_factorization
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2)) (iso : SelfcoreNativeChainStateIso first second)
    (code : SelfcoreLiteralNativeChainCode (level::remaining) first) :
    let choice := (selfcoreNativeChainIsoChoiceLabels level remaining first second iso).forward code.fst
    let recursive := selfcoreNativeChainWholeTaggedTransport remaining (selfcoreLiteralNativeChainAdvance level remaining first code.fst)
      (selfcoreLiteralNativeChainAdvance level remaining second choice) (selfcoreNativeChainIsoAdvance level remaining first second iso code.fst) code.snd
    selfcoreNativeChainWholeTaggedTransport (level::remaining) first second iso code=
      ⟨⟨choice,recursive.fst⟩,recursive.snd⟩ := by
  rfl

theorem selfcore_recovery_cons_ENTIRE_package_exact_from_tail
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (inner : SelfcoreNativeChainState (remaining.length+2)) (source : SelfcoreNativeChainState 1)
    (firstHead secondHead : selfcoreLiteralNativeChainChoice level remaining inner)
    (firstTail : (code : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining inner firstHead)) ×
      SelfcoreNativeChainStateIso source (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining inner firstHead) code))
    (secondTail : (code : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining inner secondHead)) ×
      SelfcoreNativeChainStateIso source (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining inner secondHead) code))
    (first second : (code : SelfcoreLiteralNativeChainCode (level::remaining) inner) ×
      SelfcoreNativeChainStateIso source (selfcoreLiteralNativeChainProduce (level::remaining) inner code))
    (firstEq : first=⟨⟨firstHead,firstTail.fst⟩,firstTail.snd⟩)
    (secondEq : second=⟨⟨secondHead,secondTail.fst⟩,secondTail.snd⟩)
    (heads : firstHead=secondHead) (tails : HEq firstTail secondTail) : first=second := by
  exact firstEq.trans ((eq_of_heq (selfcore_recovery_cons_ENTIRE_package_congruence level remaining inner source source rfl
    firstHead secondHead heads firstTail secondTail tails)).trans secondEq.symm)

theorem selfcore_WHOLE_original_independent_frame_ENTIRE_code_AND_final_parent_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    ∀ (shape : CoreSelfcoreShape actual) (ambientValid : actual.AllMarksValid) (marked : actual.marks m)
      (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
      (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region) (bounded : levels.length+1≤depth)
      (agreement : ∀ j,j≤levels.length+1 → frame.region j=
        (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).region j)
      (support : ∀ j,(before : j<levels.length) → levels[j]'before=
        selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
          (levels.length-j) (by omega) (by omega))
      (inner : SelfcoreNativeChainState (levels.length+1))
      (recovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
          (levels.length+1) (by omega) bounded) inner),
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered levels state code size primitive matrix
        terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical inner physicalEq recovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let original := selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
      levels bounded support inner recovered
    (⟨original.fst,finalSourceIso.trans original.snd⟩ : (newCode : SelfcoreLiteralNativeChainCode levels inner) ×
      SelfcoreNativeChainStateIso finalSource (selfcoreLiteralNativeChainProduce levels inner newCode))=
      selfcoreNativeChainWholeTaggedTransport levels state inner joinedIso code := by
  induction levels with
  | nil =>
    intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement support inner recovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso finalSource finalParent finalPhysical finalEq finalSourceIso original
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      exact (selfcore_recovery_target_cast_source_cast_trans state nativePhysical originalPhysical inner physicalEq
        (selfcoreWholeCanonicalTerminalSeedIso [] state code size primitive matrix) recovered).symm
  | cons level remaining ih =>
    intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement support inner recovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso finalSource finalParent finalPhysical finalEq finalSourceIso original
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let parent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (remaining.length+1) (by omega) (by simp only [List.length_cons] at bounded; omega)
    let originalLevel := selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
      (remaining.length+1) (by omega) (by simp only [List.length_cons] at bounded; omega)
    have headEq : originalLevel=level := by
      have actualHead := support 0 (by simp)
      change level=originalLevel at actualHead
      exact actualHead.symm
    let step := selfcoreOriginalCanonicalRecoveryStep actual loopless shape ambientValid m marked marks terminal least frame finalRegion
      remaining bounded inner recovered
    let written := selfcoreRecoveryStepLevelCast originalLevel level headEq remaining inner parent step
    let direct := (selfcoreNativeChainIsoChoiceLabels level remaining state inner joinedIso).forward code.fst
    let advanceIso := selfcoreNativeChainIsoAdvance level remaining state inner joinedIso code.fst
    have suffixAgreement : ∀ j,j≤remaining.length+1 → frame.region j=
        (selfcoreLiteralWholeFinalAAncestorFrame remaining next code.snd size primitive matrix).region j := by
      intro j before
      exact (agreement j (by simp only [List.length_cons]; omega)).trans
        (selfcore_actual_M_SUFFIX_final_A_canonical_ancestor_prefix_exact level remaining state code size primitive matrix j (by omega)).1
    have parentEq : parent=selfcoreWholeCanonicalTerminalPhysicalSeed remaining next code.snd size primitive matrix :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered remaining next code.snd size primitive matrix
        terminal least frame finalRegion (by simp only [List.length_cons] at bounded; omega) suffixAgreement
    let sourceIso := selfcoreReconstructionCastTarget next
      (selfcoreWholeCanonicalTerminalPhysicalSeed remaining next code.snd size primitive matrix) parent parentEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso remaining next code.snd size primitive matrix)
    have components := selfcore_M_WHOLE_original_independent_frame_ENTIRE_cast_step_BOTH_outputs_recovered level remaining state code.fst code.snd
      size primitive matrix valid fat shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement inner recovered
    have choices : written.fst=direct := components.1
    have parents : HEq (sourceIso.trans written.snd) advanceIso := components.2
    have tailSupport : ∀ j,(before : j<remaining.length) → remaining[j]'before=
        selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
          (remaining.length-j) (by omega) (by simp only [List.length_cons] at bounded; omega) := by
      intro j before
      have suffix := support (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using suffix
    have recursive := ih next code.snd matrix
      ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state code.fst).mp valid)
      (selfcore_literal_actual_advance_preserves_body_fat level remaining state code.fst fat)
      shape ambientValid marked marks terminal least depth frame finalRegion
      (by simp only [List.length_cons] at bounded; omega) suffixAgreement tailSupport
      (selfcoreLiteralNativeChainAdvance level remaining inner written.fst) written.snd
    have outputs := selfcore_reconstruction_literal_advance_state_choice_congruence level remaining inner inner rfl
      written.fst direct (heq_of_eq choices)
    have tailMatch := selfcore_native_WHOLE_recursive_ENTIRE_package_transport_join remaining next
      (selfcoreWholeCanonicalTerminalPhysicalSeed remaining next code.snd size primitive matrix) parent
      (selfcoreLiteralNativeChainAdvance level remaining inner written.fst)
      (selfcoreLiteralNativeChainAdvance level remaining inner direct) parentEq outputs
      (selfcoreWholeCanonicalTerminalSeedIso remaining next code.snd size primitive matrix) written.snd advanceIso parents code.snd _ recursive
    have originalCons := selfcore_original_recover_cons_ENTIRE_adjusted_package_factorization actual loopless shape ambientValid m marked marks terminal least
      frame finalRegion level remaining bounded support inner recovered finalSource finalSourceIso
    have nativeCons := selfcore_native_WHOLE_transport_cons_ENTIRE_package_factorization level remaining state inner joinedIso code
    exact selfcore_recovery_cons_ENTIRE_package_exact_from_tail level remaining inner finalSource written.fst direct
      _ _ _ _ originalCons nativeCons choices tailMatch
theorem selfcore_WHOLE_actual_original_frame_ENTIRE_code_AND_parent_inverse
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega) (fun k before => agreement k (by omega)) j before).symm
    ∀ (inner : SelfcoreNativeChainState (levels.length+1))
      (recovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
          (levels.length+1) (by omega) bounded) inner),
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical :=
      selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered levels state code size primitive matrix
        terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical inner physicalEq recovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let original := selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
      levels bounded support inner recovered
    (⟨original.fst,finalSourceIso.trans original.snd⟩ : (newCode : SelfcoreLiteralNativeChainCode levels inner) ×
      SelfcoreNativeChainStateIso finalSource (selfcoreLiteralNativeChainProduce levels inner newCode))=
      selfcoreNativeChainWholeTaggedTransport levels state inner joinedIso code := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement support inner recovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso finalSource finalParent finalPhysical finalEq finalSourceIso original
  exact selfcore_WHOLE_original_independent_frame_ENTIRE_code_AND_final_parent_recovered levels state code size primitive matrix valid fat
    shape ambientValid marked marks terminal least depth frame finalRegion bounded agreement support inner recovered


theorem selfcore_original_recovery_physical_state_ENTIRE_parts_cast
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation) (m : actual.carrier)
    (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region)
    (first second : Nat) (same : first=second)
    (firstPositive : 0<first) (firstBound : first≤depth) (secondPositive : 0<second) (secondBound : second≤depth) :
    same ▸ (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion first firstPositive firstBound)=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion second secondPositive secondBound := by
  cases same
  rfl

theorem selfcore_original_COMPLETE_literal_code_ENTIRE_roster_and_seed_arity_cast
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation) (shape : CoreSelfcoreShape actual)
    (valid : actual.AllMarksValid) (m : actual.carrier) (marked : actual.marks m)
    (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
    (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region)
    (levels : List SelfcoreLiteralMLevel)
    (rosterEq : selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion=levels)
    (bounded : levels.length+1≤depth)
    (support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual valid m marked terminal least frame finalRegion (levels.length-j) (by omega) (by omega)) :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual valid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let recovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape valid m marked marks terminal least frame finalRegion))
    HEq (selfcoreOriginalCanonicalCompleteLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion)
      (selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
        levels bounded support seed recovered).fst := by
  cases rosterEq
  rfl

theorem selfcore_WHOLE_actual_original_ENTIRE_canonical_COMPLETE_literal_code_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega) (fun k before => agreement k (by omega)) j before).symm
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual ambientValid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalPartsEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let seedRecovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalPartsEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion))
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical seed physicalEq seedRecovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    HEq (selfcoreOriginalCanonicalCompleteLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      (selfcoreNativeChainWholeTaggedTransport levels state seed joinedIso code).fst := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement support rosterEq roster arity seed oldBound physicalPartsEq seedRecovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso
  have castCode := selfcore_original_COMPLETE_literal_code_ENTIRE_roster_and_seed_arity_cast actual loopless shape ambientValid m marked marks
    terminal least frame finalRegion levels rosterEq bounded support
  have inverse := selfcore_WHOLE_actual_original_frame_ENTIRE_code_AND_parent_inverse levels state code size primitive matrix flat valid fat core
    terminal least depth frame finalRegion seed seedRecovered
  have codes := congrArg Sigma.fst inverse
  exact castCode.trans (heq_of_eq codes)

theorem selfcore_original_COMPLETE_recovery_ENTIRE_roster_and_seed_arity_cast
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation) (shape : CoreSelfcoreShape actual)
    (valid : actual.AllMarksValid) (m : actual.carrier) (marked : actual.marks m)
    (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
    (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region)
    (levels : List SelfcoreLiteralMLevel)
    (rosterEq : selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion=levels)
    (bounded : levels.length+1≤depth)
    (support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual valid m marked terminal least frame finalRegion (levels.length-j) (by omega) (by omega)) :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual valid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let recovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape valid m marked marks terminal least frame finalRegion))
    HEq (selfcoreOriginalCanonicalCompleteCodeRecovery actual loopless shape valid m marked marks terminal least frame finalRegion)
      (selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
        levels bounded support seed recovered) := by
  cases rosterEq
  rfl

theorem selfcore_recovery_parts_state_cast_HEq {n k : Nat} (same : n=k) (state : SelfcoreNativeChainState n) :
    HEq ((same ▸ state) : SelfcoreNativeChainState k) state := by
  cases same
  rfl

theorem selfcore_recovery_adjusted_package_roster_HEq
    (firstLevels secondLevels : List SelfcoreLiteralMLevel) (levels : firstLevels=secondLevels)
    (firstSeed : SelfcoreNativeChainState (firstLevels.length+1))
    (secondSeed : SelfcoreNativeChainState (secondLevels.length+1)) (seeds : HEq firstSeed secondSeed)
    (source parent : SelfcoreNativeChainState 1) (sourceIso : SelfcoreNativeChainStateIso source parent)
    (first : (code : SelfcoreLiteralNativeChainCode firstLevels firstSeed) ×
      SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainProduce firstLevels firstSeed code))
    (second : (code : SelfcoreLiteralNativeChainCode secondLevels secondSeed) ×
      SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainProduce secondLevels secondSeed code))
    (packages : HEq first second) :
    HEq (⟨first.fst,sourceIso.trans first.snd⟩ : (code : SelfcoreLiteralNativeChainCode firstLevels firstSeed) ×
      SelfcoreNativeChainStateIso source (selfcoreLiteralNativeChainProduce firstLevels firstSeed code))
      (⟨second.fst,sourceIso.trans second.snd⟩ : (code : SelfcoreLiteralNativeChainCode secondLevels secondSeed) ×
      SelfcoreNativeChainStateIso source (selfcoreLiteralNativeChainProduce secondLevels secondSeed code)) := by
  cases levels
  cases eq_of_heq seeds
  cases eq_of_heq packages
  rfl

theorem selfcore_WHOLE_actual_original_ENTIRE_canonical_COMPLETE_package_recovered
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega) (fun k before => agreement k (by omega)) j before).symm
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual ambientValid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalPartsEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let seedRecovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalPartsEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion))
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical seed physicalEq seedRecovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let original := selfcoreOriginalCanonicalCompleteCodeRecovery actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    HEq (⟨original.fst,finalSourceIso.trans original.snd⟩ :
      (newCode : SelfcoreLiteralNativeChainCode roster
        (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)) ×
      SelfcoreNativeChainStateIso finalSource
        (selfcoreLiteralNativeChainProduce roster
          (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion) newCode))
      (selfcoreNativeChainWholeTaggedTransport levels state seed joinedIso code) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement support rosterEq roster arity seed oldBound physicalPartsEq seedRecovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso finalSource finalParent finalPhysical finalEq finalSourceIso original
  have castPackage := selfcore_original_COMPLETE_recovery_ENTIRE_roster_and_seed_arity_cast actual loopless shape ambientValid m marked marks
    terminal least frame finalRegion levels rosterEq bounded support
  have seedEq := (selfcore_recovery_parts_state_cast_HEq arity
    (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)).symm
  have adjusted := selfcore_recovery_adjusted_package_roster_HEq roster levels rosterEq
    (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion) seed seedEq
    finalSource finalParent finalSourceIso original
    (selfcoreOriginalCanonicalRecoverLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
      levels bounded support seed seedRecovered) castPackage
  have inverse := selfcore_WHOLE_actual_original_frame_ENTIRE_code_AND_parent_inverse levels state code size primitive matrix flat valid fat core
    terminal least depth frame finalRegion seed seedRecovered
  exact adjusted.trans (heq_of_eq inverse)


section
variable (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
  (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
  (m : actual.carrier) (marked : actual.marks m) (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
  (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_outer_A_COMPLETE_pinned_ALL_body_vertices
    (a : SelfcoreTowerCell (markedLevelLabel actual) (markedLevelLabel actual m)) :
    (selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion).forward a.val=
      Sum.inr ((selfcoreReturnIsoWholeBodyLabels
        (selfcoreOriginalOuterACompleteChildGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion)
        (selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion).1).forward a) := by
  let child := selfcoreOriginalOuterACompleteNativeChild actual loopless shape valid m marked marks terminal least frame finalRegion
  let childIso := selfcoreOriginalOuterACompleteChildGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
  let oldPoint : SelfcoreTowerCell (markedLevelLabel actual) (markedLevelLabel actual m) :=
    ⟨markedLevelEntry actual (markedLevelLabel actual m),(marked_level_entry_spec actual (markedLevelLabel actual m)).1⟩
  let oldReturn := selfcoreOriginalOuterAChildReturn actual loopless m terminal least
  have coordinates := selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion
  let pinned := selfcoreASourceWholePinnedChildGraphIso (markedLevelVertices actual)
    (markedLevelLabel actual actual.header) (markedLevelLabel actual m)
    (selfcore_original_outer_A_marked_child_proper actual m terminal least)
    (subtypeListing actual.vertices (fun a => markedLevelLabel actual a=markedLevelLabel actual m)) oldPoint
    (selfcoreOriginalOuterAPhysicalPrimitive actual valid m marked) oldReturn
    (selfcoreOriginalOuterAExtractedMatrix actual loopless shape valid m marked marks terminal least frame finalRegion)
    child.vertices child.point child.returned childIso coordinates.1 coordinates.2
  have source : (selfcoreOriginalOuterAActualGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion).forward a.val=Sum.inr a := by
    change (selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel actual) (markedLevelEntry actual)
      (fun q => (marked_level_entry_spec actual q).1) (markedLevelLabel actual m)
      (selfcore_original_outer_A_ALL_other_cells_singleton actual shape m marked marks terminal least frame finalRegion)).forward a.val=Sum.inr a
    simp only [selfcoreCanonicalOneChildPhysicalLabels,dite_eq_left a.property]
  have body := (selfcore_A_source_WHOLE_pinned_child_ALL_physical_coordinates (markedLevelVertices actual)
    (markedLevelLabel actual actual.header) (markedLevelLabel actual m)
    (selfcore_original_outer_A_marked_child_proper actual m terminal least)
    (subtypeListing actual.vertices (fun a => markedLevelLabel actual a=markedLevelLabel actual m)) oldPoint
    (selfcoreOriginalOuterAPhysicalPrimitive actual valid m marked) oldReturn
    (selfcoreOriginalOuterAExtractedMatrix actual loopless shape valid m marked marks terminal least frame finalRegion)
    child.vertices child.point child.returned childIso coordinates.1 coordinates.2).2 a
  exact (congrArg pinned.forward source).trans body

end

theorem selfcore_outer_A_original_node_identity_ALL_body_coordinates
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (first second : OriginalTowerReturnNode actual) (nodes : first=second)
    (a : {v : actual.carrier // first.region v}) (b : {v : actual.carrier // second.region v}) (values : a.val=b.val) :
    (selfcoreOuterANodeReturnIdentityIso actual loopless first second nodes).forward (some a)=some b := by
  cases nodes
  exact congrArg some (Subtype.ext values)

section
variable (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
  (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
  (m : actual.carrier) (marked : actual.marks m) (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
  (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_outer_A_COMPLETE_child_ALL_parent_physical_coordinates
    (a : SelfcoreTowerCell (markedLevelLabel actual) (markedLevelLabel actual m))
    (b : (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega)
      (by have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion; omega)).carrier)
    (values : a.val=b.val) :
    (selfcoreOriginalOuterACompleteChildGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion).forward (some a)=
      (selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape valid m marked marks terminal least frame finalRegion).graph.forward (some b) := by
  let first := originalTowerLevelChildNode actual (markedLevelLabel actual m)
    (selfcore_original_outer_A_marked_child_proper actual m terminal least)
  let second := selfcoreOriginalAncestorNode actual frame 1 (by omega)
    (by have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion; omega)
  let nodes : first=second := (selfcore_original_outer_A_FIRST_actual_node_is_original_child actual m terminal least frame finalRegion).symm
  let recovered := selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape valid m marked marks terminal least frame finalRegion
  change recovered.graph.forward ((selfcoreOuterANodeReturnIdentityIso actual loopless first second nodes).forward (some a))=recovered.graph.forward (some b)
  exact congrArg recovered.graph.forward
    (selfcore_outer_A_original_node_identity_ALL_body_coordinates actual loopless first second nodes a b values)

end

theorem selfcore_original_physical_target_cast_ALL_ambient_coordinates
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (firstNode secondNode : OriginalTowerReturnNode actual) (nodes : firstNode=secondNode)
    {firstDepth secondDepth : Nat} (first : TowerPhysicalAncestorFrame actual firstDepth)
    (second : TowerPhysicalAncestorFrame actual secondDepth) (i : Nat)
    (firstBound : i≤firstDepth) (secondBound : i≤secondDepth)
    (firstRegion : first.region i=firstNode.region) (secondRegion : second.region i=secondNode.region)
    (firstMark : {a : actual.carrier // firstNode.region a}) (secondMark : {a : actual.carrier // secondNode.region a})
    (states : selfcoreOriginalNodePhysicalChainState actual loopless firstNode first i firstBound firstRegion firstMark=
      selfcoreOriginalNodePhysicalChainState actual loopless secondNode second i secondBound secondRegion secondMark)
    (source : SelfcoreNativeChainState i)
    (iso : SelfcoreNativeChainStateIso source
      (selfcoreOriginalNodePhysicalChainState actual loopless firstNode first i firstBound firstRegion firstMark)) (a : Option source.carrier) :
    Option.map Subtype.val ((selfcoreReconstructionCastTarget source
      (selfcoreOriginalNodePhysicalChainState actual loopless firstNode first i firstBound firstRegion firstMark)
      (selfcoreOriginalNodePhysicalChainState actual loopless secondNode second i secondBound secondRegion secondMark) states iso).graph.forward a)=
      Option.map Subtype.val (iso.graph.forward a) := by
  cases nodes
  have forwards := eq_of_heq (selfcore_recovery_target_state_cast_ALL_forward source _ _ states iso)
  exact congrArg (fun f => Option.map Subtype.val (f a)) forwards

theorem selfcore_WHOLE_actual_original_outer_A_child_tagged_iso_ENTIRE_parent_join
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel actual ambientValid m marked terminal least frame finalRegion
        (levels.length-j) (by omega) (by omega) :=
      fun j before => (selfcore_WHOLE_original_canonical_frame_ALL_literal_M_levels levels state code size primitive matrix
        valid fat ambientValid marked terminal least frame finalRegion (by omega) (fun k before => agreement k (by omega)) j before).symm
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let arity := congrArg (fun xs : List SelfcoreLiteralMLevel => xs.length+1) rosterEq
    let seed : SelfcoreNativeChainState (levels.length+1) := arity ▸ selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let oldBound : roster.length+1≤depth := by
      have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual ambientValid m marked terminal least frame finalRegion
      have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
      change roster.length+1≤depth
      dsimp only [roster]
      omega
    let physicalPartsEq : arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
        (roster.length+1) (by omega) oldBound=
      selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded :=
      selfcore_original_recovery_physical_state_ENTIRE_parts_cast actual loopless m terminal least frame finalRegion
        (roster.length+1) (levels.length+1) arity (by omega) oldBound (by omega) bounded
    let seedRecovered := selfcoreReconstructionCastSource
      (arity ▸ selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (roster.length+1) (by omega) oldBound)
      (selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded)
      seed physicalPartsEq (selfcoreSeedPartsIsoCast arity (selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion))
    let originalPhysical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion
      (levels.length+1) (by omega) bounded
    let nativePhysical := selfcoreWholeCanonicalTerminalPhysicalSeed levels state code size primitive matrix
    let physicalEq : originalPhysical=nativePhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_terminal_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let nativeRecovered := selfcoreReconstructionCastSource originalPhysical nativePhysical seed physicalEq seedRecovered
    let joinedIso := (selfcoreWholeCanonicalTerminalSeedIso levels state code size primitive matrix).trans nativeRecovered
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let outerIso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let outerChild := selfcoreLiteralOuterAWholeChildTaggedIso levels roster state
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2
    outerChild=finalSourceIso.trans (selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement support rosterEq roster arity seed oldBound physicalPartsEq seedRecovered originalPhysical nativePhysical physicalEq nativeRecovered joinedIso finalSource finalParent finalPhysical finalEq finalSourceIso recovered recoveredSize outerIso coordinates outerChild
  let canonical := selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
  let parent := finalSourceIso.trans canonical
  apply selfcore_recovery_tagged_iso_ext_ALL_forward
  intro a
  cases a with
  | none => exact outerChild.fresh.trans parent.fresh.symm
  | some a =>
    let labels := selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
      finalSource.vertices finalSource.point primitive finalSource.returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
    have member : markedLevelLabel actual (Sum.inr a)=markedLevelLabel actual m := by
      apply label_iso_injective labels
      exact (selfcore_actual_marked_A_ALL_body_source_coordinates size finalSource.vertices finalSource.point primitive finalSource.returned matrix finalSource.mark a).trans
        (selfcore_actual_marked_A_ALL_body_source_coordinates size finalSource.vertices finalSource.point primitive finalSource.returned matrix finalSource.mark finalSource.mark).symm
    let oldCell : SelfcoreTowerCell (markedLevelLabel actual) (markedLevelLabel actual m) := ⟨Sum.inr a,member⟩
    let b := (selfcoreReturnIsoWholeBodyLabels finalSourceIso.graph finalSourceIso.fresh).forward a
    let nilFrame := selfcoreLiteralWholeFinalAAncestorFrame [] finalSource () size primitive matrix
    let nilNode := selfcoreWholeCanonicalTerminalNode [] finalSource () size primitive matrix
    let originalNode := selfcoreOriginalAncestorNode actual frame 1 (by omega) (by omega)
    have nodes : nilNode=originalNode := by
      apply selfcore_original_source_node_region_unique actual nilNode originalNode
      exact ((agreement 1 (by omega)).trans
        (selfcore_WHOLE_native_final_A_frame_ALL_outer_prefix_regions levels state code size primitive matrix 1 (by omega))).symm
    have ambient := selfcore_original_physical_target_cast_ALL_ambient_coordinates actual loopless nilNode originalNode nodes nilFrame frame 1
      (by omega) (by omega) rfl rfl
      ((selfcoreWholeCanonicalTerminalBodyLabels [] finalSource () size primitive matrix).forward finalSource.mark)
      finalParent.mark finalEq.symm finalSource (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix) (some a)
    have input := selfcore_whole_canonical_terminal_return_ALL_original_coordinates [] finalSource () size primitive matrix a
    have values := selfcore_whole_canonical_terminal_body_ALL_physical_coordinates [] finalSource () size primitive matrix a
    have sourceBody := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates finalSourceIso.graph finalSourceIso.fresh a
    have bValues : b.val=Sum.inr a := by
      apply Option.some.inj
      have left := congrArg (Option.map Subtype.val) sourceBody
      have right := congrArg (Option.map Subtype.val) input
      exact left.symm.trans (ambient.trans (right.trans (congrArg some values)))
    let childGraph := selfcoreOriginalOuterACompleteChildGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    have childBody := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates childGraph
      (selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion).1 oldCell
    have childParent := selfcore_original_outer_A_COMPLETE_child_ALL_parent_physical_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion oldCell b bValues.symm
    have parentBody := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates parent.graph parent.fresh a
    have named : (selfcoreReturnIsoWholeBodyLabels childGraph
        (selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion).1).forward oldCell=
        (selfcoreReturnIsoWholeBodyLabels parent.graph parent.fresh).forward a := by
      apply Option.some.inj
      exact childBody.symm.trans (childParent.trans ((congrArg canonical.graph.forward sourceBody).symm.trans parentBody))
    have originalBody := selfcore_original_outer_A_COMPLETE_pinned_ALL_body_vertices actual loopless shape ambientValid m marked marks terminal least frame finalRegion oldCell
    have outerBody := selfcore_literal_outer_A_WHOLE_child_ALL_physical_coordinates levels roster state
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2 a
    have names : (selfcoreReturnIsoWholeBodyLabels outerChild.graph outerChild.fresh).forward a=
        (selfcoreReturnIsoWholeBodyLabels parent.graph parent.fresh).forward a :=
      Sum.inr.inj (outerBody.symm.trans (originalBody.trans (congrArg Sum.inr named)))
    exact (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates outerChild.graph outerChild.fresh a).trans
      ((congrArg some names).trans parentBody.symm)

section
variable (firstLevels secondLevels : List SelfcoreLiteralMLevel)
  (firstState : SelfcoreNativeChainState (firstLevels.length+1))
  (secondState : SelfcoreNativeChainState (secondLevels.length+1))
  (first : SelfcoreLiteralNativeChainCode firstLevels firstState)
  (second : SelfcoreLiteralNativeChainCode secondLevels secondState)
  (firstSize secondSize : Nat)
  (firstPrimitive : FlatMarkedWholeValidGraph (Fin (firstSize+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
  (secondPrimitive : FlatMarkedWholeValidGraph (Fin (secondSize+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)


variable
  (firstMatrix : ExitLiftEdges (Fin (selectionSize (finListing (firstSize+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q)))
    {a : ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).carrier // ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned.graph.val (some a) none} (fun _ => True))
  (secondMatrix : ExitLiftEdges (Fin (selectionSize (finListing (secondSize+2)).elements (fun q => secondPrimitive.val.val ⟨1,by omega⟩ q)))
    {a : ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).carrier // ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned.graph.val (some a) none} (fun _ => True))
  (iso : GraphIso (selfcoreLiteralNativeChainOuterGraph firstLevels firstState first firstSize firstPrimitive firstMatrix).val
    (selfcoreLiteralNativeChainOuterGraph secondLevels secondState second secondSize secondPrimitive secondMatrix).val)
  (roots : iso.forward (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (firstSize+2)) ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ⟨0,by omega⟩)=
    selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (secondSize+2)) ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point ⟨0,by omega⟩)
  (marked : iso.forward (.inr ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark)=.inr ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark)

include roots marked firstMatrix secondMatrix in
theorem selfcore_literal_outer_A_WHOLE_ALL_matrix_cells_through_child_tagged_iso
    (row : {a : (selfcoreLiteralNativeChainProduce firstLevels firstState first).carrier //
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned.graph.val (some a) none})
    (target : Fin (selectionSize (finListing (firstSize+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q))) :
    let child := selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize
      firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked
    firstMatrix.val row target ↔ secondMatrix.val
      ((selfcoreReturnIsoShooterLabels child.graph child.fresh).forward row)
      ((selfcoreCountedACrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    (selfcoreLiteralNativeChainProduce firstLevels firstState first).vertices (selfcoreLiteralNativeChainProduce secondLevels secondState second).vertices
    (selfcoreLiteralNativeChainProduce firstLevels firstState first).point (selfcoreLiteralNativeChainProduce secondLevels secondState second).point
    firstPrimitive secondPrimitive (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned
    (selfcoreLiteralNativeChainProduce secondLevels secondState second).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    firstMatrix secondMatrix iso roots (selfcoreLiteralNativeChainProduce firstLevels firstState first).mark
    (selfcoreLiteralNativeChainProduce secondLevels secondState second).mark marked).forward target) := by
  intro child
  let rows := selfcoreCountedACrossFrameShooterLabels (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    (selfcoreLiteralNativeChainProduce firstLevels firstState first).vertices (selfcoreLiteralNativeChainProduce secondLevels secondState second).vertices
    (selfcoreLiteralNativeChainProduce firstLevels firstState first).point (selfcoreLiteralNativeChainProduce secondLevels secondState second).point
    firstPrimitive secondPrimitive (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned
    (selfcoreLiteralNativeChainProduce secondLevels secondState second).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    firstMatrix secondMatrix iso roots (selfcoreLiteralNativeChainProduce firstLevels firstState first).mark
    (selfcoreLiteralNativeChainProduce secondLevels secondState second).mark marked
  have coordinates := selfcore_return_iso_shooter_ALL_forward_physical_coordinates child.graph child.fresh row
  have rowEq : rows.forward row=(selfcoreReturnIsoShooterLabels child.graph child.fresh).forward row := by
    apply Subtype.ext
    apply Option.some.inj
    exact coordinates
  have cells := selfcore_counted_A_cross_frame_ALL_actual_raw_matrix_cells (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    (selfcoreLiteralNativeChainProduce firstLevels firstState first).vertices (selfcoreLiteralNativeChainProduce secondLevels secondState second).vertices
    (selfcoreLiteralNativeChainProduce firstLevels firstState first).point (selfcoreLiteralNativeChainProduce secondLevels secondState second).point
    firstPrimitive secondPrimitive (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned
    (selfcoreLiteralNativeChainProduce secondLevels secondState second).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    firstMatrix secondMatrix iso roots (selfcoreLiteralNativeChainProduce firstLevels firstState first).mark
    (selfcoreLiteralNativeChainProduce secondLevels secondState second).mark marked row target
  rw [← rowEq]
  exact cells

include roots marked firstMatrix secondMatrix in
theorem selfcore_literal_outer_A_WHOLE_ALL_matrix_cells_through_equal_parent
    (parent : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce firstLevels firstState first)
      (selfcoreLiteralNativeChainProduce secondLevels secondState second))
    (joined : selfcoreLiteralOuterAWholeChildTaggedIso firstLevels secondLevels firstState secondState first second firstSize secondSize
      firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked=parent)
    (row : {a : (selfcoreLiteralNativeChainProduce firstLevels firstState first).carrier //
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned.graph.val (some a) none})
    (target : Fin (selectionSize (finListing (firstSize+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q))) :
    firstMatrix.val row target ↔ secondMatrix.val
      ((selfcoreReturnIsoShooterLabels parent.graph parent.fresh).forward row)
      ((selfcoreCountedACrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
    (finListing (firstSize+2)) (finListing (secondSize+2))
    (selfcoreLiteralNativeChainProduce firstLevels firstState first).vertices (selfcoreLiteralNativeChainProduce secondLevels secondState second).vertices
    (selfcoreLiteralNativeChainProduce firstLevels firstState first).point (selfcoreLiteralNativeChainProduce secondLevels secondState second).point
    firstPrimitive secondPrimitive (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned
    (selfcoreLiteralNativeChainProduce secondLevels secondState second).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
    firstMatrix secondMatrix iso roots (selfcoreLiteralNativeChainProduce firstLevels firstState first).mark
    (selfcoreLiteralNativeChainProduce secondLevels secondState second).mark marked).forward target) := by
  subst parent
  exact selfcore_literal_outer_A_WHOLE_ALL_matrix_cells_through_child_tagged_iso firstLevels secondLevels firstState secondState first second
    firstSize secondSize firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked row target

end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_A_source_expanded_carrier_ALL_quotient_coordinates {Q C : Type}
    (targets : FiniteListing Q) (h child : Q) (different : child≠h)
    (a : SelfcoreNativeOneChildCarrier Q child C) :
    selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin ((subtypeListing targets (fun q => q≠h ∧ q≠child)).elements.length+2))
      ((selfcoreASourceExpandedCarrierLabels targets h child different).forward a)=
    (selfcoreASourcePinnedFinLabels targets h child different).forward (selfcoreNativeOneChildLabel child a) := by
  cases a with
  | inl a => rfl
  | inr a => exact (selfcore_A_source_pinned_Fin_ALL_role_coordinates targets h child different).2.symm

variable (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
  (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
  (m : actual.carrier) (marked : actual.marks m)
  (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
  (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth) (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_outer_A_COMPLETE_pinned_ALL_quotient_coordinates (a : actual.carrier) :
    selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin ((subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length+2))
      ((selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion).forward a)=
    (selfcoreASourcePinnedFinLabels (markedLevelVertices actual) (markedLevelLabel actual actual.header) (markedLevelLabel actual m)
      (selfcore_original_outer_A_marked_child_proper actual m terminal least)).forward (markedLevelLabel actual a) := by
  let child := selfcoreOriginalOuterACompleteNativeChild actual loopless shape valid m marked marks terminal least frame finalRegion
  let childIso := selfcoreOriginalOuterACompleteChildGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
  let oldPoint : SelfcoreTowerCell (markedLevelLabel actual) (markedLevelLabel actual m) :=
    ⟨markedLevelEntry actual (markedLevelLabel actual m),(marked_level_entry_spec actual (markedLevelLabel actual m)).1⟩
  let oldReturn := selfcoreOriginalOuterAChildReturn actual loopless m terminal least
  let source := selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel actual) (markedLevelEntry actual)
    (fun q => (marked_level_entry_spec actual q).1) (markedLevelLabel actual m)
    (selfcore_original_outer_A_ALL_other_cells_singleton actual shape m marked marks terminal least frame finalRegion)
  let moved := selfcoreCountedMChildExpandedCarrierLabels (markedLevelLabel actual m) oldPoint oldReturn child.point child.returned childIso
    (selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion).1
  let pin := selfcoreASourcePinnedFinLabels (markedLevelVertices actual) (markedLevelLabel actual actual.header) (markedLevelLabel actual m)
    (selfcore_original_outer_A_marked_child_proper actual m terminal least)
  change selfcoreNativeOneChildLabel _ ((selfcoreASourceExpandedCarrierLabels (markedLevelVertices actual)
    (markedLevelLabel actual actual.header) (markedLevelLabel actual m)
    (selfcore_original_outer_A_marked_child_proper actual m terminal least)).forward (moved.forward (source.forward a)))=pin.forward (markedLevelLabel actual a)
  rw [selfcore_A_source_expanded_carrier_ALL_quotient_coordinates]
  apply congrArg pin.forward
  have movedLabels := selfcore_counted_M_child_expanded_ALL_labels (markedLevelLabel actual m) oldPoint oldReturn child.point child.returned childIso
    (selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion).1 (source.forward a)
  exact movedLabels.trans (selfcore_canonical_one_child_physical_ALL_original_labels_exact (markedLevelLabel actual) (markedLevelEntry actual)
    (fun q => (marked_level_entry_spec actual q).1) (markedLevelLabel actual m)
    (selfcore_original_outer_A_ALL_other_cells_singleton actual shape m marked marks terminal least frame finalRegion) a)
end
section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
  (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)


attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery
theorem selfcore_WHOLE_original_outer_getter_ALL_source_pin_numeric_coordinates :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let final := selfcoreLiteralNativeChainProduce levels state code
    let actualValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let different := selfcore_actual_marked_A_child_different size final.vertices final.point primitive final.returned matrix final.mark
    ∀ a : MarkedLevelVertex actual,
    ((selfcoreASourcePinnedFinLabels (markedLevelVertices actual)
      (markedLevelLabel actual actual.header) (markedLevelLabel actual (Sum.inr final.mark)) different).forward a).val=
    ((selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
      final.vertices final.point primitive final.returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix).forward a).val := by
  dsimp only
  let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
  let final := selfcoreLiteralNativeChainProduce levels state code
  let actualValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
  let different := selfcore_actual_marked_A_child_different size final.vertices final.point primitive final.returned matrix final.mark
  let labels := selfcoreActualAComponentSourceLabels (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2))
    final.vertices final.point primitive final.returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
  have ordinary := selfcore_actual_A_component_ENTIRE_ordinary_source_order
    (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (finListing (size+2)) final.vertices final.point primitive final.returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
    (fun q => q≠(⟨0,by omega⟩ : Fin (size+2)) ∧ q≠⟨1,by omega⟩) (fun member => member.2 rfl)
  have decisions : (fun b : Fin (size+2) => @decide (b≠(⟨0,by omega⟩ : Fin (size+2)) ∧ b≠⟨1,by omega⟩)
      (Classical.propDecidable _))=(fun b => decide (b≠(⟨0,by omega⟩ : Fin (size+2)) ∧ b≠⟨1,by omega⟩)) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
  rw [decisions] at ordinary
  intro a
  exact selfcore_A_original_source_pin_ALL_numeric_coordinates (markedLevelVertices actual)
    (markedLevelLabel actual actual.header) (markedLevelLabel actual (Sum.inr final.mark)) different size labels
    (selfcore_actual_marked_A_header_source_coordinate size final.vertices final.point primitive final.returned matrix final.mark)
    (selfcore_actual_marked_A_ALL_body_source_coordinates size final.vertices final.point primitive final.returned matrix final.mark final.mark)
    ordinary a

theorem selfcore_WHOLE_actual_original_outer_A_ALL_quotient_numeric_coordinates
    (core : SelfcoreNativeChainStateCore state)
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    ∀ a : actual.carrier,
    (selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (recoveredSize+2))
      ((selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m rfl marks terminal least frame finalRegion).forward a)).val=
    (selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (size+2)) a).val := by
  intro actual loopless shape ambientValid m marks recoveredSize a
  have coordinates := selfcore_original_outer_A_COMPLETE_pinned_ALL_quotient_coordinates actual loopless shape ambientValid m rfl marks terminal least frame finalRegion a
  have numeric := selfcore_WHOLE_original_outer_getter_ALL_source_pin_numeric_coordinates levels state code size primitive matrix valid fat (markedLevelLabel actual a)
  exact (congrArg Fin.val coordinates).trans numeric

end
section
variable (firstLevels secondLevels : List SelfcoreLiteralMLevel)
  (firstState : SelfcoreNativeChainState (firstLevels.length+1))
  (secondState : SelfcoreNativeChainState (secondLevels.length+1))
  (first : SelfcoreLiteralNativeChainCode firstLevels firstState)
  (second : SelfcoreLiteralNativeChainCode secondLevels secondState)
  (firstSize secondSize : Nat)
  (firstPrimitive : FlatMarkedWholeValidGraph (Fin (firstSize+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
  (secondPrimitive : FlatMarkedWholeValidGraph (Fin (secondSize+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)


variable
  (firstMatrix : ExitLiftEdges (Fin (selectionSize (finListing (firstSize+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q)))
    {a : ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).carrier // ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).returned.graph.val (some a) none} (fun _ => True))
  (secondMatrix : ExitLiftEdges (Fin (selectionSize (finListing (secondSize+2)).elements (fun q => secondPrimitive.val.val ⟨1,by omega⟩ q)))
    {a : ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).carrier // ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).returned.graph.val (some a) none} (fun _ => True))
  (iso : GraphIso (selfcoreLiteralNativeChainOuterGraph firstLevels firstState first firstSize firstPrimitive firstMatrix).val
    (selfcoreLiteralNativeChainOuterGraph secondLevels secondState second secondSize secondPrimitive secondMatrix).val)
  (roots : iso.forward (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (firstSize+2)) ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).point ⟨0,by omega⟩)=
    selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (secondSize+2)) ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).point ⟨0,by omega⟩)
  (marked : iso.forward (.inr ((selfcoreLiteralNativeChainProduce firstLevels firstState first)).mark)=.inr ((selfcoreLiteralNativeChainProduce secondLevels secondState second)).mark)

attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery
include roots marked firstMatrix secondMatrix in
theorem selfcore_literal_outer_A_WHOLE_ALL_target_numeric_coordinates
    (sizes : firstSize=secondSize) (primitives : HEq firstPrimitive secondPrimitive)
    (numeric : ∀ q : Fin (firstSize+2),
      ((selfcoreCountedACrossFrameQuotientLabels (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
      (finListing (firstSize+2)) (finListing (secondSize+2))
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).vertices (selfcoreLiteralNativeChainProduce secondLevels secondState second).vertices
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).point (selfcoreLiteralNativeChainProduce secondLevels secondState second).point
      firstPrimitive secondPrimitive (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned (selfcoreLiteralNativeChainProduce secondLevels secondState second).returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      firstMatrix secondMatrix iso roots).forward q).val=q.val)
    (target : Fin (selectionSize (finListing (firstSize+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q))) :
    ((selfcoreCountedACrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (secondSize+2)) ⟨1,by omega⟩
      (finListing (firstSize+2)) (finListing (secondSize+2))
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).vertices (selfcoreLiteralNativeChainProduce secondLevels secondState second).vertices
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).point (selfcoreLiteralNativeChainProduce secondLevels secondState second).point
      firstPrimitive secondPrimitive (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned (selfcoreLiteralNativeChainProduce secondLevels secondState second).returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      firstMatrix secondMatrix iso roots (selfcoreLiteralNativeChainProduce firstLevels firstState first).mark
      (selfcoreLiteralNativeChainProduce secondLevels secondState second).mark marked).forward target).val=target.val := by
  cases sizes
  have same : firstPrimitive=secondPrimitive := eq_of_heq primitives
  cases same
  let labels := selfcorePrimitiveAOutgoingTargetLabels (finListing (firstSize+2)) firstPrimitive.val.val (⟨1,by omega⟩ : Fin (firstSize+2))
  have coordinates := selfcore_counted_A_cross_frame_ALL_actual_target_coordinates (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩
      (finListing (firstSize+2)) (finListing (firstSize+2))
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).vertices (selfcoreLiteralNativeChainProduce secondLevels secondState second).vertices
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).point (selfcoreLiteralNativeChainProduce secondLevels secondState second).point
      firstPrimitive firstPrimitive (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned (selfcoreLiteralNativeChainProduce secondLevels secondState second).returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      firstMatrix secondMatrix iso roots (selfcoreLiteralNativeChainProduce firstLevels firstState first).mark
      (selfcoreLiteralNativeChainProduce secondLevels secondState second).mark marked target
  have exactTarget : (selfcoreCountedACrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (firstSize+2)) ⟨1,by omega⟩
      (finListing (firstSize+2)) (finListing (firstSize+2))
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).vertices (selfcoreLiteralNativeChainProduce secondLevels secondState second).vertices
      (selfcoreLiteralNativeChainProduce firstLevels firstState first).point (selfcoreLiteralNativeChainProduce secondLevels secondState second).point
      firstPrimitive firstPrimitive (selfcoreLiteralNativeChainProduce firstLevels firstState first).returned (selfcoreLiteralNativeChainProduce secondLevels secondState second).returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      firstMatrix secondMatrix iso roots (selfcoreLiteralNativeChainProduce firstLevels firstState first).mark
      (selfcoreLiteralNativeChainProduce secondLevels secondState second).mark marked).forward target=target := by
    apply label_iso_injective labels
    apply Subtype.ext
    apply Fin.ext
    exact (congrArg Fin.val coordinates).trans (numeric (labels.forward target).val)
  exact congrArg Fin.val exactTarget
end

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
  (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)


attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery
theorem selfcore_WHOLE_actual_original_outer_A_ALL_target_Fin_cast_coordinates
    (core : SelfcoreNativeChainStateCore state)
    (terminal : OriginalTowerReturnNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix))
    (least : OriginalLeastFatMarkNode (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark) terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) depth)
    (finalRegion : frame.region depth=terminal.region) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m rfl terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m rfl marks terminal least frame finalRegion
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape ambientValid m rfl marks terminal least frame finalRegion
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let child := selfcoreLiteralNativeChainProduce roster seed recovered.snd.fst
    let outerIso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m rfl marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape ambientValid m rfl marks terminal least frame finalRegion
    let degrees := (selfcore_counted_A_cross_frame_WHOLE_primitive_arity_and_parent_degree (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (recoveredSize+2)) ⟨1,by omega⟩
      (finListing (size+2)) (finListing (recoveredSize+2)) finalSource.vertices child.vertices finalSource.point child.point
      primitive recovered.fst finalSource.returned child.returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      matrix recovered.snd.snd outerIso coordinates.1 finalSource.mark child.mark coordinates.2).2
    ∀ target : Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)),
    (selfcoreCountedACrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (recoveredSize+2)) ⟨1,by omega⟩
      (finListing (size+2)) (finListing (recoveredSize+2)) finalSource.vertices child.vertices finalSource.point child.point
      primitive recovered.fst finalSource.returned child.returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      matrix recovered.snd.snd outerIso coordinates.1 finalSource.mark child.mark coordinates.2).forward target=Fin.cast degrees target := by
  intro actual loopless shape ambientValid m marks recoveredSize roster seed recovered finalSource child outerIso coordinates degrees target
  have arities := (selfcore_counted_A_cross_frame_WHOLE_primitive_arity_and_parent_degree (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (recoveredSize+2)) ⟨1,by omega⟩
      (finListing (size+2)) (finListing (recoveredSize+2)) finalSource.vertices child.vertices finalSource.point child.point
      primitive recovered.fst finalSource.returned child.returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      matrix recovered.snd.snd outerIso coordinates.1 finalSource.mark child.mark coordinates.2).1
  rw [fin_listing_length,fin_listing_length] at arities
  have sizes : size=recoveredSize := by omega
  have primitives : HEq primitive recovered.fst := (selfcore_WHOLE_original_complete_pinned_code_ENTIRE_outer_primitive_recovered
    levels state code size primitive matrix valid fat core terminal least frame finalRegion).symm
  have numeric : ∀ q : Fin (size+2),
      ((selfcoreCountedACrossFrameQuotientLabels (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (recoveredSize+2)) ⟨1,by omega⟩
      (finListing (size+2)) (finListing (recoveredSize+2)) finalSource.vertices child.vertices finalSource.point child.point
      primitive recovered.fst finalSource.returned child.returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
      matrix recovered.snd.snd outerIso coordinates.1).forward q).val=q.val := by
    intro q
    change (selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (recoveredSize+2))
      (outerIso.forward (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) finalSource.point q))).val=q.val
    have physical := selfcore_WHOLE_actual_original_outer_A_ALL_quotient_numeric_coordinates levels state code size primitive matrix valid fat core terminal least frame finalRegion
      (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) finalSource.point q)
    exact physical.trans (congrArg Fin.val (selfcore_native_one_child_ALL_entries_exact (⟨1,by omega⟩ : Fin (size+2)) finalSource.point q))
  apply Fin.ext
  exact selfcore_literal_outer_A_WHOLE_ALL_target_numeric_coordinates levels roster state seed code recovered.snd.fst
    size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2 sizes primitives numeric target
end


section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery
theorem selfcore_WHOLE_actual_original_outer_A_ENTIRE_matrix_cells_through_complete_parent
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let outerIso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let outerChild := selfcoreLiteralOuterAWholeChildTaggedIso levels roster state
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2
    let parent := finalSourceIso.trans (selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
    ∀ (row : {a : finalSource.carrier // finalSource.returned.graph.val (some a) none})
      (target : Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))),
    matrix.val row target ↔ recovered.snd.snd.val
      ((selfcoreReturnIsoShooterLabels parent.graph parent.fresh).forward row)
      ((selfcoreCountedACrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (recoveredSize+2)) ⟨1,by omega⟩
        (finListing (size+2)) (finListing (recoveredSize+2)) finalSource.vertices (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).vertices
        finalSource.point (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).point primitive recovered.fst finalSource.returned (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).returned
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        matrix recovered.snd.snd outerIso coordinates.1 finalSource.mark (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).mark coordinates.2).forward target) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement rosterEq roster finalSource finalParent finalPhysical finalEq finalSourceIso recovered recoveredSize outerIso coordinates outerChild parent row target
  have childEq : outerChild=parent := selfcore_WHOLE_actual_original_outer_A_child_tagged_iso_ENTIRE_parent_join levels state code size primitive matrix flat valid fat core
    terminal least depth frame finalRegion
  exact selfcore_literal_outer_A_WHOLE_ALL_matrix_cells_through_equal_parent levels roster state
    (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
    code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2 parent childEq row target


theorem selfcore_WHOLE_actual_original_outer_A_ALL_matrix_cells_through_complete_parent_AND_Fin_cast
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let outerIso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let outerChild := selfcoreLiteralOuterAWholeChildTaggedIso levels roster state
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2
    let parent := finalSourceIso.trans (selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
    let degrees := (selfcore_counted_A_cross_frame_WHOLE_primitive_arity_and_parent_degree (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (recoveredSize+2)) ⟨1,by omega⟩
        (finListing (size+2)) (finListing (recoveredSize+2)) finalSource.vertices (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).vertices
        finalSource.point (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).point primitive recovered.fst finalSource.returned (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).returned
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        matrix recovered.snd.snd outerIso coordinates.1 finalSource.mark (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).mark coordinates.2).2
    ∀ (row : {a : finalSource.carrier // finalSource.returned.graph.val (some a) none})
      (target : Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))),
    matrix.val row target ↔ recovered.snd.snd.val
      ((selfcoreReturnIsoShooterLabels parent.graph parent.fresh).forward row)
      (Fin.cast degrees target) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement rosterEq roster finalSource finalParent finalPhysical finalEq finalSourceIso recovered recoveredSize outerIso coordinates outerChild parent degrees row target
  have cells := selfcore_WHOLE_actual_original_outer_A_ENTIRE_matrix_cells_through_complete_parent levels state code size primitive matrix flat valid fat core
    terminal least depth frame finalRegion row target
  have targetEq := selfcore_WHOLE_actual_original_outer_A_ALL_target_Fin_cast_coordinates levels state code size primitive matrix valid fat core terminal least frame finalRegion target
  exact cells.trans (Iff.of_eq (congrArg (recovered.snd.snd.val
    ((selfcoreReturnIsoShooterLabels parent.graph parent.fresh).forward row)) targetEq))

theorem selfcore_WHOLE_actual_original_outer_A_ENTIRE_matrix_relation_through_complete_parent_AND_Fin_cast
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (flat : Acyclic (deleteVertex (fun a b => state.returned.graph.val (some a) (some b)) state.point))
    (valid : T1T2Collapse state.returned.graph.val (some state.mark)) (fat : ∃ a : state.carrier,a≠state.mark)
    (core : SelfcoreNativeChainStateCore state) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let loopless : Loopless actual.relation := (selfcoreLiteralNativeChainOuterGraph levels state code size primitive matrix).property.2.1
    let m : actual.carrier := Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark
    let shape := selfcore_literal_WHOLE_native_chain_outer_original_core_acceptance levels state code core size primitive matrix
    let ambientValid := (selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready levels state code size primitive matrix valid fat).2.1
    let marked : actual.marks m := rfl
    let marks : ∀ a,actual.marks a → a=actual.header ∨ a=m := fun _ h => Or.inr h
    ∀ (terminal : OriginalTowerReturnNode actual) (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame actual depth)
      (finalRegion : frame.region depth=terminal.region),
    let depthEq : depth=levels.length+1 := (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered
      levels state code size primitive matrix flat valid fat ambientValid marked terminal least frame finalRegion).1
    let bounded : levels.length+1≤depth := by omega
    let nativeTerminal := selfcoreWholeCanonicalTerminalNode levels state code size primitive matrix
    let nativeLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node levels state code size primitive matrix flat fat
    let nativeFrame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    let terminals : terminal=nativeTerminal := selfcore_original_least_terminal_source_node_unique actual m terminal nativeTerminal least nativeLeast
    let agreement : ∀ j,j≤levels.length+1 → frame.region j=nativeFrame.region j :=
      fun j before => (tower_ancestor_same_terminal_prefix actual frame nativeFrame
        (finalRegion.trans (congrArg OriginalTowerReturnNode.region terminals)) j (by omega) before).1
    let rosterEq : selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion=levels :=
      (selfcore_WHOLE_arbitrary_original_extraction_depth_AND_M_schedule_recovered levels state code size primitive matrix
        flat valid fat ambientValid marked terminal least frame finalRegion).2
    let roster := selfcoreOriginalAncestorNativeMLevels actual ambientValid m marked terminal least frame finalRegion
    let finalSource := selfcoreLiteralNativeChainProduce levels state code
    let finalParent := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion 1 (by omega) (by omega)
    let finalPhysical := selfcoreWholeCanonicalTerminalPhysicalSeed [] finalSource () size primitive matrix
    let finalEq : finalParent=finalPhysical := selfcore_WHOLE_original_independent_frame_ENTIRE_final_A_physical_state_recovered
      levels state code size primitive matrix terminal least frame finalRegion bounded agreement
    let finalSourceIso := selfcoreReconstructionCastTarget finalSource finalPhysical finalParent finalEq.symm
      (selfcoreWholeCanonicalTerminalSeedIso [] finalSource () size primitive matrix)
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let recoveredSize := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let outerIso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let coordinates := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape ambientValid m marked marks terminal least frame finalRegion
    let outerChild := selfcoreLiteralOuterAWholeChildTaggedIso levels roster state
      (selfcoreOriginalCanonicalCompleteSeed actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
      code recovered.snd.fst size recoveredSize primitive recovered.fst matrix recovered.snd.snd outerIso coordinates.1 coordinates.2
    let parent := finalSourceIso.trans (selfcoreOriginalCanonicalCompleteRecoveredIso actual loopless shape ambientValid m marked marks terminal least frame finalRegion)
    let degrees := (selfcore_counted_A_cross_frame_WHOLE_primitive_arity_and_parent_degree (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (recoveredSize+2)) ⟨1,by omega⟩
        (finListing (size+2)) (finListing (recoveredSize+2)) finalSource.vertices (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).vertices
        finalSource.point (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).point primitive recovered.fst finalSource.returned (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).returned
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        matrix recovered.snd.snd outerIso coordinates.1 finalSource.mark (selfcoreOriginalOuterACompleteNativeChild actual loopless shape ambientValid m marked marks terminal least frame finalRegion).mark coordinates.2).2
    let rows := selfcoreReturnIsoShooterLabels parent.graph parent.fresh
    recovered.snd.snd.val=fun row target => matrix.val (rows.backward row) (Fin.cast degrees.symm target) := by
  intro actual loopless m shape ambientValid marked marks terminal least depth frame finalRegion depthEq bounded nativeTerminal nativeLeast nativeFrame terminals agreement rosterEq roster finalSource finalParent finalPhysical finalEq finalSourceIso recovered recoveredSize outerIso coordinates outerChild parent degrees rows
  funext row target
  have cells := selfcore_WHOLE_actual_original_outer_A_ALL_matrix_cells_through_complete_parent_AND_Fin_cast levels state code size primitive matrix flat valid fat core
    terminal least depth frame finalRegion (rows.backward row) (Fin.cast degrees.symm target)
  have targetEq : Fin.cast degrees (Fin.cast degrees.symm target)=target := by
    apply Fin.ext
    rfl
  have outputEq := (congrArg (fun r => recovered.snd.snd.val r (Fin.cast degrees (Fin.cast degrees.symm target)))
    (rows.right_inverse row)).trans (congrArg (recovered.snd.snd.val row) targetEq)
  exact propext (cells.trans (Iff.of_eq outputEq)).symm

end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_literal_M_advance_ENTIRE_physical_frame_independent
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
    (frames : firstState.carrier=secondState.carrier ∧ HEq firstState.vertices secondState.vertices ∧
      HEq firstState.point secondState.point ∧ HEq firstState.mark secondState.mark)
    (first : selfcoreLiteralNativeChainChoice level remaining firstState)
    (second : selfcoreLiteralNativeChainChoice level remaining secondState) :
    let fn := selfcoreLiteralNativeChainAdvance level remaining firstState first
    let sn := selfcoreLiteralNativeChainAdvance level remaining secondState second
    fn.carrier=sn.carrier ∧ HEq fn.vertices sn.vertices ∧ HEq fn.point sn.point ∧ HEq fn.mark sn.mark := by
  cases firstState with
  | mk C fv fp fm fr fa =>
    cases secondState with
    | mk D sv sp sm sr sa =>
      obtain ⟨carriers,vertices,points,marks⟩ := frames
      cases carriers
      have vs : fv=sv := eq_of_heq vertices
      cases vs
      have ps : fp=sp := eq_of_heq points
      cases ps
      have ms : fm=sm := eq_of_heq marks
      cases ms
      exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

theorem selfcore_literal_WHOLE_chain_ENTIRE_physical_frame_independent
    (levels : List SelfcoreLiteralMLevel) :
    ∀ (firstState secondState : SelfcoreNativeChainState (levels.length+1))
      (first : SelfcoreLiteralNativeChainCode levels firstState)
      (second : SelfcoreLiteralNativeChainCode levels secondState),
    firstState.carrier=secondState.carrier ∧ HEq firstState.vertices secondState.vertices ∧
      HEq firstState.point secondState.point ∧ HEq firstState.mark secondState.mark →
    let fn := selfcoreLiteralNativeChainProduce levels firstState first
    let sn := selfcoreLiteralNativeChainProduce levels secondState second
    fn.carrier=sn.carrier ∧ HEq fn.vertices sn.vertices ∧ HEq fn.point sn.point ∧ HEq fn.mark sn.mark := by
  induction levels with
  | nil => intro fs ss first second frames; exact frames
  | cons level remaining ih =>
    intro fs ss first second frames
    exact ih (selfcoreLiteralNativeChainAdvance level remaining fs first.fst)
      (selfcoreLiteralNativeChainAdvance level remaining ss second.fst) first.snd second.snd
      (selfcore_literal_M_advance_ENTIRE_physical_frame_independent level remaining fs ss frames first.fst second.fst)
theorem selfcore_physical_sum_inr_HEq {Q C D : Type} (carriers : C=D)
    (a : C) (b : D) (coordinates : HEq a b) : HEq (Sum.inr a : Sum Q C) (Sum.inr b : Sum Q D) := by
  cases carriers
  cases eq_of_heq coordinates
  rfl

theorem selfcore_physical_sum_inr_HEq_injective {Q C D : Type} (carriers : C=D)
    (a : C) (b : D) (coordinates : HEq (Sum.inr a : Sum Q C) (Sum.inr b : Sum Q D)) : HEq a b := by
  cases carriers
  exact heq_of_eq (Sum.inr.inj (eq_of_heq coordinates))

theorem selfcore_physical_one_child_entry_HEq {Q C D : Type} (carriers : C=D)
    (point : C) (point2 : D) (points : HEq point point2) (child q : Q) :
    HEq (selfcoreNativeOneChildEntry child point q) (selfcoreNativeOneChildEntry child point2 q) := by
  cases carriers
  cases eq_of_heq points
  rfl

theorem selfcore_physical_return_iso_ENTIRE_forward_HEq {C D : Type} (carriers : C=D)
    {E : Option C → Option C → Prop} {F : Option D → Option D → Prop}
    (iso : GraphIso E F) (fresh : iso.forward none=none)
    (physical : ∀ a : C,HEq ((selfcoreReturnIsoWholeBodyLabels iso fresh).forward a) a) :
    ∀ a : Option C,HEq (iso.forward a) a := by
  cases carriers
  intro a
  cases a with
  | none => exact heq_of_eq fresh
  | some a =>
    exact heq_of_eq ((selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso fresh a).trans
      (congrArg some (eq_of_heq (physical a))))

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (first second : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (firstPrimitive secondPrimitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
  (firstMatrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state first).carrier //
      (selfcoreLiteralNativeChainProduce levels state first).returned.graph.val (some a) none} (fun _ => True))
  (secondMatrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => secondPrimitive.val.val ⟨1,by omega⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state second).carrier //
      (selfcoreLiteralNativeChainProduce levels state second).returned.graph.val (some a) none} (fun _ => True))
  (iso : GraphIso (selfcoreLiteralNativeChainOuterGraph levels state first size firstPrimitive firstMatrix).val
    (selfcoreLiteralNativeChainOuterGraph levels state second size secondPrimitive secondMatrix).val)
  (physical : ∀ a,HEq (iso.forward a) a)

include size firstPrimitive secondPrimitive firstMatrix secondMatrix iso physical in
theorem selfcore_literal_WHOLE_outer_fixed_seed_ENTIRE_M_code_injective : first=second := by
  let fs := selfcoreLiteralNativeChainProduce levels state first
  let ss := selfcoreLiteralNativeChainProduce levels state second
  have frames := selfcore_literal_WHOLE_chain_ENTIRE_physical_frame_independent levels state state first second
    ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  have roots : iso.forward (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) fs.point ⟨0,by omega⟩)=
      selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) ss.point ⟨0,by omega⟩ :=
    eq_of_heq ((physical (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) fs.point ⟨0,by omega⟩)).trans
      (selfcore_physical_one_child_entry_HEq frames.1 fs.point ss.point frames.2.2.1 (⟨1,by omega⟩ : Fin (size+2)) ⟨0,by omega⟩))
  have marked : iso.forward (.inr fs.mark)=.inr ss.mark :=
    eq_of_heq ((physical (.inr fs.mark)).trans (selfcore_physical_sum_inr_HEq frames.1 fs.mark ss.mark frames.2.2.2))
  let child := selfcoreLiteralOuterAWholeChildTaggedIso levels levels state state first second size size
    firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked
  have bodies : ∀ a : fs.carrier,HEq ((selfcoreReturnIsoWholeBodyLabels child.graph child.fresh).forward a) a := by
    intro a
    have coordinates := selfcore_literal_outer_A_WHOLE_child_ALL_physical_coordinates levels levels state state first second size size
      firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked a
    have sumCoordinates := (heq_of_eq coordinates.symm).trans (physical (.inr a))
    exact selfcore_physical_sum_inr_HEq_injective frames.1.symm _ a sumCoordinates
  have childPhysical := selfcore_physical_return_iso_ENTIRE_forward_HEq frames.1 child.graph child.fresh bodies
  exact selfcore_literal_WHOLE_native_chain_fixed_seed_actual_code_injective levels state first second child childPhysical
include iso physical in

theorem selfcore_literal_WHOLE_outer_fixed_seed_ENTIRE_primitive_code_matrix_injective :
    firstPrimitive=secondPrimitive ∧ first=second ∧ HEq firstMatrix secondMatrix := by
  have codes := selfcore_literal_WHOLE_outer_fixed_seed_ENTIRE_M_code_injective levels state first second size
    firstPrimitive secondPrimitive firstMatrix secondMatrix iso physical
  cases codes
  let final := selfcoreLiteralNativeChainProduce levels state first
  have roots : iso.forward (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) final.point ⟨0,by omega⟩)=
      selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) final.point ⟨0,by omega⟩ :=
    eq_of_heq (physical _)
  have marked : iso.forward (.inr final.mark)=.inr final.mark := eq_of_heq (physical _)
  let primitiveIso := selfcoreLiteralOuterAWholePrimitiveGraphIso levels levels state state first first size size
    firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots
  have quotientPhysical : ∀ q : Fin (size+2),primitiveIso.forward q=q := by
    intro q
    change selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (size+2))
      (iso.forward (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) final.point q))=q
    exact (congrArg (selfcoreNativeOneChildLabel (⟨1,by omega⟩ : Fin (size+2)))
      (eq_of_heq (physical _))).trans (selfcore_native_one_child_ALL_entries_exact (⟨1,by omega⟩ : Fin (size+2)) final.point q)
  have primitives : firstPrimitive=secondPrimitive := by
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    apply propext
    have edges := primitiveIso.edge_iff a b
    rw [quotientPhysical a,quotientPhysical b] at edges
    exact edges
  cases primitives
  refine ⟨rfl,rfl,?_⟩
  let child := selfcoreLiteralOuterAWholeChildTaggedIso levels levels state state first first size size
    firstPrimitive firstPrimitive firstMatrix secondMatrix iso roots marked
  let rows := selfcoreReturnIsoShooterLabels child.graph child.fresh
  have bodyPhysical : ∀ a : final.carrier,(selfcoreReturnIsoWholeBodyLabels child.graph child.fresh).forward a=a := by
    intro a
    have coordinates := selfcore_literal_outer_A_WHOLE_child_ALL_physical_coordinates levels levels state state first first size size
      firstPrimitive firstPrimitive firstMatrix secondMatrix iso roots marked a
    exact Sum.inr.inj (coordinates.symm.trans (eq_of_heq (physical (.inr a))))
  have rowPhysical : ∀ a,rows.forward a=a := by
    intro a
    apply Subtype.ext
    exact (selfcore_return_iso_WHOLE_body_ALL_shooter_coordinates child.graph child.fresh a).trans (bodyPhysical a.val)
  have quotientNumeric : ∀ q : Fin (size+2),
      ((selfcoreCountedACrossFrameQuotientLabels (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
        (finListing (size+2)) (finListing (size+2)) final.vertices final.vertices final.point final.point
        firstPrimitive firstPrimitive final.returned final.returned
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        firstMatrix secondMatrix iso roots).forward q).val=q.val :=
    fun q => congrArg Fin.val (quotientPhysical q)
  have columnPhysical : ∀ target : Fin (selectionSize (finListing (size+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q)),
      ((selfcoreCountedACrossFrameTargetCoordinates (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩ (⟨0,by omega⟩ : Fin (size+2)) ⟨1,by omega⟩
        (finListing (size+2)) (finListing (size+2)) final.vertices final.vertices final.point final.point
        firstPrimitive firstPrimitive final.returned final.returned
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega)
        firstMatrix secondMatrix iso roots final.mark final.mark marked).forward target)=target := by
    intro target
    apply Fin.ext
    exact selfcore_literal_outer_A_WHOLE_ALL_target_numeric_coordinates levels levels state state first first size size
      firstPrimitive firstPrimitive firstMatrix secondMatrix iso roots marked rfl HEq.rfl quotientNumeric target
  apply heq_of_eq
  apply Subtype.ext
  funext row target
  apply propext
  have cells := selfcore_literal_outer_A_WHOLE_ALL_matrix_cells_through_child_tagged_iso levels levels state state first first size size
    firstPrimitive firstPrimitive firstMatrix secondMatrix iso roots marked row target
  dsimp only at cells
  rw [rowPhysical row,columnPhysical target] at cells
  exact cells

end

theorem selfcore_literal_WHOLE_chain_frame_tagged_iso_ENTIRE_input_code_injective
    (levels : List SelfcoreLiteralMLevel)
    (firstState secondState : SelfcoreNativeChainState (levels.length+1))
    (frames : firstState.carrier=secondState.carrier ∧ HEq firstState.vertices secondState.vertices ∧
      HEq firstState.point secondState.point ∧ HEq firstState.mark secondState.mark)
    (first : SelfcoreLiteralNativeChainCode levels firstState)
    (second : SelfcoreLiteralNativeChainCode levels secondState)
    (iso : SelfcoreNativeChainStateIso (selfcoreLiteralNativeChainProduce levels firstState first)
      (selfcoreLiteralNativeChainProduce levels secondState second))
    (physical : ∀ a,HEq (iso.graph.forward a) a) : firstState=secondState ∧ HEq first second := by
  cases firstState with
  | mk C fv fp fm fr fa =>
    cases secondState with
    | mk D sv sp sm sr sa =>
      obtain ⟨carriers,vertices,points,marks⟩ := frames
      cases carriers
      have vs : fv=sv := eq_of_heq vertices
      cases vs
      have ps : fp=sp := eq_of_heq points
      cases ps
      have ms : fm=sm := eq_of_heq marks
      cases ms
      exact selfcore_literal_WHOLE_native_chain_fixed_physical_frame_input_and_code_injective levels
        fv fp fm fr sr fa sa first second iso physical

section
variable (levels : List SelfcoreLiteralMLevel)
  (firstState secondState : SelfcoreNativeChainState (levels.length+1))
  (inputFrames : firstState.carrier=secondState.carrier ∧ HEq firstState.vertices secondState.vertices ∧
    HEq firstState.point secondState.point ∧ HEq firstState.mark secondState.mark)
  (first : SelfcoreLiteralNativeChainCode levels firstState) (second : SelfcoreLiteralNativeChainCode levels secondState)
  (size : Nat)
  (firstPrimitive secondPrimitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,by omega⟩ ⟨1,by omega⟩)
  (firstMatrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => firstPrimitive.val.val ⟨1,by omega⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels firstState first).carrier //
      (selfcoreLiteralNativeChainProduce levels firstState first).returned.graph.val (some a) none} (fun _ => True))
  (secondMatrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => secondPrimitive.val.val ⟨1,by omega⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels secondState second).carrier //
      (selfcoreLiteralNativeChainProduce levels secondState second).returned.graph.val (some a) none} (fun _ => True))
  (iso : GraphIso (selfcoreLiteralNativeChainOuterGraph levels firstState first size firstPrimitive firstMatrix).val
    (selfcoreLiteralNativeChainOuterGraph levels secondState second size secondPrimitive secondMatrix).val)
  (physical : ∀ a,HEq (iso.forward a) a)

include inputFrames size firstPrimitive secondPrimitive firstMatrix secondMatrix iso physical in
theorem selfcore_literal_WHOLE_outer_frame_ENTIRE_input_AND_M_code_injective : firstState=secondState ∧ HEq first second := by
  let fs := selfcoreLiteralNativeChainProduce levels firstState first
  let ss := selfcoreLiteralNativeChainProduce levels secondState second
  have frames := selfcore_literal_WHOLE_chain_ENTIRE_physical_frame_independent levels firstState secondState first second inputFrames
  have roots : iso.forward (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) fs.point ⟨0,by omega⟩)=
      selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) ss.point ⟨0,by omega⟩ :=
    eq_of_heq ((physical (selfcoreNativeOneChildEntry (⟨1,by omega⟩ : Fin (size+2)) fs.point ⟨0,by omega⟩)).trans
      (selfcore_physical_one_child_entry_HEq frames.1 fs.point ss.point frames.2.2.1 (⟨1,by omega⟩ : Fin (size+2)) ⟨0,by omega⟩))
  have marked : iso.forward (.inr fs.mark)=.inr ss.mark :=
    eq_of_heq ((physical (.inr fs.mark)).trans (selfcore_physical_sum_inr_HEq frames.1 fs.mark ss.mark frames.2.2.2))
  let child := selfcoreLiteralOuterAWholeChildTaggedIso levels levels firstState secondState first second size size
    firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked
  have bodies : ∀ a : fs.carrier,HEq ((selfcoreReturnIsoWholeBodyLabels child.graph child.fresh).forward a) a := by
    intro a
    have coordinates := selfcore_literal_outer_A_WHOLE_child_ALL_physical_coordinates levels levels firstState secondState first second size size
      firstPrimitive secondPrimitive firstMatrix secondMatrix iso roots marked a
    have sumCoordinates := (heq_of_eq coordinates.symm).trans (physical (.inr a))
    exact selfcore_physical_sum_inr_HEq_injective frames.1.symm _ a sumCoordinates
  have childPhysical := selfcore_physical_return_iso_ENTIRE_forward_HEq frames.1 child.graph child.fresh bodies
  exact selfcore_literal_WHOLE_chain_frame_tagged_iso_ENTIRE_input_code_injective levels firstState secondState inputFrames first second child childPhysical
include inputFrames iso physical in
theorem selfcore_literal_WHOLE_outer_frame_ENTIRE_input_primitive_code_matrix_injective :
    firstState=secondState ∧ firstPrimitive=secondPrimitive ∧ HEq first second ∧ HEq firstMatrix secondMatrix := by
  have inputs := selfcore_literal_WHOLE_outer_frame_ENTIRE_input_AND_M_code_injective levels firstState secondState inputFrames first second size
    firstPrimitive secondPrimitive firstMatrix secondMatrix iso physical
  have states := inputs.1
  cases states
  have payload := selfcore_literal_WHOLE_outer_fixed_seed_ENTIRE_primitive_code_matrix_injective levels firstState first second size
    firstPrimitive secondPrimitive firstMatrix secondMatrix iso physical
  exact ⟨rfl,payload.1,heq_of_eq payload.2.1,payload.2.2⟩
end

theorem selfcore_native_state_EQUAL_initial_assignment_HEq {parts : Nat}
    (first second : SelfcoreNativeChainState parts) (states : first=second) : HEq first.assignment second.assignment := by
  cases states
  rfl

theorem selfcore_literal_SOURCE_WHOLE_outer_seed_assignment_primitive_code_matrix_injective
    {parts : Nat} (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (first second : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    (iso : GraphIso
      (selfcoreLiteralNativeChainOuterGraph levels (selfcoreNativeSeedRetag seed (levels.length+1) first.snd.fst)
        first.snd.snd.fst size first.fst first.snd.snd.snd).val
      (selfcoreLiteralNativeChainOuterGraph levels (selfcoreNativeSeedRetag seed (levels.length+1) second.snd.fst)
        second.snd.snd.fst size second.fst second.snd.snd.snd).val)
    (physical : ∀ a,HEq (iso.forward a) a) : first=second := by
  cases first with
  | mk fp first =>
    cases first with
    | mk fa first =>
      cases first with
      | mk fc fm =>
        cases second with
        | mk sp second =>
          cases second with
          | mk sa second =>
            cases second with
            | mk sc sm =>
              let fs := selfcoreNativeSeedRetag seed (levels.length+1) fa
              let ss := selfcoreNativeSeedRetag seed (levels.length+1) sa
              have recovered := selfcore_literal_WHOLE_outer_frame_ENTIRE_input_primitive_code_matrix_injective levels fs ss
                ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩ fc sc size fp sp fm sm iso physical
              have assignments : fa=sa := eq_of_heq (selfcore_native_state_EQUAL_initial_assignment_HEq fs ss recovered.1)
              have primitives := recovered.2.1
              cases primitives
              cases assignments
              have codes := eq_of_heq recovered.2.2.1
              cases codes
              have matrices := eq_of_heq recovered.2.2.2
              cases matrices
              rfl

theorem selfcore_chain_label_frame_ENTIRE_HEq_from_owner_entry {V : Type} {h m : V} {depth : Nat}
    {firstFlag secondFlag : Bool} (first : SelfcoreChainLabelFrame h m depth firstFlag)
    (second : SelfcoreChainLabelFrame h m depth secondFlag) (flags : firstFlag=secondFlag)
    (owners : first.owner=second.owner) (entries : first.entry=second.entry) : HEq first second := by
  cases flags
  exact heq_of_eq (selfcore_chain_label_frame_ext first second owners entries)

theorem selfcore_original_least_terminal_ENTIRE_actual_label_frame_unique
    (actual : MarkedStrongState.{0}) (m : actual.carrier) (depth : Nat)
    (firstTerminal secondTerminal : OriginalTowerReturnNode actual)
    (firstLeast : OriginalLeastFatMarkNode actual m firstTerminal.region firstTerminal.entry.val)
    (secondLeast : OriginalLeastFatMarkNode actual m secondTerminal.region secondTerminal.entry.val)
    (first second : TowerPhysicalAncestorFrame actual (depth+1))
    (firstEnd : first.region (depth+1)=firstTerminal.region)
    (secondEnd : second.region (depth+1)=secondTerminal.region) :
    HEq (selfcoreActualChainLabelFrame actual first m (firstEnd.symm ▸ firstLeast.2.1) (firstEnd.symm ▸ firstLeast.2.2.1))
      (selfcoreActualChainLabelFrame actual second m (secondEnd.symm ▸ secondLeast.2.1) (secondEnd.symm ▸ secondLeast.2.2.1)) := by
  have nodes := selfcore_original_least_terminal_source_node_unique actual m firstTerminal secondTerminal firstLeast secondLeast
  have terminalRegions : first.region (depth+1)=second.region (depth+1) :=
    firstEnd.trans ((congrArg OriginalTowerReturnNode.region nodes).trans secondEnd.symm)
  have prefixEq := tower_ancestor_same_terminal_prefix actual first second terminalRegions
  apply selfcore_chain_label_frame_ENTIRE_HEq_from_owner_entry
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,(prefixEq (depth+1) (by omega) (by omega)).2]
  · funext v
    change towerPhysicalStratumOwner actual first v=towerPhysicalStratumOwner actual second v
    let i := towerPhysicalStratumOwner actual first v
    have selected := (tower_physical_stratum_owner_iff actual first v i).mp rfl
    have moved : TowerPhysicalStratum actual second i v := by
      refine ⟨Eq.mp (congrFun (prefixEq i.val (by omega) (by omega)).1 v) selected.1,?_⟩
      intro before inside
      exact selected.2 before (Eq.mpr (congrFun (prefixEq (i.val+1) (by omega) (by omega)).1 v) inside)
    exact ((tower_physical_stratum_owner_iff actual second v i).mpr moved).symm
  · funext i
    change first.header i.val=second.header i.val
    exact (prefixEq i.val (by omega) (by omega)).2

theorem selfcore_original_least_terminal_ALL_depths_ENTIRE_actual_label_frame_unique
    (actual : MarkedStrongState.{0}) (m : actual.carrier) (firstDepth secondDepth : Nat)
    (firstTerminal secondTerminal : OriginalTowerReturnNode actual)
    (firstLeast : OriginalLeastFatMarkNode actual m firstTerminal.region firstTerminal.entry.val)
    (secondLeast : OriginalLeastFatMarkNode actual m secondTerminal.region secondTerminal.entry.val)
    (first : TowerPhysicalAncestorFrame actual (firstDepth+1)) (second : TowerPhysicalAncestorFrame actual (secondDepth+1))
    (firstEnd : first.region (firstDepth+1)=firstTerminal.region)
    (secondEnd : second.region (secondDepth+1)=secondTerminal.region) :
    firstDepth=secondDepth ∧
    HEq (selfcoreActualChainLabelFrame actual first m (firstEnd.symm ▸ firstLeast.2.1) (firstEnd.symm ▸ firstLeast.2.2.1))
      (selfcoreActualChainLabelFrame actual second m (secondEnd.symm ▸ secondLeast.2.1) (secondEnd.symm ▸ secondLeast.2.2.1)) := by
  have depths : firstDepth+1=secondDepth+1 := selfcore_original_least_terminal_source_depth_unique actual m
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd
  have same : firstDepth=secondDepth := by omega
  cases same
  exact ⟨rfl,selfcore_original_least_terminal_ENTIRE_actual_label_frame_unique actual m firstDepth
    firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd⟩

noncomputable def selfcoreSourceNativeWHOLEOuterSeedCodeLabels {parts : Nat}
    (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat) :
    LabelIso
      ((primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
        SelfcoreNativeSeedAlignedWholeSourceCode levels seed
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      ((primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
        SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))) :=
  sigmaFiberwiseLabels _ _ (fun primitive => selfcoreSourceNativeWHOLESeedChainMatrixLabels levels seed
    (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))

theorem selfcore_SOURCE_aligned_WHOLE_outer_seed_ENTIRE_payload_injective
    {parts : Nat} (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (first second : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreNativeSeedAlignedWholeSourceCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))) :
    let labels := selfcoreSourceNativeWHOLEOuterSeedCodeLabels levels seed size
    let a := labels.forward first
    let b := labels.forward second
    ∀ iso : GraphIso
      (selfcoreLiteralNativeChainOuterGraph levels (selfcoreNativeSeedRetag seed (levels.length+1) a.snd.fst)
        a.snd.snd.fst size a.fst a.snd.snd.snd).val
      (selfcoreLiteralNativeChainOuterGraph levels (selfcoreNativeSeedRetag seed (levels.length+1) b.snd.fst)
        b.snd.snd.fst size b.fst b.snd.snd.snd).val,
    (∀ q,HEq (iso.forward q) q) → first=second := by
  intro labels a b iso physical
  apply label_iso_injective labels
  exact selfcore_literal_SOURCE_WHOLE_outer_seed_assignment_primitive_code_matrix_injective levels seed size a b iso physical

end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery
theorem selfcore_literal_M_fixed_labels_ENTIRE_physical_frame_independent
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (firstState secondState : SelfcoreNativeChainState (remaining.length+2))
    (frames : firstState.carrier=secondState.carrier ∧ HEq firstState.vertices secondState.vertices ∧
      HEq firstState.point secondState.point ∧ HEq firstState.mark secondState.mark)
    (first : selfcoreLiteralNativeChainChoice level remaining firstState)
    (second : selfcoreLiteralNativeChainChoice level remaining secondState) :
    HEq (selfcoreActualMFixedPhysicalLabels level remaining firstState first)
      (selfcoreActualMFixedPhysicalLabels level remaining secondState second) := by
  cases firstState with
  | mk C fv fp fm fr fa =>
    cases secondState with
    | mk D sv sp sm sr sa =>
      obtain ⟨carriers,vertices,points,marks⟩ := frames
      cases carriers
      have vs : fv=sv := eq_of_heq vertices
      cases vs
      have ps : fp=sp := eq_of_heq points
      cases ps
      have ms : fm=sm := eq_of_heq marks
      cases ms
      apply heq_of_eq
      apply label_iso_ext
      intro a
      cases a with
      | mk a outside =>
        cases a <;> rfl

theorem selfcore_label_iso_trans_ENTIRE_source_HEq {A D B C : Type} (carriers : A=D)
    (first : LabelIso A B) (second : LabelIso D B) (labels : HEq first second) (suffix : LabelIso B C) :
    HEq (first.trans suffix) (second.trans suffix) := by
  cases carriers
  cases eq_of_heq labels
  rfl

theorem selfcore_literal_WHOLE_fixed_labels_ENTIRE_physical_frame_independent
    (levels : List SelfcoreLiteralMLevel) :
    ∀ (firstState secondState : SelfcoreNativeChainState (levels.length+1))
      (first : SelfcoreLiteralNativeChainCode levels firstState)
      (second : SelfcoreLiteralNativeChainCode levels secondState),
    firstState.carrier=secondState.carrier ∧ HEq firstState.vertices secondState.vertices ∧
      HEq firstState.point secondState.point ∧ HEq firstState.mark secondState.mark →
    HEq (selfcoreWHOLEChainFixedPhysicalLabels levels firstState first)
      (selfcoreWHOLEChainFixedPhysicalLabels levels secondState second) := by
  induction levels with
  | nil =>
    intro fs ss first second frames
    cases fs with
    | mk C fv fp fm fr fa =>
      cases ss with
      | mk D sv sp sm sr sa =>
        cases frames.1
        rfl
  | cons level remaining ih =>
    intro fs ss first second frames
    cases fs with
    | mk C fv fp fm fr fa =>
      cases ss with
      | mk D sv sp sm sr sa =>
        obtain ⟨carriers,vertices,points,marks⟩ := frames
        cases carriers
        cases eq_of_heq vertices
        cases eq_of_heq points
        cases eq_of_heq marks
        let fs := (⟨C,fv,fp,fm,fr,fa⟩ : SelfcoreNativeChainState (remaining.length+2))
        let ss := (⟨C,fv,fp,fm,sr,sa⟩ : SelfcoreNativeChainState (remaining.length+2))
        let fn := selfcoreLiteralNativeChainAdvance level remaining fs first.fst
        let sn := selfcoreLiteralNativeChainAdvance level remaining ss second.fst
        have nextFrames := selfcore_literal_M_advance_ENTIRE_physical_frame_independent level remaining fs ss
          ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩ first.fst second.fst
        have tails := ih fn sn first.snd second.snd nextFrames
        have produced := selfcore_literal_WHOLE_chain_ENTIRE_physical_frame_independent remaining fn sn first.snd second.snd nextFrames
        have steps := eq_of_heq (selfcore_literal_M_fixed_labels_ENTIRE_physical_frame_independent level remaining fs ss
          ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩ first.fst second.fst)
        simp only [selfcoreWHOLEChainFixedPhysicalLabels]
        rw [steps]
        exact selfcore_label_iso_trans_ENTIRE_source_HEq produced.1 _ _ tails _
theorem selfcore_label_iso_HEq_from_forward_HEq {A D B : Type} (carriers : A=D)
    (first : LabelIso A B) (second : LabelIso D B) (forward : HEq first.forward second.forward) : HEq first second := by
  cases carriers
  apply heq_of_eq
  apply label_iso_ext
  intro a
  exact congrFun (eq_of_heq forward) a

theorem selfcore_label_iso_sum_forward_HEq {Q A D B : Type} (carriers : A=D)
    (first : LabelIso A B) (second : LabelIso D B) (labels : HEq first second) :
    HEq (fun a : Sum Q A => match a with | .inl q => Sum.inl q | .inr b => Sum.inr (first.forward b))
      (fun a : Sum Q D => match a with | .inl q => Sum.inl q | .inr b => Sum.inr (second.forward b)) := by
  cases carriers
  cases eq_of_heq labels
  rfl

theorem selfcore_label_iso_pair_ENTIRE_physical_inverse_HEq {A D B : Type} (carriers : A=D)
    (first : LabelIso A B) (second : LabelIso D B) (labels : HEq first second) :
    ∀ a,HEq (second.backward (first.forward a)) a := by
  cases carriers
  cases eq_of_heq labels
  intro a
  exact heq_of_eq (first.left_inverse a)

theorem selfcore_literal_WHOLE_fixed_outer_labels_ENTIRE_physical_frame_independent
    (levels : List SelfcoreLiteralMLevel) (size : Nat)
    (firstState secondState : SelfcoreNativeChainState (levels.length+1))
    (frames : firstState.carrier=secondState.carrier ∧ HEq firstState.vertices secondState.vertices ∧
      HEq firstState.point secondState.point ∧ HEq firstState.mark secondState.mark)
    (first : SelfcoreLiteralNativeChainCode levels firstState)
    (second : SelfcoreLiteralNativeChainCode levels secondState) :
    HEq (selfcoreWHOLEChainFixedOuterPhysicalLabels levels firstState first size)
      (selfcoreWHOLEChainFixedOuterPhysicalLabels levels secondState second size) := by
  cases firstState with
  | mk C fv fp fm fr fa =>
    cases secondState with
    | mk D sv sp sm sr sa =>
      obtain ⟨carriers,vertices,points,marks⟩ := frames
      cases carriers
      cases eq_of_heq vertices
      cases eq_of_heq points
      cases eq_of_heq marks
      let fs := (⟨C,fv,fp,fm,fr,fa⟩ : SelfcoreNativeChainState (levels.length+1))
      let ss := (⟨C,fv,fp,fm,sr,sa⟩ : SelfcoreNativeChainState (levels.length+1))
      have produced := selfcore_literal_WHOLE_chain_ENTIRE_physical_frame_independent levels fs ss first second
        ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
      have labels := selfcore_literal_WHOLE_fixed_labels_ENTIRE_physical_frame_independent levels fs ss first second
        ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
      apply selfcore_label_iso_HEq_from_forward_HEq (congrArg (fun X => SelfcoreNativeOneChildCarrier (Fin (size+2)) (⟨1,by omega⟩ : Fin (size+2)) X) produced.1)
      exact selfcore_label_iso_sum_forward_HEq produced.1 _ _ labels

theorem selfcore_literal_SOURCE_WHOLE_seed_fixed_physical_graph_map_ENTIRE_payload_injective
    {parts : Nat} (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (first second : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    (same : (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size first.fst first.snd).val=
      (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size second.fst second.snd).val) : first=second := by
  let fs := selfcoreNativeSeedRetag seed (levels.length+1) first.snd.fst
  let ss := selfcoreNativeSeedRetag seed (levels.length+1) second.snd.fst
  let firstIso := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels fs first.snd.snd.fst size first.fst first.snd.snd.snd
  let secondIso := selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso levels ss second.snd.snd.fst size second.fst second.snd.snd.snd
  let link : GraphIso (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size first.fst first.snd).val
      (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size second.fst second.snd).val := {
    forward := id
    backward := id
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl
    edge_iff := fun a b => Iff.of_eq (congrFun (congrFun same a) b) }
  let iso := firstIso.trans (link.trans secondIso.symm)
  have frames := selfcore_literal_WHOLE_chain_ENTIRE_physical_frame_independent levels fs ss first.snd.snd.fst second.snd.snd.fst
    ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  have labels := selfcore_literal_WHOLE_fixed_outer_labels_ENTIRE_physical_frame_independent levels size fs ss
    ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩ first.snd.snd.fst second.snd.snd.fst
  have carriers := congrArg (fun X => SelfcoreNativeOneChildCarrier (Fin (size+2)) (⟨1,by omega⟩ : Fin (size+2)) X) frames.1
  have physical := selfcore_label_iso_pair_ENTIRE_physical_inverse_HEq carriers
    (selfcoreWHOLEChainFixedOuterPhysicalLabels levels fs first.snd.snd.fst size)
    (selfcoreWHOLEChainFixedOuterPhysicalLabels levels ss second.snd.snd.fst size) labels
  apply selfcore_literal_SOURCE_WHOLE_outer_seed_assignment_primitive_code_matrix_injective levels seed size first second iso
  exact physical

theorem selfcore_SOURCE_aligned_WHOLE_seed_fixed_physical_graph_map_ENTIRE_payload_injective
    {parts : Nat} (levels : List SelfcoreLiteralMLevel) (seed : SelfcoreNativeChainState parts) (size : Nat)
    (first second : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreNativeSeedAlignedWholeSourceCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q))) :
    let labels := selfcoreSourceNativeWHOLEOuterSeedCodeLabels levels seed size
    let a := labels.forward first
    let b := labels.forward second
    (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size a.fst a.snd).val=
      (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size b.fst b.snd).val → first=second := by
  intro labels a b same
  apply label_iso_injective labels
  exact selfcore_literal_SOURCE_WHOLE_seed_fixed_physical_graph_map_ENTIRE_payload_injective levels seed size a b same

end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery
variable (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
  (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
  (m : actual.carrier) (marked : actual.marks m)
  (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
  (terminal : OriginalTowerReturnNode actual)
  (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_COMPLETE_canonical_seed_actual_mark_valid :
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    T1T2Collapse seed.returned.graph.val (some seed.mark) := by
  let levels := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length actual valid m marked terminal least frame finalRegion
  have positive := selfcore_original_terminal_complete_frame_depth_positive actual terminal frame finalRegion
  have arity : levels.length+1=depth := by
    change (selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion).length+1=depth
    rw [count]
    omega
  let node := selfcoreOriginalAncestorNode actual frame (levels.length+1) (by omega) (by omega)
  let physical := selfcoreOriginalCanonicalRecoveryPhysicalState actual loopless m terminal least frame finalRegion (levels.length+1) (by omega) (by omega)
  let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
  let iso := selfcoreOriginalCanonicalCompleteSeedIso actual loopless shape valid m marked marks terminal least frame finalRegion
  have nodeValid := selfcore_original_ancestor_ALL_actual_marked_validity actual valid m marked terminal least frame finalRegion (levels.length+1) (by omega) (by omega)
  have physicalValid : T1T2Collapse physical.returned.graph.val (some physical.mark) := by
    by_cases entry : physical.mark=physical.point
    · exact entry.symm ▸ physical.returned.graph.property.2.2
    · apply nodeValid (some physical.mark)
      refine ⟨marked,?_⟩
      intro same
      exact entry same
  have transported := finite_graph_iso_collapse_iff (optionListing physical.vertices) (optionListing seed.vertices)
    iso.graph (some physical.mark) (physical.returned.graph.property.1 (some physical.mark))
  rw [iso.mark] at transported
  exact transported.mp physicalValid
noncomputable def selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreNativeSeedAlignedWholeSourceCode roster seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)) := by
  intro roster seed size
  let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
  let literal : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode roster seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)) :=
    ⟨recovered.fst,⟨seed.assignment,recovered.snd⟩⟩
  exact (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).backward literal

theorem selfcore_original_COMPLETE_SOURCE_payload_ENTIRE_literal_decode :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
    (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).forward
      (selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode actual loopless shape valid m marked marks terminal least frame finalRegion)=
    ⟨recovered.fst,⟨seed.assignment,recovered.snd⟩⟩ := by
  intro roster seed size recovered
  exact (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).right_inverse _

theorem selfcore_original_COMPLETE_canonical_seed_ENTIRE_FS_Is_source_membership :
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let parts := (selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion).length+1
    let flat := (selfcore_original_COMPLETE_canonical_seed_actual_flat_AND_fat actual loopless shape valid m marked marks terminal least frame finalRegion).1
    let seedValid := selfcore_original_COMPLETE_canonical_seed_actual_mark_valid actual loopless shape valid m marked marks terminal least frame finalRegion
    (∃ atEntry : seed.mark=seed.point, ∃ data : SelfcoreLiteralFSSeedData seed.point parts,
      (selfcoreLiteralFSSeedActualReturnLabels seed.vertices seed.point parts).forward data=
        ⟨⟨seed.returned,flat⟩,seed.assignment⟩) ∨
    (∃ different : seed.mark≠seed.point, ∃ data : SelfcoreLiteralIsSeedData seed.point seed.mark parts,
      (selfcoreLiteralIsSeedActualReturnLabels seed.vertices seed.point seed.mark different parts).forward data=
        ⟨⟨seed.returned,flat,seedValid⟩,seed.assignment⟩) := by
  intro seed parts flat seedValid
  by_cases same : seed.mark=seed.point
  · exact Or.inl ⟨same,selfcoreNativeRecoveredFSData seed same flat,selfcore_native_recovered_FS_ENTIRE_data_roundtrip seed same flat⟩
  · exact Or.inr ⟨same,selfcoreNativeRecoveredIsData seed same flat seedValid,selfcore_native_recovered_Is_ENTIRE_data_roundtrip seed same flat seedValid⟩

noncomputable def selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let source := selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode actual loopless shape valid m marked marks terminal least frame finalRegion
    let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).forward source
    GraphIso actual.relation (selfcoreNativeWholeSeedFixedPhysicalGraphMap roster seed size decoded.fst decoded.snd).val := by
  intro roster seed size source decoded
  let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
  have decodedEq : decoded=⟨recovered.fst,⟨seed.assignment,recovered.snd⟩⟩ :=
    selfcore_original_COMPLETE_SOURCE_payload_ENTIRE_literal_decode actual loopless shape valid m marked marks terminal least frame finalRegion
  let graph := (selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion).trans
    (selfcoreLiteralWHOLEFixedPhysicalOuterGraphIso roster seed recovered.snd.fst size recovered.fst recovered.snd.snd)
  have graphEq := congrArg (fun data : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreLiteralNativeSeedWholeMatrixCode roster seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)) =>
    (selfcoreNativeWholeSeedFixedPhysicalGraphMap roster seed size data.fst data.snd).val) decodedEq
  exact {
    forward := graph.forward
    backward := graph.backward
    left_inverse := graph.left_inverse
    right_inverse := graph.right_inverse
    edge_iff := fun a b => (graph.edge_iff a b).trans
      (Iff.of_eq (congrFun (congrFun graphEq (graph.forward a)) (graph.forward b)).symm) }

theorem selfcore_original_COMPLETE_SOURCE_fixed_graph_ENTIRE_reconstruction :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let source := selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode actual loopless shape valid m marked marks terminal least frame finalRegion
    let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).forward source
    let iso := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
    (∀ a b,actual.relation a b ↔
      (selfcoreNativeWholeSeedFixedPhysicalGraphMap roster seed size decoded.fst decoded.snd).val (iso.forward a) (iso.forward b)) ∧
    (∀ a,iso.backward (iso.forward a)=a) ∧ (∀ b,iso.forward (iso.backward b)=b) := by
  intro roster seed size source decoded iso
  exact ⟨iso.edge_iff,iso.left_inverse,iso.right_inverse⟩

theorem selfcore_original_COMPLETE_SOURCE_fixed_graph_actual_header_AND_mark :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let iso := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
    iso.forward actual.header=selfcoreFixedPhysicalOuterRoot roster seed.carrier size ∧
    iso.forward m=Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster seed.mark) := by
  intro roster seed size iso
  let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
  let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels roster seed recovered.snd.fst size
  have original := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion
  have fixed := selfcore_WHOLE_fixed_outer_physical_header_and_mark_exact roster seed recovered.snd.fst size
  constructor
  · change labels.forward ((selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion).forward actual.header)=_
    exact (congrArg labels.forward original.1).trans fixed.1
  · change labels.forward ((selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion).forward m)=_
    exact (congrArg labels.forward original.2).trans fixed.2

include loopless in
theorem selfcore_original_all_proper_nodes_singleton_actual_flat
    (singletons : ∀ node : OriginalTowerReturnNode actual, ∀ a b,node.region a → node.region b → a=b) :
    Acyclic (deleteVertex actual.relation actual.header) := by
  intro a b edge back
  have different : markedLevelLabel actual a≠markedLevelLabel actual actual.header :=
    fun same => edge.1 ((marked_level_root_fiber actual a).mp same)
  let node := originalTowerLevelChildNode actual (markedLevelLabel actual a) different
  have labels : markedLevelLabel actual b=markedLevelLabel actual a :=
    (component_eq_iff.mpr (⟨reach_edge edge,back⟩ : SameSCC (deleteVertex actual.relation actual.header) a b)).symm
  have same := singletons node a b rfl labels
  have arc := edge.2.2
  rw [← same] at arc
  exact loopless a arc

noncomputable def selfcoreOriginalSingletonHierarchyFlatPrimitive
    (singletons : ∀ node : OriginalTowerReturnNode actual, ∀ a b,node.region a → node.region b → a=b) :
    FlatMarkedWholeValidGraph actual.carrier actual.header m :=
  ⟨⟨actual.relation,actual.strong,selfcore_original_all_proper_nodes_singleton_actual_flat actual loopless singletons,loopless⟩,
    valid m marked⟩

end
section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_original_ENTIRE_domain_flat_OR_actual_SOURCE_coverage
    (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
    (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
    (m : actual.carrier) (marked : actual.marks m) (different : m≠actual.header)
    (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m) :
    (∃ primitive : FlatMarkedWholeValidGraph actual.carrier actual.header m,primitive.val.val=actual.relation) ∨
    (∃ terminal : OriginalTowerReturnNode actual,
      ∃ least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val,
      ∃ depth : Nat, ∃ frame : TowerPhysicalAncestorFrame actual depth,
      ∃ finalRegion : frame.region depth=terminal.region,
      let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
      let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
      let size := (subtypeListing (markedLevelVertices actual)
        (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
      ∃ source : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
        SelfcoreNativeSeedAlignedWholeSourceCode roster seed
          (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)),
      let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels roster seed size).forward source
      ∃ iso : GraphIso actual.relation (selfcoreNativeWholeSeedFixedPhysicalGraphMap roster seed size decoded.fst decoded.snd).val,
      iso.forward actual.header=selfcoreFixedPhysicalOuterRoot roster seed.carrier size ∧
      iso.forward m=Sum.inr (selfcoreFixedPhysicalSeedEmbedding roster seed.mark) ∧
      Acyclic (deleteVertex (fun a b => seed.returned.graph.val (some a) (some b)) seed.point) ∧
      (∃ a : seed.carrier,a≠seed.mark) ∧ T1T2Collapse seed.returned.graph.val (some seed.mark)) := by
  rcases selfcore_actual_chain_extraction_dichotomy actual shape m different marks with singletons | positive
  · exact Or.inl ⟨selfcoreOriginalSingletonHierarchyFlatPrimitive actual loopless valid m marked singletons,rfl⟩
  · obtain ⟨terminal,least,_⟩ := positive
    obtain ⟨depth,frame,finalRegion,_⟩ := tower_canonical_ancestor_frame_exists actual terminal.descent
    refine Or.inr ⟨terminal,least,depth,frame,finalRegion,?_,?_⟩
    · exact selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode actual loopless shape valid m marked marks terminal least frame finalRegion
    · refine ⟨selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion,?_⟩
      have pins := selfcore_original_COMPLETE_SOURCE_fixed_graph_actual_header_AND_mark actual loopless shape valid m marked marks terminal least frame finalRegion
      have seedProperties := selfcore_original_COMPLETE_canonical_seed_actual_flat_AND_fat actual loopless shape valid m marked marks terminal least frame finalRegion
      exact ⟨pins.1,pins.2,seedProperties.1,seedProperties.2,
        selfcore_original_COMPLETE_canonical_seed_actual_mark_valid actual loopless shape valid m marked marks terminal least frame finalRegion⟩

end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

def selfcoreFixedPhysicalChainOwner : (levels : List SelfcoreLiteralMLevel) → {C : Type} →
    (C → Nat) → SelfcoreFixedPhysicalChainCarrier levels C → Nat
  | [],_C,owner,a => owner a
  | level::remaining,_C,owner,a =>
    selfcoreFixedPhysicalChainOwner remaining (fun b : Sum (Fin (level.size+1)) _ =>
      match b with | .inl _ => 0 | .inr old => owner old+1) a

theorem selfcore_fixed_physical_chain_owner_ENTIRE_relabel
    (levels : List SelfcoreLiteralMLevel) :
    ∀ {C D : Type} (labels : LabelIso C D) (first : C → Nat) (second : D → Nat),
    (∀ a,second (labels.forward a)=first a) →
    ∀ a,selfcoreFixedPhysicalChainOwner levels second ((selfcoreFixedPhysicalChainSeedRelabel levels labels).forward a)=
      selfcoreFixedPhysicalChainOwner levels first a := by
  induction levels with
  | nil => intro C D labels first second same a; exact same a
  | cons level remaining ih =>
    intro C D labels first second same a
    let sums := selfcoreFixedPhysicalChainSeedRelabel [level] labels
    exact ih sums (fun b => match b with | .inl _ => 0 | .inr old => first old+1)
      (fun b => match b with | .inl _ => 0 | .inr old => second old+1)
      (by intro b; cases b with | inl q => rfl | inr old => exact congrArg (fun n => n+1) (same old)) a

theorem selfcore_original_owner_ALL_bounded_regions_equal
    (actual : MarkedStrongState.{0}) {firstDepth secondDepth : Nat}
    (first : TowerPhysicalAncestorFrame actual firstDepth) (second : TowerPhysicalAncestorFrame actual secondDepth)
    (depths : firstDepth=secondDepth) (regions : ∀ i,i≤firstDepth → first.region i=second.region i)
    (a : actual.carrier) :
    (towerPhysicalStratumOwner actual first a).val=(towerPhysicalStratumOwner actual second a).val := by
  let one := towerPhysicalStratumOwner actual first a
  let two := towerPhysicalStratumOwner actual second a
  have firstBound : one.val≤firstDepth := by have bound := one.isLt; omega
  have secondBound : two.val≤secondDepth := by have bound := two.isLt; omega
  have firstIn := (tower_physical_owner_region_iff actual first a one.val firstBound).mpr (Nat.le_refl _)
  have secondIn := (tower_physical_owner_region_iff actual second a two.val secondBound).mpr (Nat.le_refl _)
  have firstMoved : second.region one.val a := Eq.mp (congrFun (regions one.val firstBound) a) firstIn
  have secondMoved : first.region two.val a := Eq.mpr (congrFun (regions two.val (by omega)) a) secondIn
  have le := (tower_physical_owner_region_iff actual second a one.val (by omega)).mp firstMoved
  have ge := (tower_physical_owner_region_iff actual first a two.val (by omega)).mp secondMoved
  omega
theorem selfcore_literal_M_fixed_labels_ALL_original_owners
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) depth)
    (a : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier) :
    (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState (selfcoreLiteralNativeChainAdvance level remaining state choice))
      (selfcoreLiteralMAncestorFramePrepend level remaining state choice frame) a).val=
    match (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward a with
    | .inl _ => 0
    | .inr old => (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState state) frame old).val+1 := by
  have coordinates := selfcore_literal_M_ALL_physical_owner_coordinates level remaining state choice frame a
  have fixed : (selfcorePhysicalBodyOwnerOnSum (⟨1,by omega⟩ : Fin (level.size+3)) depth
      (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState state) frame) a.val).val=
    match (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward a with
    | .inl _ => 0
    | .inr old => (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState state) frame old).val+1 := by
    cases a with
    | mk a outside => cases a <;> rfl
  exact (congrArg Fin.val coordinates).trans fixed

theorem selfcore_literal_WHOLE_fixed_labels_ALL_original_owners
    (levels : List SelfcoreLiteralMLevel) :
    ∀ (state : SelfcoreNativeChainState (levels.length+1)) (code : SelfcoreLiteralNativeChainCode levels state)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) depth)
      (a : (selfcoreLiteralNativeChainProduce levels state code).carrier),
    (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState (selfcoreLiteralNativeChainProduce levels state code))
      (selfcoreLiteralWholeChainBodyAncestorFrame levels state code depth frame) a).val=
    selfcoreFixedPhysicalChainOwner levels
      (fun old => (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState state) frame old).val)
      ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward a) := by
  induction levels with
  | nil => intro state code depth frame a; rfl
  | cons level remaining ih =>
    intro state code depth frame a
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let first := selfcoreLiteralMAncestorFramePrepend level remaining state code.fst frame
    let written := selfcoreLiteralWholeChainBodyAncestorFrame (level::remaining) state code depth frame
    let result := selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (depth+1) first
    let final := selfcoreLiteralNativeChainProduce remaining next code.snd
    have frameEq := selfcore_original_owner_ALL_bounded_regions_equal (selfcoreNativeChainOriginalBodyMarkedState final)
      written result (by simp only [List.length_cons]; omega) (fun _ _ => rfl) a
    have recursive := ih next code.snd (depth+1) first a
    have shifted := selfcore_fixed_physical_chain_owner_ENTIRE_relabel remaining
      (selfcoreActualMFixedPhysicalLabels level remaining state code.fst)
      (fun old => (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState next) first old).val)
      (fun b => match b with
        | .inl _ => 0
        | .inr old => (towerPhysicalStratumOwner (selfcoreNativeChainOriginalBodyMarkedState state) frame old).val+1)
      (fun old => (selfcore_literal_M_fixed_labels_ALL_original_owners level remaining state code.fst frame old).symm)
      ((selfcoreWHOLEChainFixedPhysicalLabels remaining next code.snd).forward a)
    have joined := frameEq.trans (recursive.trans shifted.symm)
    dsimp only [final,written,next] at joined
    simp only [selfcoreLiteralNativeChainProduce,selfcoreWHOLEChainFixedPhysicalLabels,selfcoreFixedPhysicalChainOwner,LabelIso.trans,selfcoreFixedPhysicalChainSeedRelabel] at joined ⊢
    refine joined.trans ?_
    apply congrArg (fun owner : Sum (Fin (level.size+1)) state.carrier → Nat =>
      selfcoreFixedPhysicalChainOwner remaining owner
        ((selfcoreFixedPhysicalChainSeedRelabel remaining (selfcoreActualMFixedPhysicalLabels level remaining state code.fst)).forward
          ((selfcoreWHOLEChainFixedPhysicalLabels remaining next code.snd).forward a)))
    funext b
    cases b <;> rfl

def selfcoreFixedPhysicalOuterOwner (levels : List SelfcoreLiteralMLevel) {C : Type} (size : Nat) :
    SelfcoreFixedPhysicalOuterCarrier levels C size → Nat
  | .inl _ => 0
  | .inr body => selfcoreFixedPhysicalChainOwner levels (fun _ : C => 0) body+1

theorem selfcore_literal_COMPLETE_fixed_outer_labels_ALL_original_owners
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (a : (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix).carrier) :
    (towerPhysicalStratumOwner (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix)
      (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix) a).val=
    selfcoreFixedPhysicalOuterOwner levels size ((selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size).forward a) := by
  have owners := selfcore_literal_COMPLETE_final_A_source_owner_coordinates levels state code size primitive matrix a
  cases a with
  | inl q => exact owners
  | inr body =>
    let old := selfcoreNativeChainOriginalBodyMarkedState state
    let initial := towerAncestorRootFrame old
    have chain := selfcore_literal_WHOLE_fixed_labels_ALL_original_owners levels state code 0 initial body
    have zero : (fun a : state.carrier => (towerPhysicalStratumOwner old initial a).val)=(fun _ => 0) := by
      funext a
      have bound := (towerPhysicalStratumOwner old initial a).isLt
      change (towerPhysicalStratumOwner old initial a).val<1 at bound
      omega
    dsimp only [old] at zero
    have normalized := congrArg (fun owner => selfcoreFixedPhysicalChainOwner levels owner
      ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward body)) zero
    have joined := chain.trans normalized
    exact owners.trans (congrArg (fun n => n+1) joined)

def selfcoreFixedPhysicalChainShellWeight : List SelfcoreLiteralMLevel → (Nat → Nat) → Nat
  | [],_observe => 0
  | level::remaining,observe => (level.size+1)*observe remaining.length+selfcoreFixedPhysicalChainShellWeight remaining observe

theorem selfcore_fixed_physical_chain_owner_ENTIRE_weighted_population
    (levels : List SelfcoreLiteralMLevel) :
    ∀ {C : Type} (vertices : FiniteListing C) (owner : C → Nat) (observe : Nat → Nat),
    ((selfcoreFixedPhysicalChainListing levels vertices).elements.map
      (fun a => observe (selfcoreFixedPhysicalChainOwner levels owner a))).sum=
    (vertices.elements.map (fun a => observe (owner a+levels.length))).sum+
      selfcoreFixedPhysicalChainShellWeight levels observe := by
  induction levels with
  | nil => intro C vertices owner observe; simp only [selfcoreFixedPhysicalChainListing,selfcoreFixedPhysicalChainOwner,
      List.length_nil,Nat.add_zero,selfcoreFixedPhysicalChainShellWeight]; rfl
  | cons level remaining ih =>
    intro C vertices owner observe
    have counted := ih (sumListing (finListing (level.size+1)) vertices)
      (fun a => match a with | .inl _ => 0 | .inr old => owner old+1) observe
    simp only [sumListing,List.map_append,List.map_map,List.sum_append,Function.comp_def,Nat.zero_add] at counted
    have constant : ((finListing (level.size+1)).elements.map
        (fun _ => observe remaining.length)).sum=(level.size+1)*observe remaining.length := by
      rw [sum_map_constant,fin_listing_length]
    have shifted : (vertices.elements.map (fun a => observe (owner a+1+remaining.length)))=
      vertices.elements.map (fun a => observe (owner a+(level::remaining).length)) := by
      apply List.map_congr_left
      intro a _
      apply congrArg observe
      simp only [List.length_cons]
      omega
    simp only [selfcoreFixedPhysicalChainListing,selfcoreFixedPhysicalChainOwner,List.length_cons,selfcoreFixedPhysicalChainShellWeight]
    rw [constant,shifted] at counted
    simp only [List.length_cons] at counted
    simp only [sumListing,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] at counted ⊢
    refine Eq.trans ?_ counted
    apply congrArg (fun f : Sum (Fin (level.size+1)) C → Nat =>
      ((selfcoreFixedPhysicalChainListing remaining (sumListing (finListing (level.size+1)) vertices)).elements.map
        (fun a => observe (selfcoreFixedPhysicalChainOwner remaining f a))).sum)
    funext b
    cases b <;> rfl

theorem selfcore_fixed_physical_outer_owner_ENTIRE_weighted_population
    (levels : List SelfcoreLiteralMLevel) {C : Type} (vertices : FiniteListing C)
    (size : Nat) (observe : Nat → Nat) :
    ((selfcoreFixedPhysicalOuterListing levels vertices size).elements.map
      (fun a => observe (selfcoreFixedPhysicalOuterOwner levels size a))).sum =
    (size+1)*observe 0 + vertices.elements.length*observe (levels.length+1) +
      selfcoreFixedPhysicalChainShellWeight levels (fun i => observe (i+1)) := by
  have one := selection_size_at_point (finListing (size+2)) (⟨1,by omega⟩ : Fin (size+2)) (fun _ => True)
  have singleton : selectionSize (finListing (size+2)).elements
      (fun q => q=(⟨1,by omega⟩ : Fin (size+2)))=1 := by
    simpa only [and_true,decide_true,bitValue] using one
  have split := selection_size_complement (finListing (size+2)).elements
    (fun q => q=(⟨1,by omega⟩ : Fin (size+2)))
  rw [singleton,fin_listing_length] at split
  have ordinary : (subtypeListing (finListing (size+2))
      (fun q => q≠(⟨1,by omega⟩ : Fin (size+2)))).elements.length=size+1 := by
    rw [selection_size_listing]
    have split' : selectionSize (finListing (size+2)).elements
        (fun q => q≠(⟨1,by omega⟩ : Fin (size+2))) + 1 = size+2 := split
    omega
  have chain := selfcore_fixed_physical_chain_owner_ENTIRE_weighted_population levels vertices
    (fun _ => 0) (fun i => observe (i+1))
  simp only [Nat.zero_add,sum_map_constant] at chain
  unfold SelfcoreFixedPhysicalOuterCarrier at *
  unfold selfcoreFixedPhysicalOuterListing
  unfold sumListing
  dsimp only
  rw [List.map_append,List.map_map,List.map_map,List.sum_append]
  simp only [Function.comp_def,selfcoreFixedPhysicalOuterOwner]
  rw [sum_map_constant,ordinary,chain]
  omega

theorem selfcore_fixed_physical_outer_owner_ALL_fiber_populations
    (levels : List SelfcoreLiteralMLevel) {C : Type} (vertices : FiniteListing C)
    (size k : Nat) :
    selectionSize (selfcoreFixedPhysicalOuterListing levels vertices size).elements
      (fun a => selfcoreFixedPhysicalOuterOwner levels size a=k) =
    (size+1)*(if 0=k then 1 else 0) +
      vertices.elements.length*(if levels.length+1=k then 1 else 0) +
      selfcoreFixedPhysicalChainShellWeight levels (fun i => if i+1=k then 1 else 0) := by
  rw [bipartite_selection_degree_sum]
  have counted := selfcore_fixed_physical_outer_owner_ENTIRE_weighted_population levels vertices size
    (fun i => if i=k then 1 else 0)
  refine Eq.trans ?_ counted
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases hit : selfcoreFixedPhysicalOuterOwner levels size a=k <;> simp only [hit,ite_true,ite_false]

theorem selfcore_literal_COMPLETE_original_owners_ENTIRE_weighted_population
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (observe : Nat → Nat) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    (actual.vertices.elements.map (fun a => observe (towerPhysicalStratumOwner actual frame a).val)).sum =
    (size+1)*observe 0 + state.vertices.elements.length*observe (levels.length+1) +
      selfcoreFixedPhysicalChainShellWeight levels (fun i => observe (i+1)) := by
  intro actual frame
  have transported := weighted_sum_relabel actual.vertices
    (selfcoreFixedPhysicalOuterListing levels state.vertices size)
    (selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size)
    (fun a => observe (towerPhysicalStratumOwner actual frame a).val)
    (fun a => observe (selfcoreFixedPhysicalOuterOwner levels size a))
    (fun a => congrArg observe
      (selfcore_literal_COMPLETE_fixed_outer_labels_ALL_original_owners levels state code size primitive matrix a))
  exact transported.trans (selfcore_fixed_physical_outer_owner_ENTIRE_weighted_population levels state.vertices size observe)

theorem selfcore_literal_COMPLETE_original_owners_ALL_fiber_populations
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (k : Nat) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let frame := selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix
    selectionSize actual.vertices.elements (fun a => (towerPhysicalStratumOwner actual frame a).val=k) =
    (size+1)*(if 0=k then 1 else 0) + state.vertices.elements.length*(if levels.length+1=k then 1 else 0) +
      selfcoreFixedPhysicalChainShellWeight levels (fun i => if i+1=k then 1 else 0) := by
  intro actual frame
  rw [bipartite_selection_degree_sum]
  have counted := selfcore_literal_COMPLETE_original_owners_ENTIRE_weighted_population levels state code size primitive matrix
    (fun i => if i=k then 1 else 0)
  refine Eq.trans ?_ counted
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  dsimp only [actual,frame]
  by_cases hit : (towerPhysicalStratumOwner (selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix) (selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix) a).val=k <;> simp only [hit,ite_true,ite_false]

end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_original_least_fat_node_ENTIRE_graph_iso_transport
    (first second : MarkedStrongState.{0}) (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header=second.header) (m : first.carrier)
    (T : first.carrier → Prop) (e : first.carrier)
    (least : OriginalLeastFatMarkNode first m T e) :
    OriginalLeastFatMarkNode second (iso.forward m) (fun a => T (iso.backward a)) (iso.forward e) := by
  refine ⟨marked_core_hierarchy_descent_relabel first second iso roots T e least.1,?_,?_,?_⟩
  · simpa only [iso.left_inverse] using least.2.1
  · obtain ⟨a,member,different⟩ := least.2.2.1
    exact ⟨iso.forward a,by simpa only [iso.left_inverse] using member,
      fun same => different (iso_injective iso same)⟩
  · intro U f path marked fat a member
    have backwardRoots : iso.backward second.header=first.header := by
      rw [← roots,iso.left_inverse]
    have original := marked_core_hierarchy_descent_relabel second first iso.symm backwardRoots U f path
    have markedOld : U (iso.forward m) := marked
    obtain ⟨b,inside,different⟩ := fat
    have fatOld : ∃ v,U (iso.forward v) ∧ v≠m := by
      refine ⟨iso.backward b,?_,?_⟩
      · simpa only [iso.right_inverse] using inside
      · intro same
        exact different ((iso.right_inverse b).symm.trans (congrArg iso.forward same))
    have contained := least.2.2.2 (fun v => U (iso.forward v)) (iso.backward f) original markedOld fatOld (iso.backward a) member
    simpa only [iso.right_inverse] using contained

noncomputable def selfcoreOriginalAncestorFrameGraphIsoTransport
    (first second : MarkedStrongState.{0}) (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header=second.header) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame first depth) : TowerPhysicalAncestorFrame second depth := by
  let region := fun i a => frame.region i (iso.backward a)
  let header := fun i => iso.forward (frame.header i)
  let representative := fun i => iso.forward (frame.representative i)
  have hierarchy := (hierarchy_characterization second.vertices.elements second.vertices.complete
    (second.strong second.header)).mp second.headerValid
  have childEq : ∀ i,i<depth → region (i+1)=
      ChildRegion second.relation (region i) (header i) (representative i) := by
    intro i bound
    have oldHierarchy := (hierarchy_characterization first.vertices.elements first.vertices.complete
      (first.strong first.header)).mp first.headerValid
    have oldParent := descent_hierarchy oldHierarchy (tower_ancestor_frame_node first frame i (by omega))
    have path := marked_core_hierarchy_descent_relabel first second iso roots _ _
      (tower_ancestor_frame_node first frame i (by omega))
    have newParent := descent_hierarchy hierarchy path
    have oldGlobal := child_region_global_scc (entry_from_child oldParent) (frame.proper i bound).1
    have member : region i (representative i) := by
      dsimp only [region,representative]
      simpa only [iso.left_inverse] using (frame.proper i bound).1
    have newGlobal := child_region_global_scc (entry_from_child newParent) member
    dsimp only [region,header,representative] at *
    rw [frame.nextRegion i bound,oldGlobal,newGlobal]
    funext a
    exact propext (graph_iso_deleted_scc_backward iso (frame.header i) (frame.representative i) a).symm
  refine ⟨region,header,representative,?_,?_,?_,childEq,?_,?_⟩
  · dsimp only [region]; rw [frame.initial]
  · dsimp only [header]; rw [frame.initialHeader]; exact roots
  · intro i bound
    refine ⟨?_,fun same => (frame.proper i bound).2 (iso_injective iso same)⟩
    dsimp only [region,representative]
    simpa only [iso.left_inverse] using (frame.proper i bound).1
  · intro i bound
    rw [← childEq i bound]
    dsimp only [region,header]
    simpa only [iso.left_inverse,frame.nextRegion i bound] using frame.nextEntry i bound
  · intro i bound
    rw [← childEq i bound]
    exact descent_hierarchy hierarchy (marked_core_hierarchy_descent_relabel first second iso roots _ _
      (tower_ancestor_frame_node first frame (i+1) (by omega)))

theorem selfcore_original_least_frames_ENTIRE_graph_iso_prefix_transport
    (first second : MarkedStrongState.{0}) (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header=second.header) (m : first.carrier)
    {firstDepth secondDepth : Nat} (firstFrame : TowerPhysicalAncestorFrame first firstDepth)
    (secondFrame : TowerPhysicalAncestorFrame second secondDepth)
    (firstLeast : OriginalLeastFatMarkNode first m (firstFrame.region firstDepth) (firstFrame.header firstDepth))
    (secondLeast : OriginalLeastFatMarkNode second (iso.forward m)
      (secondFrame.region secondDepth) (secondFrame.header secondDepth)) :
    firstDepth=secondDepth ∧ ∀ i,i≤firstDepth → i≤secondDepth →
      (∀ a,firstFrame.region i a ↔ secondFrame.region i (iso.forward a)) ∧
        iso.forward (firstFrame.header i)=secondFrame.header i := by
  let transported := selfcoreOriginalAncestorFrameGraphIsoTransport first second iso roots firstFrame
  have least := selfcore_original_least_fat_node_ENTIRE_graph_iso_transport first second iso roots m
    (firstFrame.region firstDepth) (firstFrame.header firstDepth) firstLeast
  have hierarchy := (hierarchy_characterization second.vertices.elements second.vertices.complete
    (second.strong second.header)).mp second.headerValid
  have flow : FlowOn second.relation (fun _ => True) second.header := by
    intro a _; simpa only [inside_true_eq] using second.strong second.header a
  have terminalEq := (hierarchy_least_fat_mark_node_unique hierarchy flow (iso.forward m)
    least.1 secondLeast.1 least.2.1 secondLeast.2.1 least.2.2.1 secondLeast.2.2.1 least.2.2.2 secondLeast.2.2.2).1
  have endpoints : transported.region firstDepth=secondFrame.region secondDepth := terminalEq
  refine ⟨tower_ancestor_same_terminal_depth second transported secondFrame endpoints,?_⟩
  intro i beforeFirst beforeSecond
  have prefixEq := tower_ancestor_same_terminal_prefix second transported secondFrame endpoints i beforeFirst beforeSecond
  refine ⟨?_,prefixEq.2⟩
  intro a
  have moved := Iff.of_eq (congrFun prefixEq.1 (iso.forward a))
  change firstFrame.region i (iso.backward (iso.forward a)) ↔ _ at moved
  simpa only [iso.left_inverse] using moved


theorem selfcore_original_owner_ALL_graph_iso_regions_transport
    (first second : MarkedStrongState.{0}) (iso : GraphIso first.relation second.relation)
    {firstDepth secondDepth : Nat} (firstFrame : TowerPhysicalAncestorFrame first firstDepth)
    (secondFrame : TowerPhysicalAncestorFrame second secondDepth) (depths : firstDepth=secondDepth)
    (regions : ∀ i,i≤firstDepth → i≤secondDepth → ∀ a,
      firstFrame.region i a ↔ secondFrame.region i (iso.forward a)) (a : first.carrier) :
    (towerPhysicalStratumOwner first firstFrame a).val=
      (towerPhysicalStratumOwner second secondFrame (iso.forward a)).val := by
  let one := towerPhysicalStratumOwner first firstFrame a
  let two := towerPhysicalStratumOwner second secondFrame (iso.forward a)
  have firstBound : one.val≤firstDepth := by have bound := one.isLt; omega
  have secondBound : two.val≤secondDepth := by have bound := two.isLt; omega
  have firstIn := (tower_physical_owner_region_iff first firstFrame a one.val firstBound).mpr (Nat.le_refl _)
  have secondIn := (tower_physical_owner_region_iff second secondFrame (iso.forward a) two.val secondBound).mpr (Nat.le_refl _)
  have firstMoved := (regions one.val firstBound (by omega) a).mp firstIn
  have secondMoved := (regions two.val (by omega) secondBound a).mpr secondIn
  have le := (tower_physical_owner_region_iff second secondFrame (iso.forward a) one.val (by omega)).mp firstMoved
  have ge := (tower_physical_owner_region_iff first firstFrame a two.val (by omega)).mp secondMoved
  omega

section
variable (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
  (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
  (m : actual.carrier) (marked : actual.marks m)
  (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
  (terminal : OriginalTowerReturnNode actual)
  (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_COMPLETE_canonical_reconstruction_ALL_ancestor_regions_AND_entries :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
    let target := selfcoreLiteralWholeFinalAAncestorFrame roster seed recovered.snd.fst size recovered.fst recovered.snd.snd
    let iso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
    depth=roster.length+1 ∧ ∀ i,i≤depth → i≤roster.length+1 →
      (∀ a,frame.region i a ↔ target.region i (iso.forward a)) ∧
      iso.forward (frame.header i)=target.header i := by
  intro roster seed size recovered target iso
  let written := selfcoreLiteralWholeActualMarkedOuterState roster seed recovered.snd.fst size recovered.fst recovered.snd.snd
  have pins := selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion
  have roots : iso.forward actual.header=written.header := pins.1
  have headerEq : frame.header depth=terminal.entry.val := by
    have hierarchy := (hierarchy_characterization actual.vertices.elements actual.vertices.complete
      (actual.strong actual.header)).mp actual.headerValid
    have flow : FlowOn actual.relation (fun _ => True) actual.header := by
      intro a _; simpa only [inside_true_eq] using actual.strong actual.header a
    have path := tower_ancestor_frame_node actual frame depth (by omega)
    rw [finalRegion] at path
    exact hierarchy_descent_header_unique hierarchy flow path terminal.descent
  have initialLeast : OriginalLeastFatMarkNode actual m (frame.region depth) (frame.header depth) := by
    rw [finalRegion,headerEq]; exact least
  have properties := selfcore_original_COMPLETE_canonical_seed_actual_flat_AND_fat actual loopless shape valid m marked marks terminal least frame finalRegion
  have terminalLeast := selfcore_whole_canonical_terminal_seed_ENTIRE_least_node roster seed recovered.snd.fst size recovered.fst recovered.snd.snd properties.1 properties.2
  have targetLeast : OriginalLeastFatMarkNode written (iso.forward m)
      (target.region (roster.length+1)) (target.header (roster.length+1)) := by
    rw [pins.2]
    exact terminalLeast
  exact selfcore_original_least_frames_ENTIRE_graph_iso_prefix_transport actual written iso roots m frame target initialLeast targetLeast

theorem selfcore_original_COMPLETE_actual_ancestor_ENTIRE_weighted_population (observe : Nat → Nat) :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    (actual.vertices.elements.map (fun a => observe (towerPhysicalStratumOwner actual frame a).val)).sum =
    (size+1)*observe 0 + seed.vertices.elements.length*observe (roster.length+1) +
      selfcoreFixedPhysicalChainShellWeight roster (fun i => observe (i+1)) := by
  intro roster seed size
  let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
  let written := selfcoreLiteralWholeActualMarkedOuterState roster seed recovered.snd.fst size recovered.fst recovered.snd.snd
  let target := selfcoreLiteralWholeFinalAAncestorFrame roster seed recovered.snd.fst size recovered.fst recovered.snd.snd
  let iso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
  have prefixEq := selfcore_original_COMPLETE_canonical_reconstruction_ALL_ancestor_regions_AND_entries actual loopless shape valid m marked marks terminal least frame finalRegion
  have owners : ∀ a,(towerPhysicalStratumOwner actual frame a).val=
      (towerPhysicalStratumOwner written target (iso.forward a)).val :=
    selfcore_original_owner_ALL_graph_iso_regions_transport actual written iso frame target prefixEq.1
      (fun i beforeOld beforeNew => (prefixEq.2 i beforeOld beforeNew).1)
  have transported := weighted_sum_relabel actual.vertices written.vertices
    (⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩ : LabelIso actual.carrier written.carrier)
    (fun a => observe (towerPhysicalStratumOwner actual frame a).val)
    (fun a => observe (towerPhysicalStratumOwner written target a).val)
    (fun a => congrArg observe (owners a))
  exact transported.trans (selfcore_literal_COMPLETE_original_owners_ENTIRE_weighted_population roster seed recovered.snd.fst size recovered.fst recovered.snd.snd observe)

theorem selfcore_original_COMPLETE_actual_ancestor_ALL_fiber_populations (k : Nat) :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    selectionSize actual.vertices.elements (fun a => (towerPhysicalStratumOwner actual frame a).val=k) =
    (size+1)*(if 0=k then 1 else 0) + seed.vertices.elements.length*(if roster.length+1=k then 1 else 0) +
      selfcoreFixedPhysicalChainShellWeight roster (fun i => if i+1=k then 1 else 0) := by
  intro roster seed size
  rw [bipartite_selection_degree_sum]
  have counted := selfcore_original_COMPLETE_actual_ancestor_ENTIRE_weighted_population actual loopless shape valid m marked marks terminal least frame finalRegion
    (fun i => if i=k then 1 else 0)
  refine Eq.trans ?_ counted
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases hit : (towerPhysicalStratumOwner actual frame a).val=k <;> simp only [hit,ite_true,ite_false]

end

end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_chain_label_frame_ALL_ordinary_fiber_populations {V : Type}
    (vertices : FiniteListing V) {h m : V} (different : m≠h) {depth : Nat} {flag : Bool}
    (frame : SelfcoreChainLabelFrame h m depth flag) (k : Fin (depth+2)) :
    (selfcoreChainFramePopulation vertices frame k).val + (if k=0 then 1 else 0) +
      (if k=⟨depth+1,by omega⟩ then 1 else 0) =
    selectionSize vertices.elements (fun a => frame.owner a=k) := by
  have rootSplit := selection_size_test_partition vertices.elements (fun a => frame.owner a=k) (fun a => a=h)
  have markSplit := selection_size_test_partition vertices.elements
    (fun a => a≠h ∧ frame.owner a=k) (fun a => a=m)
  have rootCount := selection_size_at_point vertices h (fun a => frame.owner a=k)
  have markCount := selection_size_at_point vertices m (fun a => a≠h ∧ frame.owner a=k)
  have clean := contained_selection_size vertices
    (S := fun a => a≠h ∧ a≠m) (P := fun a => (a≠h ∧ a≠m) ∧ frame.owner a=k)
    (fun _ chosen => chosen.1)
  have ordinary : (selfcoreChainFramePopulation vertices frame k).val=
      selectionSize vertices.elements (fun a => (a≠h ∧ a≠m) ∧ frame.owner a=k) := by
    change (subtypeListing (selfcoreChainOrdinaryListing vertices h m) (fun a => frame.owner a.val=k)).elements.length=_
    rw [selection_size_listing]
    have selected : (fun a : SelfcoreChainOrdinary h m => frame.owner a.val=k)=
        subsetRestriction (fun a => a≠h ∧ a≠m) (fun a => (a≠h ∧ a≠m) ∧ frame.owner a=k) := by
      funext a; exact propext ⟨fun owner => ⟨a.property,owner⟩,fun chosen => chosen.2⟩
    rw [selected]
    exact clean
  have predicate : (fun a => a≠m ∧ a≠h ∧ frame.owner a=k)=
      (fun a => (a≠h ∧ a≠m) ∧ frame.owner a=k) := by
    funext a; exact propext ⟨fun ⟨nm,nh,owner⟩ => ⟨⟨nh,nm⟩,owner⟩,
      fun ⟨⟨nh,nm⟩,owner⟩ => ⟨nm,nh,owner⟩⟩
  rw [predicate,← ordinary] at markSplit
  simp only [frame.root,frame.mark,bit_value_decide] at rootCount markCount
  have rootIndicator : (if (0 : Fin (depth+2))=k then 1 else 0)=(if k=0 then 1 else 0) := by
    by_cases same : k=0 <;> simp [same,Ne.symm]
  have markIndicator : (if (⟨depth+1,by omega⟩ : Fin (depth+2))=k then 1 else 0)=
      (if k=⟨depth+1,by omega⟩ then 1 else 0) := by
    by_cases same : k=(⟨depth+1,by omega⟩ : Fin (depth+2)) <;> simp [same,Ne.symm]
  rw [rootIndicator] at rootCount
  have markTest : (if m≠h ∧ (⟨depth+1,by omega⟩ : Fin (depth+2))=k then 1 else 0)=
      (if (⟨depth+1,by omega⟩ : Fin (depth+2))=k then 1 else 0) := by
    by_cases hit : (⟨depth+1,by omega⟩ : Fin (depth+2))=k
    · rw [ite_eq_left ⟨different,hit⟩,ite_eq_left hit]
    · rw [ite_eq_right (fun selected => hit selected.2),ite_eq_right hit]
  rw [markTest,markIndicator] at markCount
  rw [rootCount] at rootSplit
  rw [markCount] at markSplit
  have joined := rootSplit.trans (congrArg (fun n => n+(if k=0 then 1 else 0)) markSplit)
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined.symm

section
variable (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
  (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
  (m : actual.carrier) (marked : actual.marks m) (different : m≠actual.header)
  (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
  (terminal : OriginalTowerReturnNode actual)
  (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame actual (depth+1))
  (finalRegion : frame.region (depth+1)=terminal.region)

include different in
theorem selfcore_original_COMPLETE_actual_ALL_ordinary_profile_populations :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let chain := selfcoreActualChainLabelFrame actual frame m (finalRegion.symm ▸ least.2.1) (finalRegion.symm ▸ least.2.2.1)
    let profile := selfcoreChainFramePopulation actual.vertices chain
    ∀ k : Fin (depth+2),(profile k).val =
      ((size+1)*(if 0=k.val then 1 else 0) + seed.vertices.elements.length*(if roster.length+1=k.val then 1 else 0) +
        selfcoreFixedPhysicalChainShellWeight roster (fun i => if i+1=k.val then 1 else 0)) -
      (if k.val=0 then 1 else 0) - (if k.val=depth+1 then 1 else 0) := by
  intro roster seed size chain profile k
  have ordinary := selfcore_chain_label_frame_ALL_ordinary_fiber_populations actual.vertices different chain k
  have counted := selfcore_original_COMPLETE_actual_ancestor_ALL_fiber_populations actual loopless shape valid m marked marks terminal least frame finalRegion k.val
  have tests : (fun a => chain.owner a=k)=(fun a => (towerPhysicalStratumOwner actual frame a).val=k.val) := by
    funext a; exact propext Fin.ext_iff
  rw [tests] at ordinary
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_mk] at ordinary
  rw [counted] at ordinary
  change (profile k).val + (if k.val=0 then 1 else 0) + (if k.val=depth+1 then 1 else 0)=
    ((size+1)*(if 0=k.val then 1 else 0) + seed.vertices.elements.length*(if roster.length+1=k.val then 1 else 0) +
      selfcoreFixedPhysicalChainShellWeight roster (fun i => if i+1=k.val then 1 else 0)) at ordinary
  omega


theorem selfcore_original_COMPLETE_actual_terminal_entry_flag_FROM_seed :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    decide (frame.header (depth+1)=m)=decide (seed.point=seed.mark) := by
  intro roster seed
  let size := (subtypeListing (markedLevelVertices actual)
    (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
  let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
  let target := selfcoreLiteralWholeFinalAAncestorFrame roster seed recovered.snd.fst size recovered.fst recovered.snd.snd
  let iso := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
  have prefixEq := selfcore_original_COMPLETE_canonical_reconstruction_ALL_ancestor_regions_AND_entries actual loopless shape valid m marked marks terminal least frame finalRegion
  have entry := (prefixEq.2 (depth+1) (by omega) (by omega)).2
  have native := (selfcore_literal_WHOLE_final_A_frame_exact_source_length_terminal_and_entry roster seed recovered.snd.fst size recovered.fst recovered.snd.snd).2
  have nativeHere : target.header (depth+1)=Sum.inr (selfcoreWholeChainOriginalEmbedding roster seed recovered.snd.fst seed.point) :=
    (congrArg target.header prefixEq.1).trans native
  have header := entry.trans nativeHere
  have mark := (selfcore_original_outer_A_COMPLETE_pinned_original_header_mark_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion).2
  have markBody := (selfcore_WHOLE_chain_original_mark_forward_and_inverse roster seed recovered.snd.fst).1
  have marked : iso.forward m=Sum.inr (selfcoreWholeChainOriginalEmbedding roster seed recovered.snd.fst seed.mark) :=
    mark.trans (congrArg Sum.inr markBody.symm)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro same
    have values := Sum.inr.inj (header.symm.trans ((congrArg iso.forward same).trans marked))
    have decoded := congrArg (selfcoreWholeChainOriginalDecode roster seed recovered.snd.fst) values
    rw [selfcore_WHOLE_chain_original_decode_embedding,selfcore_WHOLE_chain_original_decode_embedding] at decoded
    exact Option.some.inj decoded
  · intro same
    apply iso_injective iso
    exact header.trans ((congrArg (fun a => Sum.inr (selfcoreWholeChainOriginalEmbedding roster seed recovered.snd.fst a)) same).trans marked.symm)


include different in
theorem selfcore_original_COMPLETE_actual_profile_ENTIRE_multinomial_entry_count :
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let flag := decide (frame.header (depth+1)=m)
    let chain := selfcoreActualChainLabelFrame actual frame m (finalRegion.symm ▸ least.2.1) (finalRegion.symm ▸ least.2.2.1)
    let profile := selfcoreChainFramePopulation actual.vertices chain
    (finiteCardinality ⟨selfcoreChainFixedProfileListing actual.vertices different depth flag profile⟩ : Int)=
      (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing actual.vertices actual.header m).elements.length
        (finListing (depth+2)).elements (fun i => (profile i).val) : Int)*
      (((finListing (depth+1)).elements.map (fun i =>
        if i.val=depth ∧ decide (seed.point=seed.mark)=true then 1 else (profile i.succ).val)).prod : Nat) := by
  intro seed flag chain profile
  have positive : 0<(profile ⟨depth+1,by omega⟩).val := by
    obtain ⟨v,owner,notMark⟩ := chain.terminalFat
    have notHeader : v≠actual.header := by
      intro same
      have root := chain.root
      rw [same,root] at owner
      have values := congrArg Fin.val owner
      change 0=depth+1 at values
      omega
    change 0<(tagFiberListing (selfcoreChainOrdinaryListing actual.vertices actual.header m)
      (fun a => chain.owner a.val) ⟨depth+1,by omega⟩).elements.length
    change 0<(subtypeListing (selfcoreChainOrdinaryListing actual.vertices actual.header m)
      (fun a => chain.owner a.val=(⟨depth+1,by omega⟩ : Fin (depth+2)))).elements.length
    rw [selection_size_listing]
    exact (selection_size_positive_iff_exists _ _).mpr ⟨⟨v,notHeader,notMark⟩,owner⟩
  have count := selfcore_chain_fixed_profile_exact_label_count actual.vertices different depth flag profile
  unfold selfcoreChainProfileWeight at count
  rw [ite_eq_left positive] at count
  have flagEq : flag=decide (seed.point=seed.mark) :=
    selfcore_original_COMPLETE_actual_terminal_entry_flag_FROM_seed actual loopless shape valid m marked marks terminal least frame finalRegion
  have entries := congrArg (fun b : Bool => ((finListing (depth+1)).elements.map
    (fun i => if i.val=depth ∧ b=true then 1 else (profile i.succ).val)).prod) flagEq
  exact count.trans (congrArg (fun n : Nat =>
    (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing actual.vertices actual.header m).elements.length
      (finListing (depth+2)).elements (fun i => (profile i).val) : Int)*(n : Int)) entries)

end
end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

def selfcoreFixedPhysicalChainEntries : (levels : List SelfcoreLiteralMLevel) → {C : Type} →
    (Nat → C) → Nat → SelfcoreFixedPhysicalChainCarrier levels C
  | [],_C,entries,i => entries i
  | level::remaining,_C,entries,i => selfcoreFixedPhysicalChainEntries remaining
      (fun j => if j=0 then Sum.inl (⟨0,by omega⟩ : Fin (level.size+1)) else Sum.inr (entries (j-1))) i

theorem selfcore_fixed_physical_chain_entries_ENTIRE_relabel (levels : List SelfcoreLiteralMLevel) :
    ∀ {C D : Type} (labels : LabelIso C D) (entries : Nat → C) (i : Nat),
    (selfcoreFixedPhysicalChainSeedRelabel levels labels).forward (selfcoreFixedPhysicalChainEntries levels entries i)=
      selfcoreFixedPhysicalChainEntries levels (fun j => labels.forward (entries j)) i := by
  induction levels with
  | nil => intro C D labels entries i; rfl
  | cons level remaining ih =>
    intro C D labels entries i
    let sums := selfcoreFixedPhysicalChainSeedRelabel [level] labels
    have next := ih sums
      (fun j => if j=0 then Sum.inl (⟨0,by omega⟩ : Fin (level.size+1)) else Sum.inr (entries (j-1))) i
    refine next.trans ?_
    apply congrArg (fun e => selfcoreFixedPhysicalChainEntries remaining e i)
    funext j
    by_cases zero : j=0 <;> simp only [zero,ite_true,ite_false] <;> rfl

theorem selfcore_literal_M_fixed_labels_ALL_original_entries
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) {depth : Nat}
    (frame : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) depth) (i : Nat) :
    (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward
      ((selfcoreLiteralMAncestorFramePrepend level remaining state choice frame).header i)=
    (if i=0 then Sum.inl (⟨0,by omega⟩ : Fin (level.size+1)) else Sum.inr (frame.header (i-1))) := by
  cases i with
  | zero =>
    rw [(selfcoreLiteralMAncestorFramePrepend level remaining state choice frame).initialHeader]
    simp only [ite_true]
    change (selfcoreActualMFixedPhysicalLabels level remaining state choice).forward
      (selfcoreLiteralNativeChainAdvance level remaining state choice).point=_
    simp [selfcoreActualMFixedPhysicalLabels,selfcoreLiteralNativeChainAdvance,
      selfcoreNativeExpandedReturnBodyRoot,selfcoreNativeOneChildEntry,LabelIso.trans]
    rfl

  | succ j =>
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
    rfl

theorem selfcore_literal_WHOLE_fixed_labels_ALL_original_entries
    (levels : List SelfcoreLiteralMLevel) :
    ∀ (state : SelfcoreNativeChainState (levels.length+1)) (code : SelfcoreLiteralNativeChainCode levels state)
      (depth : Nat) (frame : TowerPhysicalAncestorFrame (selfcoreNativeChainOriginalBodyMarkedState state) depth) (i : Nat),
    (selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward
      ((selfcoreLiteralWholeChainBodyAncestorFrame levels state code depth frame).header i)=
    selfcoreFixedPhysicalChainEntries levels frame.header i := by
  induction levels with
  | nil => intro state code depth frame i; rfl
  | cons level remaining ih =>
    intro state code depth frame i
    let next := selfcoreLiteralNativeChainAdvance level remaining state code.fst
    let first := selfcoreLiteralMAncestorFramePrepend level remaining state code.fst frame
    let result := selfcoreLiteralWholeChainBodyAncestorFrame remaining next code.snd (depth+1) first
    let labels := selfcoreActualMFixedPhysicalLabels level remaining state code.fst
    have recursive := ih next code.snd (depth+1) first i
    have shifted := selfcore_fixed_physical_chain_entries_ENTIRE_relabel remaining labels first.header i
    have joined := (congrArg (selfcoreFixedPhysicalChainSeedRelabel remaining labels).forward recursive).trans shifted
    change (selfcoreFixedPhysicalChainSeedRelabel remaining labels).forward
      ((selfcoreWHOLEChainFixedPhysicalLabels remaining next code.snd).forward (result.header i))=_
    refine joined.trans ?_
    change selfcoreFixedPhysicalChainEntries remaining (fun j => labels.forward (first.header j)) i =
      selfcoreFixedPhysicalChainEntries remaining
        (fun j => if j=0 then Sum.inl (⟨0,by omega⟩ : Fin (level.size+1)) else Sum.inr (frame.header (j-1))) i
    apply congrArg (fun entries => selfcoreFixedPhysicalChainEntries remaining entries i)
    funext j
    exact selfcore_literal_M_fixed_labels_ALL_original_entries level remaining state code.fst frame j


noncomputable def selfcoreFixedPhysicalOuterEntries (levels : List SelfcoreLiteralMLevel) {C : Type}
    (point : C) (size : Nat) : Nat → SelfcoreFixedPhysicalOuterCarrier levels C size
  | 0 => selfcoreFixedPhysicalOuterRoot levels C size
  | j+1 => Sum.inr (selfcoreFixedPhysicalChainEntries levels (fun _ => point) j)

theorem selfcore_literal_COMPLETE_fixed_outer_labels_ALL_original_entries
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
    (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
    (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
      {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
        (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))
    (i : Nat) :
    (selfcoreWHOLEChainFixedOuterPhysicalLabels levels state code size).forward
      ((selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).header i)=
      selfcoreFixedPhysicalOuterEntries levels state.point size i := by
  cases i with
  | zero =>
    rw [(selfcoreLiteralWholeFinalAAncestorFrame levels state code size primitive matrix).initialHeader]
    exact (selfcore_WHOLE_fixed_outer_physical_header_and_mark_exact levels state code size).1
  | succ j =>
    have entry := selfcore_literal_WHOLE_fixed_labels_ALL_original_entries levels state code 0
      (towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state)) j
    change Sum.inr ((selfcoreWHOLEChainFixedPhysicalLabels levels state code).forward
      ((selfcoreLiteralWholeChainBodyAncestorFrame levels state code 0
        (towerAncestorRootFrame (selfcoreNativeChainOriginalBodyMarkedState state))).header j))=
      Sum.inr (selfcoreFixedPhysicalChainEntries levels (fun _ => state.point) j)
    exact congrArg Sum.inr entry


section
variable (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
  (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
  (m : actual.carrier) (marked : actual.marks m)
  (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
  (terminal : OriginalTowerReturnNode actual)
  (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_COMPLETE_SOURCE_fixed_allocation_ALL_owners_AND_entries :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)).elements.length
    let iso := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
    depth=roster.length+1 ∧
      (∀ a,(towerPhysicalStratumOwner actual frame a).val=selfcoreFixedPhysicalOuterOwner roster size (iso.forward a)) ∧
      (∀ i,i≤depth → iso.forward (frame.header i)=selfcoreFixedPhysicalOuterEntries roster seed.point size i) := by
  intro roster seed size iso
  let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
  let written := selfcoreLiteralWholeActualMarkedOuterState roster seed recovered.snd.fst size recovered.fst recovered.snd.snd
  let target := selfcoreLiteralWholeFinalAAncestorFrame roster seed recovered.snd.fst size recovered.fst recovered.snd.snd
  let native := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
  let labels := selfcoreWHOLEChainFixedOuterPhysicalLabels roster seed recovered.snd.fst size
  have prefixEq := selfcore_original_COMPLETE_canonical_reconstruction_ALL_ancestor_regions_AND_entries actual loopless shape valid m marked marks terminal least frame finalRegion
  refine ⟨prefixEq.1,?_,?_⟩
  · intro a
    have original := selfcore_original_owner_ALL_graph_iso_regions_transport actual written native frame target prefixEq.1
      (fun i beforeOld beforeNew => (prefixEq.2 i beforeOld beforeNew).1) a
    have fixed := selfcore_literal_COMPLETE_fixed_outer_labels_ALL_original_owners roster seed recovered.snd.fst size recovered.fst recovered.snd.snd (native.forward a)
    change (towerPhysicalStratumOwner actual frame a).val=selfcoreFixedPhysicalOuterOwner roster size (labels.forward (native.forward a))
    exact original.trans fixed
  · intro i bound
    have original := congrArg labels.forward (prefixEq.2 i bound (by omega)).2
    have fixed := selfcore_literal_COMPLETE_fixed_outer_labels_ALL_original_entries roster seed recovered.snd.fst size recovered.fst recovered.snd.snd i
    change labels.forward (native.forward (frame.header i))=selfcoreFixedPhysicalOuterEntries roster seed.point size i
    exact original.trans fixed
end
end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_A_source_pinned_Fin_ALL_ordinary_coordinates {Q : Type}
    (vertices : FiniteListing Q) (h child : Q) (different : child≠h)
    (q : {q : Q // q≠h ∧ q≠child}) :
    (selfcoreASourcePinnedFinLabels vertices h child different).forward q.val=
      ⟨((listingLabelIso (subtypeListing vertices (fun q => q≠h ∧ q≠child))).forward q).val+2,
        by have bound := ((listingLabelIso (subtypeListing vertices (fun q => q≠h ∧ q≠child))).forward q).isLt; omega⟩ := by
  simp only [selfcoreASourcePinnedFinLabels,dite_eq_right q.property.1,dite_eq_right q.property.2]


theorem selfcore_listing_label_iso_ENTIRE_forward_Fin_order {V : Type} (vertices : FiniteListing V) :
    vertices.elements.map (listingLabelIso vertices).forward=(finListing vertices.elements.length).elements := by
  apply List.ext_getElem (by rw [List.length_map,fin_listing_length])
  intro i firstBound secondBound
  apply Fin.ext
  simp only [List.getElem_map,finListing,List.getElem_finRange,listingLabelIso]
  exact vertices.nodup.idxOf_getElem i (by simpa only [List.length_map] using firstBound)

section
variable (actual : MarkedStrongState.{0}) (loopless : Loopless actual.relation)
  (shape : CoreSelfcoreShape actual) (valid : actual.AllMarksValid)
  (m : actual.carrier) (marked : actual.marks m)
  (marks : ∀ a,actual.marks a → a=actual.header ∨ a=m)
  (terminal : OriginalTowerReturnNode actual)
  (least : OriginalLeastFatMarkNode actual m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame actual depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_COMPLETE_SOURCE_outer_ALL_ordinary_pool_coordinates
    (q : {q : MarkedLevelVertex actual // q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m}) :
    let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
    let ordinary := subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)
    let iso := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
    iso.forward (markedLevelEntry actual q.val)=
      Sum.inl (⟨⟨((listingLabelIso ordinary).forward q).val+2,by
        have bound := ((listingLabelIso ordinary).forward q).isLt; omega⟩,by
          intro same; have values := congrArg Fin.val same; change ((listingLabelIso ordinary).forward q).val+2=1 at values; omega⟩ : {q : Fin (ordinary.elements.length+2) // q≠⟨1,by omega⟩}) := by
  intro roster seed ordinary iso
  let native := selfcoreOriginalOuterACompletePinnedWholeGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
  have quotient := selfcore_original_outer_A_COMPLETE_pinned_ALL_quotient_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion
    (markedLevelEntry actual q.val)
  rw [(marked_level_entry_spec actual q.val).1] at quotient
  have pinned := selfcore_A_source_pinned_Fin_ALL_ordinary_coordinates (markedLevelVertices actual)
    (markedLevelLabel actual actual.header) (markedLevelLabel actual m)
    (selfcore_original_outer_A_marked_child_proper actual m terminal least) q
  have coordinate := quotient.trans pinned
  have bodyNot : (⟨1,by omega⟩ : Fin (ordinary.elements.length+2))≠
      ⟨((listingLabelIso ordinary).forward q).val+2,by have bound := ((listingLabelIso ordinary).forward q).isLt; omega⟩ := by
    intro same; have values := congrArg Fin.val same; change 1=((listingLabelIso ordinary).forward q).val+2 at values; omega
  let recovered := selfcoreOriginalOuterACompletePinnedLiteralCode actual loopless shape valid m marked marks terminal least frame finalRegion
  change (selfcoreWHOLEChainFixedOuterPhysicalLabels roster seed recovered.snd.fst ordinary.elements.length).forward
    (native.forward (markedLevelEntry actual q.val))= _
  generalize encoded : native.forward (markedLevelEntry actual q.val)=a at coordinate ⊢
  cases a with
  | inl a =>
    change a.val=_ at coordinate
    change Sum.inl a=Sum.inl _
    exact congrArg Sum.inl (Subtype.ext coordinate)
  | inr body => exact False.elim (bodyNot coordinate)

theorem selfcore_original_COMPLETE_SOURCE_outer_ENTIRE_ordinary_pool_forward_order :
    let ordinary := subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)
    let iso := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
    ordinary.elements.map (fun q => iso.forward (markedLevelEntry actual q.val)) =
      (finListing ordinary.elements.length).elements.map (fun i =>
        Sum.inl (⟨⟨i.val+2,by have bound := i.isLt; omega⟩,by
          intro same; have values := congrArg Fin.val same; change i.val+2=1 at values; omega⟩ :
            {q : Fin (ordinary.elements.length+2) // q≠⟨1,by omega⟩})) := by
  intro ordinary iso
  let roster := selfcoreOriginalAncestorNativeMLevels actual valid m marked terminal least frame finalRegion
  let seed := selfcoreOriginalCanonicalCompleteSeed actual loopless shape valid m marked marks terminal least frame finalRegion
  let encode : Fin ordinary.elements.length → SelfcoreFixedPhysicalOuterCarrier roster seed.carrier ordinary.elements.length := fun i =>
    Sum.inl (⟨⟨i.val+2,by have bound := i.isLt; omega⟩,by
      intro same; have values := congrArg Fin.val same; change i.val+2=1 at values; omega⟩ :
        {q : Fin (ordinary.elements.length+2) // q≠⟨1,by omega⟩})
  have coordinates := List.map_congr_left (l := ordinary.elements)
    (f := fun q => iso.forward (markedLevelEntry actual q.val))
    (g := fun q => encode ((listingLabelIso ordinary).forward q))
    (fun q _ => selfcore_original_COMPLETE_SOURCE_outer_ALL_ordinary_pool_coordinates actual loopless shape valid m marked marks terminal least frame finalRegion q)
  refine coordinates.trans ?_
  have order := congrArg (fun xs => xs.map encode) (selfcore_listing_label_iso_ENTIRE_forward_Fin_order ordinary)
  rw [List.map_map] at order
  refine order.trans ?_
  apply List.map_congr_left
  intro i _
  rfl

theorem selfcore_original_COMPLETE_SOURCE_outer_ENTIRE_ordinary_pool_backward_order :
    let ordinary := subtypeListing (markedLevelVertices actual)
      (fun q => q≠markedLevelLabel actual actual.header ∧ q≠markedLevelLabel actual m)
    let iso := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso actual loopless shape valid m marked marks terminal least frame finalRegion
    ((finListing ordinary.elements.length).elements.map (fun i =>
      Sum.inl (⟨⟨i.val+2,by have bound := i.isLt; omega⟩,by
        intro same; have values := congrArg Fin.val same; change i.val+2=1 at values; omega⟩ :
          {q : Fin (ordinary.elements.length+2) // q≠⟨1,by omega⟩}))).map iso.backward =
        ordinary.elements.map (fun q => markedLevelEntry actual q.val) := by
  intro ordinary iso
  have order := selfcore_original_COMPLETE_SOURCE_outer_ENTIRE_ordinary_pool_forward_order actual loopless shape valid m marked marks terminal least frame finalRegion
  have returned := congrArg (fun xs => xs.map iso.backward) order
  rw [List.map_map] at returned
  have recovered := List.map_congr_left (l := ordinary.elements)
    (f := fun q => iso.backward (iso.forward (markedLevelEntry actual q.val)))
    (g := fun q => markedLevelEntry actual q.val) (fun q _ => iso.left_inverse _)
  exact returned.symm.trans recovered

end
end

section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_M_source_pinned_Fin_ALL_ordinary_coordinates {Q : Type}
    (vertices : FiniteListing Q) (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (a : {a : Q // a≠h ∧ a≠child ∧ a≠r}) :
    (selfcoreMSourcePinnedFinLabels vertices h child r childDifferent returnDifferent returnNotChild).forward a.val=
      ⟨((listingLabelIso (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r))).forward a).val+3,
        by have bound := ((listingLabelIso (subtypeListing vertices (fun a => a≠h ∧ a≠child ∧ a≠r))).forward a).isLt; omega⟩ := by
  simp only [selfcoreMSourcePinnedFinLabels,dite_eq_right a.property.1,
    dite_eq_right a.property.2.1,dite_eq_right a.property.2.2]

section
variable (actual : MarkedStrongState.{0}) (node : OriginalTowerReturnNode actual)
  (valid : (node.returnState actual).AllMarksValid)
  (localLoopless : Loopless (node.returnState actual).relation)
  (q : MarkedLevelVertex (node.returnState actual))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState actual) a=r → a=markedLevelEntry (node.returnState actual) r)
  (different : q≠markedLevelLabel (node.returnState actual) (node.returnState actual).header)
  (fat : MarkedLevelFatChild (node.returnState actual) q)
  (remaining : List SelfcoreLiteralMLevel) (frame : TowerPhysicalAncestorFrame actual (remaining.length+2))
  (parentRegion : frame.region (remaining.length+1)=node.region)
  (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q)
  (mark : {a : actual.carrier // node.region a}) (member : markedLevelLabel (node.returnState actual) (some mark)=q)


theorem selfcore_original_M_parent_ALL_ordinary_pool_fixed_coordinates
    (noFresh : markedLevelLabel (node.returnState actual) none≠q)
    (p : {p : MarkedLevelVertex (node.returnState actual) //
      p≠markedLevelLabel (node.returnState actual) (node.returnState actual).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState actual) none}) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let choice := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let advance := selfcoreLiteralNativeChainAdvance level remaining child choice
    let ordinary := subtypeListing (markedLevelVertices (node.returnState actual))
      (fun p => p≠markedLevelLabel (node.returnState actual) (node.returnState actual).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState actual) none)
    let iso := selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member
    ∃ b : advance.carrier,iso.forward (markedLevelEntry (node.returnState actual) p.val)=some b ∧
      (selfcoreActualMFixedPhysicalLabels level remaining child choice).forward b=
        Sum.inl (⟨((listingLabelIso ordinary).forward p).val+1,by
          have bound := ((listingLabelIso ordinary).forward p).isLt
          change ((listingLabelIso ordinary).forward p).val+1<ordinary.elements.length+1
          omega⟩ : Fin (level.size+1)) := by
  intro level child choice advance ordinary iso
  have quotient := selfcore_original_M_parent_actual_advance_ALL_source_pin_coordinates actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member noFresh
    (markedLevelEntry (node.returnState actual) p.val)
  rw [(marked_level_entry_spec (node.returnState actual) p.val).1] at quotient
  have pin := selfcore_M_source_pinned_Fin_ALL_ordinary_coordinates (markedLevelVertices (node.returnState actual))
    (markedLevelLabel (node.returnState actual) (node.returnState actual).header) q (markedLevelLabel (node.returnState actual) none)
    different (selfcore_original_node_physical_return_header_different actual node) noFresh p
  have coordinate := quotient.trans pin
  generalize encoded : iso.forward (markedLevelEntry (node.returnState actual) p.val)=image at coordinate
  cases image with
  | none =>
    simp only [levelReturnDecode,selfcore_native_one_child_ALL_entries_exact] at coordinate
    have values := congrArg Fin.val coordinate
    change 2=((listingLabelIso ordinary).forward p).val+3 at values
    omega
  | some b =>
    refine ⟨b,rfl,?_⟩
    cases b with
    | mk body retained =>
      cases body with
      | inr old =>
        have values := congrArg Fin.val coordinate
        change 1=((listingLabelIso ordinary).forward p).val+3 at values
        omega
      | inl current =>
        change current.val=_ at coordinate
        simp only [selfcoreActualMFixedPhysicalLabels,LabelIso.trans]
        apply congrArg Sum.inl
        apply Fin.ext
        change (if current.val.val=0 then 0 else current.val.val-2)=((listingLabelIso ordinary).forward p).val+1
        have values := congrArg Fin.val coordinate
        change current.val.val=((listingLabelIso ordinary).forward p).val+3 at values
        rw [values]
        have nonzero : ((listingLabelIso ordinary).forward p).val+3≠0 := by omega
        rw [ite_eq_right nonzero]
        omega
theorem selfcore_original_M_parent_ENTIRE_ordinary_pool_fixed_forward_order
    (noFresh : markedLevelLabel (node.returnState actual) none≠q) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let choice := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let advance := selfcoreLiteralNativeChainAdvance level remaining child choice
    let ordinary := subtypeListing (markedLevelVertices (node.returnState actual))
      (fun p => p≠markedLevelLabel (node.returnState actual) (node.returnState actual).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState actual) none)
    let iso := selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member
    ordinary.elements.map (fun p => Option.map (selfcoreActualMFixedPhysicalLabels level remaining child choice).forward
      (iso.forward (markedLevelEntry (node.returnState actual) p.val))) =
    (finListing ordinary.elements.length).elements.map (fun i =>
      some (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))) := by
  intro level child choice advance ordinary iso
  let labels := selfcoreActualMFixedPhysicalLabels level remaining child choice
  let encode : Fin ordinary.elements.length → Option (Sum (Fin (level.size+1)) child.carrier) := fun i =>
    some (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))
  have coordinates := List.map_congr_left (l := ordinary.elements)
    (f := fun p => Option.map labels.forward (iso.forward (markedLevelEntry (node.returnState actual) p.val)))
    (g := fun p => encode ((listingLabelIso ordinary).forward p)) (by
      intro p _
      obtain ⟨b,moved,fixed⟩ := selfcore_original_M_parent_ALL_ordinary_pool_fixed_coordinates actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member noFresh p
      rw [moved,Option.map_some,fixed])
  refine coordinates.trans ?_
  have order := congrArg (fun xs => xs.map encode) (selfcore_listing_label_iso_ENTIRE_forward_Fin_order ordinary)
  rw [List.map_map] at order
  refine order.trans ?_
  apply List.map_congr_left
  intro i _
  rfl

theorem selfcore_original_M_parent_ENTIRE_ordinary_pool_fixed_backward_order
    (noFresh : markedLevelLabel (node.returnState actual) none≠q) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let choice := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let advance := selfcoreLiteralNativeChainAdvance level remaining child choice
    let ordinary := subtypeListing (markedLevelVertices (node.returnState actual))
      (fun p => p≠markedLevelLabel (node.returnState actual) (node.returnState actual).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState actual) none)
    let iso := selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member
    (finListing ordinary.elements.length).elements.map (fun i =>
      iso.backward (some ((selfcoreActualMFixedPhysicalLabels level remaining child choice).backward
        (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))))) =
    ordinary.elements.map (fun p => markedLevelEntry (node.returnState actual) p.val) := by
  intro level child choice advance ordinary iso
  let labels := selfcoreActualMFixedPhysicalLabels level remaining child choice
  let decode := fun a : Option (Sum (Fin (level.size+1)) child.carrier) => iso.backward (Option.map labels.backward a)
  have inverse : ∀ a : Option advance.carrier,
      Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a
    cases a with
    | none => rfl
    | some b => exact congrArg some (labels.left_inverse b)
  have order := selfcore_original_M_parent_ENTIRE_ordinary_pool_fixed_forward_order actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member noFresh
  have mapped := congrArg (fun xs => xs.map decode) order
  rw [List.map_map,List.map_map] at mapped
  have recovered := List.map_congr_left (l := ordinary.elements)
    (f := fun p => decode (Option.map labels.forward (iso.forward (markedLevelEntry (node.returnState actual) p.val))))
    (g := fun p => markedLevelEntry (node.returnState actual) p.val) (by
      intro p _
      exact (congrArg iso.backward (inverse (iso.forward (markedLevelEntry (node.returnState actual) p.val)))).trans (iso.left_inverse _))
  have returned := mapped.symm.trans recovered
  exact returned

theorem selfcore_original_M_parent_WHOLE_ordinary_pool_fixed_forward_order
    (noFresh : markedLevelLabel (node.returnState actual) none≠q) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let choice := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let advance := selfcoreLiteralNativeChainAdvance level remaining child choice
    let ordinary := subtypeListing (markedLevelVertices (node.returnState actual))
      (fun p => p≠markedLevelLabel (node.returnState actual) (node.returnState actual).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState actual) none)
    let iso := selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member
    ∀ tail : SelfcoreLiteralNativeChainCode remaining advance,
    ordinary.elements.map (fun p => Option.map (fun b =>
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) child ⟨choice,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining advance tail b))
      (iso.forward (markedLevelEntry (node.returnState actual) p.val))) =
    (finListing ordinary.elements.length).elements.map (fun i =>
      some (selfcoreFixedPhysicalSeedEmbedding remaining
        (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1))))) := by
  intro level child choice advance ordinary iso tail
  let labels := selfcoreActualMFixedPhysicalLabels level remaining child choice
  let encode : Fin ordinary.elements.length → Option (SelfcoreFixedPhysicalChainCarrier remaining (Sum (Fin (level.size+1)) child.carrier)) := fun i =>
    some (selfcoreFixedPhysicalSeedEmbedding remaining
      (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1))))
  have lifted : ∀ b : advance.carrier,
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) child ⟨choice,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining advance tail b)=
      selfcoreFixedPhysicalSeedEmbedding remaining (labels.forward b) := by
    intro b
    change (selfcoreFixedPhysicalChainSeedRelabel remaining labels).forward
      ((selfcoreWHOLEChainFixedPhysicalLabels remaining advance tail).forward
        (selfcoreWholeChainOriginalEmbedding remaining advance tail b))=_
    rw [selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact,
      selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact]
  have coordinates := List.map_congr_left (l := ordinary.elements)
    (f := fun p => Option.map (fun b =>
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) child ⟨choice,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining advance tail b))
      (iso.forward (markedLevelEntry (node.returnState actual) p.val)))
    (g := fun p => encode ((listingLabelIso ordinary).forward p)) (by
      intro p _
      obtain ⟨b,moved,fixed⟩ := selfcore_original_M_parent_ALL_ordinary_pool_fixed_coordinates actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member noFresh p
      rw [moved,Option.map_some,lifted,fixed]
      rfl)
  refine coordinates.trans ?_
  have order := congrArg (fun xs => xs.map encode) (selfcore_listing_label_iso_ENTIRE_forward_Fin_order ordinary)
  rw [List.map_map] at order
  refine order.trans ?_
  apply List.map_congr_left
  intro i _
  rfl

-- The coordinate calculation below joins the actual original parent map to the pinned ordinary source order.
end
end

end ReducibleFlow.Formal

-- Recovery transport preserves every current M slot and its actual ancestor word.
namespace ReducibleFlow.Formal
open Classical
section
attribute [local irreducible] finListing selectionSize selfcoreOriginalAncestorNativeMLevels selfcoreOriginalCanonicalCompleteCodeRecovery

theorem selfcore_native_iso_advance_ALL_fixed_physical_sum_coordinates
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (first second : SelfcoreNativeChainState (remaining.length+2))
    (iso : SelfcoreNativeChainStateIso first second)
    (choice : selfcoreLiteralNativeChainChoice level remaining first)
    (a : Option (selfcoreLiteralNativeChainAdvance level remaining first choice).carrier) :
    Option.map (selfcoreActualMFixedPhysicalLabels level remaining second
      ((selfcoreNativeChainIsoChoiceLabels level remaining first second iso).forward choice)).forward
      ((selfcoreNativeChainIsoAdvance level remaining first second iso choice).graph.forward a)=
    Option.map (Sum.map id (selfcoreReturnIsoWholeBodyLabels iso.graph iso.fresh).forward)
      (Option.map (selfcoreActualMFixedPhysicalLabels level remaining first choice).forward a) := by
  cases second with
  | mk carrier vertices point mark returned assignment =>
    rcases iso with ⟨graph,fresh,root,marks,minimum⟩
    change GraphIso first.returned.graph.val returned.graph.val at graph
    change graph.forward none=none at fresh
    change graph.forward (some first.point)=some point at root
    change graph.forward (some first.mark)=some mark at marks
    change ∀ a,assignment ((selfcoreReturnIsoShooterLabels graph fresh).forward a)=first.assignment a at minimum
    let body := selfcoreReturnIsoWholeBodyLabels graph fresh
    let rows := selfcoreReturnIsoShooterLabels graph fresh
    have markEq : body.forward first.mark=mark :=
      Option.some.inj ((selfcore_return_iso_WHOLE_body_ALL_forward_coordinates graph fresh first.mark).symm.trans marks)
    have assignments : (fun a => first.assignment (rows.backward a))=assignment := by
      funext a
      have tags := minimum (rows.backward a)
      have targets := congrArg assignment (rows.right_inverse a)
      exact (targets.symm.trans tags).symm
    subst mark
    subst assignment
    cases a with
    | none => rfl
    | some a =>
      rcases a with ⟨a,proper⟩
      cases a with
      | inl q => rfl
      | inr a => rfl
section
variable (actual : MarkedStrongState.{0}) (node : OriginalTowerReturnNode actual)
  (valid : (node.returnState actual).AllMarksValid)
  (localLoopless : Loopless (node.returnState actual).relation)
  (q : MarkedLevelVertex (node.returnState actual))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState actual) a=r → a=markedLevelEntry (node.returnState actual) r)
  (different : q≠markedLevelLabel (node.returnState actual) (node.returnState actual).header)
  (fat : MarkedLevelFatChild (node.returnState actual) q)
  (remaining : List SelfcoreLiteralMLevel) (frame : TowerPhysicalAncestorFrame actual (remaining.length+2))
  (parentRegion : frame.region (remaining.length+1)=node.region)
  (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q)
  (mark : {a : actual.carrier // node.region a}) (member : markedLevelLabel (node.returnState actual) (some mark)=q)



theorem selfcore_original_M_parent_ENTIRE_transported_ordinary_pool_forward_order
    (noFresh : markedLevelLabel (node.returnState actual) none≠q)
    (inner : SelfcoreNativeChainState (remaining.length+2)) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let choice := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let ordinary := subtypeListing (markedLevelVertices (node.returnState actual))
      (fun p => p≠markedLevelLabel (node.returnState actual) (node.returnState actual).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState actual) none)
    ∀ childIso : SelfcoreNativeChainStateIso child inner,
    let transported := (selfcoreNativeChainIsoChoiceLabels level remaining child inner childIso).forward choice
    let iso := (selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).trans
      (selfcoreNativeChainIsoAdvance level remaining child inner childIso choice).graph
    ordinary.elements.map (fun p => Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner transported).forward
      (iso.forward (markedLevelEntry (node.returnState actual) p.val))) =
    (finListing ordinary.elements.length).elements.map (fun i =>
      some (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))) := by
  intro level child choice ordinary childIso transported iso
  let old := selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member
  let labels := selfcoreActualMFixedPhysicalLabels level remaining inner transported
  let encode : Fin ordinary.elements.length → Option (Sum (Fin (level.size+1)) inner.carrier) := fun i =>
    some (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))
  have coordinates := List.map_congr_left (l := ordinary.elements)
    (f := fun p => Option.map labels.forward (iso.forward (markedLevelEntry (node.returnState actual) p.val)))
    (g := fun p => encode ((listingLabelIso ordinary).forward p)) (by
      intro p _
      obtain ⟨b,moved,fixed⟩ := selfcore_original_M_parent_ALL_ordinary_pool_fixed_coordinates actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member noFresh p
      have joined := selfcore_native_iso_advance_ALL_fixed_physical_sum_coordinates level remaining child inner childIso choice
        (old.forward (markedLevelEntry (node.returnState actual) p.val))
      rw [moved,Option.map_some,fixed] at joined
      change Option.map labels.forward ((selfcoreNativeChainIsoAdvance level remaining child inner childIso choice).graph.forward
        (old.forward (markedLevelEntry (node.returnState actual) p.val)))=encode ((listingLabelIso ordinary).forward p)
      rw [moved]
      simpa only [Option.map_some,Sum.map_inl,id_eq] using joined)
  refine coordinates.trans ?_
  have order := congrArg (fun xs => xs.map encode) (selfcore_listing_label_iso_ENTIRE_forward_Fin_order ordinary)
  rw [List.map_map] at order
  refine order.trans ?_
  apply List.map_congr_left
  intro i _
  rfl
theorem selfcore_original_M_parent_WHOLE_transported_ordinary_pool_forward_order
    (noFresh : markedLevelLabel (node.returnState actual) none≠q)
    (inner : SelfcoreNativeChainState (remaining.length+2)) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let choice := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let ordinary := subtypeListing (markedLevelVertices (node.returnState actual))
      (fun p => p≠markedLevelLabel (node.returnState actual) (node.returnState actual).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState actual) none)
    ∀ childIso : SelfcoreNativeChainStateIso child inner,
    let transported := (selfcoreNativeChainIsoChoiceLabels level remaining child inner childIso).forward choice
    let iso := (selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).trans
      (selfcoreNativeChainIsoAdvance level remaining child inner childIso choice).graph
    ∀ tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported),
    ordinary.elements.map (fun p => Option.map (fun b =>
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨transported,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported) tail b))
      (iso.forward (markedLevelEntry (node.returnState actual) p.val))) =
    (finListing ordinary.elements.length).elements.map (fun i =>
      some (selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1))))) := by
  intro level child choice ordinary childIso transported iso tail
  let labels := selfcoreActualMFixedPhysicalLabels level remaining inner transported
  let lift := selfcoreFixedPhysicalSeedEmbedding remaining (C := Sum (Fin (level.size+1)) inner.carrier)
  have lifted : ∀ b : (selfcoreLiteralNativeChainAdvance level remaining inner transported).carrier,
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨transported,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported) tail b)=
      lift (labels.forward b) := by
    intro b
    change (selfcoreFixedPhysicalChainSeedRelabel remaining labels).forward
      ((selfcoreWHOLEChainFixedPhysicalLabels remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported) tail).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported) tail b))=_
    rw [selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact,
      selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact]
  have order := selfcore_original_M_parent_ENTIRE_transported_ordinary_pool_forward_order actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member noFresh inner childIso
  have mapped := congrArg (fun xs => xs.map (Option.map lift)) order
  rw [List.map_map,List.map_map] at mapped
  have coordinates := List.map_congr_left (l := ordinary.elements)
    (f := fun p => Option.map (fun b =>
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨transported,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported) tail b))
      (iso.forward (markedLevelEntry (node.returnState actual) p.val)))
    (g := fun p => Option.map lift (Option.map labels.forward (iso.forward (markedLevelEntry (node.returnState actual) p.val)))) (by
      intro p _
      cases iso.forward (markedLevelEntry (node.returnState actual) p.val) with
      | none => rfl
      | some b => exact congrArg some (lifted b))
  exact coordinates.trans mapped
end
theorem selfcore_reconstruction_cast_source_graph_HEq {n : Nat}
    (first second target : SelfcoreNativeChainState n) (same : first=second)
    (iso : SelfcoreNativeChainStateIso first target) :
    HEq (selfcoreReconstructionCastSource first second target same iso).graph iso.graph := by
  cases same
  rfl

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (node : OriginalTowerReturnNode state) (valid : (node.returnState state).AllMarksValid)
  (localLoopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (next : OriginalTowerReturnNode state) (nextChild : next.region=originalTowerChildRegion state node q)
  (remaining : List SelfcoreLiteralMLevel) {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (bounded : remaining.length+2≤depth)
  (parentRegion : frame.region (remaining.length+1)=node.region)
  (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion state node q)
  (mark : {a : state.carrier // node.region a}) (member : markedLevelLabel (node.returnState state) (some mark)=q)

variable (inner : SelfcoreNativeChainState (remaining.length+2))
  (recovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member) inner)

theorem selfcore_original_canonical_step_ENTIRE_ordinary_pool_fixed_forward_order
    (noFresh : markedLevelLabel (node.returnState state) none≠q)
    :
    let level := selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat
    let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
      (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState state) none)
    let step := selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered
    let transported := step.fst
    let iso := step.snd.graph
    ordinary.elements.map (fun p => Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner transported).forward
      (iso.forward (markedLevelEntry (node.returnState state) p.val))) =
    (finListing ordinary.elements.length).elements.map (fun i =>
      some (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))) := by
  intro level ordinary step transported iso
  have order := selfcore_original_M_parent_ENTIRE_transported_ordinary_pool_forward_order state node valid localLoopless q singleton different fat remaining
    (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion mark member noFresh inner
    (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered)
  have parentGraph :
      (selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat remaining frame bounded parentRegion childRegion mark member).graph=
      selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion mark member := by
    unfold selfcoreOriginalCanonicalParentToRawAdvanceIso
    apply eq_of_heq
    exact selfcore_reconstruction_cast_source_graph_HEq _ _ _ _ _
  change ordinary.elements.map (fun p => Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner transported).forward
    (((selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat remaining frame bounded parentRegion childRegion mark member).graph.trans
      (selfcoreNativeChainIsoAdvance level remaining _ inner
        (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered) _).graph).forward
        (markedLevelEntry (node.returnState state) p.val)))=_
  rw [parentGraph]
  exact order

theorem selfcore_original_canonical_step_WHOLE_ordinary_pool_fixed_forward_order
    (noFresh : markedLevelLabel (node.returnState state) none≠q)
    :
    let level := selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat
    let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
      (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState state) none)
    let step := selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered
    let transported := step.fst
    let iso := step.snd.graph
    ∀ tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported),
    ordinary.elements.map (fun p => Option.map (fun b =>
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨transported,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported) tail b))
      (iso.forward (markedLevelEntry (node.returnState state) p.val))) =
    (finListing ordinary.elements.length).elements.map (fun i =>
      some (selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1))))) := by
  intro level ordinary step transported iso tail
  have order := selfcore_original_M_parent_WHOLE_transported_ordinary_pool_forward_order state node valid localLoopless q singleton different fat remaining
    (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion mark member noFresh inner
    (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered) tail
  have parentGraph :
      (selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat remaining frame bounded parentRegion childRegion mark member).graph=
      selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion mark member := by
    unfold selfcoreOriginalCanonicalParentToRawAdvanceIso
    apply eq_of_heq
    exact selfcore_reconstruction_cast_source_graph_HEq _ _ _ _ _
  change ordinary.elements.map (fun p => Option.map (fun b =>
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨transported,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner transported) tail b))
    (((selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat remaining frame bounded parentRegion childRegion mark member).graph.trans
      (selfcoreNativeChainIsoAdvance level remaining _ inner
        (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered) _).graph).forward
        (markedLevelEntry (node.returnState state) p.val)))=_
  rw [parentGraph]
  exact order
theorem selfcore_original_canonical_step_ENTIRE_ordinary_pool_fixed_backward_order
    (noFresh : markedLevelLabel (node.returnState state) none≠q)
    :
    let level := selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat
    let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
      (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState state) none)
    let step := selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered
    let transported := step.fst
    let iso := step.snd.graph
    (finListing ordinary.elements.length).elements.map (fun i =>
      iso.backward (some ((selfcoreActualMFixedPhysicalLabels level remaining inner transported).backward
        (Sum.inl (⟨i.val+1,by have bound := i.isLt; change i.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))))) =
    ordinary.elements.map (fun p => markedLevelEntry (node.returnState state) p.val) := by
  intro level ordinary step transported iso
  let labels := selfcoreActualMFixedPhysicalLabels level remaining inner transported
  let decode := fun a : Option (Sum (Fin (level.size+1)) inner.carrier) => iso.backward (Option.map labels.backward a)
  have inverse : ∀ a : Option (selfcoreLiteralNativeChainAdvance level remaining inner transported).carrier,
      Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a
    cases a with
    | none => rfl
    | some b => exact congrArg some (labels.left_inverse b)
  have order := selfcore_original_canonical_step_ENTIRE_ordinary_pool_fixed_forward_order state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered noFresh
  have mapped := congrArg (fun xs => xs.map decode) order
  rw [List.map_map,List.map_map] at mapped
  have restored := List.map_congr_left (l := ordinary.elements)
    (f := fun p => decode (Option.map labels.forward (iso.forward (markedLevelEntry (node.returnState state) p.val))))
    (g := fun p => markedLevelEntry (node.returnState state) p.val) (by
      intro p _
      exact (congrArg iso.backward (inverse (iso.forward (markedLevelEntry (node.returnState state) p.val)))).trans (iso.left_inverse _))
  exact mapped.symm.trans restored

end

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_ancestor_recovery_step_WHOLE_ordinary_pool_fixed_forward_order
    (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
        (remaining.length+2) (by omega) bounded) inner) :
    let i := remaining.length+1
    let node := selfcoreOriginalAncestorNode state frame i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let level := selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
      (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState state) none)
    let step := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    ∀ tail : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst),
    ordinary.elements.map (fun p => Option.map (fun b =>
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨step.fst,tail⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) tail b))
      (step.snd.graph.forward (markedLevelEntry (node.returnState state) p.val))) =
    (finListing ordinary.elements.length).elements.map (fun j =>
      some (selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl
        (⟨j.val+1,by have bound := j.isLt; change j.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1))))) := by
  intro i node q level ordinary step tail
  have fat := selfcore_original_ancestor_selected_child_actual_fat state m marked terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have noFresh : markedLevelLabel (node.returnState state) none≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  dsimp only [step,selfcoreOriginalCanonicalRecoveryStep]
  exact selfcore_original_canonical_step_WHOLE_ordinary_pool_fixed_forward_order state loopless _ _ _ _ _ _ _ _ _ remaining frame bounded _ _ _ _ inner _ noFresh tail

theorem selfcore_original_ancestor_recovery_step_ENTIRE_ordinary_pool_fixed_backward_order
    (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
        (remaining.length+2) (by omega) bounded) inner) :
    let i := remaining.length+1
    let node := selfcoreOriginalAncestorNode state frame i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let level := selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
      (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState state) none)
    let step := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    let labels := selfcoreActualMFixedPhysicalLabels level remaining inner step.fst
    (finListing ordinary.elements.length).elements.map (fun j =>
      step.snd.graph.backward (some (labels.backward (Sum.inl
        (⟨j.val+1,by have bound := j.isLt; change j.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))))) =
    ordinary.elements.map (fun p => markedLevelEntry (node.returnState state) p.val) := by
  intro i node q level ordinary step labels
  have fat := selfcore_original_ancestor_selected_child_actual_fat state m marked terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have noFresh : markedLevelLabel (node.returnState state) none≠q := by
    intro same
    obtain ⟨a,marked,member⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber state node a).mp (member.trans same.symm)
    rw [fresh] at marked
    exact marked
  dsimp only [step,selfcoreOriginalCanonicalRecoveryStep]
  exact selfcore_original_canonical_step_ENTIRE_ordinary_pool_fixed_backward_order state loopless _ _ _ _ _ _ _ _ _ remaining frame bounded _ _ _ _ inner _ noFresh
end
end
end ReducibleFlow.Formal

-- Actual child coordinates compose through the full original recovered graph map.
namespace ReducibleFlow.Formal
open Classical
section
variable (actual : MarkedStrongState.{0}) (node : OriginalTowerReturnNode actual)
  (valid : (node.returnState actual).AllMarksValid)
  (localLoopless : Loopless (node.returnState actual).relation)
  (q : MarkedLevelVertex (node.returnState actual))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState actual) a=r → a=markedLevelEntry (node.returnState actual) r)
  (different : q≠markedLevelLabel (node.returnState actual) (node.returnState actual).header)
  (fat : MarkedLevelFatChild (node.returnState actual) q)
  (remaining : List SelfcoreLiteralMLevel) (frame : TowerPhysicalAncestorFrame actual (remaining.length+2))
  (parentRegion : frame.region (remaining.length+1)=node.region)
  (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion actual node q)
  (mark : {a : actual.carrier // node.region a}) (member : markedLevelLabel (node.returnState actual) (some mark)=q)



theorem selfcore_original_M_parent_ALL_child_fixed_coordinates
    (a : SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let choice := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let iso := selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member
    Option.map (selfcoreActualMFixedPhysicalLabels level remaining child choice).forward (iso.forward a.val)=some (Sum.inr a) := by
  intro level child choice iso
  have noFresh : markedLevelLabel (node.returnState actual) none≠q := by
    intro same
    obtain ⟨b,marked,belongs⟩ := fat.2
    have fresh := (original_tower_return_fresh_fiber actual node b).mp (belongs.trans same.symm)
    rw [fresh] at marked
    exact marked
  have native := selfcore_original_node_M_return_reconstruction_ALL_physical_coordinates actual node valid localLoopless q singleton different fat
    (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame) a.val
  have childCoordinate :
      (selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel (node.returnState actual))
        (markedLevelEntry (node.returnState actual)) (fun r => (marked_level_entry_spec (node.returnState actual) r).1) q singleton).forward a.val=Sum.inr a := by
    simp only [selfcoreCanonicalOneChildPhysicalLabels,dite_eq_left a.property]
  rw [childCoordinate] at native
  change Option.map (selfcoreActualMFixedPhysicalLabels level remaining child choice).forward
    ((selfcoreOriginalNodeMNativeToSourcePinnedGraphIso actual node valid localLoopless q singleton different fat
      (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)).forward
      ((selfcoreOriginalNodeMNativeReturnGraphIso actual node valid localLoopless q singleton different fat
        (remaining.length+1) frame parentRegion childRegion (remaining.map selfcoreLiteralMLevelFrame)).forward a.val))=_
  rw [native]
  have notReturned : Sum.inr a≠selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (node.returnState actual) q,(marked_level_entry_spec (node.returnState actual) q).1⟩ : SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q)
      (markedLevelLabel (node.returnState actual) none) := by
    rw [selfcoreNativeOneChildEntry,dite_eq_right noFresh]
    exact Sum.inr_ne_inl
  have encoded : levelReturnEncode (selfcoreNativeOneChildEntry q
      (⟨markedLevelEntry (node.returnState actual) q,(marked_level_entry_spec (node.returnState actual) q).1⟩ : SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q)
      (markedLevelLabel (node.returnState actual) none)) (Sum.inr a)=some ⟨Sum.inr a,notReturned⟩ := by
    exact dite_eq_left notReturned
  rw [encoded]
  rfl

theorem selfcore_original_M_parent_ALL_transported_child_fixed_coordinates
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (a : SelfcoreTowerCell (markedLevelLabel (node.returnState actual)) q) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel actual node valid q different fat
    let child := selfcoreOriginalNodeMLiteralChildState actual node localLoopless q different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    let choice := selfcoreOriginalNodeMLiteralExtractedChoice actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion ⟨some mark,member⟩
    ∀ childIso : SelfcoreNativeChainStateIso child inner,
    let transported := (selfcoreNativeChainIsoChoiceLabels level remaining child inner childIso).forward choice
    let iso := (selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member).trans
      (selfcoreNativeChainIsoAdvance level remaining child inner childIso choice).graph
    Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner transported).forward (iso.forward a.val)=
      Option.map Sum.inr (childIso.graph.forward (some a)) := by
  intro level child choice childIso transported iso
  let old := selfcoreOriginalNodeMParentActualAdvanceGraphIso actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member
  have joined := selfcore_native_iso_advance_ALL_fixed_physical_sum_coordinates level remaining child inner childIso choice (old.forward a.val)
  have original := selfcore_original_M_parent_ALL_child_fixed_coordinates actual node valid localLoopless q singleton different fat remaining frame parentRegion childRegion mark member a
  rw [original] at joined
  have physical := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates childIso.graph childIso.fresh a
  change Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner transported).forward
    ((selfcoreNativeChainIsoAdvance level remaining child inner childIso choice).graph.forward (old.forward a.val))=_
  rw [physical]
  exact joined
end

theorem selfcore_reconstruction_cast_target_graph_HEq {n : Nat}
    (source first second : SelfcoreNativeChainState n) (same : first=second)
    (iso : SelfcoreNativeChainStateIso source first) :
    HEq (selfcoreReconstructionCastTarget source first second same iso).graph iso.graph := by
  cases same
  rfl

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (node : OriginalTowerReturnNode state) (valid : (node.returnState state).AllMarksValid)
  (localLoopless : Loopless (node.returnState state).relation)
  (q : MarkedLevelVertex (node.returnState state))
  (singleton : ∀ r,r≠q → ∀ a,markedLevelLabel (node.returnState state) a=r → a=markedLevelEntry (node.returnState state) r)
  (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
  (fat : MarkedLevelFatChild (node.returnState state) q)
  (next : OriginalTowerReturnNode state) (nextChild : next.region=originalTowerChildRegion state node q)
  (remaining : List SelfcoreLiteralMLevel) {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (bounded : remaining.length+2≤depth)
  (parentRegion : frame.region (remaining.length+1)=node.region)
  (childRegion : frame.region (remaining.length+2)=originalTowerChildRegion state node q)
  (mark : {a : state.carrier // node.region a}) (member : markedLevelLabel (node.returnState state) (some mark)=q)

variable (inner : SelfcoreNativeChainState (remaining.length+2))
  (recovered : SelfcoreNativeChainStateIso
    (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member) inner)

theorem selfcore_original_canonical_step_ALL_child_fixed_coordinates
    (a : SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat
    let step := selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered
    let childIso := selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered
    Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner step.fst).forward (step.snd.graph.forward a.val)=
      Option.map Sum.inr (childIso.graph.forward (some a)) := by
  intro level step childIso
  have order := selfcore_original_M_parent_ALL_transported_child_fixed_coordinates state node valid localLoopless q singleton different fat remaining
    (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion mark member inner a
    (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered)
  have parentGraph :
      (selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat remaining frame bounded parentRegion childRegion mark member).graph=
      selfcoreOriginalNodeMParentActualAdvanceGraphIso state node valid localLoopless q singleton different fat remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion mark member := by
    unfold selfcoreOriginalCanonicalParentToRawAdvanceIso
    apply eq_of_heq
    exact selfcore_reconstruction_cast_source_graph_HEq _ _ _ _ _
  change Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner step.fst).forward
    (((selfcoreOriginalCanonicalParentToRawAdvanceIso state loopless node valid localLoopless q singleton different fat remaining frame bounded parentRegion childRegion mark member).graph.trans
      (selfcoreNativeChainIsoAdvance level remaining _ inner childIso _).graph).forward a.val)=_
  rw [parentGraph]
  exact order

theorem selfcore_original_canonical_child_to_inner_ALL_return_coordinates
    (a : Option (SelfcoreTowerCell (markedLevelLabel (node.returnState state)) q)) :
    (selfcoreOriginalCanonicalChildToInnerIso state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered).graph.forward a=
      recovered.graph.forward ((selfcoreOriginalNodeMAdjacentReturnGraphIso state node localLoopless q different fat next nextChild).forward a) := by
  let same := selfcore_original_node_M_adjacent_physical_state_ENTIRE_canonical_state state loopless node localLoopless q different fat next nextChild
    (remaining.length+1) (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) childRegion frame bounded
    (childRegion.trans nextChild.symm) (by intro j before; rfl) ⟨some mark,member⟩
  unfold selfcoreOriginalCanonicalChildToInnerIso
  change recovered.graph.forward ((selfcoreReconstructionCastTarget _ _
      (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member) same
      (selfcoreOriginalNodeMAdjacentTaggedStateIso state node localLoopless q different fat next nextChild remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion ⟨some mark,member⟩)).graph.forward a)=_
  have graph : (selfcoreReconstructionCastTarget _ _
      (selfcoreOriginalCanonicalNextState state loopless node q fat next nextChild remaining frame bounded childRegion mark member) same
      (selfcoreOriginalNodeMAdjacentTaggedStateIso state node localLoopless q different fat next nextChild remaining
        (selfcoreOriginalAncestorFramePrefix state frame (remaining.length+2) bounded) parentRegion childRegion ⟨some mark,member⟩)).graph=
      selfcoreOriginalNodeMAdjacentReturnGraphIso state node localLoopless q different fat next nextChild := by
    apply eq_of_heq
    exact selfcore_reconstruction_cast_target_graph_HEq _ _ _ _ _
  rw [graph]

theorem selfcore_original_canonical_step_ALL_actual_child_coordinates
    (a : {v : state.carrier // node.region v})
    (inChild : markedLevelLabel (node.returnState state) (some a)=q) :
    let level := selfcoreOriginalNodeMSourceLiteralLevel state node valid q different fat
    let step := selfcoreOriginalCanonicalNativeStep state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered
    Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner step.fst).forward (step.snd.graph.forward (some a))=
      Option.map Sum.inr (recovered.graph.forward
        (some (⟨a.val,nextChild.symm ▸ (show originalTowerChildRegion state node q a.val from ⟨a,rfl,inChild⟩)⟩ : {v : state.carrier // next.region v}))) := by
  intro level step
  have coordinates := selfcore_original_canonical_step_ALL_child_fixed_coordinates state loopless node valid localLoopless q singleton different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered ⟨some a,inChild⟩
  dsimp only at coordinates
  have forwarded := selfcore_original_canonical_child_to_inner_ALL_return_coordinates state loopless node localLoopless q different fat next nextChild remaining frame bounded parentRegion childRegion mark member inner recovered (some ⟨some a,inChild⟩)
  have adjacent := selfcore_original_node_M_adjacent_return_ALL_body_coordinates state node localLoopless q different fat next nextChild a inChild
  exact coordinates.trans (congrArg (Option.map Sum.inr) (forwarded.trans (congrArg recovered.graph.forward adjacent)))
end

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_ancestor_recovery_step_ALL_actual_child_coordinates
    (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
        (remaining.length+2) (by omega) bounded) inner)
    (a : {v : state.carrier // frame.region (remaining.length+2) v}) :
    let level := selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (remaining.length+1) (by omega) (by omega)
    let parentA : {v : state.carrier // frame.region (remaining.length+1) v} :=
      ⟨a.val,tower_ancestor_frame_nested state frame (remaining.length+1) (remaining.length+2) (by omega) bounded a.val a.property⟩
    let step := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    Option.map (selfcoreActualMFixedPhysicalLabels level remaining inner step.fst).forward (step.snd.graph.forward (some parentA))=
      Option.map Sum.inr (recovered.graph.forward (some a)) := by
  intro level parentA step
  let i := remaining.length+1
  let node := selfcoreOriginalAncestorNode state frame i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have childRegion := selfcore_original_ancestor_selected_child_ENTIRE_next_region state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
  have inRegion : originalTowerChildRegion state node q a.val := childRegion.symm ▸ a.property
  obtain ⟨v,same,inChild⟩ := inRegion
  have sameParent : v=parentA := Subtype.ext same.symm
  subst v
  dsimp only [step,selfcoreOriginalCanonicalRecoveryStep]
  exact selfcore_original_canonical_step_ALL_actual_child_coordinates state loopless node _ _ q _ _ _
    (selfcoreOriginalAncestorNode state frame (remaining.length+2) (by omega) bounded) childRegion.symm remaining frame bounded rfl childRegion.symm _ _ inner _ parentA inChild

theorem selfcore_original_canonical_WHOLE_recovery_ALL_seed_fixed_coordinates
    (levels : List SelfcoreLiteralMLevel) :
    ∀ (bounded : levels.length+1≤depth)
      (support : ∀ j,(before : j<levels.length) → levels[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (levels.length-j) (by omega) (by omega))
      (inner : SelfcoreNativeChainState (levels.length+1))
      (recovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded) inner)
      (a : {v : state.carrier // frame.region (levels.length+1) v}),
    let package := selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion levels bounded support inner recovered
    let rootA : {v : state.carrier // frame.region 1 v} :=
      ⟨a.val,tower_ancestor_frame_nested state frame 1 (levels.length+1) (by omega) bounded a.val a.property⟩
    Option.map (selfcoreWHOLEChainFixedPhysicalLabels levels inner package.fst).forward (package.snd.graph.forward (some rootA))=
      Option.map (selfcoreFixedPhysicalSeedEmbedding levels) (recovered.graph.forward (some a)) := by
  induction levels with
  | nil =>
    intro bounded support inner recovered a package rootA
    rfl
  | cons level remaining ih =>
    intro bounded support inner recovered a package rootA
    simp only [List.length_cons] at bounded
    have headEq : level=selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (remaining.length+1) (by omega) (by omega) := by
      have actual := support 0 (by simp)
      exact actual
    subst level
    let step := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    have tailSupport : ∀ j,(before : j<remaining.length) → remaining[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (remaining.length-j) (by omega) (by omega) := by
      intro j before
      have next := support (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using next
    let parentA : {v : state.carrier // frame.region (remaining.length+1) v} :=
      ⟨a.val,tower_ancestor_frame_nested state frame (remaining.length+1) (remaining.length+2) (by omega) bounded a.val a.property⟩
    let recursive := selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion remaining (by omega) tailSupport
      (selfcoreLiteralNativeChainAdvance _ remaining inner step.fst) step.snd
    let labels := selfcoreActualMFixedPhysicalLabels _ remaining inner step.fst
    let relabel := selfcoreFixedPhysicalChainSeedRelabel remaining labels
    have tailOrder := ih (by omega) tailSupport
      (selfcoreLiteralNativeChainAdvance _ remaining inner step.fst) step.snd parentA
    have moved := congrArg (Option.map relabel.forward) tailOrder
    have child := selfcore_original_ancestor_recovery_step_ALL_actual_child_coordinates state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered a
    have lift : ∀ b : Option (selfcoreLiteralNativeChainAdvance _ remaining inner step.fst).carrier,
        Option.map relabel.forward (Option.map (selfcoreFixedPhysicalSeedEmbedding remaining) b)=
        Option.map (selfcoreFixedPhysicalSeedEmbedding remaining) (Option.map labels.forward b) := by
      intro b
      cases b with
      | none => rfl
      | some b => exact congrArg some (selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact remaining labels b)
    have join := (lift (step.snd.graph.forward (some parentA))).trans
      (congrArg (Option.map (selfcoreFixedPhysicalSeedEmbedding remaining)) child)
    change Option.map (relabel.forward ∘ (selfcoreWHOLEChainFixedPhysicalLabels remaining
      (selfcoreLiteralNativeChainAdvance _ remaining inner step.fst) recursive.fst).forward)
      (recursive.snd.graph.forward (some rootA))=
      Option.map (selfcoreFixedPhysicalSeedEmbedding remaining ∘ Sum.inr) (recovered.graph.forward (some a))
    simpa only [Option.map_map] using moved.trans join

theorem selfcore_original_canonical_WHOLE_recovery_ALL_input_fixed_coordinates
    (levels : List SelfcoreLiteralMLevel)
    (bounded : levels.length+1≤depth)
    (support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (levels.length-j) (by omega) (by omega))
    (inner : SelfcoreNativeChainState (levels.length+1))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded) inner)
    (a : Option {v : state.carrier // frame.region (levels.length+1) v}) :
    let package := selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion levels bounded support inner recovered
    let lift := Option.map (fun v : {v : state.carrier // frame.region (levels.length+1) v} =>
      (⟨v.val,tower_ancestor_frame_nested state frame 1 (levels.length+1) (by omega) bounded v.val v.property⟩ : {v : state.carrier // frame.region 1 v}))
    Option.map (selfcoreWHOLEChainFixedPhysicalLabels levels inner package.fst).forward (package.snd.graph.forward (lift a))=
      Option.map (selfcoreFixedPhysicalSeedEmbedding levels) (recovered.graph.forward a) := by
  intro package lift
  cases a with
  | none =>
    exact (congrArg (Option.map (selfcoreWHOLEChainFixedPhysicalLabels levels inner package.fst).forward) package.snd.fresh).trans
      (congrArg (Option.map (selfcoreFixedPhysicalSeedEmbedding levels)) recovered.fresh).symm
  | some a =>
    exact selfcore_original_canonical_WHOLE_recovery_ALL_seed_fixed_coordinates state loopless shape valid m marked marks terminal least frame finalRegion levels bounded support inner recovered a
theorem selfcore_original_ancestor_WHOLE_recovered_map_ENTIRE_ordinary_pool_forward_order
    (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
        (remaining.length+2) (by omega) bounded) inner) :
    ∀ (support : ∀ j,(before : j<remaining.length) → remaining[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (remaining.length-j) (by omega) (by omega)),
    let i := remaining.length+1
    let node := selfcoreOriginalAncestorNode state frame i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let level := selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
      (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState state) none)
    let step := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    let recursive := selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion remaining (by omega) support
      (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) step.snd
    let lift := Option.map (fun v : {v : state.carrier // frame.region (remaining.length+1) v} =>
      (⟨v.val,tower_ancestor_frame_nested state frame 1 (remaining.length+1) (by omega) (by omega) v.val v.property⟩ : {v : state.carrier // frame.region 1 v}))
    ordinary.elements.map (fun p => Option.map
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨step.fst,recursive.fst⟩).forward
      (recursive.snd.graph.forward (lift (markedLevelEntry (node.returnState state) p.val)))) =
    (finListing ordinary.elements.length).elements.map (fun j =>
      some (selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl
        (⟨j.val+1,by have bound := j.isLt; change j.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1))))) := by
  intro support i node q level ordinary step recursive lift
  let labels := selfcoreActualMFixedPhysicalLabels level remaining inner step.fst
  let relabel := selfcoreFixedPhysicalChainSeedRelabel remaining labels
  have order := selfcore_original_ancestor_recovery_step_WHOLE_ordinary_pool_fixed_forward_order state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered recursive.fst
  have nativeLift : ∀ b : Option (selfcoreLiteralNativeChainAdvance level remaining inner step.fst).carrier,
      Option.map (fun v => (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨step.fst,recursive.fst⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst v)) b=
      Option.map relabel.forward (Option.map (selfcoreFixedPhysicalSeedEmbedding remaining) b) := by
    intro b
    cases b with
    | none => rfl
    | some b =>
      change some (relabel.forward ((selfcoreWHOLEChainFixedPhysicalLabels remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst b)))=_
      rw [selfcore_WHOLE_fixed_physical_labels_ALL_original_seed_coordinates_exact]
      rfl
  have coordinates := List.map_congr_left (l := ordinary.elements)
    (f := fun p => Option.map (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨step.fst,recursive.fst⟩).forward
      (recursive.snd.graph.forward (lift (markedLevelEntry (node.returnState state) p.val))))
    (g := fun p => Option.map (fun b =>
      (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨step.fst,recursive.fst⟩).forward
        (selfcoreWholeChainOriginalEmbedding remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst b))
      (step.snd.graph.forward (markedLevelEntry (node.returnState state) p.val))) (by
      intro p _
      have seed := selfcore_original_canonical_WHOLE_recovery_ALL_input_fixed_coordinates state loopless shape valid m marked marks terminal least frame finalRegion remaining (by omega) support
        (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) step.snd (markedLevelEntry (node.returnState state) p.val)
      have moved := congrArg (Option.map relabel.forward) seed
      have joined := moved.trans (nativeLift (step.snd.graph.forward (markedLevelEntry (node.returnState state) p.val))).symm
      change Option.map (relabel.forward ∘ (selfcoreWHOLEChainFixedPhysicalLabels remaining
        (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst).forward)
        (recursive.snd.graph.forward (lift (markedLevelEntry (node.returnState state) p.val)))=_
      simpa only [Option.map_map] using joined)
  exact coordinates.trans order

theorem selfcore_original_COMPLETE_recovered_map_ALL_seed_fixed_coordinates :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let code := selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion
    let iso := selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ a : Option {v : state.carrier // frame.region (levels.length+1) v},
    let lift := Option.map (fun v : {v : state.carrier // frame.region (levels.length+1) v} =>
      (⟨v.val,tower_ancestor_frame_nested state frame 1 (levels.length+1) (by omega)
        (by have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion; change levels.length+1≤depth; dsimp only [levels]; rw [count]; have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega)
        v.val v.property⟩ : {v : state.carrier // frame.region 1 v}))
    Option.map (selfcoreWHOLEChainFixedPhysicalLabels levels seed code).forward (iso.graph.forward (lift a))=
      Option.map (selfcoreFixedPhysicalSeedEmbedding levels)
        ((selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward a) := by
  intro levels seed code iso a lift
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
  have bound : levels.length+1≤depth := by dsimp only [levels]; rw [count]; have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion; omega
  have support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (levels.length-j) (by omega) (by omega) := by
    intro j before
    have sourceBound : j<depth-1 := by change j<_ at before; rw [count] at before; exact before
    have actual := selfcore_original_ancestor_NATIVE_M_list_ALL_exact_source_order state valid m marked terminal least frame finalRegion j sourceBound
    simpa only [levels,count] using actual
  exact selfcore_original_canonical_WHOLE_recovery_ALL_input_fixed_coordinates state loopless shape valid m marked marks terminal least frame finalRegion levels bound support seed
    (selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion) a
theorem selfcore_original_ancestor_WHOLE_recovered_map_ENTIRE_ordinary_pool_backward_order
    (remaining : List SelfcoreLiteralMLevel) (bounded : remaining.length+2≤depth)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (recovered : SelfcoreNativeChainStateIso
      (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion
        (remaining.length+2) (by omega) bounded) inner) :
    ∀ (support : ∀ j,(before : j<remaining.length) → remaining[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (remaining.length-j) (by omega) (by omega)),
    let i := remaining.length+1
    let node := selfcoreOriginalAncestorNode state frame i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let level := selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
    let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
      (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧
        p≠markedLevelLabel (node.returnState state) none)
    let step := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    let recursive := selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion remaining (by omega) support
      (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) step.snd
    let lift := Option.map (fun v : {v : state.carrier // frame.region (remaining.length+1) v} =>
      (⟨v.val,tower_ancestor_frame_nested state frame 1 (remaining.length+1) (by omega) (by omega) v.val v.property⟩ : {v : state.carrier // frame.region 1 v}))
    let labels := selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨step.fst,recursive.fst⟩
    (finListing ordinary.elements.length).elements.map (fun j =>
      recursive.snd.graph.backward (some (labels.backward
        (selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl
          (⟨j.val+1,by have bound := j.isLt; change j.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1))))))) =
    ordinary.elements.map (fun p => lift (markedLevelEntry (node.returnState state) p.val)) := by
  intro support i node q level ordinary step recursive lift labels
  let iso := recursive.snd.graph
  let decode := fun a : Option (SelfcoreFixedPhysicalChainCarrier (level::remaining) inner.carrier) =>
    iso.backward (Option.map labels.backward a)
  have inverse : ∀ a : Option (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst).carrier,
      Option.map labels.backward (Option.map labels.forward a)=a := by
    intro a
    cases a with
    | none => rfl
    | some b => exact congrArg some (labels.left_inverse b)
  have order := selfcore_original_ancestor_WHOLE_recovered_map_ENTIRE_ordinary_pool_forward_order state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered support
  have mapped := congrArg (fun xs => xs.map decode) order
  have restored := List.map_congr_left (l := ordinary.elements)
    (f := fun p => decode (Option.map labels.forward (iso.forward (lift (markedLevelEntry (node.returnState state) p.val)))))
    (g := fun p => lift (markedLevelEntry (node.returnState state) p.val)) (by
      intro p _
      exact (congrArg iso.backward (inverse (iso.forward (lift (markedLevelEntry (node.returnState state) p.val))))).trans (iso.left_inverse _))
  have originalMapped := (List.map_map (l := ordinary.elements) (g := decode)
    (f := fun p : {p : MarkedLevelVertex (node.returnState state) //
      p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧ p≠markedLevelLabel (node.returnState state) none} => Option.map labels.forward (iso.forward (lift (markedLevelEntry (node.returnState state) p.val))))).trans restored
  have finiteMapped := (List.map_map (g := decode)
    (f := fun j : Fin ordinary.elements.length => some (selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl
      (⟨j.val+1,by have bound := j.isLt; change j.val+1<ordinary.elements.length+1; omega⟩ : Fin (level.size+1)))))
    (l := (finListing ordinary.elements.length).elements)).symm
  exact finiteMapped.trans (mapped.symm.trans originalMapped)
end
end ReducibleFlow.Formal

-- FR350: actual SOURCE allocation of the complete recovered body and terminal stock.
namespace ReducibleFlow.Formal
open Classical
def selfcoreOriginalNodeReturnEqualityIso (state : MarkedStrongState.{0})
    (loopless : Loopless state.relation) (first second : OriginalTowerReturnNode state)
    (same : first=second) :
    GraphIso (selfcoreOriginalNodePhysicalReturnAlphabet state loopless first).graph.val
      (selfcoreOriginalNodePhysicalReturnAlphabet state loopless second).graph.val := by
  cases same
  exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem selfcore_original_node_return_equality_ALL_physical_coordinates
    (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
    (first second : OriginalTowerReturnNode state) (same : first=second)
    (a : {v : state.carrier // first.region v}) (b : {v : state.carrier // second.region v}) (values : a.val=b.val) :
    (selfcoreOriginalNodeReturnEqualityIso state loopless first second same).forward (some a)=some b := by
  cases same
  exact congrArg some (Subtype.ext values)

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_outer_A_COMPLETE_child_ALL_physical_coordinates
    (a : SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))
    (b : {v : state.carrier // frame.region 1 v}) (values : a.val=b.val) :
    (selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward (some a)=
      (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward (some b) := by
  unfold selfcoreOriginalOuterACompleteChildGraphIso
  apply congrArg (selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion).graph.forward
  have same := (selfcore_original_outer_A_FIRST_actual_node_is_original_child state m terminal least frame finalRegion).symm
  exact selfcore_original_node_return_equality_ALL_physical_coordinates state loopless _ _ same a b values

theorem selfcore_original_COMPLETE_SOURCE_ALL_recovered_body_coordinates
    (a : SelfcoreTowerCell (markedLevelLabel state) (markedLevelLabel state m))
    (b : {v : state.carrier // frame.region 1 v}) (values : a.val=b.val) :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let code := selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion
    let recovered := selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion
    let body := selfcoreReturnIsoWholeBodyLabels recovered.graph recovered.fresh
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    source.forward a.val=Sum.inr ((selfcoreWHOLEChainFixedPhysicalLabels levels seed code).forward (body.forward b)) := by
  intro levels seed code recovered body source
  let childIso := selfcoreOriginalOuterACompleteChildGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
  let fresh := (selfcore_original_outer_A_COMPLETE_child_fresh_root_coordinates state loopless shape valid m marked marks terminal least frame finalRegion).1
  let childBody := selfcoreReturnIsoWholeBodyLabels childIso fresh
  have coordinate := selfcore_original_outer_A_COMPLETE_child_ALL_physical_coordinates state loopless shape valid m marked marks terminal least frame finalRegion a b values
  have physical : childBody.forward a=body.forward b := by
    apply Option.some.inj
    exact (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates childIso fresh a).symm.trans
      (coordinate.trans (selfcore_return_iso_WHOLE_body_ALL_forward_coordinates recovered.graph recovered.fresh b))
  have original : (selfcoreOriginalOuterAActualGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward a.val=Sum.inr a := by
    change (selfcoreCanonicalOneChildPhysicalLabels (markedLevelLabel state) (markedLevelEntry state)
      (fun q => (marked_level_entry_spec state q).1) (markedLevelLabel state m)
      (selfcore_original_outer_A_ALL_other_cells_singleton state shape m marked marks terminal least frame finalRegion)).forward a.val=Sum.inr a
    exact dite_eq_left a.property
  let size := (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length
  change (selfcoreWHOLEChainFixedOuterPhysicalLabels levels seed code size).forward
    ((selfcoreOriginalOuterACompletePinnedWholeGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward a.val)=_
  simp only [selfcoreOriginalOuterACompletePinnedWholeGraphIso,selfcoreOriginalOuterACompleteWholeGraphIso,GraphIso.trans]
  rw [original]
  change Sum.inr ((selfcoreWHOLEChainFixedPhysicalLabels levels seed code).forward (childBody.forward a))=_
  exact congrArg (fun v => Sum.inr ((selfcoreWHOLEChainFixedPhysicalLabels levels seed code).forward v)) physical

theorem selfcore_original_COMPLETE_SOURCE_ALL_first_region_coordinates
    (b : {v : state.carrier // frame.region 1 v}) :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let code := selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion
    let recovered := selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion
    let body := selfcoreReturnIsoWholeBodyLabels recovered.graph recovered.fresh
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    source.forward b.val=Sum.inr ((selfcoreWHOLEChainFixedPhysicalLabels levels seed code).forward (body.forward b)) := by
  intro levels seed code recovered body source
  have region := selfcore_original_outer_A_FULL_child_region_exact state m terminal least frame finalRegion
  have member : markedLevelLabel state b.val=markedLevelLabel state m := (Iff.of_eq (congrFun region b.val)).mpr b.property
  exact selfcore_original_COMPLETE_SOURCE_ALL_recovered_body_coordinates state loopless shape valid m marked marks terminal least frame finalRegion ⟨b.val,member⟩ b rfl

theorem selfcore_original_COMPLETE_SOURCE_ALL_terminal_region_forward_coordinates :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seedIso := selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion
    let seedBody := selfcoreReturnIsoWholeBodyLabels seedIso.graph seedIso.fresh
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ a : {v : state.carrier // frame.region (levels.length+1) v},
      source.forward a.val=Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels (seedBody.forward a)) := by
  intro levels seedIso seedBody source a
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
  have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion
  have bound : levels.length+1≤depth := by dsimp only [levels]; rw [count]; omega
  let b : {v : state.carrier // frame.region 1 v} :=
    ⟨a.val,tower_ancestor_frame_nested state frame 1 (levels.length+1) (by omega) bound a.val a.property⟩
  let recovered := selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion
  let recoveredBody := selfcoreReturnIsoWholeBodyLabels recovered.graph recovered.fresh
  let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
  let code := selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion
  have joined := selfcore_original_COMPLETE_recovered_map_ALL_seed_fixed_coordinates state loopless shape valid m marked marks terminal least frame finalRegion (some a)
  change Option.map (selfcoreWHOLEChainFixedPhysicalLabels levels seed code).forward (recovered.graph.forward (some b))=
    Option.map (selfcoreFixedPhysicalSeedEmbedding levels) (seedIso.graph.forward (some a)) at joined
  have coordinates : (selfcoreWHOLEChainFixedPhysicalLabels levels seed code).forward (recoveredBody.forward b)=
      selfcoreFixedPhysicalSeedEmbedding levels (seedBody.forward a) := by
    have old := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates recovered.graph recovered.fresh b
    have terminal := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates seedIso.graph seedIso.fresh a
    rw [old,terminal] at joined
    exact Option.some.inj joined
  exact (selfcore_original_COMPLETE_SOURCE_ALL_first_region_coordinates state loopless shape valid m marked marks terminal least frame finalRegion b).trans
    (congrArg Sum.inr coordinates)

theorem selfcore_original_COMPLETE_SOURCE_ALL_terminal_region_backward_coordinates :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let seedIso := selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion
    let seedBody := selfcoreReturnIsoWholeBodyLabels seedIso.graph seedIso.fresh
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ a : seed.carrier,
      source.backward (Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a))=(seedBody.backward a).val := by
  intro levels seed seedIso seedBody source a
  have coordinate := selfcore_original_COMPLETE_SOURCE_ALL_terminal_region_forward_coordinates state loopless shape valid m marked marks terminal least frame finalRegion (seedBody.backward a)
  have recovered : seedBody.forward (seedBody.backward a)=a := seedBody.right_inverse a
  change source.forward (seedBody.backward a).val=Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels (seedBody.forward (seedBody.backward a))) at coordinate
  rw [recovered] at coordinate
  exact (congrArg source.backward coordinate).symm.trans (source.left_inverse _)
theorem selfcore_original_COMPLETE_SOURCE_terminal_population_exact :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ v : state.carrier, terminal.region v ↔
      ∃ a : seed.carrier, source.forward v=Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a) := by
  intro levels seed source v
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
  have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion
  have arity : levels.length+1=depth := by dsimp only [levels]; rw [count]; omega
  let seedIso := selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion
  let seedBody := selfcoreReturnIsoWholeBodyLabels seedIso.graph seedIso.fresh
  constructor
  · intro member
    have inside : frame.region (levels.length+1) v := by rw [arity,finalRegion]; exact member
    let a : {v : state.carrier // frame.region (levels.length+1) v} := ⟨v,inside⟩
    exact ⟨seedBody.forward a,
      selfcore_original_COMPLETE_SOURCE_ALL_terminal_region_forward_coordinates state loopless shape valid m marked marks terminal least frame finalRegion a⟩
  · rintro ⟨a,coordinate⟩
    have back := selfcore_original_COMPLETE_SOURCE_ALL_terminal_region_backward_coordinates state loopless shape valid m marked marks terminal least frame finalRegion a
    have value : v=(seedBody.backward a).val := (source.left_inverse v).symm.trans ((congrArg source.backward coordinate).trans back)
    rw [value]
    have member := (seedBody.backward a).property
    change frame.region (levels.length+1) (seedBody.backward a).val at member
    exact (Iff.of_eq (congrFun ((congrArg frame.region arity).trans finalRegion) (seedBody.backward a).val)).mp member

theorem selfcore_original_COMPLETE_terminal_seed_ALL_original_body_edges :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let seedIso := selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion
    let seedBody := selfcoreReturnIsoWholeBodyLabels seedIso.graph seedIso.fresh
    ∀ a b : {v : state.carrier // frame.region (levels.length+1) v},
      state.relation a.val b.val ↔
        seed.returned.graph.val (some (seedBody.forward a)) (some (seedBody.forward b)) := by
  intro levels seed seedIso seedBody a b
  have edges := seedIso.graph.edge_iff (some a) (some b)
  have first := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates seedIso.graph seedIso.fresh a
  have second := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates seedIso.graph seedIso.fresh b
  rw [first,second] at edges
  exact edges

end
end ReducibleFlow.Formal

-- FR351: EVERY original M ordinary word through complete recovery and SOURCE.
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreFixedPhysicalOrdinaryWord :
    (levels : List SelfcoreLiteralMLevel) → (C : Type) → Nat → List (SelfcoreFixedPhysicalChainCarrier levels C)
  | [],_,_ => []
  | level::remaining,C,0 => (finListing level.size).elements.map (fun j =>
      selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl (⟨j.val+1,by have bound := j.isLt; omega⟩ : Fin (level.size+1))))
  | level::remaining,C,j+1 => selfcoreFixedPhysicalOrdinaryWord remaining (Sum (Fin (level.size+1)) C) j

def selfcoreFixedPhysicalOrdinarySumLabels {A C D : Type} (labels : LabelIso C D) : LabelIso (Sum A C) (Sum A D) where
  forward := fun a => match a with | .inl a => .inl a | .inr c => .inr (labels.forward c)
  backward := fun a => match a with | .inl a => .inl a | .inr d => .inr (labels.backward d)
  left_inverse := by intro a; cases a <;> simp only [labels.left_inverse]
  right_inverse := by intro a; cases a <;> simp only [labels.right_inverse]

theorem selfcore_fixed_physical_ordinary_word_ALL_seed_relabel
    (levels : List SelfcoreLiteralMLevel) {C D : Type} (labels : LabelIso C D) (j : Nat) :
    (selfcoreFixedPhysicalOrdinaryWord levels C j).map
      (selfcoreFixedPhysicalChainSeedRelabel levels labels).forward =
      selfcoreFixedPhysicalOrdinaryWord levels D j := by
  induction levels generalizing C D j with
  | nil => rfl
  | cons level remaining ih =>
    cases j with
    | zero =>
      simp only [selfcoreFixedPhysicalOrdinaryWord]
      change List.map (selfcoreFixedPhysicalChainSeedRelabel remaining (selfcoreFixedPhysicalOrdinarySumLabels labels)).forward
        ((finListing level.size).elements.map (fun j => selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl (⟨j.val+1,by have bound := j.isLt; omega⟩ : Fin (level.size+1)))))=_
      rw [List.map_map]
      apply List.map_congr_left
      intro a _
      change (selfcoreFixedPhysicalChainSeedRelabel remaining (selfcoreFixedPhysicalOrdinarySumLabels labels)).forward
        (selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl _))=_
      rw [selfcore_fixed_physical_chain_seed_relabel_ALL_seed_coordinates_exact]
      rfl
    | succ j =>
      exact ih (selfcoreFixedPhysicalOrdinarySumLabels labels) j
section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

noncomputable def selfcoreOriginalAncestorOrdinaryBodyWord
    (i : Nat) (positive : 0<i) (before : i<depth) : List (Option {v : state.carrier // frame.region 1 v}) := by
  let node := selfcoreOriginalAncestorNode state frame i positive (by omega)
  let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before
  let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
    (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧
      p≠markedLevelLabel (node.returnState state) none)
  exact ordinary.elements.map (fun p => Option.map (fun v : {v : state.carrier // frame.region i v} =>
    (⟨v.val,tower_ancestor_frame_nested state frame 1 i (by omega) (by omega) v.val v.property⟩ : {v : state.carrier // frame.region 1 v}))
    (markedLevelEntry (node.returnState state) p.val))

theorem selfcore_original_canonical_WHOLE_recovery_ALL_ordinary_stratum_words
    (levels : List SelfcoreLiteralMLevel) :
    ∀ (bounded : levels.length+1≤depth)
      (support : ∀ j,(before : j<levels.length) → levels[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (levels.length-j) (by omega) (by omega))
      (inner : SelfcoreNativeChainState (levels.length+1))
      (recovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m terminal least frame finalRegion (levels.length+1) (by omega) bounded) inner)
      (j : Nat) (before : j<levels.length),
    let package := selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion levels bounded support inner recovered
    (selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (levels.length-j) (by omega) (by omega)).map
      (fun a => Option.map (selfcoreWHOLEChainFixedPhysicalLabels levels inner package.fst).forward (package.snd.graph.forward a)) =
      (selfcoreFixedPhysicalOrdinaryWord levels inner.carrier j).map some := by
  induction levels with
  | nil => intro bounded support inner recovered j before; simp at before
  | cons level remaining ih =>
    intro bounded support inner recovered j before package
    simp only [List.length_cons] at bounded before
    have headEq : level=selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (remaining.length+1) (by omega) (by omega) := by
      exact support 0 (by simp)
    subst level
    let level := selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (remaining.length+1) (by omega) (by omega)
    let step := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered
    have tailSupport : ∀ j,(before : j<remaining.length) → remaining[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (remaining.length-j) (by omega) (by omega) := by
      intro j before
      have next := support (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using next
    let recursive := selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion remaining (by omega) tailSupport
      (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) step.snd
    cases j with
    | zero =>
      have order := selfcore_original_ancestor_WHOLE_recovered_map_ENTIRE_ordinary_pool_forward_order state loopless shape valid m marked marks terminal least frame finalRegion remaining bounded inner recovered tailSupport
      change (List.map (fun a => Option.map (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨step.fst,recursive.fst⟩).forward (recursive.snd.graph.forward a))
        (selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (remaining.length+1) (by omega) (by omega)))=_
      let node := selfcoreOriginalAncestorNode state frame (remaining.length+1) (by omega) (by omega)
      let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion (remaining.length+1) (by omega) (by omega)
      let ordinary := subtypeListing (markedLevelVertices (node.returnState state))
        (fun p => p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧ p≠markedLevelLabel (node.returnState state) none)
      let lift := Option.map (fun v : {v : state.carrier // frame.region (remaining.length+1) v} =>
        (⟨v.val,tower_ancestor_frame_nested state frame 1 (remaining.length+1) (by omega) (by omega) v.val v.property⟩ : {v : state.carrier // frame.region 1 v}))
      let f := fun p : {p : MarkedLevelVertex (node.returnState state) // p≠markedLevelLabel (node.returnState state) (node.returnState state).header ∧ p≠q ∧ p≠markedLevelLabel (node.returnState state) none} => lift (markedLevelEntry (node.returnState state) p.val)
      let g := fun a => Option.map (selfcoreWHOLEChainFixedPhysicalLabels (level::remaining) inner ⟨step.fst,recursive.fst⟩).forward (recursive.snd.graph.forward a)
      let slots : Fin level.size → SelfcoreFixedPhysicalChainCarrier remaining (Sum (Fin (level.size+1)) inner.carrier) := fun j => selfcoreFixedPhysicalSeedEmbedding remaining
        (Sum.inl (⟨j.val+1,by have bound := j.isLt; omega⟩ : Fin (level.size+1)))
      exact (List.map_map (g := g) (f := f) (l := ordinary.elements)).trans
        (order.trans (List.map_map (g := some) (f := slots) (l := (finListing level.size).elements)).symm)
    | succ j =>
      have tailOrder := ih (by omega) tailSupport (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) step.snd j (by omega)
      let labels := selfcoreActualMFixedPhysicalLabels level remaining inner step.fst
      let relabel := selfcoreFixedPhysicalChainSeedRelabel remaining labels
      have moved := congrArg (List.map (Option.map relabel.forward)) tailOrder
      have fixed := selfcore_fixed_physical_ordinary_word_ALL_seed_relabel remaining labels j
      have optional := congrArg (List.map some) fixed
      simp only [List.map_map] at optional

      have optionalNested := (List.map_map (g := Option.map relabel.forward) (f := some)
        (l := selfcoreFixedPhysicalOrdinaryWord remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst).carrier j)).trans optional
      have joined := moved.trans optionalNested
      simp only [List.length_cons,Nat.add_sub_add_right,selfcoreFixedPhysicalOrdinaryWord]
      change (selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (remaining.length-j) (by omega) (by omega)).map
        (fun a => Option.map ((selfcoreWHOLEChainFixedPhysicalLabels remaining
          (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst).trans relabel).forward (recursive.snd.graph.forward a)) =
        (selfcoreFixedPhysicalOrdinaryWord remaining (Sum (Fin (level.size+1)) inner.carrier) j).map some
      let raw := selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (remaining.length-j) (by omega) (by omega)
      let g : Option {v : state.carrier // frame.region 1 v} → Option (SelfcoreFixedPhysicalChainCarrier remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst).carrier) :=
        fun a => Option.map (selfcoreWHOLEChainFixedPhysicalLabels remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst).forward (recursive.snd.graph.forward a)
      change List.map (Option.map relabel.forward) (raw.map g)=_ at joined
      have fused := (List.map_map (g := Option.map relabel.forward) (f := g) (l := raw)).symm.trans joined
      have mapSame : raw.map (fun a => Option.map
          ((selfcoreWHOLEChainFixedPhysicalLabels remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst).trans relabel).forward
          (recursive.snd.graph.forward a)) = raw.map (fun a => Option.map relabel.forward (g a)) := by
        apply List.map_congr_left
        intro a _
        change Option.map (relabel.forward ∘ (selfcoreWHOLEChainFixedPhysicalLabels remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst).forward)
          (recursive.snd.graph.forward a)=Option.map relabel.forward (Option.map (selfcoreWHOLEChainFixedPhysicalLabels remaining (selfcoreLiteralNativeChainAdvance level remaining inner step.fst) recursive.fst).forward (recursive.snd.graph.forward a))
        exact (Option.map_map _ _ _).symm
      exact mapSame.trans fused
theorem selfcore_original_COMPLETE_SOURCE_ALL_ordinary_stratum_forward_words :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ (j : Nat) (before : j<levels.length),
    (selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (levels.length-j) (by omega)
      (by have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion; change j<_ at before; rw [count] at before; dsimp only [levels]; rw [count]; omega)).map
      (fun a => a.map (fun b => source.forward b.val)) =
      (selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map (fun a => some (Sum.inr a)) := by
  intro levels seed source j before
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
  have positive := selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion
  have bound : levels.length+1≤depth := by dsimp only [levels]; rw [count]; omega
  have support : ∀ j,(before : j<levels.length) → levels[j]'before=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion (levels.length-j) (by omega) (by omega) := by
    intro j before
    have sourceBound : j<depth-1 := by change j<_ at before; rw [count] at before; exact before
    have actual := selfcore_original_ancestor_NATIVE_M_list_ALL_exact_source_order state valid m marked terminal least frame finalRegion j sourceBound
    simpa only [levels,count] using actual
  let code := selfcoreOriginalCanonicalCompleteLiteralCode state loopless shape valid m marked marks terminal least frame finalRegion
  let recovered := selfcoreOriginalCanonicalCompleteRecoveredIso state loopless shape valid m marked marks terminal least frame finalRegion
  let body := selfcoreReturnIsoWholeBodyLabels recovered.graph recovered.fresh
  let labels := selfcoreWHOLEChainFixedPhysicalLabels levels seed code
  have order := selfcore_original_canonical_WHOLE_recovery_ALL_ordinary_stratum_words state loopless shape valid m marked marks terminal least frame finalRegion levels bound support seed
    (selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion) j before
  let raw := selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (levels.length-j) (by omega) (by omega)
  let target := fun a => Option.map labels.forward (recovered.graph.forward a)
  change raw.map target=(selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map some at order
  have coordinate : ∀ a : Option {v : state.carrier // frame.region 1 v},
      a.map (fun b => source.forward b.val)=Option.map Sum.inr (target a) := by
    intro a
    cases a with
    | none =>
      change none=Option.map Sum.inr (Option.map labels.forward (recovered.graph.forward none))
      rw [recovered.fresh]; rfl
    | some a =>
      have actual := selfcore_original_COMPLETE_SOURCE_ALL_first_region_coordinates state loopless shape valid m marked marks terminal least frame finalRegion a
      have old := selfcore_return_iso_WHOLE_body_ALL_forward_coordinates recovered.graph recovered.fresh a
      change some (source.forward a.val)=Option.map Sum.inr (Option.map labels.forward (recovered.graph.forward (some a)))
      rw [old]
      exact congrArg some actual
  let size := (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length
  let inject : SelfcoreFixedPhysicalChainCarrier levels seed.carrier → SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size := Sum.inr
  have moved := congrArg (List.map (Option.map inject)) order
  have joined := (List.map_map (g := Option.map inject) (f := target) (l := raw)).symm.trans moved
  have final := List.map_map (g := Option.map inject) (f := some) (l := selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j)
  exact (List.map_congr_left (fun a _ => coordinate a)).trans (joined.trans final)

theorem selfcore_original_COMPLETE_SOURCE_ALL_ordinary_stratum_backward_words :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ (j : Nat) (before : j<levels.length),
    (selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map (fun a => some (source.backward (Sum.inr a))) =
    (selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (levels.length-j) (by omega)
      (by have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion; change j<_ at before; rw [count] at before; dsimp only [levels]; rw [count]; omega)).map
      (Option.map Subtype.val) := by
  intro levels seed source j before
  have order := selfcore_original_COMPLETE_SOURCE_ALL_ordinary_stratum_forward_words state loopless shape valid m marked marks terminal least frame finalRegion j before
  have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion
  let raw := selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (levels.length-j) (by omega)
    (by dsimp only [levels]; rw [count]; change j<_ at before; rw [count] at before; omega)
  let write := fun a : Option {v : state.carrier // frame.region 1 v} => a.map (fun b => source.forward b.val)
  let size := (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length
  let slots : SelfcoreFixedPhysicalChainCarrier levels seed.carrier → Option (SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size) := fun a => some (Sum.inr a)
  change raw.map write=(selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map slots at order
  have moved := congrArg (List.map (Option.map source.backward)) order
  have restored : raw.map (fun a => Option.map source.backward (write a))=raw.map (Option.map Subtype.val) := by
    apply List.map_congr_left
    intro a _
    cases a with
    | none => rfl
    | some a => exact congrArg some (source.left_inverse a.val)
  have rawMapped := List.map_map (g := Option.map source.backward) (f := write) (l := raw)
  have slotMapped := List.map_map (g := Option.map source.backward) (f := slots) (l := selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j)
  exact slotMapped.symm.trans (moved.symm.trans (rawMapped.trans restored))

end
end ReducibleFlow.Formal

-- FR352: independent whole physical stocks, both allocation/SOURCE inverses, ALL graph edges.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_fixed_physical_chain_last_entries_seed
    (levels : List SelfcoreLiteralMLevel) {C : Type} (entries : Nat → C) (n : Nat) :
    selfcoreFixedPhysicalChainEntries levels entries (levels.length+n) = selfcoreFixedPhysicalSeedEmbedding levels (entries n) := by
  induction levels generalizing C n with
  | nil => simp only [List.length_nil,Nat.zero_add,selfcoreFixedPhysicalChainEntries,selfcoreFixedPhysicalSeedEmbedding]; rfl
  | cons level remaining ih =>
    let next := fun j => if j=0 then Sum.inl (⟨0,by omega⟩ : Fin (level.size+1)) else Sum.inr (entries (j-1))
    change selfcoreFixedPhysicalChainEntries remaining next (remaining.length+1+n)=_
    have same : remaining.length+1+n=remaining.length+(n+1) := by omega
    rw [same,ih]
    rfl
theorem selfcore_fixed_physical_chain_ENTIRE_stock_cover
    (levels : List SelfcoreLiteralMLevel) {C : Type} (entries : Nat → C)
    (a : SelfcoreFixedPhysicalChainCarrier levels C) :
    (∃ c : C, a=selfcoreFixedPhysicalSeedEmbedding levels c) ∨
    (∃ i,i<levels.length ∧ a=selfcoreFixedPhysicalChainEntries levels entries i) ∨
    (∃ j,j<levels.length ∧ a∈selfcoreFixedPhysicalOrdinaryWord levels C j) := by
  induction levels generalizing C with
  | nil => exact Or.inl ⟨a,rfl⟩
  | cons level remaining ih =>
    let next := fun j => if j=0 then Sum.inl (⟨0,by omega⟩ : Fin (level.size+1)) else Sum.inr (entries (j-1))
    rcases ih next a with ⟨c,same⟩ | ⟨i,before,same⟩ | ⟨j,before,member⟩
    · cases c with
      | inr c => exact Or.inl ⟨c,same⟩
      | inl q =>
        by_cases zero : q.val=0
        · right; left
          refine ⟨remaining.length,by simp,?_⟩
          have value : q=(⟨0,by omega⟩ : Fin (level.size+1)) := Fin.ext zero
          rw [value] at same
          have entry := selfcore_fixed_physical_chain_last_entries_seed remaining next 0
          simp only [Nat.add_zero] at entry
          exact same.trans entry.symm
        · right; right
          refine ⟨0,by simp,?_⟩
          let slot : Fin level.size := ⟨q.val-1,by have bound := q.isLt; omega⟩
          change a∈(finListing level.size).elements.map (fun j => selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl (⟨j.val+1,by have bound := j.isLt; omega⟩ : Fin (level.size+1))))
          refine List.mem_map.mpr ⟨slot,(finListing level.size).complete slot,?_⟩
          have value : (⟨slot.val+1,by have bound := slot.isLt; omega⟩ : Fin (level.size+1))=q := by apply Fin.ext; dsimp only [slot]; omega
          exact (congrArg (fun r => selfcoreFixedPhysicalSeedEmbedding remaining (Sum.inl r)) value).trans same.symm
    · right; left; exact ⟨i,by simp only [List.length_cons]; omega,same⟩
    · right; right; exact ⟨j+1,by simp only [List.length_cons]; omega,member⟩

-- An ordered stock pair is indexed before any graph map is used.
def selfcoreOrderedStockPair {A B : Type} (first : List A) (second : List B) (a : A) (b : B) : Prop :=
  ∃ n : Nat,first[n]?=some a ∧ second[n]?=some b

theorem selfcore_ordered_stock_pair_map_iff {A B : Type} (first : List A) (f : A → B) (a : A) (b : B) :
    selfcoreOrderedStockPair first (first.map f) a b ↔ a∈first ∧ f a=b := by
  constructor
  · rintro ⟨n,left,right⟩
    rw [List.getElem?_map,left] at right
    exact ⟨List.mem_of_getElem? left,Option.some.inj right⟩
  · rintro ⟨member,same⟩
    obtain ⟨n,bound,value⟩ := List.mem_iff_getElem.mp member
    refine ⟨n,?_,?_⟩
    · rw [List.getElem?_eq_getElem bound,value]
    · rw [List.getElem?_map,List.getElem?_eq_getElem bound,value,Option.map_some,same]
section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

noncomputable def selfcoreOriginalIndependentPhysicalStockRelation :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let ordinary := subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)
    state.carrier → SelfcoreFixedPhysicalOuterCarrier levels seed.carrier ordinary.elements.length → Prop := by
  intro levels seed ordinary v w
  let seedIso := selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion
  let seedBody := selfcoreReturnIsoWholeBodyLabels seedIso.graph seedIso.fresh
  exact
    (∃ q : {q : MarkedLevelVertex state // q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m},
      v=markedLevelEntry state q.val ∧ w=Sum.inl
        (⟨⟨((listingLabelIso ordinary).forward q).val+2,by have bound := ((listingLabelIso ordinary).forward q).isLt; omega⟩,by intro same; have value := congrArg Fin.val same; change ((listingLabelIso ordinary).forward q).val+2=1 at value; omega⟩ : {q : Fin (ordinary.elements.length+2) // q≠⟨1,by omega⟩})) ∨
    (∃ i,i≤depth ∧ v=frame.header i ∧ w=selfcoreFixedPhysicalOuterEntries levels seed.point ordinary.elements.length i) ∨
    (∃ j : Nat,∃ before : j<levels.length,∃ a : {v : state.carrier // frame.region 1 v},a.val=v ∧
      selfcoreOrderedStockPair
        (selfcoreOriginalAncestorOrdinaryBodyWord state m terminal least frame finalRegion (levels.length-j) (by omega)
          (by have count := selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length state valid m marked terminal least frame finalRegion; change j<_ at before; rw [count] at before; dsimp only [levels]; rw [count]; omega))
        ((selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map (fun b => some (Sum.inr b))) (some a) (some w)) ∨
    (∃ a : seed.carrier,v=(seedBody.backward a).val ∧ w=Sum.inr (selfcoreFixedPhysicalSeedEmbedding levels a))

theorem selfcore_original_independent_stock_relation_SOURCE_coordinate
    (v : state.carrier)
    (w : SelfcoreFixedPhysicalOuterCarrier
      (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion)
      (selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion).carrier
      (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length)
    (stock : selfcoreOriginalIndependentPhysicalStockRelation state loopless shape valid m marked marks terminal least frame finalRegion v w) :
    (selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion).forward v=w := by
  let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
  rcases stock with ⟨q,value,position⟩ | ⟨i,bound,value,position⟩ | ⟨j,before,a,value,pair⟩ | ⟨a,value,position⟩
  · subst v; subst w
    exact selfcore_original_COMPLETE_SOURCE_outer_ALL_ordinary_pool_coordinates state loopless shape valid m marked marks terminal least frame finalRegion q
  · subst v; subst w
    exact (selfcore_original_COMPLETE_SOURCE_fixed_allocation_ALL_owners_AND_entries state loopless shape valid m marked marks terminal least frame finalRegion).2.2 i bound
  · have order := selfcore_original_COMPLETE_SOURCE_ALL_ordinary_stratum_forward_words state loopless shape valid m marked marks terminal least frame finalRegion j before
    rw [← order] at pair
    have coordinate := (selfcore_ordered_stock_pair_map_iff _ _ _ _).mp pair
    exact (congrArg source.forward value).symm.trans (Option.some.inj coordinate.2)
  · subst v; subst w
    have back := selfcore_original_COMPLETE_SOURCE_ALL_terminal_region_backward_coordinates state loopless shape valid m marked marks terminal least frame finalRegion a
    exact (congrArg source.forward back).symm.trans (source.right_inverse _)
theorem selfcore_original_independent_stock_relation_ENTIRE_physical_cover :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let ordinary := subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)
    ∀ w : SelfcoreFixedPhysicalOuterCarrier levels seed.carrier ordinary.elements.length,
      ∃ v : state.carrier,selfcoreOriginalIndependentPhysicalStockRelation state loopless shape valid m marked marks terminal least frame finalRegion v w := by
  intro levels seed ordinary w
  have count := (selfcore_original_COMPLETE_SOURCE_fixed_allocation_ALL_owners_AND_entries state loopless shape valid m marked marks terminal least frame finalRegion).1
  change depth=levels.length+1 at count
  cases w with
  | inl q =>
    by_cases zero : q.val.val=0
    · refine ⟨state.header,Or.inr (Or.inl ⟨0,by omega,frame.initialHeader.symm,?_⟩)⟩
      change Sum.inl q=selfcoreFixedPhysicalOuterRoot levels seed.carrier ordinary.elements.length
      apply congrArg Sum.inl
      apply Subtype.ext
      exact Fin.ext zero
    · have notOne := q.property
      have different : q.val.val≠1 := fun same => notOne (Fin.ext same)
      let slot : Fin ordinary.elements.length := ⟨q.val.val-2,by have bound := q.val.isLt; omega⟩
      let original := (listingLabelIso ordinary).backward slot
      refine ⟨markedLevelEntry state original.val,Or.inl ⟨original,rfl,?_⟩⟩
      have label : (listingLabelIso ordinary).forward original=slot := (listingLabelIso ordinary).right_inverse slot
      have labelValue := congrArg Fin.val label
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Fin.ext
      dsimp only [slot] at labelValue
      change q.val.val=((listingLabelIso ordinary).forward original).val+2
      omega
  | inr b =>
    rcases selfcore_fixed_physical_chain_ENTIRE_stock_cover levels (fun _ => seed.point) b with ⟨c,same⟩ | ⟨i,before,same⟩ | ⟨j,before,member⟩
    · let seedIso := selfcoreOriginalCanonicalCompleteSeedIso state loopless shape valid m marked marks terminal least frame finalRegion
      let seedBody := selfcoreReturnIsoWholeBodyLabels seedIso.graph seedIso.fresh
      exact ⟨(seedBody.backward c).val,Or.inr (Or.inr (Or.inr ⟨c,rfl,congrArg Sum.inr same⟩))⟩
    · refine ⟨frame.header (i+1),Or.inr (Or.inl ⟨i+1,by omega,rfl,?_⟩)⟩
      exact congrArg Sum.inr same
    · have order := selfcore_original_COMPLETE_SOURCE_ALL_ordinary_stratum_forward_words state loopless shape valid m marked marks terminal least frame finalRegion j before
      have target : some (Sum.inr b : SelfcoreFixedPhysicalOuterCarrier levels seed.carrier ordinary.elements.length)∈(selfcoreFixedPhysicalOrdinaryWord levels seed.carrier j).map (fun b => some (Sum.inr b)) := List.mem_map.mpr ⟨b,member,rfl⟩
      rw [← order] at target
      obtain ⟨a,inside,coordinate⟩ := List.mem_map.mp target
      cases a with
      | none => cases coordinate
      | some a =>
        refine ⟨a.val,Or.inr (Or.inr (Or.inl ⟨j,before,a,rfl,?_⟩))⟩
        rw [← order]
        exact (selfcore_ordered_stock_pair_map_iff _ _ _ _).mpr ⟨inside,coordinate⟩

noncomputable def selfcoreOriginalIndependentPhysicalStockAllocation :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length
    SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size → state.carrier := by
  intro levels seed size w
  exact Classical.choose (selfcore_original_independent_stock_relation_ENTIRE_physical_cover state loopless shape valid m marked marks terminal least frame finalRegion w)

theorem selfcore_original_WHOLE_independent_stock_allocation_SOURCE_TWO_inverses :
    let allocation := selfcoreOriginalIndependentPhysicalStockAllocation state loopless shape valid m marked marks terminal least frame finalRegion
    let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
    (∀ v : state.carrier,allocation (source.forward v)=v) ∧
    (∀ w,source.forward (allocation w)=w) := by
  intro allocation source
  have coordinate : ∀ w,source.forward (allocation w)=w := by
    intro w
    exact selfcore_original_independent_stock_relation_SOURCE_coordinate state loopless shape valid m marked marks terminal least frame finalRegion _ w
      (Classical.choose_spec (selfcore_original_independent_stock_relation_ENTIRE_physical_cover state loopless shape valid m marked marks terminal least frame finalRegion w))
  refine ⟨?_,coordinate⟩
  intro v
  have mapped := congrArg source.backward (coordinate (source.forward v))
  exact (source.left_inverse (allocation (source.forward v))).symm.trans (mapped.trans (source.left_inverse v))

theorem selfcore_original_WHOLE_independent_stock_allocation_SOURCE_ALL_graph_edges :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length
    let written := selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode state loopless shape valid m marked marks terminal least frame finalRegion
    let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels levels seed size).forward written
    let graph := selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size decoded.fst decoded.snd
    let allocation := selfcoreOriginalIndependentPhysicalStockAllocation state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ a b : SelfcoreFixedPhysicalOuterCarrier levels seed.carrier size,
      state.relation (allocation a) (allocation b) ↔ graph.val a b := by
  intro levels seed size written decoded graph allocation a b
  let source := selfcoreOriginalCanonicalCompleteSOURCEFixedPhysicalGraphIso state loopless shape valid m marked marks terminal least frame finalRegion
  have edges := source.edge_iff (allocation a) (allocation b)
  have inverse := (selfcore_original_WHOLE_independent_stock_allocation_SOURCE_TWO_inverses state loopless shape valid m marked marks terminal least frame finalRegion).2
  rw [inverse a,inverse b] at edges
  exact edges

end
end ReducibleFlow.Formal

-- FR353: exact entire SOURCE payload recovery at independent original stocks.
namespace ReducibleFlow.Formal
open Classical
section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

theorem selfcore_original_independent_stock_relation_iff_allocated_vertex :
    let allocation := selfcoreOriginalIndependentPhysicalStockAllocation state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ v w, selfcoreOriginalIndependentPhysicalStockRelation state loopless shape valid m marked marks terminal least frame finalRegion v w ↔ allocation w=v := by
  intro allocation v w
  constructor
  · intro member
    have coordinate := selfcore_original_independent_stock_relation_SOURCE_coordinate state loopless shape valid m marked marks terminal least frame finalRegion v w member
    have inverse := (selfcore_original_WHOLE_independent_stock_allocation_SOURCE_TWO_inverses state loopless shape valid m marked marks terminal least frame finalRegion).1 v
    exact (congrArg allocation coordinate).symm.trans inverse
  · intro same
    have member := Classical.choose_spec (selfcore_original_independent_stock_relation_ENTIRE_physical_cover state loopless shape valid m marked marks terminal least frame finalRegion w)
    change selfcoreOriginalIndependentPhysicalStockRelation state loopless shape valid m marked marks terminal least frame finalRegion (allocation w) w at member
    exact same ▸ member

theorem selfcore_original_WHOLE_stock_SOURCE_payload_recovery_iff :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length
    let written := selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode state loopless shape valid m marked marks terminal least frame finalRegion
    let allocation := selfcoreOriginalIndependentPhysicalStockAllocation state loopless shape valid m marked marks terminal least frame finalRegion
    ∀ candidate : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreNativeSeedAlignedWholeSourceCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)),
      let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels levels seed size).forward candidate
      (∀ a b, state.relation (allocation a) (allocation b) ↔
        (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size decoded.fst decoded.snd).val a b) ↔ candidate=written := by
  intro levels seed size written allocation candidate decoded
  have canonical := selfcore_original_WHOLE_independent_stock_allocation_SOURCE_ALL_graph_edges state loopless shape valid m marked marks terminal least frame finalRegion
  constructor
  · intro reconstructed
    apply selfcore_SOURCE_aligned_WHOLE_seed_fixed_physical_graph_map_ENTIRE_payload_injective levels seed size candidate written
    funext a b
    apply propext
    exact (reconstructed a b).symm.trans (canonical a b)
  · intro same
    cases same
    exact canonical

theorem selfcore_original_WHOLE_stock_SOURCE_payload_exists_unique :
    let levels := selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion
    let seed := selfcoreOriginalCanonicalCompleteSeed state loopless shape valid m marked marks terminal least frame finalRegion
    let size := (subtypeListing (markedLevelVertices state) (fun q => q≠markedLevelLabel state state.header ∧ q≠markedLevelLabel state m)).elements.length
    let allocation := selfcoreOriginalIndependentPhysicalStockAllocation state loopless shape valid m marked marks terminal least frame finalRegion
    ∃ candidate : (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩) ×
      SelfcoreNativeSeedAlignedWholeSourceCode levels seed
        (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)),
      let decoded := (selfcoreSourceNativeWHOLEOuterSeedCodeLabels levels seed size).forward candidate
      (∀ a b, state.relation (allocation a) (allocation b) ↔
        (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size decoded.fst decoded.snd).val a b) ∧
      ∀ other, (∀ a b, state.relation (allocation a) (allocation b) ↔
        (selfcoreNativeWholeSeedFixedPhysicalGraphMap levels seed size
          ((selfcoreSourceNativeWHOLEOuterSeedCodeLabels levels seed size).forward other).fst
          ((selfcoreSourceNativeWHOLEOuterSeedCodeLabels levels seed size).forward other).snd).val a b) → other=candidate := by
  intro levels seed size allocation
  refine ⟨selfcoreOriginalCanonicalCompleteAlignedOuterSourceCode state loopless shape valid m marked marks terminal least frame finalRegion, ?_, ?_⟩
  · exact selfcore_original_WHOLE_independent_stock_allocation_SOURCE_ALL_graph_edges state loopless shape valid m marked marks terminal least frame finalRegion
  · intro candidate reconstructs
    exact (selfcore_original_WHOLE_stock_SOURCE_payload_recovery_iff state loopless shape valid m marked marks terminal least frame finalRegion candidate).mp reconstructs
end
end ReducibleFlow.Formal

-- Exact terminal listing transport through actual generated-package recovery.
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_option_survivor_listing_ENTIRE_some_word {A : Type} (vertices : FiniteListing A) :
    (subtypeListing (optionListing vertices) (fun a => a≠none)).elements.map Subtype.val=vertices.elements.map some := by
  rw [show (subtypeListing (optionListing vertices) (fun a => a≠none)).elements=
      subtypeVertices (fun a => a≠none) (optionListing vertices).elements from
      uniqueList_eq_of_nodup (subtypeVertices_nodup _ (optionListing vertices).nodup)]
  rw [subtypeVertices_values,selfcore_ordered_option_listing_exact]
  simp

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (m : state.carrier)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (node : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m node.region node.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (region : frame.region depth=node.region)

end
end ReducibleFlow.Formal
