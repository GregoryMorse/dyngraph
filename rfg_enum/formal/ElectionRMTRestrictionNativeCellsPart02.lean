module
public import EquivariantElectionSCCAssembly
public import ElectionRMTRestrictionNativeCellsPart01
import all ElectionRMTRestrictionNativeCellsPart01

@[expose] public section

set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH actual independent covariant complete boundary WORD / injective
finite physical function maps, at EVERY original signed phase. -/
noncomputable def electionRMTActualCovariantBoundaryFunctionLabels {V : Type}
    (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) :
    LabelIso (ElectionRMTCovariantBoundaryWord permutation n phase)
      {value : ElectionSPActualEquivariantFunction (electionRMTBoundaryCompensatedIndexLabels n phase) permutation //
        ∀ a b,value.val a=value.val b→a=b} :=
  (restrictedLabelIso (electionRMTBoundaryWordInjectiveTupleLabels V n)
    (fun boundary => ∀ i,permutation.forward (boundary.val ((electionRMTBoundaryWordPositionLabels n).backward i))=
      boundary.val ((electionRMTBoundaryWordPositionLabels n).backward ((electionRMTBoundaryCompensatedIndexLabels n phase).forward i)))
    (fun tuple => ∀ i,tuple.val ((electionRMTBoundaryCompensatedIndexLabels n phase).forward i)=permutation.forward (tuple.val i))
    (fun _boundary => ⟨fun covariant i => (covariant i).symm,fun covariant i => (covariant i).symm⟩)).trans
      (electionRMTInjectiveCovariantTupleFunctionLabels (n+2) (electionRMTBoundaryCompensatedIndexLabels n phase) permutation)

/-- BOTH ENTIRE original covariant complete physical boundary WORD /
independent injective selection of actual physical sigma cycles having exact
source periods and EVERY physical phase. No boundary grammar is assumed. -/
noncomputable def electionRMTActualBoundarySelectedCyclePhaseLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) :
    LabelIso (ElectionRMTCovariantBoundaryWord permutation n phase)
      (ElectionRMTSelectedCyclePhysicalPhases (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) vertices permutation) :=
  (electionRMTActualCovariantBoundaryFunctionLabels permutation n phase).trans
    (electionRMTInjectiveEquivariantSelectedCycleLabels (finListing (n+2))
      (electionRMTBoundaryCompensatedIndexLabels n phase) vertices permutation)

abbrev ElectionRMTFiniteInjectiveFunction (A B : Type) :=
  {value : A→B // ∀ a b,value a=value b→a=b}

noncomputable def electionRMTFiniteInjectiveFunctionListing {A B : Type}
    (source : FiniteListing A) (target : FiniteListing B) : FiniteListing (ElectionRMTFiniteInjectiveFunction A B) :=
  subtypeListing (generalPiListing source (fun _ => target)) _

/-- BOTH arbitrary finite injective functions / literal injective physical
tuples. Domain labels are independent and contribute no extra multiplicity. -/
noncomputable def electionRMTFiniteInjectiveFunctionTupleLabels {A B : Type} (source : FiniteListing A) :
    LabelIso (ElectionRMTFiniteInjectiveFunction A B) (ElectionSPInjectivePhysicalTuple B source.elements.length) where
  forward value := ⟨fun i => value.val ((listingLabelIso source).backward i),fun _i _j same =>
    label_iso_backward_injective (listingLabelIso source) (value.property _ _ same)⟩
  backward value := ⟨fun i => value.val ((listingLabelIso source).forward i),fun _i _j same =>
    label_iso_injective (listingLabelIso source) (value.property _ _ same)⟩
  left_inverse value := Subtype.ext (funext (fun i => congrArg value.val ((listingLabelIso source).left_inverse i)))
  right_inverse value := Subtype.ext (funext (fun i => congrArg value.val ((listingLabelIso source).right_inverse i)))

theorem election_rmt_boundary_cycles_ENTIRE_finite_injective_FUNCTION_FALLING_count {A B : Type}
    (source : FiniteListing A) (target : FiniteListing B) :
    finiteCardinality ⟨electionRMTFiniteInjectiveFunctionListing source target⟩=
      electionSPFallingPhysicalChoices target.elements.length source.elements.length := by
  let labels := electionRMTFiniteInjectiveFunctionTupleLabels (B:=B) source
  exact (cardinality_bijection _ ⟨electionSPInjectivePhysicalTupleListing target source.elements.length⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (election_sp_cycle_owner_ENTIRE_injective_actual_joint_FALLING_count target source.elements.length)

/-- Period-class-preserving injections. Source classes are bounded finite
indices; target periods stay genuine unrestricted natural numbers. -/
abbrev ElectionRMTClassPreservingInjection {A B : Type} {bound : Nat}
    (sourceClass : A→Fin (bound+1)) (targetClass : B→Nat) :=
  {value : A→B // (∀ a b,value a=value b→a=b) ∧ ∀ a,targetClass (value a)=(sourceClass a).val}

abbrev ElectionRMTClassFiberInjection {A B : Type} {bound : Nat}
    (sourceClass : A→Fin (bound+1)) (targetClass : B→Nat) (k : Fin (bound+1)) :=
  ElectionRMTFiniteInjectiveFunction {a : A // sourceClass a=k} {b : B // targetClass b=k.val}

/-- Physical value does not change when an equal finite class index is
transported. This is the dependent-coordinate equality needed by BOTH maps. -/
theorem election_rmt_boundary_cycles_ENTIRE_class_fiber_same_physical_value {A B : Type} {bound : Nat}
    (sourceClass : A→Fin (bound+1)) (targetClass : B→Nat)
    (data : (k : Fin (bound+1))→ElectionRMTClassFiberInjection sourceClass targetClass k)
    (a : A) (k : Fin (bound+1)) (same : sourceClass a=k) :
    ((data (sourceClass a)).val ⟨a,rfl⟩).val=((data k).val ⟨a,same⟩).val := by
  cases same;rfl

/-- BOTH class-preserving injections / independent within-class injections.
Distinct period classes cannot collide, and injectivity within EVERY class
remains mandatory (including multiple physical fixed boundary vertices). -/
def electionRMTClassPreservingInjectionFiberLabels {A B : Type} {bound : Nat}
    (sourceClass : A→Fin (bound+1)) (targetClass : B→Nat) :
    LabelIso (ElectionRMTClassPreservingInjection sourceClass targetClass)
      ((k : Fin (bound+1))→ElectionRMTClassFiberInjection sourceClass targetClass k) where
  forward value k :=
    ⟨fun a => ⟨value.val a.val,(value.property.2 a.val).trans (congrArg Fin.val a.property)⟩,
      fun a b same => Subtype.ext (value.property.1 a.val b.val (congrArg Subtype.val same))⟩
  backward data := by
    let value := fun a => ((data (sourceClass a)).val ⟨a,rfl⟩).val
    refine ⟨value,?_,?_⟩
    · intro a b same
      have classes : sourceClass a=sourceClass b := Fin.ext
        (((data (sourceClass a)).val ⟨a,rfl⟩).property.symm.trans
          ((congrArg targetClass same).trans ((data (sourceClass b)).val ⟨b,rfl⟩).property))
      have physical : (data (sourceClass a)).val ⟨a,rfl⟩=
          (data (sourceClass a)).val ⟨b,classes.symm⟩ := Subtype.ext
        (same.trans (election_rmt_boundary_cycles_ENTIRE_class_fiber_same_physical_value sourceClass targetClass data b _ classes.symm))
      exact congrArg Subtype.val ((data (sourceClass a)).property _ _ physical)
    · intro a
      exact ((data (sourceClass a)).val ⟨a,rfl⟩).property
  left_inverse value := Subtype.ext rfl
  right_inverse data := by
    funext k
    apply Subtype.ext
    funext a
    apply Subtype.ext
    exact election_rmt_boundary_cycles_ENTIRE_class_fiber_same_physical_value sourceClass targetClass data a.val k a.property

noncomputable def electionRMTClassPreservingInjectionListing {A B : Type} {bound : Nat}
    (source : FiniteListing A) (target : FiniteListing B) (sourceClass : A→Fin (bound+1)) (targetClass : B→Nat) :=
  subtypeListing (generalPiListing source (fun _ => target))
    (fun value => (∀ a b,value a=value b→a=b) ∧ ∀ a,targetClass (value a)=(sourceClass a).val)

noncomputable def electionRMTClassFiberInjectionListing {A B : Type} {bound : Nat}
    (source : FiniteListing A) (target : FiniteListing B) (sourceClass : A→Fin (bound+1)) (targetClass : B→Nat)
    (k : Fin (bound+1)) :=
  electionRMTFiniteInjectiveFunctionListing (tagFiberListing source sourceClass k) (tagFiberListing target targetClass k.val)

/-- Exact independent class-preserving injection count is the PRODUCT of
actual per-class FALLING factors. Target classes outside the source bound
are correctly excluded by class preservation, never by an extra premise. -/
theorem election_rmt_boundary_cycles_ENTIRE_class_preserving_INJECTION_FALLING_PRODUCT {A B : Type} {bound : Nat}
    (source : FiniteListing A) (target : FiniteListing B) (sourceClass : A→Fin (bound+1)) (targetClass : B→Nat) :
    finiteCardinality ⟨electionRMTClassPreservingInjectionListing source target sourceClass targetClass⟩=
      ((finListing (bound+1)).elements.map (fun k => electionSPFallingPhysicalChoices
        (tagFiberListing target targetClass k.val).elements.length (tagFiberListing source sourceClass k).elements.length)).prod := by
  let labels := electionRMTClassPreservingInjectionFiberLabels sourceClass targetClass
  let fibers := electionRMTClassFiberInjectionListing source target sourceClass targetClass
  let listing := generalPiListing (finListing (bound+1)) fibers
  refine (cardinality_bijection _ ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    ((cardinality_pi_general (finListing (bound+1)) (fun k => ⟨fibers k⟩) ⟨listing⟩).trans ?_)
  apply congrArg List.prod
  apply List.map_congr_left
  intro k _
  exact election_rmt_boundary_cycles_ENTIRE_finite_injective_FUNCTION_FALLING_count
    (tagFiberListing source sourceClass k) (tagFiberListing target targetClass k.val)

/-- Bounded index of EVERY actual source-cycle period. The bound is
DERIVED from its original finite carrier, not a period cutoff assumption. -/
noncomputable def electionRMTSourceCyclePeriodClass {U : Type} (inputs : FiniteListing U) (first : LabelIso U U)
    (orbit : PermutationOrbit first) : Fin (inputs.elements.length+1) :=
  ⟨finiteOrbitPeriod inputs first orbit,Nat.lt_succ_of_le (finite_orbit_period_bounded inputs first orbit)⟩

/-- BOTH independent period-matched actual-cycle selections / genuine
period-class-preserving injections; EVERY selected actual cycle is retained. -/
def electionRMTPeriodCycleSelectionClassInjectionLabels {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) :
    LabelIso (ElectionRMTPeriodPreservingCycleSelection inputs first targets second)
      (ElectionRMTClassPreservingInjection (electionRMTSourceCyclePeriodClass inputs first) (finiteOrbitPeriod targets second)) where
  forward selection := ⟨selection.cycle,selection.injective,selection.period⟩
  backward value := {cycle:=value.val,injective:=value.property.1,period:=value.property.2}
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def electionRMTPeriodPreservingCycleSelectionListing {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) :
    FiniteListing (ElectionRMTPeriodPreservingCycleSelection inputs first targets second) :=
  listingViaLabels (electionRMTPeriodCycleSelectionClassInjectionLabels inputs first targets second)
    (electionRMTClassPreservingInjectionListing (permutationOrbitListing inputs first) (permutationOrbitListing targets second)
      (electionRMTSourceCyclePeriodClass inputs first) (finiteOrbitPeriod targets second))

/-- Each actual period fiber has exactly its original cycle inventory
multiplicity. Period and orbit-cardinality descriptions agree kernel-wise. -/
theorem election_rmt_boundary_cycles_ENTIRE_actual_period_fiber_length_IS_inventory {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (length : Nat) :
    (tagFiberListing (permutationOrbitListing vertices permutation) (finiteOrbitPeriod vertices permutation) length).elements.length=
      PermutationOrbitInventory vertices permutation length := by
  let listing := tagFiberListing (permutationOrbitListing vertices permutation) (finiteOrbitPeriod vertices permutation) length
  have ones := sum_map_constant listing.elements (1 : Nat)
  rw [Nat.mul_one] at ones
  refine ones.symm.trans ?_
  refine (weighted_subtype_sum (permutationOrbitListing vertices permutation)
    (fun orbit => finiteOrbitPeriod vertices permutation orbit=length) (fun _ => (1 : Nat))).trans ?_
  unfold PermutationOrbitInventory
  apply congrArg List.sum
  apply List.map_congr_left
  intro orbit _
  rw [finite_orbit_length_eq_period]

theorem election_rmt_boundary_cycles_ENTIRE_source_period_class_fiber_length_IS_inventory {U : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (k : Fin (inputs.elements.length+1)) :
    (tagFiberListing (permutationOrbitListing inputs first) (electionRMTSourceCyclePeriodClass inputs first) k).elements.length=
      PermutationOrbitInventory inputs first k.val := by
  let labels : LabelIso {orbit : PermutationOrbit first // electionRMTSourceCyclePeriodClass inputs first orbit=k}
      {orbit : PermutationOrbit first // finiteOrbitPeriod inputs first orbit=k.val} := {
    forward orbit := ⟨orbit.val,congrArg Fin.val orbit.property⟩
    backward orbit := ⟨orbit.val,Fin.ext orbit.property⟩
    left_inverse _ := Subtype.ext rfl
    right_inverse _ := Subtype.ext rfl }
  exact (bijection_listing_length
    (tagFiberListing (permutationOrbitListing inputs first) (electionRMTSourceCyclePeriodClass inputs first) k)
    (tagFiberListing (permutationOrbitListing inputs first) (finiteOrbitPeriod inputs first) k.val)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (election_rmt_boundary_cycles_ENTIRE_actual_period_fiber_length_IS_inventory inputs first k.val)

/-- Exact ALL-order physical cycle-selection count is the PRODUCT of
original cycle-inventory FALLING factors. Distinct physical fixed vertices
and all repeated equal-length cycles are counted injectively. -/
theorem election_rmt_boundary_cycles_ENTIRE_period_preserving_CYCLE_SELECTION_FALLING_PRODUCT {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) :
    finiteCardinality ⟨electionRMTPeriodPreservingCycleSelectionListing inputs first targets second⟩=
      ((finListing (inputs.elements.length+1)).elements.map (fun k =>
        electionSPFallingPhysicalChoices (PermutationOrbitInventory targets second k.val)
          (PermutationOrbitInventory inputs first k.val))).prod := by
  let labels := electionRMTPeriodCycleSelectionClassInjectionLabels inputs first targets second
  let target := electionRMTClassPreservingInjectionListing (permutationOrbitListing inputs first)
    (permutationOrbitListing targets second) (electionRMTSourceCyclePeriodClass inputs first) (finiteOrbitPeriod targets second)
  refine (cardinality_bijection _ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    ((election_rmt_boundary_cycles_ENTIRE_class_preserving_INJECTION_FALLING_PRODUCT (permutationOrbitListing inputs first)
      (permutationOrbitListing targets second) (electionRMTSourceCyclePeriodClass inputs first) (finiteOrbitPeriod targets second)).trans ?_)
  apply congrArg List.prod
  apply List.map_congr_left
  intro k _
  rw [election_rmt_boundary_cycles_ENTIRE_actual_period_fiber_length_IS_inventory,
    election_rmt_boundary_cycles_ENTIRE_source_period_class_fiber_length_IS_inventory]

/-- Each selected source cycle has every actual physical target phase,
whose number is the DERIVED original source period. -/
noncomputable def electionRMTSelectedCyclePhysicalPhaseListing {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V)
    (selection : ElectionRMTPeriodPreservingCycleSelection inputs first targets second) :=
  generalPiListing (permutationOrbitListing inputs first) (fun orbit => orbitVertexFiberListing targets second (selection.cycle orbit))

theorem election_rmt_boundary_cycles_ENTIRE_selected_actual_PHASE_PRODUCT {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V)
    (selection : ElectionRMTPeriodPreservingCycleSelection inputs first targets second) :
    finiteCardinality ⟨electionRMTSelectedCyclePhysicalPhaseListing inputs first targets second selection⟩=
      ((permutationOrbitListing inputs first).elements.map (finiteOrbitPeriod inputs first)).prod := by
  refine (cardinality_pi_general (permutationOrbitListing inputs first)
    (fun orbit => ⟨orbitVertexFiberListing targets second (selection.cycle orbit)⟩) _).trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact (finite_orbit_length_eq_period targets second (selection.cycle orbit)).trans (selection.period orbit)

noncomputable def electionRMTSelectedCyclePhysicalPhasesListing {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) :
    FiniteListing (ElectionRMTSelectedCyclePhysicalPhases inputs first targets second) :=
  sigmaListing (electionRMTPeriodPreservingCycleSelectionListing inputs first targets second)
    (electionRMTSelectedCyclePhysicalPhaseListing inputs first targets second)

/-- ENTIRE injective covariant physical placement count: exact inventory
FALLING selection product times every genuine source-cycle physical PHASE.
No boundary-word or cycle-selection grammar is supplied as a hypothesis. -/
theorem election_rmt_boundary_cycles_ENTIRE_ALL_selected_cycle_PHASE_FALLING_count {U V : Type}
    (inputs : FiniteListing U) (first : LabelIso U U) (targets : FiniteListing V) (second : LabelIso V V) :
    finiteCardinality ⟨electionRMTSelectedCyclePhysicalPhasesListing inputs first targets second⟩=
      (((finListing (inputs.elements.length+1)).elements.map (fun k =>
        electionSPFallingPhysicalChoices (PermutationOrbitInventory targets second k.val)
          (PermutationOrbitInventory inputs first k.val))).prod)*
      ((permutationOrbitListing inputs first).elements.map (finiteOrbitPeriod inputs first)).prod := by
  rw [cardinality_sigma (electionRMTPeriodPreservingCycleSelectionListing inputs first targets second)
    (fun selection => ⟨electionRMTSelectedCyclePhysicalPhaseListing inputs first targets second selection⟩)]
  have rows := congrArg List.sum (List.map_congr_left (fun selection _ =>
    election_rmt_boundary_cycles_ENTIRE_selected_actual_PHASE_PRODUCT inputs first targets second selection)
      (l := (electionRMTPeriodPreservingCycleSelectionListing inputs first targets second).elements))
  refine rows.trans ((sum_map_constant _ _).trans ?_)
  have selections := (cardinality_from_listing _ (electionRMTPeriodPreservingCycleSelectionListing inputs first targets second)).symm.trans
    (election_rmt_boundary_cycles_ENTIRE_period_preserving_CYCLE_SELECTION_FALLING_PRODUCT inputs first targets second)
  exact congrArg (fun count => count*((permutationOrbitListing inputs first).elements.map (finiteOrbitPeriod inputs first)).prod) selections

/-- ENTIRE original independent complete boundary WORD count at EVERY
signed phase is its DERIVED exact cycle-inventory FALLING/physical-phase
factor. All pole/joint physical labels stay distinct, including TWO fixed poles. -/
theorem election_rmt_boundary_cycles_ENTIRE_original_COVARIANT_BOUNDARY_WORD_count_IS_PHASE_FALLING {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCovariantBoundaryWordListing vertices permutation n phase⟩=
      (((finListing (n+3)).elements.map (fun k =>
        electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation k.val)
          (PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k.val))).prod)*
      ((permutationOrbitListing (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase)).elements.map
        (finiteOrbitPeriod (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase))).prod := by
  let labels := electionRMTActualBoundarySelectedCyclePhaseLabels vertices permutation n phase
  refine (cardinality_bijection _ ⟨electionRMTSelectedCyclePhysicalPhasesListing (finListing (n+2))
    (electionRMTBoundaryCompensatedIndexLabels n phase) vertices permutation⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans ?_
  have count := election_rmt_boundary_cycles_ENTIRE_ALL_selected_cycle_PHASE_FALLING_count (finListing (n+2))
    (electionRMTBoundaryCompensatedIndexLabels n phase) vertices permutation
  have ranges := congrArg (fun size : Nat =>
    ((finListing (size+1)).elements.map (fun k =>
      electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation k.val)
        (PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k.val))).prod)
    (fin_listing_length (n+2))
  exact count.trans (congrArg (fun choices => choices*
    ((permutationOrbitListing (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase)).elements.map
      (finiteOrbitPeriod (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase))).prod) ranges)


/-- BOTH original signed fixed-frame / independent injective physical
boundary-cycle selections, ALL boundary phases and EVERY actual remaining-cycle
owner-return phase maps. Complete physical allocation recovery is retained. -/
noncomputable def electionRMTOriginalSignedFrameBoundarySelectedCyclesOwnerReturnPhaseLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaFrame permutation (n+2) phase)
      (Sigma (fun choices : ElectionRMTSelectedCyclePhysicalPhases (finListing (n+2))
          (electionRMTBoundaryCompensatedIndexLabels n phase) vertices permutation =>
        ElectionRMTBoundaryOwnerReturnPhases vertices permutation phase
          ((electionRMTActualBoundarySelectedCyclePhaseLabels vertices permutation n phase).backward choices))) :=
  let boundary := electionRMTActualBoundarySelectedCyclePhaseLabels vertices permutation n phase
  let fiber := fun b : ElectionRMTCovariantBoundaryWord permutation n phase => ElectionRMTBoundaryOwnerReturnPhases vertices permutation phase b
  (electionRMTOriginalSignedFrameBoundaryOwnerReturnPhaseLabels vertices permutation n positive phase).trans
    ((fiberwiseLabelIso (fun b => fiberEqualityLabels fiber (boundary.left_inverse b).symm)).trans
      (dependentSigmaReindexLabels boundary (fun choices => fiber (boundary.backward choices))))

/-- Literal independent cycle-selection/physical-phase/owner-return listing;
all complements are the actual original physical complements recovered by
BOTH proved boundary maps. -/
noncomputable def electionRMTIndependentBoundarySelectedCycleOwnerFrameListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) :=
  sigmaListing (electionRMTSelectedCyclePhysicalPhasesListing (finListing (n+2))
    (electionRMTBoundaryCompensatedIndexLabels n phase) vertices permutation) (fun choices =>
      electionRMTBoundaryOwnerReturnPhasesListing vertices permutation phase
        ((electionRMTActualBoundarySelectedCyclePhaseLabels vertices permutation n phase).backward choices))


/-- ENTIRE all-order original signed SOURCE Gamma/native-weighted count
on independent distinct period-matched actual boundary cycles, EVERY physical
boundary phase and EVERY actual owner-return phase. COMPLETE original native
WORD/final gate, actual private profiles and Gamma period modes persist.
The proved boundary falling factor cannot replace weighted profile grouping. -/
theorem election_rmt_boundary_cycles_ENTIRE_original_SIGNED_SOURCE_count_IS_selected_BOUNDARY_CYCLES_PHASES_OWNER_RETURNS_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    let labels := electionRMTOriginalSignedFrameBoundarySelectedCyclesOwnerReturnPhaseLabels vertices permutation n positive phase
    let weight := fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation (n+2) phase =>
      ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
        ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
          let matching := electionRMTSignedGammaReturnMatching permutation phase frame
          let indices := electionRMTCyclicGammaSlotListing frame.val.snd
          let points := electionRMTCyclicGammaCellListing
            (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
            (permutationOrbitRepresentative matching.slots orbit)
          electionSPNumericGammaEvaluator (actualPermutationNumericProfile points
            (electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
              (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit))
            (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod indices matching.slots orbit)) (codes.val orbit))).prod)).sum
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      ((electionRMTIndependentBoundarySelectedCycleOwnerFrameListing vertices permutation n phase).elements.map
        (fun word => weight (labels.backward word))).sum := by
  dsimp only
  refine (election_rmt_word_action_ENTIRE_original_SIGNED_SOURCE_actual_FRAME_WORD_SUM_PHASE_PERIOD_Gamma_PRODUCT
    vertices permutation (n+2) phase).trans ?_
  let labels := electionRMTOriginalSignedFrameBoundarySelectedCyclesOwnerReturnPhaseLabels vertices permutation n positive phase
  let original := electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) phase
  let independent := electionRMTIndependentBoundarySelectedCycleOwnerFrameListing vertices permutation n phase
  have unique : (independent.elements.map labels.backward).Nodup :=
    List.Pairwise.map labels.backward (fun a b different same => different (label_iso_backward_injective labels same)) independent.nodup
  have order : original.elements.Perm (independent.elements.map labels.backward) :=
    (List.perm_ext_iff_of_nodup original.nodup unique).mpr (by
      intro frame
      constructor
      · intro _
        exact List.mem_map.mpr ⟨labels.forward frame,independent.complete _,labels.left_inverse frame⟩
      · intro _
        exact original.complete frame)
  exact ((order.map _).sum_nat).trans (by rw [List.map_map];rfl)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH complete boundary-index/complement physical coordinate maps. Its
forward map includes every literal original boundary and private vertex. -/
noncomputable def electionRMTBoundaryComplementPhysicalLabels {V : Type}
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    LabelIso (Sum (Fin (n+2)) {v : V // ∀ p,v≠boundary.val.val p}) V :=
  (sumLabelIso (electionRMTBoundaryWordPositionLabels n).symm (LabelIso.identity _)).trans
    (electionRMTBoundaryWholePopulationLabels boundary.val)

/-- The actual original physical sigma is conjugate to the DERIVED
boundary-index action plus its genuine off-WORD physical restriction. -/
theorem election_rmt_complement_inventory_ENTIRE_WHOLE_physical_sigma_split {V : Type}
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (v : Sum (Fin (n+2)) {v : V // ∀ p,v≠boundary.val.val p}) :
    (electionRMTBoundaryComplementPhysicalLabels permutation phase boundary).forward
      (((electionRMTBoundaryCompensatedIndexLabels n phase).sum
        (electionRMTBoundaryRemainingPermutation permutation phase boundary)).forward v)=
      permutation.forward ((electionRMTBoundaryComplementPhysicalLabels permutation phase boundary).forward v) := by
  cases v with
  | inl i => exact (boundary.property i).symm
  | inr _ => rfl

/-- EVERY original physical cycle lies in exactly the actual boundary or
its actual complement, with its entire original period unchanged. -/
theorem election_rmt_complement_inventory_ENTIRE_original_inventory_IS_boundary_PLUS_remaining {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) (length : Nat) :
    PermutationOrbitInventory vertices permutation length=
      PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) length+
        PermutationOrbitInventory (electionRMTBoundaryRemainingListing vertices boundary.val)
          (electionRMTBoundaryRemainingPermutation permutation phase boundary) length := by
  let remaining := electionRMTBoundaryRemainingListing vertices boundary.val
  let action := electionRMTBoundaryRemainingPermutation permutation phase boundary
  let labels := electionRMTBoundaryComplementPhysicalLabels permutation phase boundary
  have split := permutation_orbit_inventory_relabel (sumListing (finListing (n+2)) remaining) vertices labels
    ((electionRMTBoundaryCompensatedIndexLabels n phase).sum action) permutation
    (election_rmt_complement_inventory_ENTIRE_WHOLE_physical_sigma_split permutation phase boundary)
  exact (congrFun split length).symm.trans
    (sum_permutation_orbit_inventory (finListing (n+2)) remaining (electionRMTBoundaryCompensatedIndexLabels n phase) action length)

/-- The actual remaining inventory is the precise original minus boundary
inventory, at EVERY cycle length and EVERY signed phase. -/
theorem election_rmt_complement_inventory_ENTIRE_remaining_inventory_IS_original_MINUS_boundary {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) (length : Nat) :
    PermutationOrbitInventory (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) length=
        PermutationOrbitInventory vertices permutation length-
          PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) length := by
  have split := election_rmt_complement_inventory_ENTIRE_original_inventory_IS_boundary_PLUS_remaining vertices permutation phase boundary length
  omega

theorem election_rmt_complement_inventory_ENTIRE_actual_boundary_inventory_BOUNDED_BY_original {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) (length : Nat) :
    PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) length≤
      PermutationOrbitInventory vertices permutation length := by
  have split := election_rmt_complement_inventory_ENTIRE_original_inventory_IS_boundary_PLUS_remaining vertices permutation phase boundary length
  omega

/-- ALL physical-cycle scalar products regroup by their actual original
inventory. The finite bound is DERIVED from the actual carrier, not a cutoff. -/
theorem election_rmt_complement_inventory_ENTIRE_actual_CYCLE_WEIGHT_PRODUCT_IS_inventory_POWER {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (weight : Nat→Nat) :
    ((permutationOrbitListing vertices permutation).elements.map (fun orbit => weight (finiteOrbitPeriod vertices permutation orbit))).prod=
      ((finListing (vertices.elements.length+1)).elements.map (fun k =>
        (weight k.val)^(PermutationOrbitInventory vertices permutation k.val))).prod := by
  let orbits := permutationOrbitListing vertices permutation
  let classes := finListing (vertices.elements.length+1)
  let tag := electionRMTSourceCyclePeriodClass vertices permutation
  refine (product_group_by_fibers orbits classes tag (fun orbit => weight (finiteOrbitPeriod vertices permutation orbit))).trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro k _
  let fiber := tagFiberListing orbits tag k
  have constant : (fiber.elements.map (fun orbit => weight (finiteOrbitPeriod vertices permutation orbit.val))).prod=
      (weight k.val)^fiber.elements.length :=
    (congrArg List.prod (List.map_congr_left (fun orbit _ => congrArg weight (congrArg Fin.val orbit.property)))).trans
      (list_product_constant_nat fiber.elements (weight k.val))
  exact constant.trans (congrArg (fun count => (weight k.val)^count)
    (election_rmt_boundary_cycles_ENTIRE_source_period_class_fiber_length_IS_inventory vertices permutation k))

/-- Numeric owner-return factor of the actual complement. Every exponent
is the original minus DERIVED boundary cycle inventory, at its actual length. -/
noncomputable def electionRMTNumericRemainingOwnerInventoryFactor {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) : Nat :=
  ((finListing (vertices.elements.length-(n+2)+1)).elements.map (fun k =>
    (electionRMTNumericOwnerReturnPhaseCount n phase k.val)^
      (PermutationOrbitInventory vertices permutation k.val-
        PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k.val))).prod

/-- EVERY actual independent boundary has the SAME precise numeric owner
factor, DERIVED through its complete physical complement; empty stocks remain. -/
theorem election_rmt_complement_inventory_ENTIRE_EVERY_boundary_owner_PRODUCT_IS_original_MINUS_inventory_factor {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    ((electionRMTBoundaryOwnerReturnOrbitListing vertices permutation phase boundary).elements.map (fun orbit =>
      electionRMTNumericOwnerReturnPhaseCount n phase
        (finiteOrbitPeriod (electionRMTBoundaryRemainingListing vertices boundary.val)
          (electionRMTBoundaryRemainingPermutation permutation phase boundary) orbit))).prod=
      electionRMTNumericRemainingOwnerInventoryFactor vertices permutation n phase := by
  let remaining := electionRMTBoundaryRemainingListing vertices boundary.val
  let action := electionRMTBoundaryRemainingPermutation permutation phase boundary
  have grouped := election_rmt_complement_inventory_ENTIRE_actual_CYCLE_WEIGHT_PRODUCT_IS_inventory_POWER remaining action
    (electionRMTNumericOwnerReturnPhaseCount n phase)
  have rows : ((finListing (remaining.elements.length+1)).elements.map (fun k =>
      (electionRMTNumericOwnerReturnPhaseCount n phase k.val)^(PermutationOrbitInventory remaining action k.val))).prod=
      ((finListing (remaining.elements.length+1)).elements.map (fun k =>
        (electionRMTNumericOwnerReturnPhaseCount n phase k.val)^(PermutationOrbitInventory vertices permutation k.val-
          PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k.val))).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro k _
    exact congrArg (fun count => (electionRMTNumericOwnerReturnPhaseCount n phase k.val)^count)
      (election_rmt_complement_inventory_ENTIRE_remaining_inventory_IS_original_MINUS_boundary vertices permutation phase boundary k.val)
  have size := election_rmt_word_owner_ENTIRE_remaining_population_exact_size vertices boundary.val
  have bounds := congrArg (fun limit : Nat =>
    ((finListing (limit+1)).elements.map (fun k =>
      (electionRMTNumericOwnerReturnPhaseCount n phase k.val)^(PermutationOrbitInventory vertices permutation k.val-
        PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k.val))).prod) size
  exact grouped.trans (rows.trans bounds)

/-- Derived exact complete physical boundary phase/FALLING factor. -/
noncomputable def electionRMTNumericBoundaryPhaseFallingFactor {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) : Nat :=
  (((finListing (n+3)).elements.map (fun k =>
    electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices permutation k.val)
      (PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k.val))).prod)*
    ((permutationOrbitListing (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase)).elements.map
      (finiteOrbitPeriod (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase))).prod

/-- ENTIRE all-order original signed R-frame census is its independently
DERIVED boundary cycle-phase/FALLING factor times the actual complement
owner-return inventory factor, at EVERY genuine degree and signed phase.
This frame census does not replace the mandatory weighted Gamma/native sum. -/
theorem election_rmt_complement_inventory_ENTIRE_original_ALL_SIGNED_FRAME_count_IS_boundary_FALLING_times_remaining_OWNER_inventory {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) phase⟩=
      electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase*
        electionRMTNumericRemainingOwnerInventoryFactor vertices permutation n phase := by
  refine (election_rmt_reflection_factors_ENTIRE_ALL_original_SIGNED_FRAME_count_numeric_OWNER_RETURN_factors
    vertices permutation n positive phase).trans ?_
  have rows := congrArg List.sum (List.map_congr_left (fun boundary _ =>
    election_rmt_complement_inventory_ENTIRE_EVERY_boundary_owner_PRODUCT_IS_original_MINUS_inventory_factor vertices permutation phase boundary)
      (l := (electionRMTCovariantBoundaryWordListing vertices permutation n phase).elements))
  refine rows.trans ((sum_map_constant _ _).trans ?_)
  have boundaries := (cardinality_from_listing _ (electionRMTCovariantBoundaryWordListing vertices permutation n phase)).symm.trans
    (election_rmt_boundary_cycles_ENTIRE_original_COVARIANT_BOUNDARY_WORD_count_IS_PHASE_FALLING vertices permutation n phase)
  exact congrArg (fun count => count*electionRMTNumericRemainingOwnerInventoryFactor vertices permutation n phase) boundaries

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The original complete WORD complement is invariant under the actual
physical permutation of EVERY signed fixed frame. -/
theorem election_rmt_owner_fiber_ENTIRE_original_complement_invariant {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) (v : V) :
    (∀ p,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary p) ↔
      (∀ p,permutation.forward v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary p) := by
  let word := electionRMTPhysicalFrameWordOwner frame.val
  have coordinates (x : V) : (∃ p,x=word.boundary p) ↔ x∈electionRMTIndependentPhysicalGammaBoundaryWord frame.val := by
    rw [← election_rmt_word_owner_ENTIRE_original_FRAME_FORWARD_COMPLETE_WORD frame.val]
    exact (election_rmt_word_owner_ENTIRE_EVERY_boundary_vertex_IFF_WORD_member word x).symm
  have members : permutation.forward v∈electionRMTIndependentPhysicalGammaBoundaryWord frame.val ↔
      v∈electionRMTIndependentPhysicalGammaBoundaryWord frame.val := by
    have moved := election_rmt_frame_word_ENTIRE_compensated_boundary_membership permutation phase frame.val (permutation.forward v)
    rw [frame.property.2] at moved
    refine moved.trans ?_
    constructor
    · intro mapped
      obtain ⟨x,inside,same⟩ := List.mem_map.mp mapped
      exact (label_iso_injective permutation same) ▸ inside
    · intro inside
      exact List.mem_map.mpr ⟨v,inside,rfl⟩
  constructor
  · intro outside p same
    obtain ⟨q,old⟩ := (coordinates v).mpr (members.mp ((coordinates _).mp ⟨p,same⟩))
    exact outside q old
  · intro outside p same
    obtain ⟨q,next⟩ := (coordinates _).mpr (members.mpr ((coordinates v).mp ⟨p,same⟩))
    exact outside q next

/-- Literal physical sigma on ALL off-WORD vertices of the actual frame. -/
noncomputable def electionRMTSignedFrameRemainingPermutation {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  restrictedLabelIso permutation
    (fun v => ∀ p,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary p)
    (fun v => ∀ p,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary p)
    (election_rmt_owner_fiber_ENTIRE_original_complement_invariant permutation phase frame)

/-- The actual owner is the original roster inverse, and covariance follows
the actual compensated matching on EVERY private physical vertex. -/
noncomputable def electionRMTSignedFrameActualOwnerFunction {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    ElectionSPActualEquivariantFunction (electionRMTSignedFrameRemainingPermutation permutation phase frame)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots := by
  let roster := electionRMTGammaClosingFirstRoster frame.val.snd
  let word := electionRMTPhysicalFrameWordOwner frame.val
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  refine ⟨fun v => roster.backward (word.owner v),?_⟩
  intro v
  obtain ⟨w,physical,owner⟩ := election_rmt_word_action_ENTIRE_matching_ALL_original_WORD_owners matching v
  have same : (electionRMTSignedFrameRemainingPermutation permutation phase frame).forward v=w := Subtype.ext physical.symm
  rw [same]
  have ranks : word.owner w=roster.forward (matching.slots.forward (roster.backward (word.owner v))) := Fin.ext owner
  exact (congrArg roster.backward ranks).trans (roster.left_inverse _)

/-- BOTH original private-cell/function-owner-fiber maps. The function uses
the actual original slot permutation, without changing any dependent degree. -/
noncomputable def electionRMTSignedGammaActualOwnerFiberLabels {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    LabelIso (ElectionRMTCyclicGammaCell frame.val.snd slot)
      (ElectionSPActualFunctionFiber (electionRMTSignedFrameRemainingPermutation permutation phase frame)
        (electionRMTSignedGammaReturnMatching permutation phase frame).slots
        (electionRMTSignedFrameActualOwnerFunction permutation phase frame) slot) := by
  let roster := electionRMTGammaClosingFirstRoster frame.val.snd
  let word := electionRMTPhysicalFrameWordOwner frame.val
  let labels := electionRMTPhysicalGammaWordOwnerCellLabels frame.val slot
  let fiber : LabelIso (ElectionRMTCompleteWordOwnerCell word (roster.forward slot))
      (ElectionSPActualFunctionFiber (electionRMTSignedFrameRemainingPermutation permutation phase frame)
        (electionRMTSignedGammaReturnMatching permutation phase frame).slots
        (electionRMTSignedFrameActualOwnerFunction permutation phase frame) slot) := {
    forward := fun v => ⟨v.val,(congrArg roster.backward v.property).trans (roster.left_inverse slot)⟩
    backward := fun v => ⟨v.val,(roster.right_inverse (word.owner v.val)).symm.trans (congrArg roster.forward v.property)⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext rfl }
  exact labels.trans fiber

/-- Each private vertex retains its literal original physical coordinate. -/
theorem election_rmt_owner_fiber_ENTIRE_EVERY_original_private_coordinate {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) (v : ElectionRMTCyclicGammaCell frame.val.snd slot) :
    ((electionRMTSignedGammaActualOwnerFiberLabels permutation phase frame slot).forward v).val.val=
      (electionPhysicalReferenceLabels frame.val.fst.val.fst frame.val.fst.val.snd frame.val.fst.property).backward
        (electionRMTCyclicGammaEmbedding frame.val.snd slot (Sum.inr v)) :=
  election_rmt_word_coordinates_ENTIRE_EVERY_private_cell_SAME_physical_vertex frame.val slot v

/-- The physical owner-fiber return is literally sigma to the actual slot
period, for EVERY original vertex, with no private involution assumption. -/
theorem election_rmt_owner_fiber_ENTIRE_function_return_original_physical_POWER {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) (period : Nat)
    (returns : ((electionRMTSignedGammaReturnMatching permutation phase frame).slots.power period).forward slot=slot)
    (v : ElectionSPActualFunctionFiber (electionRMTSignedFrameRemainingPermutation permutation phase frame)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots
      (electionRMTSignedFrameActualOwnerFunction permutation phase frame) slot) :
    ((electionSPActualFunctionFiberReturn (electionRMTSignedFrameRemainingPermutation permutation phase frame)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots
      (electionRMTSignedFrameActualOwnerFunction permutation phase frame) slot period returns).forward v).val.val=
      (permutation.power period).forward v.val.val := by
  let embedding : ElectionSPActualEquivariantFunction (electionRMTSignedFrameRemainingPermutation permutation phase frame) permutation :=
    ⟨Subtype.val,fun _ => rfl⟩
  exact election_sp_owner_phases_ENTIRE_actual_function_power _ _ embedding period v.val

/-- The actual original Gamma return and the protected general function
fiber return are conjugate by BOTH literal physical private-cell maps. -/
theorem election_rmt_owner_fiber_ENTIRE_actual_Gamma_return_CONJUGATE_function_fiber {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame)
    (v : ElectionRMTCyclicGammaCell frame.val.snd
      (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let indices := electionRMTCyclicGammaSlotListing frame.val.snd
    let slot := permutationOrbitRepresentative matching.slots orbit
    let period := finiteOrbitPeriod indices matching.slots orbit
    let labels := electionRMTSignedGammaActualOwnerFiberLabels permutation phase frame slot
    labels.forward ((electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
        (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit).forward v)=
      (electionSPActualFunctionFiberReturn (electionRMTSignedFrameRemainingPermutation permutation phase frame)
        matching.slots (electionRMTSignedFrameActualOwnerFunction permutation phase frame) slot period
        (finite_orbit_period_exact indices matching.slots orbit).2.1).forward (labels.forward v) := by
  dsimp only
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  let slot := permutationOrbitRepresentative matching.slots orbit
  let period := finiteOrbitPeriod indices matching.slots orbit
  let labels := electionRMTSignedGammaActualOwnerFiberLabels permutation phase frame slot
  let returned := electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
    (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit
  have physical := election_rmt_return_product_ENTIRE_signed_return_IS_original_physical_sigma_POWER permutation phase frame orbit (Sum.inr v)
  dsimp only at physical
  change (permutation.power period).forward
      ((electionPhysicalReferenceLabels frame.val.fst.val.fst frame.val.fst.val.snd frame.val.fst.property).backward
        (electionRMTCyclicGammaEmbedding frame.val.snd slot (Sum.inr v)))=
      (electionPhysicalReferenceLabels frame.val.fst.val.fst frame.val.fst.val.snd frame.val.fst.property).backward
        (electionRMTCyclicGammaEmbedding frame.val.snd slot
          ((electionSPPhysicalPoleActionLabels (electionRMTGammaOrbitReturnPoleParity indices matching.slots matching.exchange orbit) returned).forward (Sum.inr v))) at physical
  have coordinates : (permutation.power period).forward
      ((labels.forward v).val.val)=(labels.forward (returned.forward v)).val.val := by
    rw [election_rmt_owner_fiber_ENTIRE_EVERY_original_private_coordinate,
      election_rmt_owner_fiber_ENTIRE_EVERY_original_private_coordinate]
    cases mode : electionRMTGammaOrbitReturnPoleParity indices matching.slots matching.exchange orbit <;>
      rw [mode] at physical <;> exact physical
  apply Subtype.ext
  apply Subtype.ext
  exact coordinates.symm.trans (election_rmt_owner_fiber_ENTIRE_function_return_original_physical_POWER
    permutation phase frame slot period (finite_orbit_period_exact indices matching.slots orbit).2.1 (labels.forward v)).symm

/-- Actual complete off-WORD population listing of an original fixed frame. -/
noncomputable def electionRMTSignedFrameRemainingListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  subtypeListing vertices (fun v => ∀ p,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary p)

/-- Genuine function-fiber return profile at the actual original slot
period. Its multiplicities are the occupied original cycle lengths divided
by that period, through the protected general function-return theorem. -/
noncomputable def electionRMTSignedGammaActualOwnerFiberReturnProfile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :=
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  electionSPActualFunctionFiberReturnProfile (electionRMTSignedFrameRemainingListing vertices permutation phase frame)
    (electionRMTSignedFrameRemainingPermutation permutation phase frame) matching.slots
    (electionRMTSignedFrameActualOwnerFunction permutation phase frame)
    (permutationOrbitRepresentative matching.slots orbit) (finiteOrbitPeriod indices matching.slots orbit)
    (finite_orbit_period_exact indices matching.slots orbit)

/-- ALL actual Gamma-return profile fields equal those of the independently
established owner-function fiber return, including the exact physical bound. -/
theorem election_rmt_owner_fiber_ENTIRE_actual_Gamma_PROFILE_IS_function_fiber_PROFILE {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let indices := electionRMTCyclicGammaSlotListing frame.val.snd
    let points := electionRMTCyclicGammaCellListing
      (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
      (permutationOrbitRepresentative matching.slots orbit)
    actualPermutationNumericProfile points (electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
      (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit)=
      electionRMTSignedGammaActualOwnerFiberReturnProfile vertices permutation phase frame orbit := by
  dsimp only
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  let slot := permutationOrbitRepresentative matching.slots orbit
  let points := electionRMTCyclicGammaCellListing
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd slot
  let labels := electionRMTSignedGammaActualOwnerFiberLabels permutation phase frame slot
  let remaining := electionRMTSignedFrameRemainingListing vertices permutation phase frame
  let first := electionRMTSignedFrameRemainingPermutation permutation phase frame
  let owner := electionRMTSignedFrameActualOwnerFunction permutation phase frame
  let targets := electionSPActualFunctionFiberListing remaining first matching.slots owner slot
  apply election_sp_owner_profile_ENTIRE_numeric_profile_ext
  · exact bijection_listing_length points targets labels.forward labels.backward labels.left_inverse labels.right_inverse
  · exact permutation_orbit_inventory_relabel points targets labels _ _
      (election_rmt_owner_fiber_ENTIRE_actual_Gamma_return_CONJUGATE_function_fiber permutation phase frame orbit)

/-- EVERY original returned Gamma multiplicity is exactly the occupied
original physical-cycle inventory with length divided by actual slot period. -/
theorem election_rmt_owner_fiber_ENTIRE_original_Gamma_EVERY_multiplicity_IS_occupied_cycle_DIVIDED {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let remaining := electionRMTSignedFrameRemainingListing vertices permutation phase frame
    let first := electionRMTSignedFrameRemainingPermutation permutation phase frame
    let owner := electionRMTSignedFrameActualOwnerFunction permutation phase frame
    let slot := permutationOrbitRepresentative matching.slots orbit
    let period := finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd) matching.slots orbit
    (electionRMTSignedGammaActualOwnerFiberReturnProfile vertices permutation phase frame orbit).multiplicity=
      CycleIndexLengthInventory (electionSPActualOccupiedOwnerCycleListing remaining first matching.slots owner slot)
        (fun physicalOrbit => finiteOrbitPeriod remaining first physicalOrbit.val/period) :=
  election_sp_actual_return_ENTIRE_fiber_numeric_profile_EVERY_original_DIVIDED_multiplicity _ _ _ _ _ _
    (finite_orbit_period_exact (electionRMTCyclicGammaSlotListing frame.val.snd)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)

/-- Actual returned GRAPH/native cells are the unfuelled Gamma evaluator on
its precise original owner-function return profile and DERIVED pole parity. -/
theorem election_rmt_owner_fiber_ENTIRE_original_RETURNED_GRAPH_native_count_IS_function_profile_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) (state : ElectionSPFiniteNetworkState) :
    finiteCardinality ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit state⟩=
      electionSPNumericGammaEvaluator (electionRMTSignedGammaActualOwnerFiberReturnProfile vertices permutation phase frame orbit)
        (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
          (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) state := by
  refine (election_rmt_word_action_ENTIRE_original_RETURNED_GRAPH_native_count_PHASE_PERIOD_Gamma
    vertices permutation phase frame orbit state).trans ?_
  exact congrArg (fun profile => electionSPNumericGammaEvaluator profile
    (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) state)
    (election_rmt_owner_fiber_ENTIRE_actual_Gamma_PROFILE_IS_function_fiber_PROFILE vertices permutation phase frame orbit)

/-- ENTIRE original signed SOURCE count is the genuine unfuelled
Gamma/native-weighted sum on actual equivariant-owner return profiles.
Complete native word, final whole-word gate, closing/empty Q and EVERY
independent physical private stock are inherited from the original SOURCE. -/
theorem election_rmt_owner_fiber_ENTIRE_original_SIGNED_SOURCE_count_IS_function_fiber_PROFILE_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
          ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
            electionSPNumericGammaEvaluator (electionRMTSignedGammaActualOwnerFiberReturnProfile vertices permutation phase frame orbit)
              (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
                (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) (codes.val orbit))).prod)).sum)).sum := by
  refine (election_rmt_return_product_ENTIRE_original_SIGNED_SOURCE_IS_FRAME_WORD_SUM_SINGLE_GRAPH_PRODUCT
    vertices permutation degree phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_owner_fiber_ENTIRE_original_RETURNED_GRAPH_native_count_IS_function_profile_Gamma
    vertices permutation phase frame orbit (codes.val orbit)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual finite owner action with an arbitrary natural cyclic power. This
retains the actual flat degree when the public degree is only propositionally
equal, so no dependent physical population is replaced. -/
def electionRMTNaturalOwnerIndexLabels (n power : Nat) (sign : Bool) : LabelIso (Fin (n+2)) (Fin (n+2)) :=
  (if sign then (electionSPFlatPositionAction true (n+2)).trans (cyclicPermutation (n+2) (by omega))
    else LabelIso.identity _).trans ((cyclicPermutation (n+2) (by omega)).power power)

theorem election_rmt_roster_histogram_ENTIRE_natural_owner_index_value (n power : Nat) (sign : Bool) (i : Fin (n+2)) :
    ((electionRMTNaturalOwnerIndexLabels n power sign).forward i).val=
      ((if sign then n+2-i.val else i.val)+power)%(n+2) := by
  cases sign with
  | false => exact cyclic_power_value (n+2) (by omega) power i
  | true =>
    change (((cyclicPermutation (n+2) (by omega)).power power).forward
      ((cyclicPermutation (n+2) (by omega)).forward ((electionSPFlatPositionAction true (n+2)).forward i))).val=_
    rw [cyclic_power_value,cyclic_permutation_value,election_sp_flat_action_ENTIRE_position_value]
    change ((((n+2)-1-i.val)+1)%(n+2)+power)%(n+2)=((n+2-i.val)+power)%(n+2)
    rw [Nat.mod_add_mod]
    apply congrArg (fun k => k%(n+2))
    have bound := i.isLt
    omega

/-- Natural-power coordinates specialize literally to the already proved
original compensated index action at its genuine public degree. -/
theorem election_rmt_roster_histogram_ENTIRE_natural_action_IS_original_compensated (n : Nat) (phase : Fin (n+2)×Bool) :
    electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd=electionRMTGammaOwnerCompensatedIndexLabels n phase := rfl

/-- Equality transport changes no actual slot rank. The target equality is
kept isolated so all dependent frame stocks retain their original types. -/
theorem election_rmt_roster_histogram_ENTIRE_target_equality_preserves_actual_slot_rank {V : Type}
    {source target other : ElectionRMTIndependentPhysicalGammaFrame V} {whole : LabelIso V V}
    (same : target=other) (matching : ElectionRMTIndependentPhysicalGammaMatching source target whole)
    (slot : ElectionRMTCyclicGammaSlot source.snd) :
    electionRMTPhysicalGammaWordRank other
      ((Eq.mp (congrArg (fun next => ElectionRMTIndependentPhysicalGammaMatching source next whole) same) matching).slots.forward slot)=
      electionRMTPhysicalGammaWordRank target (matching.slots.forward slot) := by
  cases same
  rfl

/-- BOTH actual original slot/finite owner roster maps conjugate the
actual compensated matching to its DERIVED literal inverse-phase action. -/
theorem election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    (electionRMTGammaClosingFirstRoster frame.val.snd).forward
      ((electionRMTSignedGammaReturnMatching permutation phase frame).slots.forward slot)=
      (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
        (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
        (electionRMTPhysicalDihedralPhaseInverse phase).snd).forward
          ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot) := by
  apply Fin.ext
  have transported := election_rmt_roster_histogram_ENTIRE_target_equality_preserves_actual_slot_rank frame.property.2
    (electionRMTIndependentPhysicalGammaCompensatedMatching permutation phase frame.val) slot
  have actual := election_rmt_word_action_ENTIRE_compensated_ALL_slot_ranks permutation phase frame.val slot
  exact (transported.trans actual).trans
    (election_rmt_roster_histogram_ENTIRE_natural_owner_index_value _ _ _ _).symm

/-- The original owner WORD is an equivariant function to the literal
finite inverse-phase owner action. This is derived from the actual matching. -/
noncomputable def electionRMTSignedFrameLiteralOwnerFunction {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    ElectionSPActualEquivariantFunction (electionRMTSignedFrameRemainingPermutation permutation phase frame)
      (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
        (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd) := by
  let original := electionRMTSignedFrameActualOwnerFunction permutation phase frame
  let roster := electionRMTGammaClosingFirstRoster frame.val.snd
  refine ⟨fun v => roster.forward (original.val v),?_⟩
  intro v
  exact (congrArg roster.forward (original.property v)).trans
    (election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame (original.val v))

theorem election_rmt_roster_histogram_ENTIRE_literal_function_IS_EVERY_original_owner {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (v : {v : V // ∀ p,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary p}) :
    (electionRMTSignedFrameLiteralOwnerFunction permutation phase frame).val v=
      (electionRMTPhysicalFrameWordOwner frame.val).owner v :=
  (electionRMTGammaClosingFirstRoster frame.val.snd).right_inverse _

/-- Genuine Gamma on ANY exactly realized numeric profile; its finite
support bound may differ from the actual carrier bound. Every cycle
multiplicity and BOTH original graph/native inverses remain exact. -/
theorem election_rmt_roster_histogram_ENTIRE_physical_Gamma_count_on_ANY_realized_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation=profile.multiplicity)
    (exchange : Bool) (code : ElectionSPFiniteNetworkState) :
    electionSPActualGammaNativeCount vertices permutation exchange code.val=
      electionSPNumericGammaEvaluator profile exchange code := by
  let labels := numericCycleProfileSourceLabels vertices permutation profile inventory
  let maps := restrictedLabelIso
    (electionSPActualReturnedIrreducibleConjugacyLabels permutation (numericCycleProfilePermutation profile) labels
      (numeric_cycle_profile_source_labels_commutes _ _ _ _) exchange)
    (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=code.val)
    (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=code.val)
    (fun factor => Iff.of_eq (congrArg (fun native => native=code.val)
      (election_sp_concat_ENTIRE_factor_original_code_invariant labels factor.val)).symm)
  have count := cardinality_bijection
    ⟨subtypeListing (electionSPActualGammaFixedGraphListing vertices permutation exchange)
      (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=code.val)⟩
    ⟨subtypeListing (electionSPActualGammaFixedGraphListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange)
      (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=code.val)⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse
  exact count.trans ((election_sp_gamma_SET_ENTIRE_actual_Gamma_getter_IS_raw_native_count profile exchange code).symm.trans
    (election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count profile exchange code).symm)

/-- The actual returned Gamma histogram profile. EVERY q multiplicity
is original cycles of length actualPeriod*q assigned to its actual owner orbit. -/
noncomputable def electionRMTSignedGammaActualOwnerHistogramProfile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :=
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  electionSPActualOwnerHistogramReturnProfile (electionRMTSignedFrameRemainingListing vertices permutation phase frame)
    (electionRMTSignedFrameRemainingPermutation permutation phase frame) matching.slots
    (electionRMTSignedFrameActualOwnerFunction permutation phase frame)
    (permutationOrbitRepresentative matching.slots orbit) (finiteOrbitPeriod indices matching.slots orbit)
    (finite_orbit_period_exact indices matching.slots orbit)

/-- Every original private return cycle is the actual occupied-cycle
histogram column; no finite-prefix or desired profile is substituted. -/
theorem election_rmt_roster_histogram_ENTIRE_original_Gamma_inventory_IS_actual_HISTOGRAM_column {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let indices := electionRMTCyclicGammaSlotListing frame.val.snd
    let points := electionRMTCyclicGammaCellListing
      (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
      (permutationOrbitRepresentative matching.slots orbit)
    PermutationOrbitInventory points (electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
      (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit)=
      (electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit).multiplicity := by
  dsimp only
  have profile := election_rmt_owner_fiber_ENTIRE_actual_Gamma_PROFILE_IS_function_fiber_PROFILE vertices permutation phase frame orbit
  have inventories := congrArg NumericCycleProfile.multiplicity profile
  refine inventories.trans ?_
  funext q
  exact election_sp_owner_histogram_ENTIRE_actual_returned_inventory_IS_histogram_column _ _ _ _ _ _
    (finite_orbit_period_exact (electionRMTCyclicGammaSlotListing frame.val.snd)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit) q

/-- EACH actual returned Gamma GRAPH/native cell is the unfuelled Gamma
column of the original occupied-cycle HISTOGRAM and derived period parity. -/
theorem election_rmt_roster_histogram_ENTIRE_original_RETURNED_GRAPH_native_count_IS_HISTOGRAM_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) (code : ElectionSPFiniteNetworkState) :
    finiteCardinality ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit code⟩=
      electionSPNumericGammaEvaluator (electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit)
        (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
          (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) code := by
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  let points := electionRMTCyclicGammaCellListing
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd
    (permutationOrbitRepresentative matching.slots orbit)
  let returned := electionRMTGammaOrbitReturnPrivateLabels indices matching.slots
    (ElectionRMTCyclicGammaCell frame.val.snd) matching.privateLabels orbit
  let parity := electionRMTGammaOrbitReturnPoleParity indices matching.slots matching.exchange orbit
  let target := subtypeListing (electionSPActualGammaFixedGraphListing points returned parity)
    (fun factor => electionOriginalBlockFiniteCode factor.val.val (Sum.inl 0) (Sum.inl 1)=code.val)
  let labels : LabelIso {graph : ElectionRMTSignedGammaReturnedGraph permutation phase frame orbit //
      electionRMTSignedGammaReturnedGraphNative vertices permutation phase frame orbit graph=code}
      {graph : ElectionSPActualReturnedIrreducibleFactor returned parity //
        electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=code.val} := {
    forward := fun point => ⟨point.val,congrArg Subtype.val point.property⟩
    backward := fun point => ⟨point.val,Subtype.ext point.property⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext rfl }
  have count := (cardinality_bijection
    ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit code⟩
    ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (election_rmt_roster_histogram_ENTIRE_physical_Gamma_count_on_ANY_realized_profile points returned
      (electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit)
      (election_rmt_roster_histogram_ENTIRE_original_Gamma_inventory_IS_actual_HISTOGRAM_column vertices permutation phase frame orbit) parity code)
  exact count.trans (congrArg (fun mode => electionSPNumericGammaEvaluator
    (electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit) mode code)
    (election_rmt_word_action_ENTIRE_original_ALL_returned_Gamma_PHASE_PERIOD_mode permutation phase frame orbit))

/-- ENTIRE original signed SOURCE/native count on exact actual owner
HISTOGRAM columns, retaining its original full word and final gate. -/
theorem election_rmt_roster_histogram_ENTIRE_original_SIGNED_SOURCE_count_IS_actual_HISTOGRAM_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
          ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
            electionSPNumericGammaEvaluator (electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit)
              (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
                (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) (codes.val orbit))).prod)).sum)).sum := by
  refine (election_rmt_return_product_ENTIRE_original_SIGNED_SOURCE_IS_FRAME_WORD_SUM_SINGLE_GRAPH_PRODUCT
    vertices permutation degree phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_roster_histogram_ENTIRE_original_RETURNED_GRAPH_native_count_IS_HISTOGRAM_Gamma
    vertices permutation phase frame orbit (codes.val orbit)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Every actual matched-slot period equals the literal finite owner
period through the original roster, including the closing cell. -/
theorem election_rmt_all_phase_histogram_ENTIRE_original_roster_preserves_EXACT_slot_period {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :
    ExactPermutationPeriod
      (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
        (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)
      ((electionRMTGammaClosingFirstRoster frame.val.snd).forward
        (permutationOrbitRepresentative (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit))
      (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
        (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit) := by
  let roster := electionRMTGammaClosingFirstRoster frame.val.snd
  exact election_rmt_boundary_cycles_ENTIRE_injective_function_exact_period _ _
    ⟨roster.forward,election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame⟩
    (fun _ _ same => label_iso_injective roster same) _ _
    (finite_orbit_period_exact (electionRMTCyclicGammaSlotListing frame.val.snd)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)

/-- Actual slot inventories are exactly those of the derived finite
inverse-phase owner action, at EVERY natural cycle length. -/
theorem election_rmt_all_phase_histogram_ENTIRE_actual_slot_inventory_IS_literal_owner_inventory {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    PermutationOrbitInventory (electionRMTCyclicGammaSlotListing frame.val.snd)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots=
      PermutationOrbitInventory (finListing (electionRMTPhysicalGammaWordDegree frame.val))
        (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
          (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd) :=
  permutation_orbit_inventory_relabel _ _ (electionRMTGammaClosingFirstRoster frame.val.snd) _ _
    (election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame)

/-- ALL actual equivariant owner functions on independently given finite
physical populations, with no restriction on either permutation. -/
noncomputable def electionRMTAllPhaseEquivariantOwnerListing {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W) :
    FiniteListing (ElectionSPActualEquivariantFunction source target) :=
  subtypeListing (generalPiListing vertices (fun _ => targets)) (fun owner => ∀ v,owner (source.forward v)=target.forward (owner v))

noncomputable def electionRMTAllPhaseOwnerColorMatrix {U W : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (target : LabelIso W W)
    (colors : PermutationOrbit source→PermutationOrbit target) : ElectionSPActualOwnerHistogramMatrix vertices source target :=
  fiberColorPopulationMatrix (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source)
    (fun _ => PermutationOrbit target) colors

/-- Numeric phase factor of an actual owner orbit. Its period is the
number of possible physical phases precisely when it divides source length. -/
noncomputable def electionRMTAllPhaseOwnerDivisorCoefficient {W : Type}
    (targets : FiniteListing W) (target : LabelIso W W) (length : Nat) (color : PermutationOrbit target) : Nat :=
  if finiteOrbitPeriod targets target color ∣ length then finiteOrbitPeriod targets target color else 0

/-- Actual all-phase coefficient is derived from BOTH literal phase-fiber
maps and exact original periods; no private involution is assumed. -/
theorem election_rmt_all_phase_histogram_ENTIRE_actual_phase_fiber_LENGTH_IS_divisor_coefficient {W : Type}
    (targets : FiniteListing W) (target : LabelIso W W) (length : Nat) (color : PermutationOrbit target) :
    (electionSPActualOwnerReturnPhaseFiberListing targets target length color).elements.length=
      electionRMTAllPhaseOwnerDivisorCoefficient targets target length color :=
  (cardinality_from_listing _ _).symm.trans
    (election_sp_owner_histogram_ENTIRE_actual_owner_phase_fiber_EXACT_divisor_count targets target length color)

/-- EVERY actual histogram is the exact cycle-color matrix of the
independently extracted physical return phases. -/
theorem election_rmt_all_phase_histogram_ENTIRE_actual_owner_phase_observation_matrix {U W : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (target : LabelIso W W)
    (owner : ElectionSPActualEquivariantFunction source target) :
    electionSPActualOwnerHistogramMatrix vertices source target owner=
      electionRMTAllPhaseOwnerColorMatrix vertices source target (fun orbit =>
        electionSPActualOwnerPhaseOrbitObservation target (finiteOrbitPeriod vertices source orbit)
          (((electionSPActualCycleFunctionPhaseLabels vertices source target).forward owner) orbit)) := by
  apply congrArg (fiberColorPopulationMatrix (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source)
    (fun _ => PermutationOrbit target))
  funext orbit
  exact (congrArg (electionSPActualOwnerOrbitObservation source target owner)
    (permutation_orbit_representative_member source orbit)).symm

/-- ALL-order arbitrary-permutation equivariant owner words with ANY
whole-histogram weight regroup by their true owner-orbit colors and DERIVED
divisor phase coefficients. No separability of the whole weight is required. -/
theorem election_rmt_all_phase_histogram_ENTIRE_actual_owner_weighted_PHASE_COLOR_SUM {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W)
    (value : ElectionSPActualOwnerHistogramMatrix vertices source target→Nat) :
    ((electionRMTAllPhaseEquivariantOwnerListing vertices targets source target).elements.map (fun owner =>
      value (electionSPActualOwnerHistogramMatrix vertices source target owner))).sum=
    ((generalPiListing (permutationOrbitListing vertices source) (fun _ => permutationOrbitListing targets target)).elements.map
      (fun colors => ((permutationOrbitListing vertices source).elements.map
        (fun orbit => electionRMTAllPhaseOwnerDivisorCoefficient targets target (finiteOrbitPeriod vertices source orbit) (colors orbit))).prod *
          value (electionRMTAllPhaseOwnerColorMatrix vertices source target colors))).sum := by
  let cycles := permutationOrbitListing vertices source
  let phases := fun orbit : PermutationOrbit source => subtypeListing targets
    (fun phase => (target.power (finiteOrbitPeriod vertices source orbit)).forward phase=phase)
  let colors := fun _ : PermutationOrbit source => permutationOrbitListing targets target
  let observation := fun orbit => electionSPActualOwnerPhaseOrbitObservation target (finiteOrbitPeriod vertices source orbit)
  let weight := fun assignment => value (electionRMTAllPhaseOwnerColorMatrix vertices source target assignment)
  have reindex := weighted_sum_relabel (electionRMTAllPhaseEquivariantOwnerListing vertices targets source target) (generalPiListing cycles phases)
    (electionSPActualCycleFunctionPhaseLabels vertices source target)
    (fun owner => value (electionSPActualOwnerHistogramMatrix vertices source target owner))
    (fun selected => weight (fun orbit => observation orbit (selected orbit))) (fun owner =>
      congrArg value (election_rmt_all_phase_histogram_ENTIRE_actual_owner_phase_observation_matrix vertices source target owner))
  have grouped := election_sp_histogram_conjugacy_ENTIRE_independent_phase_observation_SUM cycles phases colors observation weight
  refine reindex.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment _
  apply congrArg (fun count => count * weight assignment)
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_all_phase_histogram_ENTIRE_actual_phase_fiber_LENGTH_IS_divisor_coefficient
    targets target (finiteOrbitPeriod vertices source orbit) (assignment orbit)

noncomputable def electionRMTAllPhaseOwnerHistogramListing {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W) :
    FiniteListing (ElectionSPActualOwnerHistogramMatrix vertices source target) :=
  fiberColorPopulationMatrixListing (permutationOrbitListing vertices source) (finListing (vertices.elements.length+1))
    (electionSPActualOwnerHistogramLengthTag vertices source) (fun _ => PermutationOrbit target)
    (fun _ => permutationOrbitListing targets target)

/-- Guarded original-cycle multinomial times actual owner-period phase
powers. Impossible rows contribute zero, forbidden occupied cells zero,
and empty cells retain their genuine 0^0=1 factor. -/
noncomputable def electionRMTAllPhaseOwnerHistogramMultinomialFactor {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source target) : Nat :=
  ((finListing (vertices.elements.length+1)).elements.map (fun length =>
    colorPopulationVectorCoefficient
      (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source) length)
      (permutationOrbitListing targets target) (matrix length) *
    ((permutationOrbitListing targets target).elements.map (fun color =>
      electionRMTAllPhaseOwnerDivisorCoefficient targets target length.val color ^ (matrix length color).val)).prod)).prod

/-- Entire all-phase cycle-color sum is the exact guarded multinomial
histogram sum, allowing the weight to inspect the COMPLETE matrix. -/
theorem election_rmt_all_phase_histogram_ENTIRE_actual_color_GUARDED_MULTINOMIAL_SUM {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W)
    (value : ElectionSPActualOwnerHistogramMatrix vertices source target→Nat) :
    ((generalPiListing (permutationOrbitListing vertices source) (fun _ => permutationOrbitListing targets target)).elements.map
      (fun colors => ((permutationOrbitListing vertices source).elements.map
        (fun orbit => electionRMTAllPhaseOwnerDivisorCoefficient targets target (finiteOrbitPeriod vertices source orbit) (colors orbit))).prod *
          value (electionRMTAllPhaseOwnerColorMatrix vertices source target colors))).sum=
    ((electionRMTAllPhaseOwnerHistogramListing vertices targets source target).elements.map (fun matrix =>
      electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices targets source target matrix * value matrix)).sum := by
  apply Int.ofNat.inj
  let cycles := permutationOrbitListing vertices source
  let lengths := finListing (vertices.elements.length+1)
  let tag := electionSPActualOwnerHistogramLengthTag vertices source
  let colors := fun _ : Fin (vertices.elements.length+1) => permutationOrbitListing targets target
  let coefficient := fun (length : Fin (vertices.elements.length+1)) color => electionRMTAllPhaseOwnerDivisorCoefficient targets target length.val color
  have grouped := fiber_color_population_matrix_weighted_sum cycles lengths tag
    (fun _ => PermutationOrbit target) colors coefficient (fun matrix => (value matrix : Int))
  have left : (((generalPiListing cycles (fun orbit => colors (tag orbit))).elements.map (fun assignment =>
      (cycles.elements.map (fun orbit => coefficient (tag orbit) (assignment orbit))).prod *
        value (electionRMTAllPhaseOwnerColorMatrix vertices source target assignment))).sum : Int)=
    ((generalPiListing cycles (fun orbit => colors (tag orbit))).elements.map (fun assignment =>
      (cycles.elements.map (fun orbit => (coefficient (tag orbit) (assignment orbit) : Int))).prod *
        (value (electionRMTAllPhaseOwnerColorMatrix vertices source target assignment) : Int))).sum := by
    refine (sum_map_nat_cast _ _).symm.trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro assignment _
    exact (Int.natCast_mul _ _).trans (congrArg (fun count => count * (value (electionRMTAllPhaseOwnerColorMatrix vertices source target assignment) : Int))
      (product_map_nat_cast cycles.elements (fun orbit => coefficient (tag orbit) (assignment orbit))).symm)
  have right : ((electionRMTAllPhaseOwnerHistogramListing vertices targets source target).elements.map (fun matrix =>
      (fiberColorPopulationMatrixCoefficient cycles lengths tag (fun _ => PermutationOrbit target)
        colors coefficient matrix : Int) * (value matrix : Int))).sum=
      (((electionRMTAllPhaseOwnerHistogramListing vertices targets source target).elements.map (fun matrix =>
        electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices targets source target matrix * value matrix)).sum : Int) := by
    refine (congrArg List.sum (List.map_congr_left (fun matrix _ => ?_))).trans (sum_map_nat_cast _ _)
    exact (Int.natCast_mul (electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices targets source target matrix) (value matrix)).symm
  exact left.trans (grouped.trans right)

/-- ENTIRE all-order arbitrary-permutation owner sum, with unrestricted
whole-histogram weight, equals its guarded multinomial/divisor-phase sum. -/
theorem election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W)
    (value : ElectionSPActualOwnerHistogramMatrix vertices source target→Nat) :
    ((electionRMTAllPhaseEquivariantOwnerListing vertices targets source target).elements.map (fun owner =>
      value (electionSPActualOwnerHistogramMatrix vertices source target owner))).sum=
    ((electionRMTAllPhaseOwnerHistogramListing vertices targets source target).elements.map (fun matrix =>
      electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices targets source target matrix * value matrix)).sum :=
  (election_rmt_all_phase_histogram_ENTIRE_actual_owner_weighted_PHASE_COLOR_SUM vertices targets source target value).trans
    (election_rmt_all_phase_histogram_ENTIRE_actual_color_GUARDED_MULTINOMIAL_SUM vertices targets source target value)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH whole physical maps extend a genuine off-WORD population map by
fixing EACH original boundary position, with the original vertex stock. -/
noncomputable def electionRMTBoundaryPrivateWholeLabels {V : Type} {n : Nat}
    (boundary : ElectionRMTDistinctBoundaryWord V n)
    (privateLabels : LabelIso {v : V // ∀ p,v≠boundary.val p} {v : V // ∀ p,v≠boundary.val p}) : LabelIso V V :=
  (electionRMTBoundaryWholePopulationLabels boundary).symm.trans
    (((LabelIso.identity _).sum privateLabels).trans (electionRMTBoundaryWholePopulationLabels boundary))

theorem election_rmt_histogram_weight_ENTIRE_whole_map_EVERY_boundary_fixed {V : Type} {n : Nat}
    (boundary : ElectionRMTDistinctBoundaryWord V n)
    (privateLabels : LabelIso {v : V // ∀ p,v≠boundary.val p} {v : V // ∀ p,v≠boundary.val p}) (p : Sum (Fin 2) (Fin n)) :
    (electionRMTBoundaryPrivateWholeLabels boundary privateLabels).forward (boundary.val p)=boundary.val p := by
  let labels := electionRMTBoundaryWholePopulationLabels boundary
  change labels.forward (((LabelIso.identity _).sum privateLabels).forward (labels.backward (labels.forward (Sum.inl p))))=_
  rw [labels.left_inverse]
  rfl

theorem election_rmt_histogram_weight_ENTIRE_whole_map_EVERY_private_coordinate {V : Type} {n : Nat}
    (boundary : ElectionRMTDistinctBoundaryWord V n)
    (privateLabels : LabelIso {v : V // ∀ p,v≠boundary.val p} {v : V // ∀ p,v≠boundary.val p}) (v : {v : V // ∀ p,v≠boundary.val p}) :
    (electionRMTBoundaryPrivateWholeLabels boundary privateLabels).forward v.val=(privateLabels.forward v).val := by
  let labels := electionRMTBoundaryWholePopulationLabels boundary
  change labels.forward (((LabelIso.identity _).sum privateLabels).forward (labels.backward (labels.forward (Sum.inr v))))=_
  rw [labels.left_inverse]
  rfl

/-- A true complement conjugacy extends to a true whole-sigma conjugacy,
fixing BOTH original poles and EVERY ordered joint. -/
theorem election_rmt_histogram_weight_ENTIRE_whole_map_commutes_original_sigma {V : Type}
    (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (privateLabels : LabelIso {v : V // ∀ p,v≠boundary.val.val p} {v : V // ∀ p,v≠boundary.val.val p})
    (commutes : ∀ v,privateLabels.forward ((electionRMTBoundaryRemainingPermutation permutation phase boundary).forward v)=
      (electionRMTBoundaryRemainingPermutation permutation phase boundary).forward (privateLabels.forward v)) (v : V) :
    (electionRMTBoundaryPrivateWholeLabels boundary.val privateLabels).forward (permutation.forward v)=
      permutation.forward ((electionRMTBoundaryPrivateWholeLabels boundary.val privateLabels).forward v) := by
  by_cases inside : ∃ p,v=boundary.val.val p
  · obtain ⟨p,rfl⟩ := inside
    let positions := electionRMTBoundaryWordPositionLabels n
    let action := electionRMTBoundaryCompensatedIndexLabels n phase
    have moved := boundary.property (positions.forward p)
    change permutation.forward (boundary.val.val (positions.backward (positions.forward p)))=
      boundary.val.val (positions.backward (action.forward (positions.forward p))) at moved
    rw [positions.left_inverse] at moved
    rw [moved,election_rmt_histogram_weight_ENTIRE_whole_map_EVERY_boundary_fixed,
      election_rmt_histogram_weight_ENTIRE_whole_map_EVERY_boundary_fixed,moved]
  · let point : {v : V // ∀ p,v≠boundary.val.val p} := ⟨v,fun p same => inside ⟨p,same⟩⟩
    have first := election_rmt_histogram_weight_ENTIRE_whole_map_EVERY_private_coordinate boundary.val privateLabels
      ((electionRMTBoundaryRemainingPermutation permutation phase boundary).forward point)
    have second := election_rmt_histogram_weight_ENTIRE_whole_map_EVERY_private_coordinate boundary.val privateLabels point
    exact first.trans ((congrArg Subtype.val (commutes point)).trans (congrArg permutation.forward second.symm))

/-- Graph fixedness is the full physical forward covariance on ALL pairs. -/
theorem election_rmt_histogram_weight_ENTIRE_graph_fixed_IFF_ALL_forward_pairs {V : Type}
    (permutation : LabelIso V V) (edges : V→V→Prop) :
    transportedRelation permutation edges=edges ↔ ∀ a b,edges (permutation.forward a) (permutation.forward b)=edges a b := by
  constructor
  · intro fixed a b
    have pair := congrFun (congrFun fixed (permutation.forward a)) (permutation.forward b)
    change edges (permutation.backward (permutation.forward a)) (permutation.backward (permutation.forward b))=_ at pair
    rw [permutation.left_inverse,permutation.left_inverse] at pair
    exact pair.symm
  · intro fixed
    funext a b
    have pair := fixed (permutation.backward a) (permutation.backward b)
    rw [permutation.right_inverse,permutation.right_inverse] at pair
    exact pair.symm

/-- Exact whole graph conjugacy transfers true sigma fixedness in BOTH
directions. Equality is on every physical pair, not only on native states. -/
theorem election_rmt_histogram_weight_ENTIRE_graph_conjugacy_fixed_IFF {V : Type}
    (permutation : LabelIso V V) (labels : LabelIso V V)
    (commutes : ∀ v,labels.forward (permutation.forward v)=permutation.forward (labels.forward v))
    (first second : V→V→Prop) (physical : ∀ a b,second (labels.forward a) (labels.forward b)=first a b) :
    transportedRelation permutation first=first ↔ transportedRelation permutation second=second := by
  rw [election_rmt_histogram_weight_ENTIRE_graph_fixed_IFF_ALL_forward_pairs,
    election_rmt_histogram_weight_ENTIRE_graph_fixed_IFF_ALL_forward_pairs]
  constructor
  · intro fixed a b
    have moved := physical (permutation.forward (labels.backward a)) (permutation.forward (labels.backward b))
    rw [commutes,commutes,labels.right_inverse,labels.right_inverse] at moved
    exact moved.trans ((fixed _ _).trans ((physical _ _).symm.trans (by rw [labels.right_inverse,labels.right_inverse])))
  · intro fixed a b
    have moved := fixed (labels.forward a) (labels.forward b)
    rw [←commutes,←commutes,physical,physical] at moved
    exact moved

/-- BOTH entire ordered Gamma-family maps along same-slot physical private
maps. Every original pole flag, closing cell and empty Q remain present. -/
noncomputable def electionRMTCompleteWordGammaCellConjugacyLabels {V : Type} {n : Nat}
    (first second : ElectionRMTCompleteBoundaryWordOwner V n)
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell)) :
    LabelIso (ElectionRMTCompleteWordGammaGraphFamily first) (ElectionRMTCompleteWordGammaGraphFamily second) :=
  dependentPiFiberwiseLabels _ _ (fun cell => electionSPFlatIrreducibleFactorLabels (labels cell))

/-- EVERY COMPLETE native state is unchanged in its original word slot. -/
theorem election_rmt_histogram_weight_ENTIRE_Gamma_cell_conjugacy_ALL_native {V : Type} {n : Nat}
    (vertices : FiniteListing V) (first second : ElectionRMTCompleteBoundaryWordOwner V n)
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell))
    (family : ElectionRMTCompleteWordGammaGraphFamily first) :
    electionRMTCompleteWordGammaFamilyFiniteNative vertices second
      ((electionRMTCompleteWordGammaCellConjugacyLabels first second labels).forward family)=
      electionRMTCompleteWordGammaFamilyFiniteNative vertices first family := by
  funext cell
  apply Subtype.ext
  exact election_sp_concat_ENTIRE_factor_original_code_invariant (labels cell) (family cell)

/-- The ENTIRE ordered native fold is retained, including final-only
acceptance after the complete closing Gamma. -/
theorem election_rmt_histogram_weight_ENTIRE_Gamma_cell_conjugacy_COMPLETE_native_WORD {V : Type} {n : Nat}
    (vertices : FiniteListing V) (first second : ElectionRMTCompleteBoundaryWordOwner V n)
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell))
    (family : ElectionRMTCompleteWordGammaGraphFamily first) :
    electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative vertices second
      ((electionRMTCompleteWordGammaCellConjugacyLabels first second labels).forward family))=
      electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative vertices first family) :=
  congrArg electionRMTCompleteWordGammaNativeWordResult
    (election_rmt_histogram_weight_ENTIRE_Gamma_cell_conjugacy_ALL_native vertices first second labels family)

/-- ENTIRE whole physical graph is conjugated by the actual embeddings,
with every directed edge retained and each Gamma still in its original slot. -/
theorem election_rmt_histogram_weight_ENTIRE_Gamma_cell_conjugacy_WHOLE_physical_graph {V : Type} {n : Nat}
    (first second : ElectionRMTCompleteBoundaryWordOwner V n) (whole : LabelIso V V)
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell))
    (embeddings : ∀ cell v,electionRMTCompleteWordGammaEmbedding second cell
      ((electionPhysicalParallelInteriorLabels (labels cell)).forward v)=whole.forward (electionRMTCompleteWordGammaEmbedding first cell v))
    (family : ElectionRMTCompleteWordGammaGraphFamily first) (a b : V) :
    electionRMTCompleteWordGammaGraphEvaluate second
      ((electionRMTCompleteWordGammaCellConjugacyLabels first second labels).forward family) (whole.forward a) (whole.forward b)=
      electionRMTCompleteWordGammaGraphEvaluate first family a b := by
  apply propext
  constructor
  · rintro ⟨cell,x,y,atFirst,atLast,edge⟩
    let physical := electionPhysicalParallelInteriorLabels (labels cell)
    have firstCoordinate := embeddings cell (physical.backward x)
    have lastCoordinate := embeddings cell (physical.backward y)
    rw [physical.right_inverse] at firstCoordinate
    rw [physical.right_inverse] at lastCoordinate
    refine ⟨cell,physical.backward x,physical.backward y,?_,?_,edge⟩
    · exact label_iso_injective whole (firstCoordinate.symm.trans atFirst)
    · exact label_iso_injective whole (lastCoordinate.symm.trans atLast)
  · rintro ⟨cell,x,y,atFirst,atLast,edge⟩
    let physical := electionPhysicalParallelInteriorLabels (labels cell)
    refine ⟨cell,physical.forward x,physical.forward y,(embeddings cell x).trans (congrArg whole.forward atFirst),
      (embeddings cell y).trans (congrArg whole.forward atLast),?_⟩
    change (family cell).val (physical.backward (physical.forward x)) (physical.backward (physical.forward y))
    rw [physical.left_inverse,physical.left_inverse]
    exact edge

/-- Actual accepted whole-Gamma graph stock at a complete independent
WORD-owner frame, filtered by genuine WHOLE physical sigma fixedness. -/
abbrev ElectionRMTCompleteWordFixedGammaSection {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {n : Nat} (word : ElectionRMTCompleteBoundaryWordOwner V n) :=
  {family : ElectionRMTCompleteWordGammaGraphFamily word //
    ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices word family) ∧
      transportedRelation permutation (electionRMTCompleteWordGammaGraphEvaluate word family)=
        electionRMTCompleteWordGammaGraphEvaluate word family}

noncomputable def electionRMTCompleteWordFixedGammaSectionListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (word : ElectionRMTCompleteBoundaryWordOwner V n) :
    FiniteListing (ElectionRMTCompleteWordFixedGammaSection vertices permutation word) :=
  subtypeListing (generalPiListing (finListing (n+2)) (fun cell => electionSPSeriesIrreducibleFactorListing
    (electionRMTCompleteWordOwnerCellListing vertices word cell))) (fun family =>
      ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices word family) ∧
        transportedRelation permutation (electionRMTCompleteWordGammaGraphEvaluate word family)=
          electionRMTCompleteWordGammaGraphEvaluate word family)

/-- BOTH true fixed whole-graph/native-word section maps along an actual
same-slot cell conjugacy commuting with original physical sigma. -/
noncomputable def electionRMTCompleteWordFixedGammaConjugacyLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat}
    (first second : ElectionRMTCompleteBoundaryWordOwner V n) (whole : LabelIso V V)
    (commutes : ∀ v,whole.forward (permutation.forward v)=permutation.forward (whole.forward v))
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell))
    (embeddings : ∀ cell v,electionRMTCompleteWordGammaEmbedding second cell
      ((electionPhysicalParallelInteriorLabels (labels cell)).forward v)=whole.forward (electionRMTCompleteWordGammaEmbedding first cell v)) :
    LabelIso (ElectionRMTCompleteWordFixedGammaSection vertices permutation first)
      (ElectionRMTCompleteWordFixedGammaSection vertices permutation second) :=
  restrictedLabelIso (electionRMTCompleteWordGammaCellConjugacyLabels first second labels) _ _ (fun family => by
    have native := election_rmt_histogram_weight_ENTIRE_Gamma_cell_conjugacy_ALL_native vertices first second labels family
    have graph := election_rmt_histogram_weight_ENTIRE_graph_conjugacy_fixed_IFF permutation whole commutes _ _
      (election_rmt_histogram_weight_ENTIRE_Gamma_cell_conjugacy_WHOLE_physical_graph first second whole labels embeddings family)
    rw [native]
    exact and_congr Iff.rfl graph)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH original signed-frame sections / complete WORD-owner true
whole-graph-fixed Gamma sections. The final native gate is unchanged. -/
noncomputable def electionRMTOriginalSignedFrameWordFixedGammaLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)
      (ElectionRMTCompleteWordFixedGammaSection vertices permutation (electionRMTPhysicalFrameWordOwner frame.val)) :=
  restrictedLabelIso (electionRMTPhysicalFrameWordGammaGraphLabels frame.val) _ _ (fun family => by
    let accepted := electionRMTPhysicalFrameAcceptedWordGammaGraphLabels vertices frame.val
    have gate : ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd family) ↔
        ElectionRMTCompleteWordGammaNativeAccepted (electionRMTCompleteWordGammaFamilyFiniteNative vertices
          (electionRMTPhysicalFrameWordOwner frame.val) ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward family)) := by
      constructor
      · intro valid
        exact (accepted.forward ⟨family,valid⟩).property
      · intro valid
        have original := (accepted.backward ⟨(electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward family,valid⟩).property
        change ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd
          ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).backward
            ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward family))) at original
        rw [(electionRMTPhysicalFrameWordGammaGraphLabels frame.val).left_inverse] at original
        exact original
    have graph : ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 family ↔
        transportedRelation permutation (electionRMTCompleteWordGammaGraphEvaluate (electionRMTPhysicalFrameWordOwner frame.val)
          ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward family))=
        electionRMTCompleteWordGammaGraphEvaluate (electionRMTPhysicalFrameWordOwner frame.val)
          ((electionRMTPhysicalFrameWordGammaGraphLabels frame.val).forward family) := by
      rw [election_rmt_word_coordinates_ENTIRE_GRAPH_family_WHOLE_physical_graph]
      exact (election_rmt_signed_frame_ENTIRE_WHOLE_graph_fixed_IFF_ALL_Gamma_covariance permutation phase frame.val frame.property.2 family).symm
    exact and_congr gate graph)

/-- Genuine complete-word fixed graph/native weight, counted directly on
independent physical Gamma graphs with the complete final native gate. -/
noncomputable def electionRMTCompleteWordTrueGammaNativeWeight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (word : ElectionRMTCompleteBoundaryWordOwner V n) : Nat :=
  finiteCardinality ⟨electionRMTCompleteWordFixedGammaSectionListing vertices permutation word⟩

theorem election_rmt_histogram_weight_ENTIRE_original_FRAME_section_count_IS_actual_WORD_GRAPH_weight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase frame⟩=
      electionRMTCompleteWordTrueGammaNativeWeight vertices permutation (electionRMTPhysicalFrameWordOwner frame.val) := by
  let labels := electionRMTOriginalSignedFrameWordFixedGammaLabels vertices permutation phase frame
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- Original complete physical word at one actual boundary and one actual
remaining-owner function. This population is independent of SOURCE recovery. -/
def electionRMTBoundaryActualOwnerWord {V : Type} (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (owner : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n phase)) : ElectionRMTCompleteBoundaryWordOwner V n :=
  ⟨boundary.val.val,boundary.val.property,owner.val⟩

noncomputable def electionRMTBoundaryOwnerHistogramPrivateLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (first second : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (same : electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) first=
      electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) second) :=
  electionSPActualOwnerHistogramConjugacy (electionRMTBoundaryRemainingListing vertices boundary.val)
    (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) first second same

/-- BOTH exact private maps in EVERY original word slot, furnished by the
actual whole-histogram conjugacy rather than by assumed factor independence. -/
noncomputable def electionRMTBoundaryOwnerHistogramCellLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (first second : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (same : electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) first=
      electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) second)
    (cell : Fin (n+2)) :
    LabelIso (ElectionRMTCompleteWordOwnerCell (electionRMTBoundaryActualOwnerWord permutation phase boundary first) cell)
      (ElectionRMTCompleteWordOwnerCell (electionRMTBoundaryActualOwnerWord permutation phase boundary second) cell) :=
  restrictedLabelIso (electionRMTBoundaryOwnerHistogramPrivateLabels vertices permutation phase boundary first second same)
    (fun v => first.val v=cell) (fun v => second.val v=cell) (fun v =>
      Iff.of_eq (congrArg (fun value => value=cell)
        (election_sp_histogram_conjugacy_ENTIRE_EVERY_actual_physical_owner_value
          (electionRMTBoundaryRemainingListing vertices boundary.val) (electionRMTBoundaryRemainingPermutation permutation phase boundary)
          (electionRMTGammaOwnerCompensatedIndexLabels n phase) first second same v)).symm)

/-- EVERY pole and EVERY private vertex of EVERY original Gamma retains
its actual whole physical coordinate under the histogram population maps. -/
theorem election_rmt_histogram_weight_ENTIRE_histogram_conjugacy_ALL_original_Gamma_embeddings {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (first second : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (same : electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) first=
      electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) second)
    (cell : Fin (n+2)) (v : Sum (Fin 2)
      (ElectionRMTCompleteWordOwnerCell (electionRMTBoundaryActualOwnerWord permutation phase boundary first) cell)) :
    electionRMTCompleteWordGammaEmbedding (electionRMTBoundaryActualOwnerWord permutation phase boundary second) cell
      ((electionPhysicalParallelInteriorLabels (electionRMTBoundaryOwnerHistogramCellLabels vertices permutation phase boundary first second same cell)).forward v)=
      (electionRMTBoundaryPrivateWholeLabels boundary.val (electionRMTBoundaryOwnerHistogramPrivateLabels vertices permutation phase boundary first second same)).forward
        (electionRMTCompleteWordGammaEmbedding (electionRMTBoundaryActualOwnerWord permutation phase boundary first) cell v) := by
  cases v with
  | inl pole =>
    change (if pole.val=0 then _ else _)=(electionRMTBoundaryPrivateWholeLabels boundary.val
      (electionRMTBoundaryOwnerHistogramPrivateLabels vertices permutation phase boundary first second same)).forward (if pole.val=0 then _ else _)
    split <;> exact (election_rmt_histogram_weight_ENTIRE_whole_map_EVERY_boundary_fixed _ _ _).symm
  | inr v =>
    exact (election_rmt_histogram_weight_ENTIRE_whole_map_EVERY_private_coordinate boundary.val
      (electionRMTBoundaryOwnerHistogramPrivateLabels vertices permutation phase boundary first second same) v.val).symm

/-- BOTH complete native-accepted WHOLE fixed-graph section maps for equal
actual owner histograms on the SAME original physical boundary. -/
noncomputable def electionRMTBoundaryOwnerHistogramTrueGammaSectionLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (first second : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (same : electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) first=
      electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) second) :
    LabelIso (ElectionRMTCompleteWordFixedGammaSection vertices permutation (electionRMTBoundaryActualOwnerWord permutation phase boundary first))
      (ElectionRMTCompleteWordFixedGammaSection vertices permutation (electionRMTBoundaryActualOwnerWord permutation phase boundary second)) :=
  electionRMTCompleteWordFixedGammaConjugacyLabels vertices permutation _ _
    (electionRMTBoundaryPrivateWholeLabels boundary.val (electionRMTBoundaryOwnerHistogramPrivateLabels vertices permutation phase boundary first second same))
    (election_rmt_histogram_weight_ENTIRE_whole_map_commutes_original_sigma permutation phase boundary _
      (election_sp_histogram_conjugacy_ENTIRE_actual_sigma_commutes (electionRMTBoundaryRemainingListing vertices boundary.val)
        (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) first second same))
    (electionRMTBoundaryOwnerHistogramCellLabels vertices permutation phase boundary first second same)
    (election_rmt_histogram_weight_ENTIRE_histogram_conjugacy_ALL_original_Gamma_embeddings vertices permutation phase boundary first second same)

/-- This genuine complete graph/native-word weight is constant on actual
owner histograms, by BOTH whole graph maps with EACH original slot retained. -/
theorem election_rmt_histogram_weight_ENTIRE_actual_WORD_GRAPH_native_weight_CONSTANT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (first second : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (same : electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) first=
      electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) second) :
    electionRMTCompleteWordTrueGammaNativeWeight vertices permutation (electionRMTBoundaryActualOwnerWord permutation phase boundary first)=
      electionRMTCompleteWordTrueGammaNativeWeight vertices permutation (electionRMTBoundaryActualOwnerWord permutation phase boundary second) := by
  let labels := electionRMTBoundaryOwnerHistogramTrueGammaSectionLabels vertices permutation phase boundary first second same
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- Independently counted true whole-Gamma graph weight at an actual
histogram; unrepresented histograms contribute zero. -/
noncomputable def electionRMTBoundaryHistogramTrueGammaNativeWeight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (matrix : ElectionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)) : Nat :=
  fiberConstantNatValue (electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
    (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (fun owner => electionRMTCompleteWordTrueGammaNativeWeight vertices permutation (electionRMTBoundaryActualOwnerWord permutation phase boundary owner)) matrix

theorem election_rmt_histogram_weight_ENTIRE_actual_matrix_true_WORD_GRAPH_native_weight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase)
    (owner : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
      (electionRMTGammaOwnerCompensatedIndexLabels n phase)) :
    electionRMTBoundaryHistogramTrueGammaNativeWeight vertices permutation phase boundary
      (electionSPActualOwnerHistogramMatrix (electionRMTBoundaryRemainingListing vertices boundary.val)
        (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) owner)=
      electionRMTCompleteWordTrueGammaNativeWeight vertices permutation (electionRMTBoundaryActualOwnerWord permutation phase boundary owner) :=
  fiber_constant_nat_value_at _ _
    (fun first second same => election_rmt_histogram_weight_ENTIRE_actual_WORD_GRAPH_native_weight_CONSTANT
      vertices permutation phase boundary first second same) owner

/-- ENTIRE actual boundary/owner complete GRAPH/native count is its derived
all-phase guarded multinomial sum, retaining the COMPLETE original native gate. -/
theorem election_rmt_histogram_weight_ENTIRE_actual_BOUNDARY_OWNER_GRAPH_native_GUARDED_MULTINOMIAL_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    ((electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map
        (fun owner => electionRMTCompleteWordTrueGammaNativeWeight vertices permutation
          (electionRMTBoundaryActualOwnerWord permutation phase boundary owner))).sum=
    ((electionRMTAllPhaseOwnerHistogramListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map (fun matrix =>
        electionRMTAllPhaseOwnerHistogramMultinomialFactor (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
          (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) matrix *
        electionRMTBoundaryHistogramTrueGammaNativeWeight vertices permutation phase boundary matrix)).sum := by
  have actual := congrArg List.sum (List.map_congr_left (fun owner _ =>
    election_rmt_histogram_weight_ENTIRE_actual_matrix_true_WORD_GRAPH_native_weight vertices permutation phase boundary owner)
      (l := (electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
        (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements))
  exact actual.symm.trans (election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM _ _ _ _
    (electionRMTBoundaryHistogramTrueGammaNativeWeight vertices permutation phase boundary))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Reconstructing an original signed frame from the independent complete
WORD gives exactly the independently counted whole fixed-Gamma weight.
The proof uses the actual BOTH allocation/WORD inverses, including degree. -/
theorem election_rmt_histogram_weight_ENTIRE_reconstructed_original_FRAME_count_IS_same_WORD_weight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool)
    (word : {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word}) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase
      ((electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).backward word)⟩=
      electionRMTCompleteWordTrueGammaNativeWeight vertices permutation word.val := by
  let frame := (electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).backward word
  have original := election_rmt_histogram_weight_ENTIRE_original_FRAME_section_count_IS_actual_WORD_GRAPH_weight vertices permutation phase frame
  let data : Sigma (fun m : {m : Nat // 0<m} => ElectionRMTCompleteBoundaryWordOwner V m.val) := ⟨⟨n,positive⟩,word.val⟩
  have recovered := (electionRMTIndependentPhysicalBoundaryWordOwnerLabels V).right_inverse data
  have weight := congrArg (fun data : Sigma (fun m : {m : Nat // 0<m} => ElectionRMTCompleteBoundaryWordOwner V m.val) =>
    electionRMTCompleteWordTrueGammaNativeWeight vertices permutation data.snd) recovered
  exact original.trans weight

/-- ENTIRE original signed SOURCE is the independent complete WORD/owner
sum of true whole-graph/native-word weights, with BOTH original maps used. -/
theorem election_rmt_histogram_weight_ENTIRE_original_SIGNED_SOURCE_count_IS_actual_WORD_GRAPH_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      ((electionRMTIndependentPhaseFixedWordOwnerListing vertices permutation n phase).elements.map
        (fun word => electionRMTCompleteWordTrueGammaNativeWeight vertices permutation word.val)).sum := by
  let labels := electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase
  let original := electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation (n+2) phase
  let independent := electionRMTIndependentPhaseFixedWordOwnerListing vertices permutation n phase
  let weight := fun frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation (n+2) phase =>
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase frame⟩
  have reindex := weighted_sum_relabel original independent labels weight (fun word => weight (labels.backward word))
    (fun frame => (congrArg weight (labels.left_inverse frame)).symm)
  have rows := congrArg List.sum (List.map_congr_left (fun word _ =>
    election_rmt_histogram_weight_ENTIRE_reconstructed_original_FRAME_count_IS_same_WORD_weight vertices permutation n positive phase word)
      (l := independent.elements))
  exact (election_rmt_signed_frame_ENTIRE_original_SIGNED_SOURCE_IS_independent_FRAME_SECTION_SUM vertices permutation (n+2) phase).trans
    (reindex.trans rows)

/-- ENTIRE original signed SOURCE count, reindexed by EVERY independent
covariant boundary and EVERY actual equivariant remaining-owner function.
Full native acceptance and true whole-graph covariance are still counted. -/
theorem election_rmt_histogram_weight_ENTIRE_original_SIGNED_SOURCE_count_IS_BOUNDARY_OWNER_actual_GRAPH_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      ((electionRMTCovariantBoundaryWordListing vertices permutation n phase).elements.map (fun boundary =>
        ((electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
          (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map
            (fun owner => electionRMTCompleteWordTrueGammaNativeWeight vertices permutation
              (electionRMTBoundaryActualOwnerWord permutation phase boundary owner))).sum)).sum := by
  let boundaries := electionRMTCovariantBoundaryWordListing vertices permutation n phase
  let owners := fun boundary : ElectionRMTCovariantBoundaryWord permutation n phase =>
    electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)
  let population := sigmaListing boundaries owners
  let labels := electionRMTPhaseFixedWordOwnerCovariantLabels permutation n phase
  let weight := fun data : Sigma (fun boundary : ElectionRMTCovariantBoundaryWord permutation n phase =>
      ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase boundary)
        (electionRMTGammaOwnerCompensatedIndexLabels n phase)) =>
    electionRMTCompleteWordTrueGammaNativeWeight vertices permutation (electionRMTBoundaryActualOwnerWord permutation phase data.fst data.snd)
  have reindex := weighted_sum_relabel (electionRMTIndependentPhaseFixedWordOwnerListing vertices permutation n phase) population labels
    (fun word => electionRMTCompleteWordTrueGammaNativeWeight vertices permutation word.val) weight (fun _ => rfl)
  exact (election_rmt_histogram_weight_ENTIRE_original_SIGNED_SOURCE_count_IS_actual_WORD_GRAPH_SUM vertices permutation n positive phase).trans
    (reindex.trans (weighted_sigma_sum boundaries owners weight))

/-- ENTIRE original all-order signed SOURCE count equals its actual
boundary SUM of guarded original-cycle multinomial/divisor-phase factors
times genuine whole-graph/native-word HISTOGRAM weights. All original
Gamma graphs, physical labels, closing/empty Q, flags, pins and final-only
acceptance survive the proved maps; no weighted independence is assumed. -/
theorem election_rmt_histogram_weight_ENTIRE_original_SIGNED_SOURCE_count_IS_boundary_GUARDED_HISTOGRAM_GRAPH_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      ((electionRMTCovariantBoundaryWordListing vertices permutation n phase).elements.map (fun boundary =>
        ((electionRMTAllPhaseOwnerHistogramListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
          (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map (fun matrix =>
            electionRMTAllPhaseOwnerHistogramMultinomialFactor (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
              (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) matrix *
            electionRMTBoundaryHistogramTrueGammaNativeWeight vertices permutation phase boundary matrix)).sum)).sum := by
  refine (election_rmt_histogram_weight_ENTIRE_original_SIGNED_SOURCE_count_IS_BOUNDARY_OWNER_actual_GRAPH_SUM
    vertices permutation n positive phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro boundary _
  exact election_rmt_histogram_weight_ENTIRE_actual_BOUNDARY_OWNER_GRAPH_native_GUARDED_MULTINOMIAL_SUM vertices permutation phase boundary

/-- The independently counted WORD weight equals the genuine unfuelled
Gamma/native product at its actual recovered original frame. The complete
word gate, all actual return profiles and derived period modes are retained. -/
theorem election_rmt_histogram_weight_ENTIRE_actual_WORD_GRAPH_weight_IS_original_unfuelled_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool)
    (word : {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word}) :
    let frame := (electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).backward word
    electionRMTCompleteWordTrueGammaNativeWeight vertices permutation word.val=
      ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
        ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
          electionSPNumericGammaEvaluator (electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit)
            (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
              (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) (codes.val orbit))).prod)).sum := by
  dsimp only
  let frame := (electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).backward word
  refine (election_rmt_histogram_weight_ENTIRE_reconstructed_original_FRAME_count_IS_same_WORD_weight
    vertices permutation n positive phase word).symm.trans ?_
  refine (election_rmt_return_product_ENTIRE_signed_FRAME_IS_native_WORD_SUM_SINGLE_return_GRAPH_PRODUCT vertices permutation phase frame).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_roster_histogram_ENTIRE_original_RETURNED_GRAPH_native_count_IS_HISTOGRAM_Gamma vertices permutation phase frame orbit (codes.val orbit)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Exact whole graph conjugacy transfers true sigma fixedness in BOTH
directions. Equality is on every physical pair, not only on native states. -/
theorem election_rmt_population_transport_ENTIRE_graph_conjugacy_fixed_IFF {V W : Type}
    (permutation : LabelIso V V) (target : LabelIso W W) (labels : LabelIso V W)
    (commutes : ∀ v,labels.forward (permutation.forward v)=target.forward (labels.forward v))
    (first : V→V→Prop) (second : W→W→Prop) (physical : ∀ a b,second (labels.forward a) (labels.forward b)=first a b) :
    transportedRelation permutation first=first ↔ transportedRelation target second=second := by
  rw [election_rmt_histogram_weight_ENTIRE_graph_fixed_IFF_ALL_forward_pairs,
    election_rmt_histogram_weight_ENTIRE_graph_fixed_IFF_ALL_forward_pairs]
  constructor
  · intro fixed a b
    have moved := physical (permutation.forward (labels.backward a)) (permutation.forward (labels.backward b))
    rw [commutes,commutes,labels.right_inverse,labels.right_inverse] at moved
    exact moved.trans ((fixed _ _).trans ((physical _ _).symm.trans (by rw [labels.right_inverse,labels.right_inverse])))
  · intro fixed a b
    have moved := fixed (labels.forward a) (labels.forward b)
    rw [←commutes,←commutes,physical,physical] at moved
    exact moved

/-- BOTH entire ordered Gamma-family maps along same-slot physical private
maps. Every original pole flag, closing cell and empty Q remain present. -/
noncomputable def electionRMTCompleteWordGammaPopulationLabels {V W : Type} {n : Nat}
    (first : ElectionRMTCompleteBoundaryWordOwner V n) (second : ElectionRMTCompleteBoundaryWordOwner W n)
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell)) :
    LabelIso (ElectionRMTCompleteWordGammaGraphFamily first) (ElectionRMTCompleteWordGammaGraphFamily second) :=
  dependentPiFiberwiseLabels _ _ (fun cell => electionSPFlatIrreducibleFactorLabels (labels cell))

/-- EVERY COMPLETE native state is unchanged in its original word slot. -/
theorem election_rmt_population_transport_ENTIRE_Gamma_conjugacy_ALL_native {V W : Type} {n : Nat}
    (vertices : FiniteListing V) (targets : FiniteListing W) (first : ElectionRMTCompleteBoundaryWordOwner V n) (second : ElectionRMTCompleteBoundaryWordOwner W n)
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell))
    (family : ElectionRMTCompleteWordGammaGraphFamily first) :
    electionRMTCompleteWordGammaFamilyFiniteNative targets second
      ((electionRMTCompleteWordGammaPopulationLabels first second labels).forward family)=
      electionRMTCompleteWordGammaFamilyFiniteNative vertices first family := by
  funext cell
  apply Subtype.ext
  exact election_sp_concat_ENTIRE_factor_original_code_invariant (labels cell) (family cell)

/-- The ENTIRE ordered native fold is retained, including final-only
acceptance after the complete closing Gamma. -/
theorem election_rmt_population_transport_ENTIRE_Gamma_conjugacy_COMPLETE_native_WORD {V W : Type} {n : Nat}
    (vertices : FiniteListing V) (targets : FiniteListing W) (first : ElectionRMTCompleteBoundaryWordOwner V n) (second : ElectionRMTCompleteBoundaryWordOwner W n)
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell))
    (family : ElectionRMTCompleteWordGammaGraphFamily first) :
    electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative targets second
      ((electionRMTCompleteWordGammaPopulationLabels first second labels).forward family))=
      electionRMTCompleteWordGammaNativeWordResult (electionRMTCompleteWordGammaFamilyFiniteNative vertices first family) :=
  congrArg electionRMTCompleteWordGammaNativeWordResult
    (election_rmt_population_transport_ENTIRE_Gamma_conjugacy_ALL_native vertices targets first second labels family)

/-- ENTIRE whole physical graph is conjugated by the actual embeddings,
with every directed edge retained and each Gamma still in its original slot. -/
theorem election_rmt_population_transport_ENTIRE_Gamma_conjugacy_WHOLE_physical_graph {V W : Type} {n : Nat}
    (first : ElectionRMTCompleteBoundaryWordOwner V n) (second : ElectionRMTCompleteBoundaryWordOwner W n) (whole : LabelIso V W)
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell))
    (embeddings : ∀ cell v,electionRMTCompleteWordGammaEmbedding second cell
      ((electionPhysicalParallelInteriorLabels (labels cell)).forward v)=whole.forward (electionRMTCompleteWordGammaEmbedding first cell v))
    (family : ElectionRMTCompleteWordGammaGraphFamily first) (a b : V) :
    electionRMTCompleteWordGammaGraphEvaluate second
      ((electionRMTCompleteWordGammaPopulationLabels first second labels).forward family) (whole.forward a) (whole.forward b)=
      electionRMTCompleteWordGammaGraphEvaluate first family a b := by
  apply propext
  constructor
  · rintro ⟨cell,x,y,atFirst,atLast,edge⟩
    let physical := electionPhysicalParallelInteriorLabels (labels cell)
    have firstCoordinate := embeddings cell (physical.backward x)
    have lastCoordinate := embeddings cell (physical.backward y)
    rw [physical.right_inverse] at firstCoordinate
    rw [physical.right_inverse] at lastCoordinate
    refine ⟨cell,physical.backward x,physical.backward y,?_,?_,edge⟩
    · exact label_iso_injective whole (firstCoordinate.symm.trans atFirst)
    · exact label_iso_injective whole (lastCoordinate.symm.trans atLast)
  · rintro ⟨cell,x,y,atFirst,atLast,edge⟩
    let physical := electionPhysicalParallelInteriorLabels (labels cell)
    refine ⟨cell,physical.forward x,physical.forward y,(embeddings cell x).trans (congrArg whole.forward atFirst),
      (embeddings cell y).trans (congrArg whole.forward atLast),?_⟩
    change (family cell).val (physical.backward (physical.forward x)) (physical.backward (physical.forward y))
    rw [physical.left_inverse,physical.left_inverse]
    exact edge

/-- BOTH true fixed whole-graph/native-word section maps along an actual
same-slot cell conjugacy commuting with original physical sigma. -/
noncomputable def electionRMTCompleteWordFixedGammaPopulationLabels {V W : Type}
    (vertices : FiniteListing V) (targets : FiniteListing W) (permutation : LabelIso V V) (target : LabelIso W W) {n : Nat}
    (first : ElectionRMTCompleteBoundaryWordOwner V n) (second : ElectionRMTCompleteBoundaryWordOwner W n) (whole : LabelIso V W)
    (commutes : ∀ v,whole.forward (permutation.forward v)=target.forward (whole.forward v))
    (labels : ∀ cell,LabelIso (ElectionRMTCompleteWordOwnerCell first cell) (ElectionRMTCompleteWordOwnerCell second cell))
    (embeddings : ∀ cell v,electionRMTCompleteWordGammaEmbedding second cell
      ((electionPhysicalParallelInteriorLabels (labels cell)).forward v)=whole.forward (electionRMTCompleteWordGammaEmbedding first cell v)) :
    LabelIso (ElectionRMTCompleteWordFixedGammaSection vertices permutation first)
      (ElectionRMTCompleteWordFixedGammaSection targets target second) :=
  restrictedLabelIso (electionRMTCompleteWordGammaPopulationLabels first second labels) _ _ (fun family => by
    have native := election_rmt_population_transport_ENTIRE_Gamma_conjugacy_ALL_native vertices targets first second labels family
    have graph := election_rmt_population_transport_ENTIRE_graph_conjugacy_fixed_IFF permutation target whole commutes _ _
      (election_rmt_population_transport_ENTIRE_Gamma_conjugacy_WHOLE_physical_graph first second whole labels embeddings family)
    rw [native]
    exact and_congr Iff.rfl graph)


end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH whole physical maps between arbitrary independent boundary/private
populations. The same literal boundary index is retained at BOTH ends. -/
noncomputable def electionRMTBoundaryPairWholeLabels {V W : Type} {n : Nat}
    (first : ElectionRMTDistinctBoundaryWord V n) (second : ElectionRMTDistinctBoundaryWord W n)
    (privateLabels : LabelIso {v : V // ∀ p,v≠first.val p} {v : W // ∀ p,v≠second.val p}) : LabelIso V W :=
  (electionRMTBoundaryWholePopulationLabels first).symm.trans
    ((sumLabelIso (LabelIso.identity _) privateLabels).trans (electionRMTBoundaryWholePopulationLabels second))

theorem election_rmt_boundary_transport_ENTIRE_EVERY_boundary_coordinate {V W : Type} {n : Nat}
    (first : ElectionRMTDistinctBoundaryWord V n) (second : ElectionRMTDistinctBoundaryWord W n)
    (privateLabels : LabelIso {v : V // ∀ p,v≠first.val p} {v : W // ∀ p,v≠second.val p}) (p : Sum (Fin 2) (Fin n)) :
    (electionRMTBoundaryPairWholeLabels first second privateLabels).forward (first.val p)=second.val p := by
  let labels := electionRMTBoundaryWholePopulationLabels first
  change (electionRMTBoundaryWholePopulationLabels second).forward
    ((sumLabelIso (LabelIso.identity _) privateLabels).forward (labels.backward (labels.forward (Sum.inl p))))=_
  rw [labels.left_inverse]
  rfl

theorem election_rmt_boundary_transport_ENTIRE_EVERY_private_coordinate {V W : Type} {n : Nat}
    (first : ElectionRMTDistinctBoundaryWord V n) (second : ElectionRMTDistinctBoundaryWord W n)
    (privateLabels : LabelIso {v : V // ∀ p,v≠first.val p} {v : W // ∀ p,v≠second.val p}) (v : {v : V // ∀ p,v≠first.val p}) :
    (electionRMTBoundaryPairWholeLabels first second privateLabels).forward v.val=(privateLabels.forward v).val := by
  let labels := electionRMTBoundaryWholePopulationLabels first
  change (electionRMTBoundaryWholePopulationLabels second).forward
    ((sumLabelIso (LabelIso.identity _) privateLabels).forward (labels.backward (labels.forward (Sum.inr v))))=_
  rw [labels.left_inverse]
  rfl

/-- Actual complement covariance extends to WHOLE physical covariance at
EVERY boundary and private vertex, for arbitrary signed phase and sigma. -/
theorem election_rmt_boundary_transport_ENTIRE_WHOLE_permutation_commutes {V W : Type}
    (permutation : LabelIso V V) (target : LabelIso W W) {n : Nat} (phase : Fin (n+2)×Bool)
    (first : ElectionRMTCovariantBoundaryWord permutation n phase) (second : ElectionRMTCovariantBoundaryWord target n phase)
    (privateLabels : LabelIso {v : V // ∀ p,v≠first.val.val p} {v : W // ∀ p,v≠second.val.val p})
    (commutes : ∀ v,privateLabels.forward ((electionRMTBoundaryRemainingPermutation permutation phase first).forward v)=
      (electionRMTBoundaryRemainingPermutation target phase second).forward (privateLabels.forward v)) (v : V) :
    (electionRMTBoundaryPairWholeLabels first.val second.val privateLabels).forward (permutation.forward v)=
      target.forward ((electionRMTBoundaryPairWholeLabels first.val second.val privateLabels).forward v) := by
  by_cases inside : ∃ p,v=first.val.val p
  · obtain ⟨p,rfl⟩ := inside
    let positions := electionRMTBoundaryWordPositionLabels n
    let action := electionRMTBoundaryCompensatedIndexLabels n phase
    have moved := first.property (positions.forward p)
    have next := second.property (positions.forward p)
    change permutation.forward (first.val.val (positions.backward (positions.forward p)))=
      first.val.val (positions.backward (action.forward (positions.forward p))) at moved
    change target.forward (second.val.val (positions.backward (positions.forward p)))=
      second.val.val (positions.backward (action.forward (positions.forward p))) at next
    rw [positions.left_inverse] at moved next
    rw [moved,election_rmt_boundary_transport_ENTIRE_EVERY_boundary_coordinate,
      election_rmt_boundary_transport_ENTIRE_EVERY_boundary_coordinate]
    exact next.symm
  · let point : {v : V // ∀ p,v≠first.val.val p} := ⟨v,fun p same => inside ⟨p,same⟩⟩
    have moved := election_rmt_boundary_transport_ENTIRE_EVERY_private_coordinate first.val second.val privateLabels
      ((electionRMTBoundaryRemainingPermutation permutation phase first).forward point)
    have old := election_rmt_boundary_transport_ENTIRE_EVERY_private_coordinate first.val second.val privateLabels point
    exact moved.trans ((congrArg Subtype.val (commutes point)).trans (congrArg target.forward old.symm))

noncomputable def electionRMTBoundaryOwnerPopulationCellLabels {V W : Type}
    (permutation : LabelIso V V) (target : LabelIso W W) {n : Nat} (phase : Fin (n+2)×Bool)
    (first : ElectionRMTCovariantBoundaryWord permutation n phase) (second : ElectionRMTCovariantBoundaryWord target n phase)
    (privateLabels : LabelIso {v : V // ∀ p,v≠first.val.val p} {v : W // ∀ p,v≠second.val.val p})
    (owner : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase first) (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (other : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation target phase second) (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (owners : ∀ v,other.val (privateLabels.forward v)=owner.val v) (cell : Fin (n+2)) :
    LabelIso (ElectionRMTCompleteWordOwnerCell (electionRMTBoundaryActualOwnerWord permutation phase first owner) cell)
      (ElectionRMTCompleteWordOwnerCell (electionRMTBoundaryActualOwnerWord target phase second other) cell) :=
  restrictedLabelIso privateLabels (fun v => owner.val v=cell) (fun v => other.val v=cell)
    (fun v => Iff.of_eq (congrArg (fun value => value=cell) (owners v)).symm)

/-- EVERY Gamma pole and private vertex retains its prescribed actual
whole physical coordinate across independent boundary populations. -/
theorem election_rmt_boundary_transport_ENTIRE_ALL_Gamma_embeddings {V W : Type}
    (permutation : LabelIso V V) (target : LabelIso W W) {n : Nat} (phase : Fin (n+2)×Bool)
    (first : ElectionRMTCovariantBoundaryWord permutation n phase) (second : ElectionRMTCovariantBoundaryWord target n phase)
    (privateLabels : LabelIso {v : V // ∀ p,v≠first.val.val p} {v : W // ∀ p,v≠second.val.val p})
    (owner : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase first) (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (other : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation target phase second) (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (owners : ∀ v,other.val (privateLabels.forward v)=owner.val v) (cell : Fin (n+2))
    (v : Sum (Fin 2) (ElectionRMTCompleteWordOwnerCell (electionRMTBoundaryActualOwnerWord permutation phase first owner) cell)) :
    electionRMTCompleteWordGammaEmbedding (electionRMTBoundaryActualOwnerWord target phase second other) cell
      ((electionPhysicalParallelInteriorLabels (electionRMTBoundaryOwnerPopulationCellLabels permutation target phase first second privateLabels owner other owners cell)).forward v)=
      (electionRMTBoundaryPairWholeLabels first.val second.val privateLabels).forward
        (electionRMTCompleteWordGammaEmbedding (electionRMTBoundaryActualOwnerWord permutation phase first owner) cell v) := by
  cases v with
  | inl pole =>
    change (if pole.val=0 then _ else _)=(electionRMTBoundaryPairWholeLabels first.val second.val privateLabels).forward (if pole.val=0 then _ else _)
    split <;> exact (election_rmt_boundary_transport_ENTIRE_EVERY_boundary_coordinate _ _ _ _).symm
  | inr v => exact (election_rmt_boundary_transport_ENTIRE_EVERY_private_coordinate first.val second.val privateLabels v.val).symm

/-- BOTH full accepted true fixed-Gamma graph maps across a genuine
physical complement conjugacy, preserving COMPLETE original native words. -/
noncomputable def electionRMTBoundaryOwnerPopulationSectionLabels {V W : Type}
    (vertices : FiniteListing V) (targets : FiniteListing W) (permutation : LabelIso V V) (target : LabelIso W W)
    {n : Nat} (phase : Fin (n+2)×Bool)
    (first : ElectionRMTCovariantBoundaryWord permutation n phase) (second : ElectionRMTCovariantBoundaryWord target n phase)
    (privateLabels : LabelIso {v : V // ∀ p,v≠first.val.val p} {v : W // ∀ p,v≠second.val.val p})
    (commutes : ∀ v,privateLabels.forward ((electionRMTBoundaryRemainingPermutation permutation phase first).forward v)=
      (electionRMTBoundaryRemainingPermutation target phase second).forward (privateLabels.forward v))
    (owner : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation permutation phase first) (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (other : ElectionSPActualEquivariantFunction (electionRMTBoundaryRemainingPermutation target phase second) (electionRMTGammaOwnerCompensatedIndexLabels n phase))
    (owners : ∀ v,other.val (privateLabels.forward v)=owner.val v) :
    LabelIso (ElectionRMTCompleteWordFixedGammaSection vertices permutation (electionRMTBoundaryActualOwnerWord permutation phase first owner))
      (ElectionRMTCompleteWordFixedGammaSection targets target (electionRMTBoundaryActualOwnerWord target phase second other)) :=
  electionRMTCompleteWordFixedGammaPopulationLabels vertices targets permutation target _ _
    (electionRMTBoundaryPairWholeLabels first.val second.val privateLabels)
    (election_rmt_boundary_transport_ENTIRE_WHOLE_permutation_commutes permutation target phase first second privateLabels commutes)
    (electionRMTBoundaryOwnerPopulationCellLabels permutation target phase first second privateLabels owner other owners)
    (election_rmt_boundary_transport_ENTIRE_ALL_Gamma_embeddings permutation target phase first second privateLabels owner other owners)

/-- Genuine boundary coefficient includes EVERY actual owner function and
its complete accepted whole fixed-Gamma graph/native-word weight. -/
noncomputable def electionRMTBoundaryTrueGammaCoefficient {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) : Nat :=
  ((electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
    (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map
      (fun owner => electionRMTCompleteWordTrueGammaNativeWeight vertices permutation
        (electionRMTBoundaryActualOwnerWord permutation phase boundary owner))).sum

/-- ENTIRE boundary Gamma/native coefficient is preserved by a genuine
physical complement conjugacy, with arbitrary sigma on BOTH carriers. -/
theorem election_rmt_boundary_transport_ENTIRE_true_Gamma_coefficient_conjugacy {V W : Type}
    (vertices : FiniteListing V) (targets : FiniteListing W) (permutation : LabelIso V V) (target : LabelIso W W)
    {n : Nat} (phase : Fin (n+2)×Bool)
    (first : ElectionRMTCovariantBoundaryWord permutation n phase) (second : ElectionRMTCovariantBoundaryWord target n phase)
    (privateLabels : LabelIso {v : V // ∀ p,v≠first.val.val p} {v : W // ∀ p,v≠second.val.val p})
    (commutes : ∀ v,privateLabels.forward ((electionRMTBoundaryRemainingPermutation permutation phase first).forward v)=
      (electionRMTBoundaryRemainingPermutation target phase second).forward (privateLabels.forward v)) :
    electionRMTBoundaryTrueGammaCoefficient vertices permutation phase first=electionRMTBoundaryTrueGammaCoefficient targets target phase second := by
  let owners := electionSPActualCycleFunctionConjugacyLabels (electionRMTBoundaryRemainingPermutation permutation phase first)
    (electionRMTBoundaryRemainingPermutation target phase second) privateLabels (electionRMTGammaOwnerCompensatedIndexLabels n phase) commutes
  refine weighted_sum_relabel _ _ owners _ _ ?_
  intro owner
  let labels := electionRMTBoundaryOwnerPopulationSectionLabels vertices targets permutation target phase first second privateLabels commutes
    owner (owners.forward owner) (election_sp_remainder_ENTIRE_actual_function_conjugacy_EVERY_physical_value _ _ privateLabels _ commutes owner)
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Numeric complement inventory derived solely from original sigma minus
the actual boundary-index inventory. The support bound is original carrier
size; validity holds even when the boundary population is empty. -/
noncomputable def electionRMTRemainingInventoryNumericProfile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (phase : Fin (n+2)×Bool) : NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity k := PermutationOrbitInventory vertices permutation k-
    PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k
  zero := by rw [permutation_orbit_inventory_zero];exact Nat.zero_sub _
  outside k above := by
    have empty : PermutationOrbitInventory vertices permutation k=0 := (actualPermutationNumericProfile vertices permutation).outside k above
    rw [empty]
    exact Nat.zero_sub _

/-- Literal canonical whole physical stock: EVERY ordered boundary index
plus the independently realized exact private-cycle profile. -/
abbrev ElectionRMTCanonicalBoundaryPopulation (profile : NumericCycleProfile) (n : Nat) :=
  Sum (Sum (Fin 2) (Fin n)) (NumericCycleProfileVertex profile)

noncomputable def electionRMTCanonicalBoundaryPopulationListing (profile : NumericCycleProfile) (n : Nat) :=
  sumListing (sumListing (finListing 2) (finListing n)) (numericCycleProfileVertexListing profile)

def electionRMTRawBoundaryCompensatedIndexLabels (n : Nat) (phase : Fin (n+2)×Bool) :=
  (electionRMTBoundaryWordPositionLabels n).trans
    ((electionRMTBoundaryCompensatedIndexLabels n phase).trans (electionRMTBoundaryWordPositionLabels n).symm)

noncomputable def electionRMTCanonicalBoundaryPermutation (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) :=
  (electionRMTRawBoundaryCompensatedIndexLabels n phase).sum (numericCycleProfilePermutation profile)

/-- The literal independent canonical boundary is genuinely covariant
under the DERIVED original compensated boundary action. -/
noncomputable def electionRMTCanonicalCovariantBoundary (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) :
    ElectionRMTCovariantBoundaryWord (electionRMTCanonicalBoundaryPermutation profile n phase) n phase := by
  refine ⟨⟨Sum.inl,fun _ _ same => Sum.inl.inj same⟩,?_⟩
  intro i
  let positions := electionRMTBoundaryWordPositionLabels n
  let action := electionRMTBoundaryCompensatedIndexLabels n phase
  change Sum.inl (positions.backward (action.forward (positions.forward (positions.backward i))))=
    (Sum.inl (positions.backward (action.forward i)) : ElectionRMTCanonicalBoundaryPopulation profile n)
  rw [positions.right_inverse]

/-- BOTH private-profile/canonical off-WORD physical maps, retaining all
empty and nonempty original private populations. -/
noncomputable def electionRMTCanonicalBoundaryPrivateLabels (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) :
    LabelIso (NumericCycleProfileVertex profile)
      {v : ElectionRMTCanonicalBoundaryPopulation profile n // ∀ p,v≠(electionRMTCanonicalCovariantBoundary profile n phase).val.val p} where
  forward v := ⟨Sum.inr v,by intro p same;change Sum.inr v=Sum.inl p at same;cases same⟩
  backward
    | ⟨Sum.inl p,outside⟩ => False.elim (outside p rfl)
    | ⟨Sum.inr v,_⟩ => v
  left_inverse _ := rfl
  right_inverse v := by
    rcases v with ⟨v,outside⟩
    cases v with
    | inl p => exact False.elim (outside p rfl)
    | inr v => rfl

theorem election_rmt_canonical_boundary_ENTIRE_private_labels_commute (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool)
    (v : NumericCycleProfileVertex profile) :
    (electionRMTCanonicalBoundaryPrivateLabels profile n phase).forward ((numericCycleProfilePermutation profile).forward v)=
      (electionRMTBoundaryRemainingPermutation (electionRMTCanonicalBoundaryPermutation profile n phase) phase
        (electionRMTCanonicalCovariantBoundary profile n phase)).forward ((electionRMTCanonicalBoundaryPrivateLabels profile n phase).forward v) :=
by
  apply Subtype.ext
  change Sum.inr ((numericCycleProfilePermutation profile).forward v)=
    (electionRMTCanonicalBoundaryPermutation profile n phase).forward (Sum.inr v)
  rfl

/-- EVERY actual original complement has exactly the pure original-minus-
boundary numeric inventory, at ALL natural lengths, with no finite cutoff. -/
theorem election_rmt_canonical_boundary_ENTIRE_original_remaining_inventory_IS_numeric_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    PermutationOrbitInventory (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary)=
      (electionRMTRemainingInventoryNumericProfile vertices permutation n phase).multiplicity := by
  funext k
  exact election_rmt_complement_inventory_ENTIRE_remaining_inventory_IS_original_MINUS_boundary vertices permutation phase boundary k

/-- BOTH actual complement/canonical profile maps and physical-cycle
conjugacy, derived from the protected complete original inventory theorem. -/
noncomputable def electionRMTActualBoundaryCanonicalPrivateLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :=
  (numericCycleProfileSourceLabels (electionRMTBoundaryRemainingListing vertices boundary.val)
    (electionRMTBoundaryRemainingPermutation permutation phase boundary)
    (electionRMTRemainingInventoryNumericProfile vertices permutation n phase)
    (election_rmt_canonical_boundary_ENTIRE_original_remaining_inventory_IS_numeric_profile vertices permutation phase boundary)).trans
      (electionRMTCanonicalBoundaryPrivateLabels (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n phase)

theorem election_rmt_canonical_boundary_ENTIRE_actual_private_labels_commute {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) (v : {v : V // ∀ p,v≠boundary.val.val p}) :
    (electionRMTActualBoundaryCanonicalPrivateLabels vertices permutation phase boundary).forward
      ((electionRMTBoundaryRemainingPermutation permutation phase boundary).forward v)=
      (electionRMTBoundaryRemainingPermutation
        (electionRMTCanonicalBoundaryPermutation (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n phase) phase
        (electionRMTCanonicalCovariantBoundary (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n phase)).forward
          ((electionRMTActualBoundaryCanonicalPrivateLabels vertices permutation phase boundary).forward v) := by
  let profile := electionRMTRemainingInventoryNumericProfile vertices permutation n phase
  exact (congrArg (electionRMTCanonicalBoundaryPrivateLabels profile n phase).forward
    (numeric_cycle_profile_source_labels_commutes (electionRMTBoundaryRemainingListing vertices boundary.val)
      (electionRMTBoundaryRemainingPermutation permutation phase boundary) profile
      (election_rmt_canonical_boundary_ENTIRE_original_remaining_inventory_IS_numeric_profile vertices permutation phase boundary) v)).trans
        (election_rmt_canonical_boundary_ENTIRE_private_labels_commute profile n phase _)

/-- Independent canonical complete graph/native coefficient is parameterized
ONLY by an exact numeric private profile and the original signed phase. -/
noncomputable def electionRMTCanonicalBoundaryTrueGammaCoefficient (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) : Nat :=
  electionRMTBoundaryTrueGammaCoefficient (electionRMTCanonicalBoundaryPopulationListing profile n)
    (electionRMTCanonicalBoundaryPermutation profile n phase) phase (electionRMTCanonicalCovariantBoundary profile n phase)

/-- EVERY original covariant physical boundary has the SAME canonical
Gamma/native coefficient, through BOTH genuine entire physical graph maps. -/
theorem election_rmt_canonical_boundary_ENTIRE_EVERY_original_boundary_coefficient_IS_numeric_profile_coefficient {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {n : Nat} (phase : Fin (n+2)×Bool)
    (boundary : ElectionRMTCovariantBoundaryWord permutation n phase) :
    electionRMTBoundaryTrueGammaCoefficient vertices permutation phase boundary=
      electionRMTCanonicalBoundaryTrueGammaCoefficient (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n phase :=
  election_rmt_boundary_transport_ENTIRE_true_Gamma_coefficient_conjugacy vertices _ permutation _ phase boundary _
    (electionRMTActualBoundaryCanonicalPrivateLabels vertices permutation phase boundary)
    (election_rmt_canonical_boundary_ENTIRE_actual_private_labels_commute vertices permutation phase boundary)

/-- ENTIRE original all-order signed SOURCE count is the exact original
boundary phase/FALLING factor times the genuine canonical Gamma/native
coefficient at the original-minus-boundary profile. Empty/impossible boundary
populations give zero via the same exact formula. All original graphs/pins,
closing/empty Q, full native-word acceptance and independent stocks survive. -/
theorem election_rmt_canonical_boundary_ENTIRE_original_SIGNED_SOURCE_count_IS_boundary_PHASE_FALLING_times_numeric_profile_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase *
        electionRMTCanonicalBoundaryTrueGammaCoefficient (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n phase := by
  refine (election_rmt_histogram_weight_ENTIRE_original_SIGNED_SOURCE_count_IS_BOUNDARY_OWNER_actual_GRAPH_SUM vertices permutation n positive phase).trans ?_
  have rows := congrArg List.sum (List.map_congr_left (fun boundary _ =>
    election_rmt_canonical_boundary_ENTIRE_EVERY_original_boundary_coefficient_IS_numeric_profile_coefficient vertices permutation phase boundary)
      (l := (electionRMTCovariantBoundaryWordListing vertices permutation n phase).elements))
  refine rows.trans ((sum_map_constant _ _).trans ?_)
  have boundaries := (cardinality_from_listing _ (electionRMTCovariantBoundaryWordListing vertices permutation n phase)).symm.trans
    (election_rmt_boundary_cycles_ENTIRE_original_COVARIANT_BOUNDARY_WORD_count_IS_PHASE_FALLING vertices permutation n phase)
  exact congrArg (fun count => count*electionRMTCanonicalBoundaryTrueGammaCoefficient
    (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n phase) boundaries

/-- The same canonical coefficient is the actual guarded owner-histogram
multinomial/divisor-phase sum with COMPLETE native-accepted fixed-graph weights. -/
theorem election_rmt_canonical_boundary_ENTIRE_numeric_profile_Gamma_coefficient_IS_guarded_HISTOGRAM_SUM
    (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) :
    let vertices := electionRMTCanonicalBoundaryPopulationListing profile n
    let permutation := electionRMTCanonicalBoundaryPermutation profile n phase
    let boundary := electionRMTCanonicalCovariantBoundary profile n phase
    electionRMTCanonicalBoundaryTrueGammaCoefficient profile n phase=
      ((electionRMTAllPhaseOwnerHistogramListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
        (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map (fun matrix =>
          electionRMTAllPhaseOwnerHistogramMultinomialFactor (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
            (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase) matrix *
          electionRMTBoundaryHistogramTrueGammaNativeWeight vertices permutation phase boundary matrix)).sum :=
  election_rmt_histogram_weight_ENTIRE_actual_BOUNDARY_OWNER_GRAPH_native_GUARDED_MULTINOMIAL_SUM _ _ _ _

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Genuine unfuelled Gamma/native coefficient on the canonical exact
private profile. Every actual owner, complete final word and returned
Gamma profile/mode is evaluated, with no recursion fuel or size cutoff. -/
noncomputable def electionRMTCanonicalUnfuelledGammaCoefficient (profile : NumericCycleProfile)
    (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) : Nat :=
  let vertices := electionRMTCanonicalBoundaryPopulationListing profile n
  let permutation := electionRMTCanonicalBoundaryPermutation profile n phase
  let boundary := electionRMTCanonicalCovariantBoundary profile n phase
  ((electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
    (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map (fun owner =>
      let word := (electionRMTPhaseFixedWordOwnerCovariantLabels permutation n phase).backward ⟨boundary,owner⟩
      let frame := (electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).backward word
      ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
        ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
          electionSPNumericGammaEvaluator (electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit)
            (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
              (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) (codes.val orbit))).prod)).sum)).sum

/-- Canonical coefficient counts genuine full accepted fixed Gamma graphs
EXACTLY, by the original BOTH frame/word maps and unfuelled Gamma/native cells. -/
theorem election_rmt_canonical_boundary_ENTIRE_true_profile_coefficient_IS_unfuelled_Gamma_native_coefficient
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    electionRMTCanonicalBoundaryTrueGammaCoefficient profile n phase=
      electionRMTCanonicalUnfuelledGammaCoefficient profile n positive phase := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  exact election_rmt_histogram_weight_ENTIRE_actual_WORD_GRAPH_weight_IS_original_unfuelled_Gamma_SUM _ _ n positive phase
    ((electionRMTPhaseFixedWordOwnerCovariantLabels (electionRMTCanonicalBoundaryPermutation profile n phase) n phase).backward
      ⟨electionRMTCanonicalCovariantBoundary profile n phase,owner⟩)

/-- ENTIRE original all-order signed SOURCE count is its exact original
boundary phase/FALLING factor times the genuine unfuelled Gamma/native
coefficient at the original-minus-boundary numeric private inventory.
Original physical domain, marks, flags, complete native gate and independent
populations are preserved by BOTH complete physical graph maps. -/
theorem election_rmt_canonical_boundary_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_unfuelled_Gamma_coefficient {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase *
        electionRMTCanonicalUnfuelledGammaCoefficient (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n positive phase :=
  (election_rmt_canonical_boundary_ENTIRE_original_SIGNED_SOURCE_count_IS_boundary_PHASE_FALLING_times_numeric_profile_Gamma
    vertices permutation n positive phase).trans
      (congrArg (fun coefficient => electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase * coefficient)
        (election_rmt_canonical_boundary_ENTIRE_true_profile_coefficient_IS_unfuelled_Gamma_native_coefficient
          (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n positive phase))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- A numeric returned column defined ONLY from a realized actual
length/owner-orbit matrix and its genuine target return period. Its finite
support is derived from the original physical carrier, not imposed as a cutoff. -/
noncomputable def electionRMTRealizedOwnerHistogramColumnProfile {U W : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (target : LabelIso W W)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source target)
    (realized : ∃ owner,electionSPActualOwnerHistogramMatrix vertices source target owner=matrix)
    (color : PermutationOrbit target) (period : Nat) (positive : 0<period) : NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity q := if within : period*q≤vertices.elements.length then
    (matrix ⟨period*q,Nat.lt_succ_of_le within⟩ color).val else 0
  zero := by
    simp only [Nat.mul_zero,dite_eq_left (Nat.zero_le _)]
    obtain ⟨owner,rfl⟩ := realized
    exact (election_sp_histogram_conjugacy_ENTIRE_matrix_entry_IS_actual_histogram vertices source target owner ⟨0,by omega⟩ color).trans
      (election_sp_owner_histogram_ENTIRE_actual_cycle_histogram_ZERO_length vertices source target owner color)
  outside q above := by
    have product : q≤period*q := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (Nat.succ_le_of_lt positive)
    exact dite_eq_right (by omega)

/-- Every genuine actual owner return profile equals its matrix-ONLY
numeric column, including all natural lengths outside the derived support. -/
theorem election_rmt_literal_matrix_ENTIRE_actual_owner_return_profile_IS_numeric_MATRIX_column {U W : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (target : LabelIso W W)
    (owner : ElectionSPActualEquivariantFunction source target) (i : W) (period : Nat)
    (exactTarget : ExactPermutationPeriod target i period) :
    electionSPActualOwnerHistogramReturnProfile vertices source target owner i period exactTarget=
      electionRMTRealizedOwnerHistogramColumnProfile vertices source target
        (electionSPActualOwnerHistogramMatrix vertices source target owner) ⟨owner,rfl⟩
        (permutationOrbitOf target i) period exactTarget.1 := by
  apply election_sp_owner_profile_ENTIRE_numeric_profile_ext
  · rfl
  funext q
  change electionSPActualOwnerOrbitCycleHistogram vertices source target owner (period*q) (permutationOrbitOf target i)=
    if within : period*q≤vertices.elements.length then
      ((electionSPActualOwnerHistogramMatrix vertices source target owner) ⟨period*q,Nat.lt_succ_of_le within⟩ (permutationOrbitOf target i)).val else 0
  by_cases within : period*q≤vertices.elements.length
  · rw [dite_eq_left within]
    exact (election_sp_histogram_conjugacy_ENTIRE_matrix_entry_IS_actual_histogram vertices source target owner ⟨period*q,Nat.lt_succ_of_le within⟩ (permutationOrbitOf target i)).symm
  · rw [dite_eq_right within]
    exact election_sp_owner_histogram_ENTIRE_actual_cycle_histogram_outside_original_size vertices source target owner (period*q) (by omega) _

/-- BOTH actual slot-owner/finite literal-owner fiber maps. The original
physical vertex is the identity at BOTH ends; only the owner name is changed. -/
noncomputable def electionRMTSignedLiteralOwnerFiberLabels {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    LabelIso (ElectionSPActualFunctionFiber (electionRMTSignedFrameRemainingPermutation permutation phase frame)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots
      (electionRMTSignedFrameActualOwnerFunction permutation phase frame) slot)
      (ElectionSPActualFunctionFiber (electionRMTSignedFrameRemainingPermutation permutation phase frame)
        (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
          (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)
        (electionRMTSignedFrameLiteralOwnerFunction permutation phase frame)
        ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)) where
  forward v := ⟨v.val,congrArg (electionRMTGammaClosingFirstRoster frame.val.snd).forward v.property⟩
  backward v := ⟨v.val,label_iso_injective (electionRMTGammaClosingFirstRoster frame.val.snd) v.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

/-- Numeric Gamma column of the literal original finite owner histogram.
The color is the actual literal owner orbit, and its period is DERIVED from
the exact original slot period through the proved roster conjugacy. -/
noncomputable def electionRMTSignedGammaLiteralHistogramColumnProfile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :=
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let source := electionRMTSignedFrameRemainingPermutation permutation phase frame
  let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
    (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let remaining := electionRMTSignedFrameRemainingListing vertices permutation phase frame
  let owner := electionRMTSignedFrameLiteralOwnerFunction permutation phase frame
  let i := (electionRMTGammaClosingFirstRoster frame.val.snd).forward (permutationOrbitRepresentative matching.slots orbit)
  let period := finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd) matching.slots orbit
  electionRMTRealizedOwnerHistogramColumnProfile remaining source target
    (electionSPActualOwnerHistogramMatrix remaining source target owner) ⟨owner,rfl⟩ (permutationOrbitOf target i) period
    (election_rmt_all_phase_histogram_ENTIRE_original_roster_preserves_EXACT_slot_period permutation phase frame orbit).1

/-- EVERY actual returned Gamma profile is the independently constructed
literal finite-owner matrix column. Both fiber-return maps preserve the same
original physical power, and ALL numeric profile fields agree exactly. -/
theorem election_rmt_literal_matrix_ENTIRE_actual_Gamma_PROFILE_IS_literal_MATRIX_COLUMN {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :
    electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit=
      electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation phase frame orbit := by
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  let slot := permutationOrbitRepresentative matching.slots orbit
  let period := finiteOrbitPeriod indices matching.slots orbit
  let remaining := electionRMTSignedFrameRemainingListing vertices permutation phase frame
  let source := electionRMTSignedFrameRemainingPermutation permutation phase frame
  let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
    (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let owner := electionRMTSignedFrameActualOwnerFunction permutation phase frame
  let literal := electionRMTSignedFrameLiteralOwnerFunction permutation phase frame
  let i := (electionRMTGammaClosingFirstRoster frame.val.snd).forward slot
  have exactTarget := election_rmt_all_phase_histogram_ENTIRE_original_roster_preserves_EXACT_slot_period permutation phase frame orbit
  let firstReturn := electionSPActualFunctionFiberReturn source matching.slots owner slot period (finite_orbit_period_exact indices matching.slots orbit).2.1
  let secondReturn := electionSPActualFunctionFiberReturn source target literal i period exactTarget.2.1
  let firstPoints := electionSPActualFunctionFiberListing remaining source matching.slots owner slot
  let secondPoints := electionSPActualFunctionFiberListing remaining source target literal i
  let labels := electionRMTSignedLiteralOwnerFiberLabels permutation phase frame slot
  have inventories := permutation_orbit_inventory_relabel firstPoints secondPoints labels firstReturn secondReturn (fun _ => Subtype.ext rfl)
  have profiles : electionRMTSignedGammaActualOwnerHistogramProfile vertices permutation phase frame orbit=
      electionSPActualOwnerHistogramReturnProfile remaining source target literal i period exactTarget := by
    apply election_sp_owner_profile_ENTIRE_numeric_profile_ext
    · rfl
    funext q
    exact (election_sp_owner_histogram_ENTIRE_actual_returned_inventory_IS_histogram_column remaining source matching.slots owner slot period
      (finite_orbit_period_exact indices matching.slots orbit) q).symm.trans
        ((congrFun inventories q).trans
          (election_sp_owner_histogram_ENTIRE_actual_returned_inventory_IS_histogram_column remaining source target literal i period exactTarget q))
  exact profiles.trans (election_rmt_literal_matrix_ENTIRE_actual_owner_return_profile_IS_numeric_MATRIX_column remaining source target literal i period exactTarget)

/-- The actual original returned GRAPH/native cell is the genuine unfuelled
Gamma evaluator on its literal finite-owner numeric MATRIX column and its
DERIVED sign/period pole mode. -/
theorem election_rmt_literal_matrix_ENTIRE_original_RETURNED_GRAPH_native_count_IS_MATRIX_COLUMN_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) (code : ElectionSPFiniteNetworkState) :
    finiteCardinality ⟨electionRMTSignedGammaReturnedGraphNativeCellListing vertices permutation phase frame orbit code⟩=
      electionSPNumericGammaEvaluator (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation phase frame orbit)
        (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
          (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) code := by
  refine (election_rmt_roster_histogram_ENTIRE_original_RETURNED_GRAPH_native_count_IS_HISTOGRAM_Gamma vertices permutation phase frame orbit code).trans ?_
  exact congrArg (fun profile => electionSPNumericGammaEvaluator profile
    (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
      (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) code)
    (election_rmt_literal_matrix_ENTIRE_actual_Gamma_PROFILE_IS_literal_MATRIX_COLUMN vertices permutation phase frame orbit)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY actual returned slot period is the literal finite owner-orbit
period. The equality follows from exact period uniqueness, without phase bounds. -/
theorem election_rmt_literal_matrix_ENTIRE_actual_slot_period_IS_literal_owner_orbit_period {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (orbit : ElectionRMTSignedGammaReturnOrbit permutation phase frame) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
    let i := (electionRMTGammaClosingFirstRoster frame.val.snd).forward (permutationOrbitRepresentative matching.slots orbit)
    finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd) matching.slots orbit=
      finiteOrbitPeriod (finListing (electionRMTPhysicalGammaWordDegree frame.val)) target (permutationOrbitOf target i) :=
  exact_permutation_period_unique _ _ _ _
    (election_rmt_all_phase_histogram_ENTIRE_original_roster_preserves_EXACT_slot_period permutation phase frame orbit)
    (election_sp_actual_return_ENTIRE_EVERY_physical_vertex_original_exact_period _ _ _)

/-- Original literal local pole gauge: sign XOR closing at the source slot
XOR closing at its actual finite owner successor. -/
noncomputable def electionRMTSignedLiteralOwnerPoleMode {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (cell : Fin (electionRMTPhysicalGammaWordDegree frame.val)) : Bool :=
  Bool.xor phase.snd (Bool.xor (decide (cell.val=0))
    (decide (((electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd).forward cell).val=0)))

theorem election_rmt_literal_matrix_ENTIRE_original_ALL_local_pole_modes_IS_literal_SLOT_gauge {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    (electionRMTSignedGammaReturnMatching permutation phase frame).exchange slot=
      electionRMTSignedLiteralOwnerPoleMode permutation phase frame ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot) := by
  have gauge := election_rmt_word_action_ENTIRE_original_FIXED_FRAME_closing_gauge permutation phase frame slot
  have rank := election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame slot
  change (electionRMTSignedGammaReturnMatching permutation phase frame).exchange slot=
    Bool.xor phase.snd (Bool.xor (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot).val=0))
      (decide (((electionRMTGammaClosingFirstRoster frame.val.snd).forward
        ((electionRMTSignedGammaReturnMatching permutation phase frame).slots.forward slot)).val=0))) at gauge
  rw [rank] at gauge
  exact gauge

/-- COMPLETE native expansion at every original literal finite word slot.
This includes closing ZERO once, after all open cells in the final fold. -/
noncomputable def electionRMTSignedGammaLiteralReturnedNativeExpansion {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (codes : ElectionRMTSignedGammaReturnOrbit permutation phase frame→ElectionSPFiniteNetworkState) :
    Fin (electionRMTPhysicalGammaWordDegree frame.val)→ElectionSPFiniteNetworkState :=
  fun cell => electionRMTSignedGammaReturnedNativeExpansion permutation phase frame codes
    ((electionRMTGammaClosingFirstRoster frame.val.snd).backward cell)

/-- The actual original returned-native acceptance gate is EXACTLY the
literal COMPLETE finite-slot word gate. No cellwise acceptance is introduced. -/
theorem election_rmt_literal_matrix_ENTIRE_original_returned_native_gate_IFF_COMPLETE_literal_WORD {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (codes : ElectionRMTSignedGammaReturnOrbit permutation phase frame→ElectionSPFiniteNetworkState) :
    ElectionRMTSignedGammaReturnedNativeAccepted permutation phase frame codes ↔
      ElectionRMTCompleteWordGammaNativeAccepted (electionRMTSignedGammaLiteralReturnedNativeExpansion permutation phase frame codes) := by
  have word := election_rmt_word_coordinates_ENTIRE_ALL_native_WORD_evaluators_agree frame.val.snd
    (electionRMTSignedGammaReturnedNativeExpansion permutation phase frame codes)
    (electionRMTSignedGammaLiteralReturnedNativeExpansion permutation phase frame codes)
    (fun slot => congrArg (electionRMTSignedGammaReturnedNativeExpansion permutation phase frame codes)
      ((electionRMTGammaClosingFirstRoster frame.val.snd).left_inverse slot))
  change (∃ output,electionRMTCyclicGammaNativeWordResult frame.val.snd
    (electionRMTSignedGammaReturnedNativeExpansion permutation phase frame codes)=some output ∧ electionOriginalExecutableStateAccept output=true) ↔ _
  rw [word]
  exact Iff.rfl

/-- ENTIRE actual signed SOURCE count on literal finite-owner numeric
MATRIX columns, with the COMPLETE native word and all original graph/native
stocks counted through their genuine unfuelled Gamma evaluators. -/
theorem election_rmt_literal_matrix_ENTIRE_original_SIGNED_SOURCE_count_IS_literal_MATRIX_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
          ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
            electionSPNumericGammaEvaluator (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation phase frame orbit)
              (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
                (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) (codes.val orbit))).prod)).sum)).sum := by
  refine (election_rmt_return_product_ENTIRE_original_SIGNED_SOURCE_IS_FRAME_WORD_SUM_SINGLE_GRAPH_PRODUCT
    vertices permutation degree phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_literal_matrix_ENTIRE_original_RETURNED_GRAPH_native_count_IS_MATRIX_COLUMN_Gamma vertices permutation phase frame orbit (codes.val orbit)

/-- Canonical unfuelled Gamma/native coefficient with EVERY actual return
profile replaced by its derived literal finite-owner matrix-ONLY column. -/
noncomputable def electionRMTCanonicalLiteralMatrixGammaCoefficient (profile : NumericCycleProfile)
    (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) : Nat :=
  let vertices := electionRMTCanonicalBoundaryPopulationListing profile n
  let permutation := electionRMTCanonicalBoundaryPermutation profile n phase
  let boundary := electionRMTCanonicalCovariantBoundary profile n phase
  ((electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
    (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map (fun owner =>
      let word := (electionRMTPhaseFixedWordOwnerCovariantLabels permutation n phase).backward ⟨boundary,owner⟩
      let frame := (electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).backward word
      ((electionRMTSignedGammaAcceptedReturnedNativeListing permutation phase frame).elements.map (fun codes =>
        ((electionRMTSignedGammaReturnOrbitListing permutation phase frame).elements.map (fun orbit =>
          electionSPNumericGammaEvaluator (electionRMTSignedGammaLiteralHistogramColumnProfile vertices permutation phase frame orbit)
            (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (electionRMTCyclicGammaSlotListing frame.val.snd)
              (electionRMTSignedGammaReturnMatching permutation phase frame).slots orbit)) (codes.val orbit))).prod)).sum)).sum

/-- ENTIRE canonical genuine Gamma coefficient equals the literal numeric
matrix-column Gamma/native coefficient, with all source-native gates retained. -/
theorem election_rmt_literal_matrix_ENTIRE_canonical_unfuelled_coefficient_IS_literal_MATRIX_Gamma_coefficient
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    electionRMTCanonicalUnfuelledGammaCoefficient profile n positive phase=
      electionRMTCanonicalLiteralMatrixGammaCoefficient profile n positive phase := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact congrArg (fun profile => electionSPNumericGammaEvaluator profile _ (codes.val orbit))
    (election_rmt_literal_matrix_ENTIRE_actual_Gamma_PROFILE_IS_literal_MATRIX_COLUMN _ _ _ _ orbit)

/-- ENTIRE original signed SOURCE count equals boundary PHASE/FALLING
times the literal finite-owner numeric matrix-column unfuelled Gamma/native
coefficient at the exact original-minus-boundary private inventory. -/
theorem election_rmt_literal_matrix_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_literal_MATRIX_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase *
        electionRMTCanonicalLiteralMatrixGammaCoefficient (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n positive phase :=
  (election_rmt_canonical_boundary_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_unfuelled_Gamma_coefficient
    vertices permutation n positive phase).trans
      (congrArg (fun coefficient => electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase * coefficient)
        (election_rmt_literal_matrix_ENTIRE_canonical_unfuelled_coefficient_IS_literal_MATRIX_Gamma_coefficient
          (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n positive phase))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY original finite native word position is the actual returned
state with DERIVED sign-prefix parity and the TWO original closing endpoint
gauges. The complete original alphabet and every real pole flag survive. -/
theorem election_rmt_literal_matrix_ENTIRE_EVERY_literal_native_slot_IS_explicit_prefix_closing_gauge {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (codes : ElectionRMTSignedGammaReturnOrbit permutation phase frame→ElectionSPFiniteNetworkState)
    (cell : Fin (electionRMTPhysicalGammaWordDegree frame.val)) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let indices := electionRMTCyclicGammaSlotListing frame.val.snd
    let roster := electionRMTGammaClosingFirstRoster frame.val.snd
    let point := (electionRMTGammaSlotCycleLabels indices matching.slots).backward (roster.backward cell)
    let origin := permutationOrbitRepresentative matching.slots point.fst
    electionRMTSignedGammaLiteralReturnedNativeExpansion permutation phase frame codes cell=
      electionSPFinitePoleAction (Bool.xor (electionRMTWordPhasePowerOrientation phase.snd point.snd.val)
        (Bool.xor (decide ((roster.forward origin).val=0)) (decide (cell.val=0)))) (codes point.fst) := by
  dsimp only
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let indices := electionRMTCyclicGammaSlotListing frame.val.snd
  let roster := electionRMTGammaClosingFirstRoster frame.val.snd
  let point := (electionRMTGammaSlotCycleLabels indices matching.slots).backward (roster.backward cell)
  let origin := permutationOrbitRepresentative matching.slots point.fst
  have coordinates := (electionRMTGammaSlotCycleLabels indices matching.slots).right_inverse (roster.backward cell)
  change (matching.slots.power point.snd.val).forward origin=roster.backward cell at coordinates
  have gauge := election_rmt_word_action_ENTIRE_closing_gauge_ALL_power_prefixes frame.val permutation matching phase.snd
    (election_rmt_word_action_ENTIRE_original_FIXED_FRAME_closing_gauge permutation phase frame) point.snd.val origin
  rw [coordinates] at gauge
  change electionRMTGammaPowerPoleParity matching.slots matching.exchange point.snd.val origin=
    Bool.xor (electionRMTWordPhasePowerOrientation phase.snd point.snd.val)
      (Bool.xor (decide ((roster.forward origin).val=0)) (decide ((roster.forward (roster.backward cell)).val=0))) at gauge
  have number := congrArg (fun x : Fin ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2) => x.val) (roster.right_inverse cell)
  have endpoint := congrArg (fun k : Nat => Bool.xor (electionRMTWordPhasePowerOrientation phase.snd point.snd.val)
    (Bool.xor (decide ((roster.forward origin).val=0)) (decide (k=0)))) number
  exact congrArg (fun mode => electionSPFinitePoleAction mode (codes point.fst)) (gauge.trans endpoint)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH private-cell steps derived directly from physical sigma and the
actual equivariant owner function. No original matching or decoder is used. -/
def electionRMTEquivariantOwnerPrivateStep {U I : Type}
    (source : LabelIso U U) (slots : LabelIso I I) (owner : ElectionSPActualEquivariantFunction source slots) (i : I) :
    LabelIso (ElectionSPActualFunctionFiber source slots owner i)
      (ElectionSPActualFunctionFiber source slots owner (slots.forward i)) where
  forward v := ⟨source.forward v.val,(owner.property v.val).trans (congrArg slots.forward v.property)⟩
  backward v := ⟨source.backward v.val,by
    apply label_iso_injective slots
    exact (owner.property (source.backward v.val)).symm.trans ((congrArg owner.val (source.right_inverse v.val)).trans v.property)⟩
  left_inverse v := Subtype.ext (source.left_inverse v.val)
  right_inverse v := Subtype.ext (source.right_inverse v.val)

/-- Equality reindexing of a function fiber changes no physical vertex. -/
theorem election_rmt_independent_step_ENTIRE_fiber_equality_same_physical_vertex {U I : Type}
    (source : LabelIso U U) (slots : LabelIso I I) (owner : ElectionSPActualEquivariantFunction source slots)
    {i j : I} (same : i=j) (v : ElectionSPActualFunctionFiber source slots owner i) :
    ((fiberEqualityLabels (ElectionSPActualFunctionFiber source slots owner) same).forward v).val=v.val := by
  cases same
  rfl

/-- True relation transport along a commuting square of FOUR physical
populations. This retains all ordered pairs and BOTH original map inverses. -/
theorem election_rmt_independent_step_ENTIRE_relation_transport_commuting_square {A B C D : Type}
    (left : LabelIso A C) (right : LabelIso B D) (oldStep : LabelIso A B) (newStep : LabelIso C D)
    (commutes : ∀ v,newStep.forward (left.forward v)=right.forward (oldStep.forward v)) (edges : A→A→Prop) :
    transportedRelation newStep (transportedRelation left edges)=transportedRelation right (transportedRelation oldStep edges) := by
  have backwards (v : D) : left.backward (newStep.backward v)=oldStep.backward (right.backward v) := by
    apply label_iso_injective left
    apply label_iso_injective newStep
    rw [left.right_inverse,newStep.right_inverse,commutes,oldStep.right_inverse,right.right_inverse]
  funext a b
  change edges (left.backward (newStep.backward a)) (left.backward (newStep.backward b))=
    edges (oldStep.backward (right.backward a)) (oldStep.backward (right.backward b))
  rw [backwards,backwards]

/-- ALL irreducible Gamma graph transports commute with the actual private
cell square and its original local pole mode. No native predicate replaces graphs. -/
theorem election_rmt_independent_step_ENTIRE_Gamma_factor_transport_commuting_square {A B C D : Type}
    (left : LabelIso A C) (right : LabelIso B D) (oldStep : LabelIso A B) (newStep : LabelIso C D)
    (commutes : ∀ v,newStep.forward (left.forward v)=right.forward (oldStep.forward v))
    (exchange : Bool) (factor : ElectionSPTerminalIrreducibleFactor A) :
    (electionRMTGammaFactorActionLabels exchange newStep).forward
      ((electionSPFlatIrreducibleFactorLabels left).forward factor)=
      (electionSPFlatIrreducibleFactorLabels right).forward
        ((electionRMTGammaFactorActionLabels exchange oldStep).forward factor) := by
  apply Subtype.ext
  change (electionRMTFactorAction exchange newStep (electionSPSeriesFactorRelabel left factor)).val=
    (electionSPSeriesFactorRelabel right (electionRMTFactorAction exchange oldStep factor)).val
  rw [election_rmt_action_ENTIRE_factor_actual_graph]
  change transportedRelation (electionSPPhysicalPoleActionLabels exchange newStep)
    (transportedRelation (electionPhysicalParallelInteriorLabels left) factor.val)=
    transportedRelation (electionPhysicalParallelInteriorLabels right) (electionRMTFactorAction exchange oldStep factor).val
  rw [election_rmt_action_ENTIRE_factor_actual_graph]
  apply election_rmt_independent_step_ENTIRE_relation_transport_commuting_square
    (electionPhysicalParallelInteriorLabels left) (electionPhysicalParallelInteriorLabels right)
    (electionSPPhysicalPoleActionLabels exchange oldStep) (electionSPPhysicalPoleActionLabels exchange newStep)
  intro v
  cases v with
  | inl pole => rcases election_mso_series_ENTIRE_two_pole_cases pole with rfl | rfl <;> cases exchange <;> rfl
  | inr v => cases exchange <;> exact congrArg Sum.inr (commutes v)

/-- Reindexing a target Gamma fiber uses ONLY the actual proved index
equality; the graph is unchanged at every physical local vertex. -/
theorem election_rmt_independent_step_ENTIRE_factor_index_equality {J A : Type}
    (cells : J→Type) {j k : J} (same : j=k) (mode : Bool) (step : LabelIso A (cells k))
    (factor : ElectionSPTerminalIrreducibleFactor A) :
    (same.symm ▸ (electionRMTGammaFactorActionLabels mode step).forward factor)=
      (electionRMTGammaFactorActionLabels mode (step.trans (fiberEqualityLabels cells same.symm))).forward factor := by
  cases same
  rfl

/-- BOTH original Gamma private-cell/literal-owner fiber maps, each
retaining its original physical vertex, before ANY return or native filter. -/
noncomputable def electionRMTSignedGammaLiteralPrivateLabels {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :=
  (electionRMTSignedGammaActualOwnerFiberLabels permutation phase frame slot).trans
    (electionRMTSignedLiteralOwnerFiberLabels permutation phase frame slot)

/-- Actual original matching private steps coincide with the INDEPENDENT
physical-sigma owner-fiber steps, after the proved literal roster reindexing. -/
theorem election_rmt_independent_step_ENTIRE_actual_matching_private_step_IS_independent_owner_step {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) (v : ElectionRMTCyclicGammaCell frame.val.snd slot) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let roster := electionRMTGammaClosingFirstRoster frame.val.snd
    let source := electionRMTSignedFrameRemainingPermutation permutation phase frame
    let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
    let owner := electionRMTSignedFrameLiteralOwnerFunction permutation phase frame
    (fiberEqualityLabels (ElectionSPActualFunctionFiber source target owner)
      (election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame slot)).forward
      ((electionRMTSignedGammaLiteralPrivateLabels permutation phase frame (matching.slots.forward slot)).forward
        ((matching.privateLabels slot).forward v))=
      (electionRMTEquivariantOwnerPrivateStep source target owner (roster.forward slot)).forward
        ((electionRMTSignedGammaLiteralPrivateLabels permutation phase frame slot).forward v) := by
  dsimp only
  apply Subtype.ext
  rw [election_rmt_independent_step_ENTIRE_fiber_equality_same_physical_vertex]
  apply Subtype.ext
  exact election_rmt_word_action_ENTIRE_matching_ALL_private_physical_coordinates
    (electionRMTSignedGammaReturnMatching permutation phase frame) slot v

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent finite-slot Gamma section. ALL private transport is
computed directly from physical sigma and the equivariant owner function. -/
abbrev ElectionRMTIndependentOwnerGammaSection {U I : Type}
    (source : LabelIso U U) (slots : LabelIso I I) (owner : ElectionSPActualEquivariantFunction source slots)
    (exchange : I→Bool) :=
  EquivariantSection slots (fun i => ElectionSPTerminalIrreducibleFactor (ElectionSPActualFunctionFiber source slots owner i))
    (fun i => electionRMTFactorAction (exchange i) (electionRMTEquivariantOwnerPrivateStep source slots owner i))

/-- Pull back ONLY the proved roster-index equality. The private step
itself is the independent physical-sigma function-fiber step. -/
noncomputable def electionRMTSignedLiteralPulledPrivateStep {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :=
  let source := electionRMTSignedFrameRemainingPermutation permutation phase frame
  let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
    (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let owner := electionRMTSignedFrameLiteralOwnerFunction permutation phase frame
  (electionRMTEquivariantOwnerPrivateStep source target owner ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)).trans
    (fiberEqualityLabels (ElectionSPActualFunctionFiber source target owner)
      (election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame slot).symm)

theorem election_rmt_independent_family_ENTIRE_original_private_square {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) (v : ElectionRMTCyclicGammaCell frame.val.snd slot) :
    (electionRMTSignedLiteralPulledPrivateStep permutation phase frame slot).forward
      ((electionRMTSignedGammaLiteralPrivateLabels permutation phase frame slot).forward v)=
      (electionRMTSignedGammaLiteralPrivateLabels permutation phase frame
        ((electionRMTSignedGammaReturnMatching permutation phase frame).slots.forward slot)).forward
          (((electionRMTSignedGammaReturnMatching permutation phase frame).privateLabels slot).forward v) := by
  let source := electionRMTSignedFrameRemainingPermutation permutation phase frame
  let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
    (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let owner := electionRMTSignedFrameLiteralOwnerFunction permutation phase frame
  let rank := election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame slot
  let equality := fiberEqualityLabels (ElectionSPActualFunctionFiber source target owner) rank
  have square := election_rmt_independent_step_ENTIRE_actual_matching_private_step_IS_independent_owner_step permutation phase frame slot v
  have back := congrArg equality.backward square
  rw [equality.left_inverse] at back
  exact back.symm

/-- EVERY Gamma graph step commutes with BOTH original/literal physical
cell maps and the independently computed owner-fiber step. -/
theorem election_rmt_independent_family_ENTIRE_original_Gamma_step_square {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd)
    (factor : ElectionSPTerminalIrreducibleFactor (ElectionRMTCyclicGammaCell frame.val.snd slot)) :
    let matching := electionRMTSignedGammaReturnMatching permutation phase frame
    let source := electionRMTSignedFrameRemainingPermutation permutation phase frame
    let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
    let owner := electionRMTSignedFrameLiteralOwnerFunction permutation phase frame
    reindexedSectionStep (electionRMTGammaClosingFirstRoster frame.val.snd) matching.slots target
      (election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame)
      (fun i => ElectionSPTerminalIrreducibleFactor (ElectionSPActualFunctionFiber source target owner i))
      (fun i => electionRMTFactorAction (electionRMTSignedLiteralOwnerPoleMode permutation phase frame i)
        (electionRMTEquivariantOwnerPrivateStep source target owner i)) slot
      ((electionSPFlatIrreducibleFactorLabels (electionRMTSignedGammaLiteralPrivateLabels permutation phase frame slot)).forward factor)=
      (electionSPFlatIrreducibleFactorLabels (electionRMTSignedGammaLiteralPrivateLabels permutation phase frame (matching.slots.forward slot))).forward
        (electionRMTFactorAction (matching.exchange slot) (matching.privateLabels slot) factor) := by
  dsimp only
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let source := electionRMTSignedFrameRemainingPermutation permutation phase frame
  let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
    (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let owner := electionRMTSignedFrameLiteralOwnerFunction permutation phase frame
  let roster := electionRMTGammaClosingFirstRoster frame.val.snd
  have cast := election_rmt_independent_step_ENTIRE_factor_index_equality (ElectionSPActualFunctionFiber source target owner)
    (election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame slot)
    (electionRMTSignedLiteralOwnerPoleMode permutation phase frame (roster.forward slot))
    (electionRMTEquivariantOwnerPrivateStep source target owner (roster.forward slot))
    ((electionSPFlatIrreducibleFactorLabels (electionRMTSignedGammaLiteralPrivateLabels permutation phase frame slot)).forward factor)
  refine cast.trans ?_
  rw [←election_rmt_literal_matrix_ENTIRE_original_ALL_local_pole_modes_IS_literal_SLOT_gauge]
  exact election_rmt_independent_step_ENTIRE_Gamma_factor_transport_commuting_square _ _ _ _
    (election_rmt_independent_family_ENTIRE_original_private_square permutation phase frame slot) (matching.exchange slot) factor

/-- BOTH entire original covariant Gamma-family / independent finite-slot
Gamma-section maps. Physical sigma, actual local pole modes, every private
graph and all original independent populations are retained. -/
noncomputable def electionRMTSignedIndependentOwnerGammaFamilyLabels {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    LabelIso {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors}
      (ElectionRMTIndependentOwnerGammaSection (electionRMTSignedFrameRemainingPermutation permutation phase frame)
        (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
          (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)
        (electionRMTSignedFrameLiteralOwnerFunction permutation phase frame) (electionRMTSignedLiteralOwnerPoleMode permutation phase frame)) := by
  let matching := electionRMTSignedGammaReturnMatching permutation phase frame
  let source := electionRMTSignedFrameRemainingPermutation permutation phase frame
  let target := electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
    (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let owner := electionRMTSignedFrameLiteralOwnerFunction permutation phase frame
  let roster := electionRMTGammaClosingFirstRoster frame.val.snd
  let sourceFiber := fun i => ElectionSPTerminalIrreducibleFactor (ElectionRMTCyclicGammaCell frame.val.snd i)
  let targetFiber := fun i => ElectionSPTerminalIrreducibleFactor (ElectionSPActualFunctionFiber source target owner i)
  let sourceStep := fun i => electionRMTFactorAction (matching.exchange i) (matching.privateLabels i)
  let targetStep := fun i => electionRMTFactorAction (electionRMTSignedLiteralOwnerPoleMode permutation phase frame i)
    (electionRMTEquivariantOwnerPrivateStep source target owner i)
  let ranks := election_rmt_roster_histogram_ENTIRE_original_matching_slots_CONJUGATE_literal_owner permutation phase frame
  let raw : LabelIso {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors}
      (EquivariantSection matching.slots sourceFiber sourceStep) := {
    forward := fun family => ⟨family.val,fun i => Subtype.ext ((election_rmt_action_ENTIRE_factor_actual_graph _ _ (family.val i)).trans (family.property i))⟩
    backward := fun family => ⟨family.val,fun i => (election_rmt_action_ENTIRE_factor_actual_graph _ _ (family.val i)).symm.trans (congrArg Subtype.val (family.property i))⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext rfl }
  let fibers := equivariantSectionFiberLabels matching.slots sourceFiber (fun i => targetFiber (roster.forward i)) sourceStep
    (reindexedSectionStep roster matching.slots target ranks targetFiber targetStep)
    (fun i => electionSPFlatIrreducibleFactorLabels (electionRMTSignedGammaLiteralPrivateLabels permutation phase frame i))
    (election_rmt_independent_family_ENTIRE_original_Gamma_step_square permutation phase frame)
  exact (raw.trans fibers).trans (equivariantSectionReindexLabels roster matching.slots target ranks targetFiber targetStep).symm

/-- EVERY actual original Gamma graph occupies its literal finite slot,
with the independently transported private coordinates and BOTH graph maps. -/
theorem election_rmt_independent_family_ENTIRE_FORWARD_EVERY_actual_Gamma_slot {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (family : {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors})
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    ((electionRMTSignedIndependentOwnerGammaFamilyLabels permutation phase frame).forward family).val
      ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)=
      electionSPSeriesFactorRelabel (electionRMTSignedGammaLiteralPrivateLabels permutation phase frame slot) (family.val slot) := by
  change dependentPiPushforward (electionRMTGammaClosingFirstRoster frame.val.snd) _ _
    ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)=_
  exact dependent_pi_pushforward_at_forward _ _ _ slot

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal finite stock of independent Gamma graph sections, with only
the directly computed physical-sigma owner-fiber steps and actual local modes. -/
noncomputable def electionRMTIndependentOwnerGammaSectionListing {U I : Type}
    (vertices : FiniteListing U) (indices : FiniteListing I) (source : LabelIso U U) (slots : LabelIso I I)
    (owner : ElectionSPActualEquivariantFunction source slots) (exchange : I→Bool) :
    FiniteListing (ElectionRMTIndependentOwnerGammaSection source slots owner exchange) :=
  subtypeListing (generalPiListing indices (fun i => electionSPSeriesIrreducibleFactorListing
    (electionSPActualFunctionFiberListing vertices source slots owner i))) (fun family =>
      ∀ i,electionRMTFactorAction (exchange i) (electionRMTEquivariantOwnerPrivateStep source slots owner i) (family i)=family (slots.forward i))

abbrev ElectionRMTSignedIndependentOwnerGammaSection {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  ElectionRMTIndependentOwnerGammaSection (electionRMTSignedFrameRemainingPermutation permutation phase frame)
    (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)
    (electionRMTSignedFrameLiteralOwnerFunction permutation phase frame) (electionRMTSignedLiteralOwnerPoleMode permutation phase frame)

/-- Complete native observation of EVERY independent finite-slot Gamma,
including every real pole flag and the complete closing/empty Q stock. -/
noncomputable def electionRMTSignedIndependentOwnerGammaNative {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (family : ElectionRMTSignedIndependentOwnerGammaSection permutation phase frame) :
    Fin ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2)→ElectionSPFiniteNetworkState :=
  fun i => electionSPSeriesFactorFiniteNative (electionSPActualFunctionFiberListing
    (electionRMTSignedFrameRemainingListing vertices permutation phase frame)
    (electionRMTSignedFrameRemainingPermutation permutation phase frame)
    (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)
    (electionRMTSignedFrameLiteralOwnerFunction permutation phase frame) i) (family.val i)

/-- EVERY independent native state equals its actual original Gamma native
at the same literal word slot, before ANY final native acceptance test. -/
theorem election_rmt_independent_native_ENTIRE_FORWARD_EVERY_actual_Gamma_FULL_native {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (family : {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors})
    (slot : ElectionRMTCyclicGammaSlot frame.val.snd) :
    electionRMTSignedIndependentOwnerGammaNative vertices permutation phase frame
      ((electionRMTSignedIndependentOwnerGammaFamilyLabels permutation phase frame).forward family)
        ((electionRMTGammaClosingFirstRoster frame.val.snd).forward slot)=
      electionRMTCyclicGammaFamilyFiniteNative (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd)
        frame.val.snd family.val slot := by
  unfold electionRMTSignedIndependentOwnerGammaNative
  rw [election_rmt_independent_family_ENTIRE_FORWARD_EVERY_actual_Gamma_slot]
  apply Subtype.ext
  exact election_sp_concat_ENTIRE_factor_original_code_invariant
    (electionRMTSignedGammaLiteralPrivateLabels permutation phase frame slot) (family.val slot)

/-- The ENTIRE independent finite native word equals the actual original
recursive fold. Closing is included ONCE and acceptance remains final-only. -/
theorem election_rmt_independent_native_ENTIRE_FORWARD_COMPLETE_original_native_WORD {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (family : {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
      ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors}) :
    electionRMTCompleteWordGammaNativeWordResult (electionRMTSignedIndependentOwnerGammaNative vertices permutation phase frame
      ((electionRMTSignedIndependentOwnerGammaFamilyLabels permutation phase frame).forward family))=
      electionRMTIndependentPhysicalGammaNativeWordResult vertices frame.val family.val :=
  (election_rmt_word_coordinates_ENTIRE_ALL_native_WORD_evaluators_agree frame.val.snd _ _
    (election_rmt_independent_native_ENTIRE_FORWARD_EVERY_actual_Gamma_FULL_native vertices permutation phase frame family)).symm

abbrev ElectionRMTSignedIndependentOwnerAcceptedGammaSection {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :=
  {family : ElectionRMTSignedIndependentOwnerGammaSection permutation phase frame //
    ElectionRMTCompleteWordGammaNativeAccepted (electionRMTSignedIndependentOwnerGammaNative vertices permutation phase frame family)}

/-- BOTH ENTIRE original accepted signed-frame section / independent
finite-slot physical-owner Gamma graph/native section maps. The ONLY native
gate is acceptance of the COMPLETE independent word, with all actual flags. -/
noncomputable def electionRMTSignedIndependentOwnerAcceptedGammaLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)
      (ElectionRMTSignedIndependentOwnerAcceptedGammaSection vertices permutation phase frame) := by
  let packed : LabelIso (ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)
      {family : {factors : ElectionRMTCyclicGammaGraphFamily frame.val.snd //
        ElectionRMTIndependentPhysicalGammaCovariance permutation phase frame.val frame.property.2 factors} //
        ElectionOriginalProperBlockCondition (electionRMTCyclicGammaGraphEvaluate frame.val.snd family.val)} := {
    forward := fun family => ⟨⟨family.val,family.property.2⟩,family.property.1⟩
    backward := fun family => ⟨family.val.val,⟨family.property,family.val.property⟩⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext (Subtype.ext rfl) }
  refine packed.trans (restrictedLabelIso (electionRMTSignedIndependentOwnerGammaFamilyLabels permutation phase frame) _ _ ?_)
  intro family
  have gate := election_rmt_gamma_cells_ENTIRE_FINAL_original_graph_gate_IFF_COMPLETE_native_word_ONLY
    (ordinaryTwoMarkListing vertices frame.val.fst.val.fst frame.val.fst.val.snd) frame.val.snd family.val
  have word := election_rmt_independent_native_ENTIRE_FORWARD_COMPLETE_original_native_WORD vertices permutation phase frame family
  refine gate.trans ?_
  change (∃ output,electionRMTIndependentPhysicalGammaNativeWordResult vertices frame.val family.val=some output ∧ electionOriginalExecutableStateAccept output=true) ↔ _
  rw [←word]
  exact Iff.rfl

noncomputable def electionRMTSignedIndependentOwnerAcceptedGammaListing {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    FiniteListing (ElectionRMTSignedIndependentOwnerAcceptedGammaSection vertices permutation phase frame) :=
  subtypeListing (electionRMTIndependentOwnerGammaSectionListing (electionRMTSignedFrameRemainingListing vertices permutation phase frame)
    (finListing ((electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst+2))
    (electionRMTSignedFrameRemainingPermutation permutation phase frame)
    (electionRMTNaturalOwnerIndexLabels (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)
    (electionRMTSignedFrameLiteralOwnerFunction permutation phase frame) (electionRMTSignedLiteralOwnerPoleMode permutation phase frame))
    (fun family => ElectionRMTCompleteWordGammaNativeAccepted (electionRMTSignedIndependentOwnerGammaNative vertices permutation phase frame family))

/-- Exact original signed-frame section count on the independently
computed finite-slot physical-owner Gamma stock and COMPLETE native gate. -/
theorem election_rmt_independent_native_ENTIRE_original_FRAME_count_IS_independent_OWNER_Gamma_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase frame⟩=
      finiteCardinality ⟨electionRMTSignedIndependentOwnerAcceptedGammaListing vertices permutation phase frame⟩ := by
  let labels := electionRMTSignedIndependentOwnerAcceptedGammaLabels vertices permutation phase frame
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- ENTIRE actual original signed SOURCE count now uses independently
computed finite-slot owner-fiber physical steps and the COMPLETE native gate,
with BOTH original full Gamma/native section maps and no assumed grammar. -/
theorem election_rmt_independent_native_ENTIRE_original_SIGNED_SOURCE_count_IS_independent_OWNER_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) (phase : Fin degree×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation degree phase⟩=
      ((electionRMTIndependentSignedPhysicalGammaFrameListing vertices permutation degree phase).elements.map (fun frame =>
        finiteCardinality ⟨electionRMTSignedIndependentOwnerAcceptedGammaListing vertices permutation phase frame⟩)).sum := by
  refine (election_rmt_signed_frame_ENTIRE_original_SIGNED_SOURCE_IS_independent_FRAME_SECTION_SUM vertices permutation degree phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact election_rmt_independent_native_ENTIRE_original_FRAME_count_IS_independent_OWNER_Gamma_count vertices permutation phase frame

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Canonical coefficient counted on the INDEPENDENT physical owner-fiber
Gamma stock. The original matching private maps are absent from its steps;
its sole native gate is acceptance of the COMPLETE literal finite word. -/
noncomputable def electionRMTCanonicalIndependentOwnerGammaCoefficient (profile : NumericCycleProfile)
    (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) : Nat :=
  let vertices := electionRMTCanonicalBoundaryPopulationListing profile n
  let permutation := electionRMTCanonicalBoundaryPermutation profile n phase
  let boundary := electionRMTCanonicalCovariantBoundary profile n phase
  ((electionRMTAllPhaseEquivariantOwnerListing (electionRMTBoundaryRemainingListing vertices boundary.val) (finListing (n+2))
    (electionRMTBoundaryRemainingPermutation permutation phase boundary) (electionRMTGammaOwnerCompensatedIndexLabels n phase)).elements.map (fun owner =>
      let word := (electionRMTPhaseFixedWordOwnerCovariantLabels permutation n phase).backward ⟨boundary,owner⟩
      let frame := (electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).backward word
      finiteCardinality ⟨electionRMTSignedIndependentOwnerAcceptedGammaListing vertices permutation phase frame⟩)).sum

/-- Genuine canonical Gamma/native coefficient counts the independent
owner-fiber graph sections EXACTLY through BOTH original full section maps. -/
theorem election_rmt_independent_native_ENTIRE_canonical_unfuelled_coefficient_IS_independent_OWNER_Gamma_coefficient
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    electionRMTCanonicalUnfuelledGammaCoefficient profile n positive phase=
      electionRMTCanonicalIndependentOwnerGammaCoefficient profile n positive phase := by
  refine (election_rmt_canonical_boundary_ENTIRE_true_profile_coefficient_IS_unfuelled_Gamma_native_coefficient profile n positive phase).symm.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  let word := (electionRMTPhaseFixedWordOwnerCovariantLabels (electionRMTCanonicalBoundaryPermutation profile n phase) n phase).backward
    ⟨electionRMTCanonicalCovariantBoundary profile n phase,owner⟩
  exact (election_rmt_histogram_weight_ENTIRE_reconstructed_original_FRAME_count_IS_same_WORD_weight _ _ n positive phase word).symm.trans
    (election_rmt_independent_native_ENTIRE_original_FRAME_count_IS_independent_OWNER_Gamma_count _ _ phase
      ((electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels _ n positive phase).backward word))

/-- ENTIRE original signed SOURCE count equals boundary PHASE/FALLING
times the genuine canonical independent owner-fiber Gamma/native coefficient
at the exact original-minus-boundary numeric private-cycle inventory. -/
theorem election_rmt_independent_native_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_independent_OWNER_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase *
        electionRMTCanonicalIndependentOwnerGammaCoefficient (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n positive phase :=
  (election_rmt_canonical_boundary_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_unfuelled_Gamma_coefficient
    vertices permutation n positive phase).trans
      (congrArg (fun coefficient => electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase * coefficient)
        (election_rmt_independent_native_ENTIRE_canonical_unfuelled_coefficient_IS_independent_OWNER_Gamma_coefficient
          (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n positive phase))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The PURE complete signed WORD return implies invariance of the ENTIRE
original off-WORD stock. No frame, matching or graph is used. -/
theorem election_rmt_pure_word_ENTIRE_complete_complement_invariant {V : Type}
    (permutation : LabelIso V V) {degree n : Nat} (phase : Fin degree×Bool)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word) (v : V) :
    (∀ p,v≠word.boundary p) ↔ (∀ p,permutation.forward v≠word.boundary p) := by
  have coordinates (x : V) : (∃ p,x=word.boundary p) ↔ x∈electionRMTCompleteBoundaryWord word :=
    (election_rmt_word_owner_ENTIRE_EVERY_boundary_vertex_IFF_WORD_member word x).symm
  have members : permutation.forward v∈electionRMTCompleteBoundaryWord word ↔ v∈electionRMTCompleteBoundaryWord word := by
    have moved := election_rmt_frame_word_ENTIRE_PHASE_WORD_membership (electionRMTPhysicalDihedralPhaseInverse phase)
      ((electionRMTCompleteBoundaryWord word).map permutation.forward) (permutation.forward v)
    rw [fixed.1] at moved
    refine moved.trans ?_
    constructor
    · intro mapped
      obtain ⟨x,inside,same⟩ := List.mem_map.mp mapped
      exact (label_iso_injective permutation same) ▸ inside
    · intro inside
      exact List.mem_map.mpr ⟨v,inside,rfl⟩
  constructor
  · intro outside p same
    obtain ⟨q,old⟩ := (coordinates v).mpr (members.mp ((coordinates _).mp ⟨p,same⟩))
    exact outside q old
  · intro outside p same
    obtain ⟨q,next⟩ := (coordinates _).mpr (members.mpr ((coordinates v).mp ⟨p,same⟩))
    exact outside q next

/-- Literal physical sigma on a PURE signed complete WORD complement. -/
noncomputable def electionRMTPureWordRemainingPermutation {V : Type}
    (permutation : LabelIso V V) {degree n : Nat} (phase : Fin degree×Bool)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word) :=
  restrictedLabelIso permutation (fun v => ∀ p,v≠word.boundary p) (fun v => ∀ p,v≠word.boundary p)
    (election_rmt_pure_word_ENTIRE_complete_complement_invariant permutation phase word fixed)

/-- PURE original owners are covariant under the literal finite inverse-
phase action, derived from the necessary-and-sufficient complete WORD criterion. -/
noncomputable def electionRMTPureWordOwnerFunction {V : Type}
    (permutation : LabelIso V V) {degree n : Nat} (phase : Fin degree×Bool)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word) :
    ElectionSPActualEquivariantFunction (electionRMTPureWordRemainingPermutation permutation phase word fixed)
      (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd) := by
  refine ⟨word.owner,?_⟩
  intro v
  obtain ⟨w,physical,owner⟩ := fixed.2 v
  have same : (electionRMTPureWordRemainingPermutation permutation phase word fixed).forward v=w := Subtype.ext physical.symm
  rw [same]
  exact Fin.ext (owner.trans (election_rmt_roster_histogram_ENTIRE_natural_owner_index_value n
    (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd (word.owner v)).symm)

/-- Independent literal finite owner pole gauge, using ONLY original
phase, finite successor and source/target closing positions. -/
noncomputable def electionRMTFiniteOwnerPoleMode (n : Nat) {degree : Nat} (phase : Fin degree×Bool) (cell : Fin (n+2)) : Bool :=
  Bool.xor phase.snd (Bool.xor (decide (cell.val=0))
    (decide (((electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd).forward cell).val=0)))

/-- Independent finite-slot Gamma section defined without ANY recovered
frame. Its private steps are direct physical-sigma owner-fiber maps. -/
abbrev ElectionRMTFiniteOwnerGammaSection {U : Type} (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :=
  ElectionRMTIndependentOwnerGammaSection source (electionRMTNaturalOwnerIndexLabels n
    (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd) owner
    (electionRMTFiniteOwnerPoleMode n phase)

noncomputable def electionRMTFiniteOwnerGammaNative {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (family : ElectionRMTFiniteOwnerGammaSection source n phase owner) : Fin (n+2)→ElectionSPFiniteNetworkState :=
  fun cell => electionSPSeriesFactorFiniteNative (electionSPActualFunctionFiberListing vertices source
    (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd) owner cell) (family.val cell)

/-- The sole gate on the independent full Gamma family is acceptance
of the COMPLETE literal native word, with closing Gamma included once. -/
abbrev ElectionRMTFiniteOwnerAcceptedGammaSection {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :=
  {family : ElectionRMTFiniteOwnerGammaSection source n phase owner //
    ElectionRMTCompleteWordGammaNativeAccepted (electionRMTFiniteOwnerGammaNative vertices source n phase owner family)}

noncomputable def electionRMTFiniteOwnerAcceptedGammaListing {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    FiniteListing (ElectionRMTFiniteOwnerAcceptedGammaSection vertices source n phase owner) :=
  subtypeListing (electionRMTIndependentOwnerGammaSectionListing vertices (finListing (n+2)) source
    (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd) owner (electionRMTFiniteOwnerPoleMode n phase))
    (fun family => ElectionRMTCompleteWordGammaNativeAccepted (electionRMTFiniteOwnerGammaNative vertices source n phase owner family))

/-- Genuine independent finite-owner Gamma/native count at a pure WORD.
The degree, owner values and physical complement all come directly from the
WORD; this definition contains NO original frame or matching. -/
noncomputable def electionRMTPureWordIndependentGammaWeight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree n : Nat} (phase : Fin degree×Bool)
    (word : ElectionRMTCompleteBoundaryWordOwner V n) (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word) : Nat :=
  finiteCardinality ⟨electionRMTFiniteOwnerAcceptedGammaListing
    (subtypeListing vertices (fun v => ∀ p,v≠word.boundary p)) (electionRMTPureWordRemainingPermutation permutation phase word fixed)
    n phase (electionRMTPureWordOwnerFunction permutation phase word fixed)⟩

/-- The actual literal owner function equals the PURE original WORD
owner function at EVERY physical vertex; only proof fields differ. -/
theorem election_rmt_pure_word_ENTIRE_actual_literal_owner_IS_pure_WORD_owner {V : Type}
    (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation phase (electionRMTPhysicalFrameWordOwner frame.val)) :
    electionRMTSignedFrameLiteralOwnerFunction permutation phase frame=
      electionRMTPureWordOwnerFunction permutation phase (electionRMTPhysicalFrameWordOwner frame.val) fixed := by
  apply Subtype.ext
  funext v
  exact election_rmt_roster_histogram_ENTIRE_literal_function_IS_EVERY_original_owner permutation phase frame v

/-- BOTH complete actual signed-frame/independent PURE-WORD Gamma maps,
with identical original physical graphs, native fold and final acceptance. -/
noncomputable def electionRMTOriginalSignedFramePureWordGammaLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation phase (electionRMTPhysicalFrameWordOwner frame.val)) :
    LabelIso (ElectionRMTIndependentSignedPhysicalGammaSection permutation phase frame)
      (ElectionRMTFiniteOwnerAcceptedGammaSection (subtypeListing vertices (fun v => ∀ p,v≠(electionRMTPhysicalFrameWordOwner frame.val).boundary p))
        (electionRMTPureWordRemainingPermutation permutation phase (electionRMTPhysicalFrameWordOwner frame.val) fixed)
        (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst phase
        (electionRMTPureWordOwnerFunction permutation phase (electionRMTPhysicalFrameWordOwner frame.val) fixed)) := by
  have owners := election_rmt_pure_word_ENTIRE_actual_literal_owner_IS_pure_WORD_owner permutation phase frame fixed
  let labels := fiberEqualityLabels (fun owner => ElectionRMTFiniteOwnerAcceptedGammaSection
    (electionRMTSignedFrameRemainingListing vertices permutation phase frame)
    (electionRMTSignedFrameRemainingPermutation permutation phase frame)
    (electionSPSeriesAllocationFlat frame.val.snd.snd.val).fst phase owner) owners
  exact (electionRMTSignedIndependentOwnerAcceptedGammaLabels vertices permutation phase frame).trans labels

/-- Exact original signed-frame count on the directly defined pure WORD
stock, without using a recovered frame to define its degree or private steps. -/
theorem election_rmt_pure_word_ENTIRE_original_FRAME_count_IS_pure_WORD_independent_Gamma_weight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) {degree : Nat} (phase : Fin degree×Bool)
    (frame : ElectionRMTIndependentSignedPhysicalGammaFrame permutation degree phase)
    (fixed : ElectionRMTCompleteWordOwnerPhaseFixed permutation phase (electionRMTPhysicalFrameWordOwner frame.val)) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase frame⟩=
      electionRMTPureWordIndependentGammaWeight vertices permutation phase (electionRMTPhysicalFrameWordOwner frame.val) fixed := by
  let labels := electionRMTOriginalSignedFramePureWordGammaLabels vertices permutation phase frame fixed
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Pure finite-slot Gamma/native coefficient on ANY independent physical
private permutation. No frame, decoder, matching or boundary appears. -/
noncomputable def electionRMTFiniteOwnerGammaCoefficient {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool) : Nat :=
  ((electionRMTAllPhaseEquivariantOwnerListing vertices (finListing (n+2)) source
    (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd)).elements.map
        (fun owner => finiteCardinality ⟨electionRMTFiniteOwnerAcceptedGammaListing vertices source n phase owner⟩)).sum

/-- BOTH complete original frame/WORD inverses remove the recovered-frame
coordinate factory from the pure independent Gamma/native weight. -/
theorem election_rmt_pure_word_ENTIRE_reconstructed_FRAME_count_IS_given_pure_WORD_weight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool)
    (word : {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word}) :
    finiteCardinality ⟨electionRMTIndependentSignedPhysicalGammaSectionListing vertices permutation phase
      ((electionRMTOriginalSignedDegreeFrameCompleteWordOwnerLabels permutation n positive phase).backward word)⟩=
      electionRMTPureWordIndependentGammaWeight vertices permutation phase word.val word.property := by
  let labels := electionRMTOriginalSignedFrameBoundaryWordOwnerLabels permutation (n+2) phase
  let data := (electionRMTIndependentSignedWordOwnerSizeLabels permutation n positive phase).backward word
  let frame := labels.backward data
  have original := election_rmt_pure_word_ENTIRE_original_FRAME_count_IS_pure_WORD_independent_Gamma_weight vertices permutation phase frame
    (labels.forward frame).property.2
  have recovered := congrArg (fun data : ElectionRMTIndependentSignedBoundaryWordOwner permutation (n+2) phase =>
    electionRMTPureWordIndependentGammaWeight vertices permutation phase data.val.snd data.property.2) (labels.right_inverse data)
  exact original.trans recovered

/-- True physical whole-Gamma/native WORD weight equals the pure finite
owner-fiber count, on the exact original signed criterion and physical stock. -/
theorem election_rmt_pure_word_ENTIRE_true_WORD_GRAPH_weight_IS_pure_independent_Gamma_weight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool)
    (word : {word : ElectionRMTCompleteBoundaryWordOwner V n // ElectionRMTCompleteWordOwnerPhaseFixed permutation phase word}) :
    electionRMTCompleteWordTrueGammaNativeWeight vertices permutation word.val=
      electionRMTPureWordIndependentGammaWeight vertices permutation phase word.val word.property :=
  (election_rmt_histogram_weight_ENTIRE_reconstructed_original_FRAME_count_IS_same_WORD_weight vertices permutation n positive phase word).symm.trans
    (election_rmt_pure_word_ENTIRE_reconstructed_FRAME_count_IS_given_pure_WORD_weight vertices permutation n positive phase word)

/-- ENTIRE original signed SOURCE count on directly specified PURE WORD
owner-fiber Gamma stocks, with no recovered-frame coordinates in its weights. -/
theorem election_rmt_pure_word_ENTIRE_original_SIGNED_SOURCE_count_IS_pure_WORD_Gamma_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      ((electionRMTIndependentPhaseFixedWordOwnerListing vertices permutation n phase).elements.map
        (fun word => electionRMTPureWordIndependentGammaWeight vertices permutation phase word.val word.property)).sum := by
  refine (election_rmt_histogram_weight_ENTIRE_original_SIGNED_SOURCE_count_IS_actual_WORD_GRAPH_SUM vertices permutation n positive phase).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  exact election_rmt_pure_word_ENTIRE_true_WORD_GRAPH_weight_IS_pure_independent_Gamma_weight vertices permutation n positive phase word

/-- Canonical true whole-Gamma/native coefficient is the independent pure
finite-slot coefficient on its exact off-boundary private permutation. No
recovered frame or original matching remains anywhere in the latter stock. -/
theorem election_rmt_pure_word_ENTIRE_canonical_true_coefficient_IS_pure_finite_OWNER_coefficient
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    let vertices := electionRMTCanonicalBoundaryPopulationListing profile n
    let permutation := electionRMTCanonicalBoundaryPermutation profile n phase
    let boundary := electionRMTCanonicalCovariantBoundary profile n phase
    electionRMTCanonicalBoundaryTrueGammaCoefficient profile n phase=
      electionRMTFiniteOwnerGammaCoefficient (electionRMTBoundaryRemainingListing vertices boundary.val)
        (electionRMTBoundaryRemainingPermutation permutation phase boundary) n phase := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  let word := (electionRMTPhaseFixedWordOwnerCovariantLabels (electionRMTCanonicalBoundaryPermutation profile n phase) n phase).backward
    ⟨electionRMTCanonicalCovariantBoundary profile n phase,owner⟩
  exact election_rmt_pure_word_ENTIRE_true_WORD_GRAPH_weight_IS_pure_independent_Gamma_weight _ _ n positive phase word

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH private Gamma-cell maps under any genuine physical population
conjugacy preserving the actual finite owner values. -/
noncomputable def electionRMTFiniteOwnerPopulationCellLabels {U W : Type}
    (source : LabelIso U U) (target : LabelIso W W) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (labels : LabelIso U W)
    (first : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (second : ElectionSPActualEquivariantFunction target (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (owners : ∀ v,second.val (labels.forward v)=first.val v) (i : Fin (n+2)) :=
  restrictedLabelIso labels (fun v => first.val v=i) (fun v => second.val v=i)
    (fun v => Iff.of_eq (congrArg (fun cell => cell=i) (owners v)).symm)

/-- Independently computed physical owner steps commute at EVERY private
vertex under a genuine population conjugacy; no original matching is used. -/
theorem election_rmt_numeric_private_ENTIRE_owner_private_step_square {U W : Type}
    (source : LabelIso U U) (target : LabelIso W W) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (source.forward v)=target.forward (labels.forward v))
    (first : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (second : ElectionSPActualEquivariantFunction target (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (owners : ∀ v,second.val (labels.forward v)=first.val v) (i : Fin (n+2))
    (v : ElectionSPActualFunctionFiber source _ first i) :
    (electionRMTEquivariantOwnerPrivateStep target _ second i).forward
      ((electionRMTFiniteOwnerPopulationCellLabels source target n phase labels first second owners i).forward v)=
      (electionRMTFiniteOwnerPopulationCellLabels source target n phase labels first second owners
        ((electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
          (electionRMTPhysicalDihedralPhaseInverse phase).snd).forward i)).forward
            ((electionRMTEquivariantOwnerPrivateStep source _ first i).forward v) :=
  Subtype.ext (commutes v.val).symm

/-- BOTH whole independent finite Gamma-family maps across arbitrary
physical carriers, preserving the exact local pole gauges and private steps. -/
noncomputable def electionRMTFiniteOwnerGammaPopulationLabels {U W : Type}
    (source : LabelIso U U) (target : LabelIso W W) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (source.forward v)=target.forward (labels.forward v))
    (first : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (second : ElectionSPActualEquivariantFunction target (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (owners : ∀ v,second.val (labels.forward v)=first.val v) :
    LabelIso (ElectionRMTFiniteOwnerGammaSection source n phase first) (ElectionRMTFiniteOwnerGammaSection target n phase second) :=
  equivariantSectionFiberLabels _ _ _ _ _
    (fun i => electionSPFlatIrreducibleFactorLabels (electionRMTFiniteOwnerPopulationCellLabels source target n phase labels first second owners i))
    (fun i factor => election_rmt_independent_step_ENTIRE_Gamma_factor_transport_commuting_square _ _ _ _
      (election_rmt_numeric_private_ENTIRE_owner_private_step_square source target n phase labels commutes first second owners i)
      (electionRMTFiniteOwnerPoleMode n phase i) factor)

theorem election_rmt_numeric_private_ENTIRE_population_maps_ALL_full_native_states {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (source.forward v)=target.forward (labels.forward v))
    (first : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (second : ElectionSPActualEquivariantFunction target (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (owners : ∀ v,second.val (labels.forward v)=first.val v) (family : ElectionRMTFiniteOwnerGammaSection source n phase first) :
    electionRMTFiniteOwnerGammaNative targets target n phase second
      ((electionRMTFiniteOwnerGammaPopulationLabels source target n phase labels commutes first second owners).forward family)=
      electionRMTFiniteOwnerGammaNative vertices source n phase first family := by
  funext i
  apply Subtype.ext
  exact election_sp_concat_ENTIRE_factor_original_code_invariant
    (electionRMTFiniteOwnerPopulationCellLabels source target n phase labels first second owners i) (family.val i)

/-- BOTH full accepted independent finite Gamma stocks commute with the
physical population conjugacy, including COMPLETE final native acceptance. -/
noncomputable def electionRMTFiniteOwnerAcceptedGammaPopulationLabels {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (source.forward v)=target.forward (labels.forward v))
    (first : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (second : ElectionSPActualEquivariantFunction target (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (owners : ∀ v,second.val (labels.forward v)=first.val v) :
    LabelIso (ElectionRMTFiniteOwnerAcceptedGammaSection vertices source n phase first)
      (ElectionRMTFiniteOwnerAcceptedGammaSection targets target n phase second) :=
  restrictedLabelIso (electionRMTFiniteOwnerGammaPopulationLabels source target n phase labels commutes first second owners) _ _
    (fun family => Iff.of_eq (congrArg ElectionRMTCompleteWordGammaNativeAccepted
      (election_rmt_numeric_private_ENTIRE_population_maps_ALL_full_native_states vertices targets source target n phase labels commutes first second owners family)).symm)

/-- ENTIRE independent finite Gamma/native coefficient depends only on
the genuine physical cycle permutation, through BOTH complete stock maps. -/
theorem election_rmt_numeric_private_ENTIRE_finite_Gamma_coefficient_conjugacy {U W : Type}
    (vertices : FiniteListing U) (targets : FiniteListing W) (source : LabelIso U U) (target : LabelIso W W)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (labels : LabelIso U W) (commutes : ∀ v,labels.forward (source.forward v)=target.forward (labels.forward v)) :
    electionRMTFiniteOwnerGammaCoefficient vertices source n phase=electionRMTFiniteOwnerGammaCoefficient targets target n phase := by
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let owners := electionSPActualCycleFunctionConjugacyLabels source target labels slots commutes
  refine weighted_sum_relabel _ _ owners _ _ ?_
  intro owner
  let maps := electionRMTFiniteOwnerAcceptedGammaPopulationLabels vertices targets source target n phase labels commutes owner (owners.forward owner)
    (election_sp_remainder_ENTIRE_actual_function_conjugacy_EVERY_physical_value source target labels slots commutes owner)
  exact cardinality_bijection _ _ maps.forward maps.backward maps.left_inverse maps.right_inverse

/-- Independent numeric R Gamma/native coefficient on canonical private
cycles and literal finite slots. NO original frame, decoder, matching, boundary
or recovered-slot representative appears in this definition. -/
noncomputable def electionRMTNumericFiniteOwnerGammaCoefficient (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) : Nat :=
  electionRMTFiniteOwnerGammaCoefficient (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n phase

/-- True canonical boundary coefficient is EXACTLY the independent numeric
finite-slot Gamma/native coefficient on its literal numeric private cycles. -/
theorem election_rmt_numeric_private_ENTIRE_canonical_true_coefficient_IS_pure_numeric_finite_Gamma
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    electionRMTCanonicalBoundaryTrueGammaCoefficient profile n phase=electionRMTNumericFiniteOwnerGammaCoefficient profile n phase := by
  refine (election_rmt_pure_word_ENTIRE_canonical_true_coefficient_IS_pure_finite_OWNER_coefficient profile n positive phase).trans ?_
  exact (election_rmt_numeric_private_ENTIRE_finite_Gamma_coefficient_conjugacy _ _ _ _ n phase
    (electionRMTCanonicalBoundaryPrivateLabels profile n phase)
    (election_rmt_canonical_boundary_ENTIRE_private_labels_commute profile n phase)).symm

/-- ENTIRE original signed SOURCE count is boundary PHASE/FALLING times
the pure numeric finite-slot Gamma/native coefficient at exact original-minus-
boundary inventory. All original graphs, pins, independent populations,
closing/empty Q and COMPLETE native-word acceptance survive BOTH full maps. -/
theorem election_rmt_numeric_private_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_pure_NUMERIC_finite_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase *
        electionRMTNumericFiniteOwnerGammaCoefficient (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n phase :=
  (election_rmt_canonical_boundary_ENTIRE_original_SIGNED_SOURCE_count_IS_boundary_PHASE_FALLING_times_numeric_profile_Gamma
    vertices permutation n positive phase).trans
      (congrArg (fun coefficient => electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase * coefficient)
        (election_rmt_numeric_private_ENTIRE_canonical_true_coefficient_IS_pure_numeric_finite_Gamma
          (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n positive phase))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY independent private prefix is literally the original physical
sigma power on EVERY vertex, at arbitrary owner action and period. -/
theorem election_rmt_direct_return_ENTIRE_EVERY_private_prefix_IS_physical_POWER {U I : Type}
    (source : LabelIso U U) (slots : LabelIso I I) (owner : ElectionSPActualEquivariantFunction source slots)
    (power : Nat) (i : I) (v : ElectionSPActualFunctionFiber source slots owner i) :
    ((electionRMTGammaPowerPrivateLabels slots (ElectionSPActualFunctionFiber source slots owner)
      (electionRMTEquivariantOwnerPrivateStep source slots owner) power i).forward v).val=(source.power power).forward v.val := by
  induction power with
  | zero => rfl
  | succ power ih =>
    change source.forward ((electionRMTGammaPowerPrivateLabels slots (ElectionSPActualFunctionFiber source slots owner)
      (electionRMTEquivariantOwnerPrivateStep source slots owner) power i).forward v).val=_
    rw [ih]
    rfl

/-- The actual independent Gamma return IS the protected genuine owner-
function fiber return at the exact owner-orbit period, on EVERY physical vertex. -/
theorem election_rmt_direct_return_ENTIRE_Gamma_private_return_IS_function_fiber_return {U I : Type}
    (source : LabelIso U U) (indices : FiniteListing I) (slots : LabelIso I I)
    (owner : ElectionSPActualEquivariantFunction source slots) (orbit : PermutationOrbit slots)
    (v : ElectionSPActualFunctionFiber source slots owner (permutationOrbitRepresentative slots orbit)) :
    (electionRMTGammaOrbitReturnPrivateLabels indices slots (ElectionSPActualFunctionFiber source slots owner)
      (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit).forward v=
      (electionSPActualFunctionFiberReturn source slots owner (permutationOrbitRepresentative slots orbit)
        (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_exact indices slots orbit).2.1).forward v := by
  apply Subtype.ext
  exact (election_rmt_independent_step_ENTIRE_fiber_equality_same_physical_vertex source slots owner
    (finite_orbit_period_exact indices slots orbit).2.1 _).trans
      (election_rmt_direct_return_ENTIRE_EVERY_private_prefix_IS_physical_POWER source slots owner _ _ v)

/-- All closing gauges telescope over independent finite owner prefixes;
only sign-power parity and the TWO endpoint gauges remain. -/
theorem election_rmt_direct_return_ENTIRE_pole_gauge_ALL_prefixes {I : Type}
    (slots : LabelIso I I) (closing : I→Bool) (sign : Bool) (power : Nat) (i : I) :
    electionRMTGammaPowerPoleParity slots (fun i => Bool.xor sign (Bool.xor (closing i) (closing (slots.forward i)))) power i=
      Bool.xor (electionRMTWordPhasePowerOrientation sign power)
        (Bool.xor (closing i) (closing ((slots.power power).forward i))) := by
  induction power with
  | zero =>
    change false=Bool.xor (electionRMTWordPhasePowerOrientation sign 0) (Bool.xor (closing i) (closing i))
    cases sign <;> cases closing i <;> rfl
  | succ power ih =>
    rw [electionRMTGammaPowerPoleParity,ih,election_rmt_word_action_ENTIRE_phase_power_orientation_successor]
    have algebra (a b c l r : Bool) :
        Bool.xor (Bool.xor l (Bool.xor a b)) (Bool.xor r (Bool.xor b c))=
          Bool.xor (Bool.xor l r) (Bool.xor a c) := by
      cases a <;> cases b <;> cases c <;> cases l <;> cases r <;> rfl
    exact algebra _ _ _ _ _

/-- EVERY true independent finite-slot Gamma return has its original
DERIVED sign/period pole mode, including the complete closing/empty Q cell. -/
theorem election_rmt_direct_return_ENTIRE_literal_pole_return_IS_phase_period (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (orbit : PermutationOrbit (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd
    electionRMTGammaOrbitReturnPoleParity (finListing (n+2)) slots (electionRMTFiniteOwnerPoleMode n phase) orbit=
      electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (finListing (n+2)) slots orbit) := by
  dsimp only
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  change electionRMTGammaPowerPoleParity slots
    (fun i => Bool.xor phase.snd (Bool.xor (decide (i.val=0)) (decide ((slots.forward i).val=0)))) _ _=_
  rw [election_rmt_direct_return_ENTIRE_pole_gauge_ALL_prefixes,
    (finite_orbit_period_exact (finListing (n+2)) slots orbit).2.1]
  have algebra (a b : Bool) : Bool.xor a (Bool.xor b b)=a := by cases a <;> cases b <;> rfl
  exact algebra _ _

/-- Numeric Gamma return column of the direct independent finite owner
model: ONLY actual length/owner-orbit matrix entries and exact slot period. -/
noncomputable def electionRMTFiniteOwnerReturnMatrixProfile {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : PermutationOrbit (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :=
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  electionRMTRealizedOwnerHistogramColumnProfile vertices source slots
    (electionSPActualOwnerHistogramMatrix vertices source slots owner) ⟨owner,rfl⟩
    (permutationOrbitOf slots (permutationOrbitRepresentative slots orbit))
    (finiteOrbitPeriod (finListing (n+2)) slots orbit) (finite_orbit_period_exact (finListing (n+2)) slots orbit).1

/-- The actual independent returned private inventory equals its exact
numeric matrix column at EVERY natural length, including zeros/outside support. -/
theorem election_rmt_direct_return_ENTIRE_actual_private_inventory_IS_numeric_MATRIX_column {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : PermutationOrbit (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
      (electionRMTPhysicalDihedralPhaseInverse phase).snd
    let points := electionSPActualFunctionFiberListing vertices source slots owner (permutationOrbitRepresentative slots orbit)
    PermutationOrbitInventory points (electionRMTGammaOrbitReturnPrivateLabels (finListing (n+2)) slots
      (ElectionSPActualFunctionFiber source slots owner) (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit)=
      (electionRMTFiniteOwnerReturnMatrixProfile vertices source n phase owner orbit).multiplicity := by
  dsimp only
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let indices := finListing (n+2)
  let i := permutationOrbitRepresentative slots orbit
  let period := finiteOrbitPeriod indices slots orbit
  let points := electionSPActualFunctionFiberListing vertices source slots owner i
  have inventory := permutation_orbit_inventory_relabel points points (LabelIso.identity _)
    (electionRMTGammaOrbitReturnPrivateLabels indices slots (ElectionSPActualFunctionFiber source slots owner)
      (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit)
    (electionSPActualFunctionFiberReturn source slots owner i period (finite_orbit_period_exact indices slots orbit).2.1)
    (fun v => election_rmt_direct_return_ENTIRE_Gamma_private_return_IS_function_fiber_return source indices slots owner orbit v)
  have histogram : PermutationOrbitInventory points (electionSPActualFunctionFiberReturn source slots owner i period
      (finite_orbit_period_exact indices slots orbit).2.1)=
      (electionSPActualOwnerHistogramReturnProfile vertices source slots owner i period (finite_orbit_period_exact indices slots orbit)).multiplicity := by
    funext q
    exact election_sp_owner_histogram_ENTIRE_actual_returned_inventory_IS_histogram_column vertices source slots owner i period
      (finite_orbit_period_exact indices slots orbit) q
  exact inventory.trans (histogram.trans (congrArg NumericCycleProfile.multiplicity
    (election_rmt_literal_matrix_ENTIRE_actual_owner_return_profile_IS_numeric_MATRIX_column vertices source slots owner i period
      (finite_orbit_period_exact indices slots orbit))))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionRMTFiniteOwnerReturnOrbit (n : Nat) {degree : Nat} (phase : Fin degree×Bool) :=
  PermutationOrbit (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd)

abbrev ElectionRMTFiniteOwnerReturnedGraph {U : Type} (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) :=
  ElectionRMTGammaActualReturnedGraph (finListing (n+2))
    (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)
    (ElectionSPActualFunctionFiber source _ owner) (electionRMTFiniteOwnerPoleMode n phase)
    (electionRMTEquivariantOwnerPrivateStep source _ owner) orbit

/-- BOTH entire independent Gamma-family/ONE actual returned GRAPH per
finite owner-orbit maps, retaining complete private graphs and real pole flags. -/
noncomputable def electionRMTFiniteOwnerReturnGraphFamilyLabels {U : Type} (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    LabelIso (ElectionRMTFiniteOwnerGammaSection source n phase owner)
      ((orbit : ElectionRMTFiniteOwnerReturnOrbit n phase)→ElectionRMTFiniteOwnerReturnedGraph source n phase owner orbit) :=
  (electionRMTGammaEquivariantOrbitFamilyLabels (finListing (n+2)) _ (ElectionSPActualFunctionFiber source _ owner)
    (electionRMTFiniteOwnerPoleMode n phase) (electionRMTEquivariantOwnerPrivateStep source _ owner)).trans
      (dependentPiFiberwiseLabels _ _ (electionRMTGammaOrbitActualReturnGraphLabels (finListing (n+2)) _
        (ElectionSPActualFunctionFiber source _ owner) (electionRMTFiniteOwnerPoleMode n phase) (electionRMTEquivariantOwnerPrivateStep source _ owner)))

noncomputable def electionRMTFiniteOwnerReturnedGraphListing {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) :=
  electionRMTGammaActualReturnedGraphListing (finListing (n+2)) _ (ElectionSPActualFunctionFiber source _ owner)
    (electionRMTFiniteOwnerPoleMode n phase) (electionRMTEquivariantOwnerPrivateStep source _ owner)
    (electionSPActualFunctionFiberListing vertices source _ owner) orbit

noncomputable def electionRMTFiniteOwnerReturnedGraphNative {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) (graph : ElectionRMTFiniteOwnerReturnedGraph source n phase owner orbit) :=
  electionSPSeriesFactorFiniteNative (electionSPActualFunctionFiberListing vertices source _ owner
    (permutationOrbitRepresentative _ orbit)) graph.val

/-- COMPLETE graph-free returned native acceptance depends ONLY on the
literal finite slot action and original pole gauges, NEVER on private owners. -/
def ElectionRMTFiniteReturnedNativeAccepted (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (codes : ElectionRMTFiniteOwnerReturnOrbit n phase→ElectionSPFiniteNetworkState) : Prop :=
  ElectionRMTCompleteWordGammaNativeAccepted (electionRMTGammaReturnedNativeExpansion (finListing (n+2)) _
    (electionRMTFiniteOwnerPoleMode n phase) codes)

noncomputable def electionRMTFiniteReturnedNativeListing (n : Nat) {degree : Nat} (phase : Fin degree×Bool) :=
  subtypeListing (generalPiListing (permutationOrbitListing (finListing (n+2))
    (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (fun _ => electionSPFiniteGeneratedStateListing)) (ElectionRMTFiniteReturnedNativeAccepted n phase)

/-- EVERY full native word is the actual one-return-per-orbit expansion,
including the COMPLETE closing Gamma and every original pole flag. -/
theorem election_rmt_direct_native_ENTIRE_family_ALL_native_slots_IS_returned_expansion {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (family : ElectionRMTFiniteOwnerGammaSection source n phase owner) :
    electionRMTFiniteOwnerGammaNative vertices source n phase owner family=
      electionRMTGammaReturnedNativeExpansion (finListing (n+2)) _ (electionRMTFiniteOwnerPoleMode n phase)
        (fun orbit => electionRMTFiniteOwnerReturnedGraphNative vertices source n phase owner orbit
          ((electionRMTFiniteOwnerReturnGraphFamilyLabels source n phase owner).forward family orbit)) := by
  let graphs := (electionRMTFiniteOwnerReturnGraphFamilyLabels source n phase owner).forward family
  have expanded := election_rmt_return_product_ENTIRE_BACKWARD_ALL_slots_FULL_native (finListing (n+2)) _
    (ElectionSPActualFunctionFiber source _ owner) (electionRMTFiniteOwnerPoleMode n phase)
    (electionRMTEquivariantOwnerPrivateStep source _ owner) (electionSPActualFunctionFiberListing vertices source _ owner) graphs
  change electionRMTFiniteOwnerGammaNative vertices source n phase owner
    ((electionRMTFiniteOwnerReturnGraphFamilyLabels source n phase owner).backward
      ((electionRMTFiniteOwnerReturnGraphFamilyLabels source n phase owner).forward family))=_ at expanded
  rw [(electionRMTFiniteOwnerReturnGraphFamilyLabels source n phase owner).left_inverse] at expanded
  exact expanded

/-- BOTH COMPLETE accepted independent Gamma-family / actual returned
GRAPH-product maps. Only the full expanded native word is tested. -/
noncomputable def electionRMTFiniteOwnerAcceptedReturnGraphLabels {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    LabelIso (ElectionRMTFiniteOwnerAcceptedGammaSection vertices source n phase owner)
      {graphs : (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase)→ElectionRMTFiniteOwnerReturnedGraph source n phase owner orbit //
        ElectionRMTFiniteReturnedNativeAccepted n phase (fun orbit => electionRMTFiniteOwnerReturnedGraphNative vertices source n phase owner orbit (graphs orbit))} :=
  restrictedLabelIso (electionRMTFiniteOwnerReturnGraphFamilyLabels source n phase owner) _ _ (fun family =>
    Iff.of_eq (congrArg ElectionRMTCompleteWordGammaNativeAccepted
      (election_rmt_direct_native_ENTIRE_family_ALL_native_slots_IS_returned_expansion vertices source n phase owner family)))

noncomputable def electionRMTFiniteOwnerReturnedGraphNativeCellListing {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) (code : ElectionSPFiniteNetworkState) :=
  subtypeListing (electionRMTFiniteOwnerReturnedGraphListing vertices source n phase owner orbit)
    (fun graph => electionRMTFiniteOwnerReturnedGraphNative vertices source n phase owner orbit graph=code)

/-- EACH actual returned irreducible GRAPH/native cell counts exactly the
genuine unfuelled Gamma evaluator on its independent numeric MATRIX column
and DERIVED phase/period pole mode, without any original frame or matching. -/
theorem election_rmt_direct_native_ENTIRE_returned_GRAPH_cell_count_IS_numeric_MATRIX_Gamma {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) (code : ElectionSPFiniteNetworkState) :
    finiteCardinality ⟨electionRMTFiniteOwnerReturnedGraphNativeCellListing vertices source n phase owner orbit code⟩=
      electionSPNumericGammaEvaluator (electionRMTFiniteOwnerReturnMatrixProfile vertices source n phase owner orbit)
        (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (finListing (n+2)) _ orbit)) code := by
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let cells := ElectionSPActualFunctionFiber source slots owner
  let points := electionSPActualFunctionFiberListing vertices source slots owner (permutationOrbitRepresentative slots orbit)
  let returned := electionRMTGammaOrbitReturnPrivateLabels (finListing (n+2)) slots cells (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit
  let parity := electionRMTGammaOrbitReturnPoleParity (finListing (n+2)) slots (electionRMTFiniteOwnerPoleMode n phase) orbit
  let target := subtypeListing (electionSPActualGammaFixedGraphListing points returned parity)
    (fun graph => electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=code.val)
  let maps : LabelIso {graph : ElectionRMTFiniteOwnerReturnedGraph source n phase owner orbit //
      electionRMTFiniteOwnerReturnedGraphNative vertices source n phase owner orbit graph=code}
      {graph : ElectionSPActualReturnedIrreducibleFactor returned parity //
        electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1)=code.val} := {
    forward := fun point => ⟨point.val,congrArg Subtype.val point.property⟩
    backward := fun point => ⟨point.val,Subtype.ext point.property⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => Subtype.ext rfl }
  have count := (cardinality_bijection
    ⟨electionRMTFiniteOwnerReturnedGraphNativeCellListing vertices source n phase owner orbit code⟩ ⟨target⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse).trans
      (election_rmt_roster_histogram_ENTIRE_physical_Gamma_count_on_ANY_realized_profile points returned
        (electionRMTFiniteOwnerReturnMatrixProfile vertices source n phase owner orbit)
        (election_rmt_direct_return_ENTIRE_actual_private_inventory_IS_numeric_MATRIX_column vertices source n phase owner orbit) parity code)
  exact count.trans (congrArg (fun mode => electionSPNumericGammaEvaluator
    (electionRMTFiniteOwnerReturnMatrixProfile vertices source n phase owner orbit) mode code)
    (election_rmt_direct_return_ENTIRE_literal_pole_return_IS_phase_period n phase orbit))

/-- BOTH actual accepted Gamma families / COMPLETE native-word SUM of
one returned actual GRAPH/native fiber per finite owner orbit. -/
noncomputable def electionRMTFiniteOwnerReturnedNativeGraphProductLabels {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :=
  (electionRMTFiniteOwnerAcceptedReturnGraphLabels vertices source n phase owner).trans
    (electionSPFamilyNativeObservationLabels (electionRMTFiniteOwnerReturnedGraphNative vertices source n phase owner)
      (ElectionRMTFiniteReturnedNativeAccepted n phase))

/-- Entire accepted independent Gamma count is its EXACT complete native-
word sum of genuine unfuelled numeric matrix-column Gamma PRODUCTS. -/
theorem election_rmt_direct_native_ENTIRE_independent_OWNER_count_IS_complete_WORD_MATRIX_Gamma_PRODUCT {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    finiteCardinality ⟨electionRMTFiniteOwnerAcceptedGammaListing vertices source n phase owner⟩=
      ((electionRMTFiniteReturnedNativeListing n phase).elements.map (fun codes =>
        ((permutationOrbitListing (finListing (n+2)) _).elements.map (fun orbit =>
          electionSPNumericGammaEvaluator (electionRMTFiniteOwnerReturnMatrixProfile vertices source n phase owner orbit)
            (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (finListing (n+2)) _ orbit)) (codes.val orbit))).prod)).sum := by
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  let orbits := permutationOrbitListing (finListing (n+2)) slots
  let codes := electionRMTFiniteReturnedNativeListing n phase
  let cells := fun (codes : {codes : ElectionRMTFiniteOwnerReturnOrbit n phase→ElectionSPFiniteNetworkState // ElectionRMTFiniteReturnedNativeAccepted n phase codes}) orbit =>
    electionRMTFiniteOwnerReturnedGraphNativeCellListing vertices source n phase owner orbit (codes.val orbit)
  let product := sigmaListing codes (fun codes => generalPiListing orbits (cells codes))
  let labels := electionRMTFiniteOwnerReturnedNativeGraphProductLabels vertices source n phase owner
  refine (cardinality_bijection _ ⟨product⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans ?_
  refine (cardinality_sigma codes (fun codes => ⟨generalPiListing orbits (cells codes)⟩) ⟨product⟩).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  refine (cardinality_pi_general orbits (fun orbit => ⟨cells code orbit⟩) ⟨generalPiListing orbits (cells code)⟩).trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_rmt_direct_native_ENTIRE_returned_GRAPH_cell_count_IS_numeric_MATRIX_Gamma vertices source n phase owner orbit (code.val orbit)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original physical permutations have NO zero-length cycle row. This
is a derived row-capacity fact, so it holds for EVERY bounded histogram. -/
theorem election_rmt_guarded_operator_ENTIRE_source_ZERO_length_row_empty {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) :
    (tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source)
      ⟨0,by omega⟩).elements.length=0 :=
  (election_rmt_boundary_cycles_ENTIRE_source_period_class_fiber_length_IS_inventory vertices source ⟨0,by omega⟩).trans
    (permutation_orbit_inventory_zero vertices source)

/-- A genuine numeric return column on ANY bounded length/owner-orbit
matrix. Zero-row capacity and actual physical support prove its profile
laws without an owner-realization premise or a finite-prefix substitute. -/
noncomputable def electionRMTUnrestrictedOwnerHistogramColumnProfile {U I : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (slots : LabelIso I I)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source slots)
    (color : PermutationOrbit slots) (period : Nat) (positive : 0<period) : NumericCycleProfile where
  bound := vertices.elements.length
  multiplicity q := if within : period*q≤vertices.elements.length then
    (matrix ⟨period*q,Nat.lt_succ_of_le within⟩ color).val else 0
  zero := by
    simp only [Nat.mul_zero,dite_eq_left (Nat.zero_le _)]
    have bound := (matrix ⟨0,by omega⟩ color).isLt
    have empty := election_rmt_guarded_operator_ENTIRE_source_ZERO_length_row_empty vertices source
    omega
  outside q above := by
    have product : q≤period*q := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (Nat.succ_le_of_lt positive)
    exact dite_eq_right (by omega)

/-- Independent matrix-ONLY column at one literal finite owner orbit.
All matrix entries are admitted; impossible populations have guarded zero
coefficient in the complete histogram sum below. -/
noncomputable def electionRMTFiniteOwnerHistogramColumnProfile {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) :=
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  electionRMTUnrestrictedOwnerHistogramColumnProfile vertices source slots matrix
    (permutationOrbitOf slots (permutationOrbitRepresentative slots orbit))
    (finiteOrbitPeriod (finListing (n+2)) slots orbit) (finite_orbit_period_exact (finListing (n+2)) slots orbit).1

/-- EVERY actual private return is the unrestricted matrix-only column,
with ALL profile fields and every natural-length multiplicity identical. -/
theorem election_rmt_guarded_operator_ENTIRE_actual_return_profile_IS_unrestricted_MATRIX_column {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd))
    (orbit : ElectionRMTFiniteOwnerReturnOrbit n phase) :
    electionRMTFiniteOwnerReturnMatrixProfile vertices source n phase owner orbit=
      electionRMTFiniteOwnerHistogramColumnProfile vertices source n phase (electionSPActualOwnerHistogramMatrix vertices source _ owner) orbit := by
  apply election_sp_owner_profile_ENTIRE_numeric_profile_ext
  · rfl
  · funext q;rfl

/-- Explicit entire native-word Gamma coefficient of one independent
histogram matrix. ONLY true numeric Gamma evaluations, actual finite owner
periods and the COMPLETE original expanded-word native gate are used. -/
noncomputable def electionRMTFiniteHistogramGammaNativeWeight {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) : Nat :=
  ((electionRMTFiniteReturnedNativeListing n phase).elements.map (fun codes =>
    ((permutationOrbitListing (finListing (n+2)) _).elements.map (fun orbit =>
      electionSPNumericGammaEvaluator (electionRMTFiniteOwnerHistogramColumnProfile vertices source n phase matrix orbit)
        (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (finListing (n+2)) _ orbit)) (codes.val orbit))).prod)).sum

/-- Genuine complete independent owner GRAPH/native count equals the
explicit unrestricted histogram matrix Gamma/native-word weight. -/
theorem election_rmt_guarded_operator_ENTIRE_actual_OWNER_GRAPH_count_IS_explicit_MATRIX_Gamma_weight {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool)
    (owner : ElectionSPActualEquivariantFunction source (electionRMTNaturalOwnerIndexLabels n
      (electionRMTPhysicalDihedralPhaseInverse phase).fst.val (electionRMTPhysicalDihedralPhaseInverse phase).snd)) :
    finiteCardinality ⟨electionRMTFiniteOwnerAcceptedGammaListing vertices source n phase owner⟩=
      electionRMTFiniteHistogramGammaNativeWeight vertices source n phase (electionSPActualOwnerHistogramMatrix vertices source _ owner) := by
  refine (election_rmt_direct_native_ENTIRE_independent_OWNER_count_IS_complete_WORD_MATRIX_Gamma_PRODUCT vertices source n phase owner).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact congrArg (fun profile => electionSPNumericGammaEvaluator profile _ (codes.val orbit))
    (election_rmt_guarded_operator_ENTIRE_actual_return_profile_IS_unrestricted_MATRIX_column vertices source n phase owner orbit)

/-- ALL-order independent finite R coefficient: original-cycle guarded
multinomials and exact divisor phase powers times the COMPLETE native-word
product of true unfuelled Gamma columns, at EVERY signed phase. -/
noncomputable def electionRMTFiniteHistogramGammaOperator {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool) : Nat :=
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  ((electionRMTAllPhaseOwnerHistogramListing vertices (finListing (n+2)) source slots).elements.map (fun matrix =>
    electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing (n+2)) source slots matrix *
      electionRMTFiniteHistogramGammaNativeWeight vertices source n phase matrix)).sum

/-- ENTIRE genuine independent finite Gamma/native graph coefficient IS
the explicit guarded histogram/divisor-phase/Gamma-native operator. All
original graph objects are counted, before grouping by their actual histogram. -/
theorem election_rmt_guarded_operator_ENTIRE_independent_GRAPH_coefficient_IS_explicit_histogram_Gamma_operator {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (n : Nat) {degree : Nat} (phase : Fin degree×Bool) :
    electionRMTFiniteOwnerGammaCoefficient vertices source n phase=electionRMTFiniteHistogramGammaOperator vertices source n phase := by
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  have actual := congrArg List.sum (List.map_congr_left (fun owner _ =>
    election_rmt_guarded_operator_ENTIRE_actual_OWNER_GRAPH_count_IS_explicit_MATRIX_Gamma_weight vertices source n phase owner)
      (l := (electionRMTAllPhaseEquivariantOwnerListing vertices (finListing (n+2)) source slots).elements))
  exact actual.trans (election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM vertices (finListing (n+2)) source slots
    (electionRMTFiniteHistogramGammaNativeWeight vertices source n phase))

noncomputable def electionRMTNumericHistogramGammaOperator (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) : Nat :=
  electionRMTFiniteHistogramGammaOperator (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n phase

/-- ENTIRE original all-order signed SOURCE count equals the derived
boundary PHASE/FALLING factor times the EXPLICIT numeric histogram Gamma/
native-word operator at exact original-minus-boundary private inventory.
Both complete graph/native inverses, every original mark/pin/flag/closing/
empty Q and all independent physical populations survive this equality. -/
theorem election_rmt_guarded_operator_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_explicit_NUMERIC_histogram_Gamma {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase *
        electionRMTNumericHistogramGammaOperator (electionRMTRemainingInventoryNumericProfile vertices permutation n phase) n phase :=
  (election_rmt_numeric_private_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_pure_NUMERIC_finite_Gamma
    vertices permutation n positive phase).trans
      (congrArg (fun coefficient => electionRMTNumericBoundaryPhaseFallingFactor vertices permutation n phase * coefficient)
        (election_rmt_guarded_operator_ENTIRE_independent_GRAPH_coefficient_IS_explicit_histogram_Gamma_operator _ _ n phase))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The explicit numeric Gamma/native operator is invariant under ALL
numeric support-bound presentations of the same exact private inventory,
through BOTH genuine independent physical population maps. -/
theorem election_rmt_original_R_ENTIRE_histogram_Gamma_operator_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity)
    (n : Nat) (phase : Fin (n+2)×Bool) :
    electionRMTNumericHistogramGammaOperator first n phase=electionRMTNumericHistogramGammaOperator second n phase := by
  let sources := numericCycleProfileVertexListing first
  let targets := numericCycleProfileVertexListing second
  let source := numericCycleProfilePermutation first
  let target := numericCycleProfilePermutation second
  have inventories : PermutationOrbitInventory sources source=PermutationOrbitInventory targets target :=
    (numeric_cycle_profile_permutation_inventory first).trans (same.trans (numeric_cycle_profile_permutation_inventory second).symm)
  let labels := actualCycleInventoryConjugacy sources targets source target inventories
  exact (election_rmt_guarded_operator_ENTIRE_independent_GRAPH_coefficient_IS_explicit_histogram_Gamma_operator sources source n phase).symm.trans
    ((election_rmt_numeric_private_ENTIRE_finite_Gamma_coefficient_conjugacy sources targets source target n phase labels
      (actual_cycle_inventory_conjugacy_commutes sources targets source target inventories)).trans
        (election_rmt_guarded_operator_ENTIRE_independent_GRAPH_coefficient_IS_explicit_histogram_Gamma_operator targets target n phase))

/-- Pure original-profile boundary PHASE/FALLING factor at every signed
phase. Its physical derivation is retained by the original all-graph count. -/
noncomputable def electionRMTNumericBoundaryProfileFactor (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) : Nat :=
  (((finListing (n+3)).elements.map (fun k => electionSPFallingPhysicalChoices (profile.multiplicity k.val)
    (PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k.val))).prod)*
      ((permutationOrbitListing (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase)).elements.map
        (finiteOrbitPeriod (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase))).prod

/-- Exact numeric original-minus-boundary inventory, with arbitrary valid
input support bound. No boundary-existence or desired grammar premise is used. -/
noncomputable def electionRMTNumericBoundaryRemovalProfile (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2)×Bool) : NumericCycleProfile where
  bound := profile.bound
  multiplicity k := profile.multiplicity k-
    PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k
  zero := by rw [profile.zero];exact Nat.zero_sub _
  outside k above := by rw [profile.outside k above];exact Nat.zero_sub _

/-- Entire original source count at ONE actual signed phase now depends
only on its exact numeric original inventory, on ALL physical carriers. -/
theorem election_rmt_original_R_ENTIRE_EACH_original_signed_SOURCE_IS_pure_NUMERIC_phase_term {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) (phase : Fin (n+2)×Bool) :
    finiteCardinality ⟨electionRMTCompensatedFixedRSourceListing vertices permutation (n+2) phase⟩=
      electionRMTNumericBoundaryProfileFactor (actualPermutationNumericProfile vertices permutation) n phase *
        electionRMTNumericHistogramGammaOperator (electionRMTNumericBoundaryRemovalProfile (actualPermutationNumericProfile vertices permutation) n phase) n phase :=
  election_rmt_guarded_operator_ENTIRE_original_SIGNED_SOURCE_count_IS_PHASE_FALLING_times_explicit_NUMERIC_histogram_Gamma vertices permutation n positive phase

/-- Explicit all-phase numerator for the ORIGINAL graph/R degree stock.
All rotations and reflections and their COMPLETE native gates are retained. -/
noncomputable def electionRMTNumericRPhaseNumerator (profile : NumericCycleProfile) (n : Nat) : Nat :=
  ((productListing (finListing (n+2)) boolListing).elements.map (fun phase =>
    electionRMTNumericBoundaryProfileFactor profile n phase *
      electionRMTNumericHistogramGammaOperator (electionRMTNumericBoundaryRemovalProfile profile n phase) n phase)).sum

/-- The entire numeric phase numerator IS exactly TWO*degree times the
independent ORIGINAL fixed-R graph catalogue count. Normalization is derived
from BOTH global original/source maps and actual physical ports. -/
theorem election_rmt_original_R_ENTIRE_explicit_PHASE_numerator_IS_TWO_degree_original_GRAPH_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    electionRMTNumericRPhaseNumerator (actualPermutationNumericProfile vertices permutation) n=
      (2*(n+2))*finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩ := by
  have rows := congrArg List.sum (List.map_congr_left (fun phase _ =>
    election_rmt_original_R_ENTIRE_EACH_original_signed_SOURCE_IS_pure_NUMERIC_phase_term vertices permutation n positive phase)
      (l := (productListing (finListing (n+2)) boolListing).elements))
  exact rows.symm.trans (election_rmt_fixed_count_ENTIRE_ALL_signed_PHASE_fixed_SOURCE_SUM_IS_original_FIXED_R vertices permutation (n+2))

/-- Every actual signed-phase normalization divides EXACTLY by the derived
number TWO*degree of original physical ports; its remainder is ZERO. -/
theorem election_rmt_original_R_ENTIRE_explicit_PHASE_numerator_DIVISIBLE_TWO_degree {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    electionRMTNumericRPhaseNumerator (actualPermutationNumericProfile vertices permutation) n % (2*(n+2))=0 := by
  rw [election_rmt_original_R_ENTIRE_explicit_PHASE_numerator_IS_TWO_degree_original_GRAPH_count vertices permutation n positive]
  simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]

/-- Genuine all-order fixed ORIGINAL R graph count from the explicit
finite signed-phase Gamma/native operator, with exact physical normalization. -/
theorem election_rmt_original_R_ENTIRE_original_GRAPH_count_IS_explicit_PHASE_numerator_DIV_TWO_degree {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (n : Nat) (positive : 0<n) :
    finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation (n+2)⟩=
      electionRMTNumericRPhaseNumerator (actualPermutationNumericProfile vertices permutation) n / (2*(n+2)) := by
  rw [election_rmt_original_R_ENTIRE_explicit_PHASE_numerator_IS_TWO_degree_original_GRAPH_count vertices permutation n positive]
  rw [Nat.mul_comm]
  exact (Nat.mul_div_cancel _ (by omega)).symm

/-- Pure numeric original R evaluator at EVERY degree, including all low
and impossible degree zeros. It performs no permutation-fixed digraph scan. -/
noncomputable def electionRMTNumericOriginalRCount (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  if 3≤degree then electionRMTNumericRPhaseNumerator profile (degree-2)/(2*degree) else 0

/-- ENTIRE independent original graph/R degree catalogue is counted by
the explicit numeric R phase evaluator at EVERY order and EVERY degree. -/
theorem election_rmt_original_R_ENTIRE_ALL_original_GRAPH_degrees_IS_numeric_R_evaluator {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (degree : Nat) :
    finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree⟩=
      electionRMTNumericOriginalRCount (actualPermutationNumericProfile vertices permutation) degree := by
  by_cases enough : 3≤degree
  · rw [electionRMTNumericOriginalRCount,ite_eq_left enough]
    have positive : 0<degree-2 := by omega
    have size : degree-2+2=degree := by omega
    have count := election_rmt_original_R_ENTIRE_original_GRAPH_count_IS_explicit_PHASE_numerator_DIV_TWO_degree vertices permutation (degree-2) positive
    rw [size] at count
    exact count
  · rw [electionRMTNumericOriginalRCount,ite_eq_right enough]
    exact election_rmt_signed_graph_word_ENTIRE_original_fixed_R_outside_actual_degree_range_ZERO vertices permutation degree (Or.inl (by omega))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- All-bound numeric phase numerators depend ONLY on exact original
cycle multiplicities, not on a chosen profile support bound. -/
theorem election_rmt_original_R_ENTIRE_PHASE_numerator_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) (n : Nat) :
    electionRMTNumericRPhaseNumerator first n=electionRMTNumericRPhaseNumerator second n := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro phase _
  have boundary : electionRMTNumericBoundaryProfileFactor first n phase=electionRMTNumericBoundaryProfileFactor second n phase := by
    unfold electionRMTNumericBoundaryProfileFactor
    rw [same]
  have remaining : (electionRMTNumericBoundaryRemovalProfile first n phase).multiplicity=
      (electionRMTNumericBoundaryRemovalProfile second n phase).multiplicity := by
    funext k
    exact congrArg (fun count => count-PermutationOrbitInventory (finListing (n+2)) (electionRMTBoundaryCompensatedIndexLabels n phase) k) (congrFun same k)
  rw [boundary,election_rmt_original_R_ENTIRE_histogram_Gamma_operator_inventory_invariant _ _ remaining n phase]

theorem election_rmt_original_R_ENTIRE_numeric_R_evaluator_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) (degree : Nat) :
    electionRMTNumericOriginalRCount first degree=electionRMTNumericOriginalRCount second degree := by
  unfold electionRMTNumericOriginalRCount
  by_cases enough : 3≤degree
  · rw [ite_eq_left enough,ite_eq_left enough]
    exact congrArg (fun numerator => numerator/(2*degree))
      (election_rmt_original_R_ENTIRE_PHASE_numerator_inventory_invariant first second same (degree-2))
  · rw [ite_eq_right enough,ite_eq_right enough]

/-- The explicit numeric evaluator counts the ENTIRE ORIGINAL graph/R
stock on EVERY numeric profile, even with arbitrary unused support bound. -/
theorem election_rmt_original_R_ENTIRE_EVERY_numeric_profile_original_GRAPH_count_IS_R_evaluator
    (profile : NumericCycleProfile) (degree : Nat) :
    finiteCardinality ⟨electionRMTOriginalFixedMarkedRDegreeListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile) degree⟩=electionRMTNumericOriginalRCount profile degree := by
  have original := election_rmt_original_R_ENTIRE_ALL_original_GRAPH_degrees_IS_numeric_R_evaluator
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) degree
  have inventory : (actualPermutationNumericProfile (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)).multiplicity=profile.multiplicity := numeric_cycle_profile_permutation_inventory profile
  exact original.trans (election_rmt_original_R_ENTIRE_numeric_R_evaluator_inventory_invariant _ _ inventory degree)

/-- Exact normalization for ALL input numeric profiles, derived from the
independent ORIGINAL graph catalogue and its full TWO*degree port stock. -/
theorem election_rmt_original_R_ENTIRE_EVERY_numeric_PHASE_numerator_IS_TWO_degree_R_evaluator
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) :
    electionRMTNumericRPhaseNumerator profile n=(2*(n+2))*electionRMTNumericOriginalRCount profile (n+2) := by
  have inventory : (actualPermutationNumericProfile (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)).multiplicity=profile.multiplicity := numeric_cycle_profile_permutation_inventory profile
  exact (election_rmt_original_R_ENTIRE_PHASE_numerator_inventory_invariant _ _ inventory n).symm.trans
    ((election_rmt_original_R_ENTIRE_explicit_PHASE_numerator_IS_TWO_degree_original_GRAPH_count
      (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) n positive).trans
        (congrArg (fun count => (2*(n+2))*count)
          (election_rmt_original_R_ENTIRE_EVERY_numeric_profile_original_GRAPH_count_IS_R_evaluator profile (n+2))))

theorem election_rmt_original_R_ENTIRE_EVERY_numeric_PHASE_division_remainder_ZERO
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) :
    electionRMTNumericRPhaseNumerator profile n%(2*(n+2))=0 := by
  rw [election_rmt_original_R_ENTIRE_EVERY_numeric_PHASE_numerator_IS_TWO_degree_R_evaluator profile n positive]
  simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]

/-- ALL impossible original degrees vanish: this is a derived graph-domain
bound, not an imposed finite-prefix evaluator or a size-cutoff replacement. -/
theorem election_rmt_original_R_ENTIRE_numeric_R_outside_original_degree_range_ZERO
    (profile : NumericCycleProfile) (degree : Nat) (outside : degree<3 ∨ numericCycleProfileWeight profile<degree) :
    electionRMTNumericOriginalRCount profile degree=0 := by
  refine (election_rmt_original_R_ENTIRE_EVERY_numeric_profile_original_GRAPH_count_IS_R_evaluator profile degree).symm.trans ?_
  apply election_rmt_signed_graph_word_ENTIRE_original_fixed_R_outside_actual_degree_range_ZERO
  rcases outside with low | high
  · exact Or.inl low
  · exact Or.inr (by simpa only [numeric_cycle_profile_vertex_weight] using high)

/-- Each pure normalized R evaluator row is the exact all-rotation AND
all-reflection sum of genuine Gamma/native operator terms over TWO*degree. -/
theorem election_rmt_original_R_ENTIRE_numeric_R_genuine_degree_IS_explicit_signed_PHASE_average
    (profile : NumericCycleProfile) (n : Nat) (positive : 0<n) :
    electionRMTNumericOriginalRCount profile (n+2)=electionRMTNumericRPhaseNumerator profile n/(2*(n+2)) := by
  unfold electionRMTNumericOriginalRCount
  rw [ite_eq_left (by omega)]
  rfl

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual original graph-only R degree is HALF its independent complete
physical ordered-port count; no source code or arithmetic grammar defines it. -/
noncomputable def electionRMTOriginalWholeRActualDegree {V : Type} (vertices : FiniteListing V)
    (data : ElectionRMTOriginalWholeMarkedR V) : Nat :=
  electionRMTOriginalWholeRPhysicalPortCount vertices data/2

/-- Every original graph/R has exactly TWO*actual-degree physical ports,
derived from BOTH original/source inverses, without an extra degree premise. -/
theorem election_rmt_original_R_ENTIRE_original_physical_ports_IS_TWO_actual_degree {V : Type}
    (vertices : FiniteListing V) (data : ElectionRMTOriginalWholeMarkedR V) :
    electionRMTOriginalWholeRPhysicalPortCount vertices data=2*electionRMTOriginalWholeRActualDegree vertices data := by
  let source := electionRMTOriginalWholeMarkedRBaseSource vertices data
  have ports := election_rmt_fixed_count_ENTIRE_original_port_count_source_coordinate vertices source
  have represents := election_rmt_global_source_ENTIRE_EVERY_original_unpointed_R_HAS_source vertices data
  rw [represents] at ports
  unfold electionRMTOriginalWholeRActualDegree
  omega

/-- Entire actual original R degree lies between THREE and the physical
carrier size. This derives the full finite degree support from original graphs. -/
theorem election_rmt_original_R_ENTIRE_original_actual_degree_bounds {V : Type}
    (vertices : FiniteListing V) (data : ElectionRMTOriginalWholeMarkedR V) :
    3≤electionRMTOriginalWholeRActualDegree vertices data ∧ electionRMTOriginalWholeRActualDegree vertices data≤vertices.elements.length := by
  let source := electionRMTOriginalWholeMarkedRBaseSource vertices data
  have ports := election_rmt_fixed_count_ENTIRE_original_port_count_source_coordinate vertices source
  have represents := election_rmt_global_source_ENTIRE_EVERY_original_unpointed_R_HAS_source vertices data
  rw [represents] at ports
  have bounds := election_rmt_signed_graph_word_ENTIRE_EVERY_source_degree_bounds vertices (⟨source,rfl⟩ : ElectionRMTPhysicalCyclicDegreeSource vertices _)
  unfold electionRMTOriginalWholeRActualDegree
  omega

/-- ENTIRE independent original fixed graph/R Euler stock, before
choosing ANY physical port or specifying ANY source representation. -/
abbrev ElectionRMTOriginalGlobalFixedMarkedR {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  {data : ElectionRMTOriginalWholeMarkedR V // electionRMTOriginalWholeMarkedRExternal vertices vertices permutation data=data}

noncomputable def electionRMTOriginalGlobalFixedMarkedRListing {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  subtypeListing (electionRMTOriginalWholeMarkedRListing vertices) (fun data => electionRMTOriginalWholeMarkedRExternal vertices vertices permutation data=data)

noncomputable def electionRMTOriginalGlobalFixedRActualDegreeTag {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : ElectionRMTOriginalGlobalFixedMarkedR vertices permutation) : Fin (vertices.elements.length+1) :=
  ⟨electionRMTOriginalWholeRActualDegree vertices data.val,Nat.lt_succ_of_le (election_rmt_original_R_ENTIRE_original_actual_degree_bounds vertices data.val).2⟩

/-- BOTH full original graph/R stock / exact actual-degree fibre maps.
EVERY original graph and actual R node is retained exactly once, with degree
support derived from the graph rather than imposed as a finite prefix. -/
noncomputable def electionRMTOriginalGlobalFixedRDegreeSigmaLabels {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso (ElectionRMTOriginalGlobalFixedMarkedR vertices permutation)
      (Sigma (fun degree : Fin (vertices.elements.length+1) => ElectionRMTOriginalFixedMarkedRDegree vertices permutation degree.val)) where
  forward data := ⟨electionRMTOriginalGlobalFixedRActualDegreeTag vertices permutation data,
    ⟨data.val,⟨election_rmt_original_R_ENTIRE_original_physical_ports_IS_TWO_actual_degree vertices data.val,data.property⟩⟩⟩
  backward data := ⟨data.snd.val,data.snd.property.2⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse data := by
    rcases data with ⟨degree,⟨data,ports,fixed⟩⟩
    have same : electionRMTOriginalGlobalFixedRActualDegreeTag vertices permutation ⟨data,fixed⟩=degree := by
      apply Fin.ext
      change electionRMTOriginalWholeRPhysicalPortCount vertices data/2=degree.val
      omega
    apply Sigma.ext same
    cases same
    rfl

/-- Genuine all-order original graph/R Euler number obtained by the full
sum of exact normalized numeric degree rows. Every degree support bound is
derived from the original graph domain; no fixed-graph scan occurs here. -/
noncomputable def electionRMTNumericGlobalOriginalRCount (profile : NumericCycleProfile) : Nat :=
  ((finListing (numericCycleProfileWeight profile+1)).elements.map (fun degree => electionRMTNumericOriginalRCount profile degree.val)).sum

/-- ENTIRE original fixed graph/R Euler stock is counted by the explicit
ALL-degree numeric phase/Gamma-native operator, through BOTH complete degree
maps and exact original physical TWO*degree normalization. -/
theorem election_rmt_original_R_ENTIRE_original_GLOBAL_GRAPH_R_count_IS_explicit_numeric_R_evaluator {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩=
      electionRMTNumericGlobalOriginalRCount (actualPermutationNumericProfile vertices permutation) := by
  let degrees := finListing (vertices.elements.length+1)
  let stocks := fun degree : Fin (vertices.elements.length+1) => electionRMTOriginalFixedMarkedRDegreeListing vertices permutation degree.val
  let population := sigmaListing degrees stocks
  let labels := electionRMTOriginalGlobalFixedRDegreeSigmaLabels vertices permutation
  have source := cardinality_bijection ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩ ⟨population⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have rows := congrArg List.sum (List.map_congr_left (fun degree _ =>
    election_rmt_original_R_ENTIRE_ALL_original_GRAPH_degrees_IS_numeric_R_evaluator vertices permutation degree.val) (l := degrees.elements))
  have size := congrArg (fun count : Nat => ((finListing (count+1)).elements.map
    (fun degree => electionRMTNumericOriginalRCount (actualPermutationNumericProfile vertices permutation) degree.val)).sum)
      (actual_permutation_numeric_profile_weight vertices permutation)
  exact source.trans ((cardinality_sigma degrees (fun degree => ⟨stocks degree⟩) ⟨population⟩).trans (rows.trans size.symm))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Equal exact original cycle inventories have equal actual total
physical sizes, even when their numeric support bounds differ. -/
theorem election_rmt_original_R_ENTIRE_profile_inventory_same_actual_weight
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    numericCycleProfileWeight first=numericCycleProfileWeight second := by
  let sources := numericCycleProfileVertexListing first
  let targets := numericCycleProfileVertexListing second
  let source := numericCycleProfilePermutation first
  let target := numericCycleProfilePermutation second
  have inventory : PermutationOrbitInventory sources source=PermutationOrbitInventory targets target :=
    (numeric_cycle_profile_permutation_inventory first).trans (same.trans (numeric_cycle_profile_permutation_inventory second).symm)
  let labels := actualCycleInventoryConjugacy sources targets source target inventory
  have size := bijection_listing_length sources targets labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (numeric_cycle_profile_vertex_weight first).symm.trans (size.trans (numeric_cycle_profile_vertex_weight second))

/-- The ENTIRE original graph/R Euler evaluator depends only on actual
cycle multiplicities, with the full degree support derived rather than fixed. -/
theorem election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTNumericGlobalOriginalRCount first=electionRMTNumericGlobalOriginalRCount second := by
  have rows := congrArg List.sum (List.map_congr_left (fun degree _ =>
    election_rmt_original_R_ENTIRE_numeric_R_evaluator_inventory_invariant first second same degree.val)
      (l := (finListing (numericCycleProfileWeight first+1)).elements))
  have support := congrArg (fun size : Nat => ((finListing (size+1)).elements.map
    (fun degree => electionRMTNumericOriginalRCount second degree.val)).sum)
      (election_rmt_original_R_ENTIRE_profile_inventory_same_actual_weight first second same)
  exact rows.trans support

/-- EVERY numeric original profile supplies the exact full graph/R Euler
count, with NO original graph scan or restricted profile presentation in the
numeric evaluator and BOTH independent whole-graph degree maps preserved. -/
theorem election_rmt_original_R_ENTIRE_EVERY_numeric_profile_GLOBAL_original_GRAPH_R_count_IS_numeric_evaluator
    (profile : NumericCycleProfile) :
    finiteCardinality ⟨electionRMTOriginalGlobalFixedMarkedRListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)⟩=electionRMTNumericGlobalOriginalRCount profile := by
  have actual := election_rmt_original_R_ENTIRE_original_GLOBAL_GRAPH_R_count_IS_explicit_numeric_R_evaluator
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
  have inventory : (actualPermutationNumericProfile (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)).multiplicity=profile.multiplicity := numeric_cycle_profile_permutation_inventory profile
  exact actual.trans (election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant _ _ inventory)

/-- Derived true global R degree support, including the empty orders.
Its scalar count is the COMPLETE normalized signed-phase/Gamma-native sum. -/
theorem election_rmt_original_R_ENTIRE_numeric_GLOBAL_R_count_IS_complete_degree_SUM (profile : NumericCycleProfile) :
    electionRMTNumericGlobalOriginalRCount profile=
      ((finListing (numericCycleProfileWeight profile+1)).elements.map (fun degree =>
        if 3≤degree.val then electionRMTNumericRPhaseNumerator profile (degree.val-2)/(2*degree.val) else 0)).sum := rfl

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Physical R marks commute with the conjugated WHOLE automorphism.
The equality uses ALL actual vertices of the original unordered R node. -/
theorem election_rmt_global_EULER_ENTIRE_R_conjugated_action_commutes {V W : Type}
    {G : V→V→Prop} {H : W→W→Prop} (labels : GraphIso G H) (action : GraphIso G G)
    (R : Quotient (electionRMTActualUnorderedRingSetoid (electionRMTIntrinsicPortGraph G))) :
    (electionRMTPhysicalRNodeLabels (labels.symm.trans (action.trans labels))).forward
      ((electionRMTPhysicalRNodeLabels labels).forward R)=
    (electionRMTPhysicalRNodeLabels labels).forward ((electionRMTPhysicalRNodeLabels action).forward R) := by
  apply election_rmt_marked_R_pivot_ENTIRE_actual_membership_determines_node
  intro w
  rw [election_rmt_marked_R_pivot_ENTIRE_actual_membership_physical_iso,
    election_rmt_marked_R_pivot_ENTIRE_actual_membership_physical_iso,
    election_rmt_marked_R_pivot_ENTIRE_actual_membership_physical_iso,
    election_rmt_marked_R_pivot_ENTIRE_actual_membership_physical_iso]
  change ElectionRMTActualRingHasVertex _ R
      (labels.backward (labels.forward (action.backward (labels.backward w)))) ↔ _
  rw [labels.left_inverse]

/-- The unordered physical M action has the same WHOLE conjugacy,
including the possible exchange of its two genuine poles. -/
theorem election_rmt_global_EULER_ENTIRE_M_conjugated_action_commutes {V W : Type}
    {G : V→V→Prop} {H : W→W→Prop} (labels : GraphIso G H) (action : GraphIso G G)
    (M : Quotient (electionRMTActualUnorderedMultiedgeSetoid G)) :
    (electionRMTPhysicalMNodeLabels (labels.symm.trans (action.trans labels))).forward
      ((electionRMTPhysicalMNodeLabels labels).forward M)=
    (electionRMTPhysicalMNodeLabels labels).forward ((electionRMTPhysicalMNodeLabels action).forward M) := by
  induction M using Quotient.inductionOn with
  | h pair =>
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply Prod.ext
    · change labels.forward (action.forward (labels.backward (labels.forward pair.val.fst)))=
        labels.forward (action.forward pair.val.fst)
      rw [labels.left_inverse]
    · change labels.forward (action.forward (labels.backward (labels.forward pair.val.snd)))=
        labels.forward (action.forward pair.val.snd)
      rw [labels.left_inverse]

theorem election_rmt_global_EULER_ENTIRE_R_fixed_conjugacy_IFF {V W : Type}
    {G : V→V→Prop} {H : W→W→Prop} (labels : GraphIso G H) (action : GraphIso G G)
    (R : Quotient (electionRMTActualUnorderedRingSetoid (electionRMTIntrinsicPortGraph G))) :
    (electionRMTPhysicalRNodeLabels action).forward R=R ↔
      (electionRMTPhysicalRNodeLabels (labels.symm.trans (action.trans labels))).forward
        ((electionRMTPhysicalRNodeLabels labels).forward R)=(electionRMTPhysicalRNodeLabels labels).forward R := by
  rw [election_rmt_global_EULER_ENTIRE_R_conjugated_action_commutes]
  constructor
  · exact congrArg (electionRMTPhysicalRNodeLabels labels).forward
  · exact label_iso_injective (electionRMTPhysicalRNodeLabels labels)

theorem election_rmt_global_EULER_ENTIRE_M_fixed_conjugacy_IFF {V W : Type}
    {G : V→V→Prop} {H : W→W→Prop} (labels : GraphIso G H) (action : GraphIso G G)
    (M : Quotient (electionRMTActualUnorderedMultiedgeSetoid G)) :
    (electionRMTPhysicalMNodeLabels action).forward M=M ↔
      (electionRMTPhysicalMNodeLabels (labels.symm.trans (action.trans labels))).forward
        ((electionRMTPhysicalMNodeLabels labels).forward M)=(electionRMTPhysicalMNodeLabels labels).forward M := by
  rw [election_rmt_global_EULER_ENTIRE_M_conjugated_action_commutes]
  constructor
  · exact congrArg (electionRMTPhysicalMNodeLabels labels).forward
  · exact label_iso_injective (electionRMTPhysicalMNodeLabels labels)

/-- BOTH actual WHOLE fixed R stocks under physical conjugacy. -/
def electionRMTActualFixedRConjugacyLabels {V W : Type} {G : V→V→Prop} {H : W→W→Prop}
    (labels : GraphIso G H) (action : GraphIso G G) :
    LabelIso (ElectionRMTActualFixedR action) (ElectionRMTActualFixedR (labels.symm.trans (action.trans labels))) :=
  restrictedLabelIso (electionRMTPhysicalRNodeLabels labels) _ _
    (election_rmt_global_EULER_ENTIRE_R_fixed_conjugacy_IFF labels action)

/-- BOTH actual WHOLE fixed unordered M stocks, with pole exchange. -/
def electionRMTActualFixedMConjugacyLabels {V W : Type} {G : V→V→Prop} {H : W→W→Prop}
    (labels : GraphIso G H) (action : GraphIso G G) :
    LabelIso (ElectionRMTActualFixedM action) (ElectionRMTActualFixedM (labels.symm.trans (action.trans labels))) :=
  restrictedLabelIso (electionRMTPhysicalMNodeLabels labels) _ _
    (election_rmt_global_EULER_ENTIRE_M_fixed_conjugacy_IFF labels action)

/-- BOTH genuine fixed R-M incidence stocks, retaining the original
incidence predicate and both independently fixed unordered marks. -/
def electionRMTActualFixedRMConjugacyLabels {V W : Type} {G : V→V→Prop} {H : W→W→Prop}
    (labels : GraphIso G H) (action : GraphIso G G) :
    LabelIso (ElectionRMTActualFixedRM action) (ElectionRMTActualFixedRM (labels.symm.trans (action.trans labels))) := by
  let R := electionRMTPhysicalRNodeLabels labels
  let M := electionRMTPhysicalMNodeLabels labels
  let pair : LabelIso
      ((Quotient (electionRMTActualUnorderedRingSetoid (electionRMTIntrinsicPortGraph G)))×
        (Quotient (electionRMTActualUnorderedMultiedgeSetoid G)))
      ((Quotient (electionRMTActualUnorderedRingSetoid (electionRMTIntrinsicPortGraph H)))×
        (Quotient (electionRMTActualUnorderedMultiedgeSetoid H))) := {
    forward p := (R.forward p.fst,M.forward p.snd)
    backward p := (R.backward p.fst,M.backward p.snd)
    left_inverse p := Prod.ext (R.left_inverse p.fst) (M.left_inverse p.snd)
    right_inverse p := Prod.ext (R.right_inverse p.fst) (M.right_inverse p.snd)}
  exact restrictedLabelIso pair _ _ (fun p =>
    and_congr (election_rmt_physical_ENTIRE_actual_RM_incidence_IFF labels p.fst p.snd)
      (and_congr (election_rmt_global_EULER_ENTIRE_R_fixed_conjugacy_IFF labels action p.fst)
        (election_rmt_global_EULER_ENTIRE_M_fixed_conjugacy_IFF labels action p.snd)))

/-- Actual graph-only fixed R listing on an arbitrary physical carrier. -/
noncomputable def electionRMTActualGraphOnlyFixedRListing {V : Type} (vertices : FiniteListing V)
    {G : V→V→Prop} (action : GraphIso G G) : FiniteListing (ElectionRMTActualFixedR action) :=
  subtypeListing (electionRMTActualGraphOnlyRingListing vertices (electionRMTIntrinsicPortGraph G)) _

/-- WHOLE original per-graph Euler identity on ANY finite carrier and
ANY physical automorphism. The auxiliary real reference exists by the
original domain and is transported away; no reference is a counted mark. -/
theorem election_rmt_global_EULER_ENTIRE_ANY_original_graph_FIXED_count {V : Type}
    (vertices : FiniteListing V) (graph : {G : V→V→Prop // ElectionOriginalProperBlockCondition G})
    (action : GraphIso graph.val graph.val) :
    1+(electionRMTActualGraphOnlyFixedRMListing vertices action).elements.length=
      (if vertices.elements.length=2 then 1 else 0)+
        ((electionRMTActualGraphOnlyFixedRListing vertices action).elements.length+
          (electionRMTActualAllFixedMListing vertices action).elements.length) := by
  obtain ⟨first,second,reference⟩ := election_physical_child_ENTIRE_every_original_has_actual_reference graph.val graph.property
  let q : ElectionRMTOrderedSupportEdge graph.val := ⟨(first,second),reference⟩
  let ordinary := ordinaryTwoMarkListing vertices first second
  let rooted := electionRMTOriginalAtRealReference vertices graph.val graph.property q
  let move : GraphIso graph.val rooted.val := transportedRelationIso
    (electionPhysicalReferenceLabels first second reference.1) graph.val
  let final := move.symm.trans (action.trans move)
  have euler := election_rmt_dissym_ENTIRE_original_RMT_fixed_count ordinary rooted final
  let R := electionRMTActualFixedRConjugacyLabels move action
  let M := electionRMTActualFixedMConjugacyLabels move action
  let RM := electionRMTActualFixedRMConjugacyLabels move action
  have rcount := bijection_listing_length (electionRMTActualGraphOnlyFixedRListing vertices action)
    (electionRMTOriginalFixedRListing ordinary rooted final) R.forward R.backward R.left_inverse R.right_inverse
  have mcount := bijection_listing_length (electionRMTActualAllFixedMListing vertices action)
    (electionRMTOriginalFixedMListing ordinary rooted final) M.forward M.backward M.left_inverse M.right_inverse
  have rmcount := bijection_listing_length (electionRMTActualGraphOnlyFixedRMListing vertices action)
    (electionRMTOriginalFixedRMListing ordinary rooted final) RM.forward RM.backward RM.left_inverse RM.right_inverse
  have population := bijection_listing_length vertices (sumListing (finListing 2) ordinary)
    move.forward move.backward move.left_inverse move.right_inverse
  have size : vertices.elements.length=2+ordinary.elements.length := by
    exact population.trans (by simp only [sumListing,List.length_append,List.length_map];rfl)
  by_cases nonempty : Nonempty (OrdinaryTwoMark first second)
  · have positive : 0<ordinary.elements.length := by
      obtain ⟨v⟩ := nonempty
      exact List.length_pos_of_mem (ordinary.complete v)
    have large : vertices.elements.length≠2 := by omega
    rw [ite_eq_left nonempty] at euler
    rw [ite_eq_right large]
    omega
  · have empty : ordinary.elements.length=0 := by
      cases same : ordinary.elements with
      | nil => rfl
      | cons v tail => exact False.elim (nonempty ⟨v⟩)
    have two : vertices.elements.length=2 := by omega
    rw [ite_eq_right nonempty] at euler
    rw [ite_eq_left two]
    omega

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ENTIRE original global R-M incidence stock before any degree,
orientation, source, reference edge or representation is selected. -/
abbrev ElectionRMTOriginalGlobalFixedRM {V : Type} (permutation : LabelIso V V) :=
  Sigma (fun graph : ElectionRMTOriginalPhysicalFixedGraph permutation =>
    ElectionRMTActualFixedRM (electionRMTOriginalPhysicalFixedGraphIso permutation graph))

noncomputable def electionRMTOriginalGlobalFixedRMListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionRMTOriginalGlobalFixedRM permutation) :=
  sigmaListing (electionRMTOriginalPhysicalFixedGraphListing vertices permutation)
    (fun graph => electionRMTActualGraphOnlyFixedRMListing vertices (electionRMTOriginalPhysicalFixedGraphIso permutation graph))

noncomputable def electionRMTOriginalGlobalFixedRMActualDegreeTag {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : ElectionRMTOriginalGlobalFixedRM permutation) : Fin (vertices.elements.length+1) :=
  ⟨electionRMTOriginalWholeRActualDegree vertices ⟨data.fst.val,data.snd.val.fst⟩,
    Nat.lt_succ_of_le (election_rmt_original_R_ENTIRE_original_actual_degree_bounds vertices ⟨data.fst.val,data.snd.val.fst⟩).2⟩

/-- BOTH global incidence/actual-degree fibre maps. The degree bound is
derived from each actual original R, with no counting cutoff assumption. -/
noncomputable def electionRMTOriginalGlobalFixedRMDegreeSigmaLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : LabelIso (ElectionRMTOriginalGlobalFixedRM permutation)
      (Sigma (fun degree : Fin (vertices.elements.length+1) => ElectionRMTOriginalGlobalFixedRMDegree vertices permutation degree.val)) where
  forward data := ⟨electionRMTOriginalGlobalFixedRMActualDegreeTag vertices permutation data,
    ⟨data.fst,⟨data.snd,election_rmt_original_R_ENTIRE_original_physical_ports_IS_TWO_actual_degree vertices
      ⟨data.fst.val,data.snd.val.fst⟩⟩⟩⟩
  backward data := ⟨data.snd.fst,data.snd.snd.val⟩
  left_inverse _ := rfl
  right_inverse data := by
    rcases data with ⟨degree,graph,⟨pair,ports⟩⟩
    have same : electionRMTOriginalGlobalFixedRMActualDegreeTag vertices permutation ⟨graph,pair⟩=degree := by
      apply Fin.ext
      change electionRMTOriginalWholeRPhysicalPortCount vertices ⟨graph.val,pair.val.fst⟩/2=degree.val
      omega
    apply Sigma.ext same
    cases same
    rfl

/-- Explicit full numeric incidence term, over the derived complete
degree range and genuine TWO-orientation normalized native convolution. -/
noncomputable def electionRMTNumericGlobalOriginalRMCount (profile : NumericCycleProfile) : Nat :=
  ((finListing (numericCycleProfileWeight profile+1)).elements.map (fun degree =>
    electionRMTGlobalRMExplicitPoleCycleProfileCount profile degree.val)).sum

theorem election_rmt_global_EULER_ENTIRE_original_GLOBAL_RM_IS_explicit_numeric_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩=
      electionRMTNumericGlobalOriginalRMCount (actualPermutationNumericProfile vertices permutation) := by
  let degrees := finListing (vertices.elements.length+1)
  let stocks := fun degree : Fin (vertices.elements.length+1) => electionRMTOriginalGlobalFixedRMDegreeListing vertices permutation degree.val
  let population := sigmaListing degrees stocks
  let labels := electionRMTOriginalGlobalFixedRMDegreeSigmaLabels vertices permutation
  have source := cardinality_bijection ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩ ⟨population⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have rows := congrArg List.sum (List.map_congr_left (fun degree _ =>
    election_rmt_native_profile_ENTIRE_original_GLOBAL_EULER_RM_IS_explicit_numeric_profile vertices permutation degree.val) (l := degrees.elements))
  have size := congrArg (fun count : Nat => ((finListing (count+1)).elements.map (fun degree =>
    electionRMTGlobalRMExplicitPoleCycleProfileCount (actualPermutationNumericProfile vertices permutation) degree.val)).sum)
      (actual_permutation_numeric_profile_weight vertices permutation)
  exact source.trans ((cardinality_sigma degrees (fun degree => ⟨stocks degree⟩) ⟨population⟩).trans (rows.trans size.symm))

/-- BOTH original unpointed fixed graph/R and independently fixed
graph-plus-actual-R maps. Equality includes the WHOLE physical graph. -/
noncomputable def electionRMTOriginalGlobalFixedRByGraphLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : LabelIso (ElectionRMTOriginalGlobalFixedMarkedR vertices permutation)
      (Sigma (fun graph : ElectionRMTOriginalPhysicalFixedGraph permutation =>
        ElectionRMTActualFixedR (electionRMTOriginalPhysicalFixedGraphIso permutation graph))) where
  forward data :=
    ⟨⟨data.val.fst,congrArg (fun point : ElectionRMTOriginalWholeMarkedR V => point.fst.val) data.property⟩,
      ⟨data.val.snd,election_rmt_fixed_RM_ENTIRE_original_fixed_R_actual_R_fixed vertices permutation
        (electionRMTOriginalWholeRActualDegree vertices data.val)
        ⟨data.val,election_rmt_original_R_ENTIRE_original_physical_ports_IS_TWO_actual_degree vertices data.val,data.property⟩⟩⟩
  backward data := ⟨⟨data.fst.val,data.snd.val⟩,
    election_rmt_fixed_RM_ENTIRE_ANY_fixed_original_graph_and_R_HAS_fixed_unpointed_action vertices permutation data.fst data.snd.val data.snd.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := rfl

/-- On an actual TWO-vertex original proper block, strong connectivity
forces BOTH directed arcs. This proves the literal bare term uniquely. -/
theorem election_rmt_global_EULER_ENTIRE_original_two_vertices_IS_bidirected {V : Type}
    (vertices : FiniteListing V) (small : vertices.elements.length≤2)
    (graph : {G : V→V→Prop // ElectionOriginalProperBlockCondition G}) :
    graph.val=(fun a b => a≠b) := by
  funext a b
  apply propext
  constructor
  · intro edge same
    subst b
    exact graph.property.1.1 a edge
  · intro different
    obtain ⟨x,y,outside,inside,edge,_⟩ := first_entry (S:=fun v => v≠a)
      (graph.property.1.2.1 a b) (fun hit => hit rfl) (Ne.symm different)
    have xa : x=a := Classical.byContradiction (fun hit => outside hit)
    have yb : y=b := by
      rcases small_listing_two_vertices vertices small a y b with same | same | same
      · exact False.elim (inside same)
      · exact False.elim (different same.symm)
      · exact same
    simpa only [xa,yb] using edge

/-- The bare bidirected block exists and is fixed by EVERY permutation
of its actual TWO vertices; no endpoint order is counted. -/
theorem election_rmt_global_EULER_ENTIRE_original_two_vertices_FIXED_graph_count_ONE {V : Type}
    (vertices : FiniteListing V) (two : vertices.elements.length=2) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTOriginalPhysicalFixedGraphListing vertices permutation⟩=1 := by
  have distinct : ∃ a b : V,a≠b := by
    cases same : vertices.elements with
    | nil => simp only [same,List.length_nil] at two;omega
    | cons a tail =>
      cases tail with
      | nil => simp only [same,List.length_cons,List.length_nil] at two;omega
      | cons b rest =>
        refine ⟨a,b,?_⟩
        intro hit
        have unique := vertices.nodup
        rw [same] at unique
        exact (List.nodup_cons.mp unique).1 (List.mem_cons.mpr (Or.inl hit))
  let G : V→V→Prop := fun a b => a≠b
  have strong : Strong G := by
    intro a b
    by_cases same : a=b
    · subst b;exact .refl
    · exact .tail .refl same
  have robust : RobustSupport G (fun _ => True) := by
    refine ⟨⟨Classical.choose distinct,True.intro⟩,?_,?_⟩
    · intro a b
      by_cases same : a.val=b.val
      · have equal : a=b := Subtype.ext same
        subst b;exact .refl
      · exact .tail .refl ⟨same,Or.inl same⟩
    · intro x _ a b
      by_cases same : a.val=b.val
      · have equal : a=b := Subtype.ext same
        subst b;exact .refl
      · exact .tail .refl ⟨same,Or.inl same⟩
  have collapse : ∀ root,T1T2Collapse G root := by
    intro root
    exact (finite_collapse_iff_hu vertices.elements vertices.complete (strong root)).mpr
      (two_vertex_hu G root (small_listing_two_vertices vertices (by omega) root))
  have original : ElectionOriginalProperBlockCondition G :=
    ⟨⟨fun _ hit => hit rfl,strong,robust,collapse⟩,distinct⟩
  have fixed : transportedRelation permutation G=G := by
    funext a b
    apply propext
    change permutation.backward a≠permutation.backward b ↔ a≠b
    constructor
    · intro hit same
      exact hit (congrArg permutation.backward same)
    · intro hit same
      exact hit (label_iso_backward_injective permutation same)
  let point : ElectionRMTOriginalPhysicalFixedGraph permutation := ⟨⟨G,original⟩,fixed⟩
  apply finite_listing_unique_cardinality (electionRMTOriginalPhysicalFixedGraphListing vertices permutation) point
  intro other
  apply Subtype.ext
  apply Subtype.ext
  exact election_rmt_global_EULER_ENTIRE_original_two_vertices_IS_bidirected vertices (by omega) other.val

/-- ENTIRE original graph Euler stock equation. Summing the already
proved per-graph identity counts every whole fixed graph ONCE, with no
reference edge, terminal pair or source representation multiplicity. -/
theorem election_rmt_global_EULER_ENTIRE_ALL_original_fixed_GRAPH_stock_equation {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTOriginalPhysicalFixedGraphListing vertices permutation⟩+
      finiteCardinality ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩=
    (if vertices.elements.length=2 then 1 else 0)+
      (finiteCardinality ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩+
        finiteCardinality ⟨electionRMTOriginalGlobalFixedUnorderedMListing vertices permutation⟩) := by
  let graphs := electionRMTOriginalPhysicalFixedGraphListing vertices permutation
  let r := fun graph : ElectionRMTOriginalPhysicalFixedGraph permutation =>
    electionRMTActualGraphOnlyFixedRListing vertices (electionRMTOriginalPhysicalFixedGraphIso permutation graph)
  let m := fun graph : ElectionRMTOriginalPhysicalFixedGraph permutation =>
    electionRMTActualAllFixedMListing vertices (electionRMTOriginalPhysicalFixedGraphIso permutation graph)
  let rm := fun graph : ElectionRMTOriginalPhysicalFixedGraph permutation =>
    electionRMTActualGraphOnlyFixedRMListing vertices (electionRMTOriginalPhysicalFixedGraphIso permutation graph)
  have perGraph := congrArg List.sum (List.map_congr_left (fun graph _ =>
    election_rmt_global_EULER_ENTIRE_ANY_original_graph_FIXED_count vertices graph.val
      (electionRMTOriginalPhysicalFixedGraphIso permutation graph)) (l := graphs.elements))
  change (graphs.elements.map (fun graph => 1+(rm graph).elements.length)).sum=
    (graphs.elements.map (fun graph => (if vertices.elements.length=2 then 1 else 0)+
      ((r graph).elements.length+(m graph).elements.length))).sum at perGraph
  have rsum : finiteCardinality ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩=
      (graphs.elements.map (fun graph => (r graph).elements.length)).sum := by
    let labels := electionRMTOriginalGlobalFixedRByGraphLabels vertices permutation
    have moved := cardinality_bijection ⟨electionRMTOriginalGlobalFixedMarkedRListing vertices permutation⟩ ⟨sigmaListing graphs r⟩
      labels.forward labels.backward labels.left_inverse labels.right_inverse
    exact moved.trans ((cardinality_sigma graphs (fun graph => ⟨r graph⟩) ⟨sigmaListing graphs r⟩).trans
      (congrArg List.sum (List.map_congr_left (fun graph _ => cardinality_from_listing ⟨r graph⟩ (r graph)))))
  have msum := (cardinality_sigma graphs (fun graph => ⟨m graph⟩) ⟨electionRMTOriginalGlobalFixedUnorderedMListing vertices permutation⟩).trans
    (congrArg List.sum (List.map_congr_left (fun graph _ => cardinality_from_listing ⟨m graph⟩ (m graph)) (l := graphs.elements)))
  have rmsum := (cardinality_sigma graphs (fun graph => ⟨rm graph⟩) ⟨electionRMTOriginalGlobalFixedRMListing vertices permutation⟩).trans
    (congrArg List.sum (List.map_congr_left (fun graph _ => cardinality_from_listing ⟨rm graph⟩ (rm graph)) (l := graphs.elements)))
  simp only [sum_map_add_weights,sum_map_constant,Nat.mul_one] at perGraph
  have gc := cardinality_from_listing ⟨graphs⟩ graphs
  by_cases two : vertices.elements.length=2
  · have bare := election_rmt_global_EULER_ENTIRE_original_two_vertices_FIXED_graph_count_ONE vertices two permutation
    rw [ite_eq_left two] at perGraph ⊢
    change finiteCardinality ⟨graphs⟩=1 at bare
    omega
  · rw [ite_eq_right two] at perGraph ⊢
    omega

/-- The COMPLETE original unpointed fixed block count is the numeric
RMT Euler L+R+M-RM formula. All terms are obtained from the actual graph
stocks and genuine native/phase kernels; no fixed-graph scan evaluates it. -/
noncomputable def electionRMTNumericOriginalBlockCount (profile : NumericCycleProfile) : Nat :=
  (if numericCycleProfileWeight profile=2 then 1 else 0)+
    (electionRMTNumericGlobalOriginalRCount profile+electionRMTGlobalMExplicitPoleProfileCount profile)-
      electionRMTNumericGlobalOriginalRMCount profile

theorem election_rmt_global_EULER_ENTIRE_ALL_original_fixed_BLOCK_count_IS_numeric_RMT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionRMTOriginalPhysicalFixedGraphListing vertices permutation⟩=
      electionRMTNumericOriginalBlockCount (actualPermutationNumericProfile vertices permutation) := by
  have stocks := election_rmt_global_EULER_ENTIRE_ALL_original_fixed_GRAPH_stock_equation vertices permutation
  rw [election_rmt_global_EULER_ENTIRE_original_GLOBAL_RM_IS_explicit_numeric_count vertices permutation,
    election_rmt_original_R_ENTIRE_original_GLOBAL_GRAPH_R_count_IS_explicit_numeric_R_evaluator vertices permutation,
    election_rmt_pole_frames_ENTIRE_original_GLOBAL_EULER_M_IS_explicit_numeric_profile vertices permutation] at stocks
  unfold electionRMTNumericOriginalBlockCount
  rw [actual_permutation_numeric_profile_weight]
  omega

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The true global unordered M formula depends only on ALL-length
inventory, even for profiles with different unused support bounds. -/
theorem election_rmt_global_EULER_ENTIRE_numeric_M_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTGlobalMExplicitPoleProfileCount first=electionRMTGlobalMExplicitPoleProfileCount second := by
  have removal : ∀ exchange,(electionRMTPoleRemovalProfile first exchange).multiplicity=
      (electionRMTPoleRemovalProfile second exchange).multiplicity := by
    intro exchange
    funext k
    exact congrArg (fun count => count-(if exchange then (if k=2 then 1 else 0) else (if k=1 then 2 else 0))) (congrFun same k)
  have factor : ∀ exchange,electionRMTPoleFrameMultiplicity first exchange*
      electionRMTMarkedMNumericFixedCount (electionRMTPoleRemovalProfile first exchange) exchange=
      electionRMTPoleFrameMultiplicity second exchange*
        electionRMTMarkedMNumericFixedCount (electionRMTPoleRemovalProfile second exchange) exchange := by
    intro exchange
    have poles : electionRMTPoleFrameMultiplicity first exchange=electionRMTPoleFrameMultiplicity second exchange := by
      unfold electionRMTPoleFrameMultiplicity
      rw [same]
    rw [poles,election_rmt_pole_frames_ENTIRE_marked_M_count_inventory_invariant _ _ (removal exchange) exchange]
  unfold electionRMTGlobalMExplicitPoleProfileCount
  rw [factor false,factor true]

/-- The complete original incidence degree term is likewise independent
of numeric profile presentation; BOTH actual stock populations survive. -/
theorem election_rmt_global_EULER_ENTIRE_numeric_RM_degree_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) (degree : Nat) :
    electionRMTGlobalRMExplicitPoleCycleProfileCount first degree=electionRMTGlobalRMExplicitPoleCycleProfileCount second degree := by
  have removal : ∀ exchange,(electionRMTPoleRemovalProfile first exchange).multiplicity=
      (electionRMTPoleRemovalProfile second exchange).multiplicity := by
    intro exchange
    funext k
    exact congrArg (fun count => count-(if exchange then (if k=2 then 1 else 0) else (if k=1 then 2 else 0))) (congrFun same k)
  have factor : ∀ exchange,electionRMTPoleFrameMultiplicity first exchange*
      electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile first exchange) exchange degree=
      electionRMTPoleFrameMultiplicity second exchange*
        electionRMTNativeCycleProfileConvolutionCount (electionRMTPoleRemovalProfile second exchange) exchange degree := by
    intro exchange
    have poles : electionRMTPoleFrameMultiplicity first exchange=electionRMTPoleFrameMultiplicity second exchange := by
      unfold electionRMTPoleFrameMultiplicity
      rw [same]
    rw [poles,election_rmt_native_profile_ENTIRE_RM_convolution_inventory_invariant _ _ (removal exchange) exchange degree]
  unfold electionRMTGlobalRMExplicitPoleCycleProfileCount
  rw [factor false,factor true]

theorem election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTNumericGlobalOriginalRMCount first=electionRMTNumericGlobalOriginalRMCount second := by
  have rows := congrArg List.sum (List.map_congr_left (fun degree _ =>
    election_rmt_global_EULER_ENTIRE_numeric_RM_degree_inventory_invariant first second same degree.val)
      (l := (finListing (numericCycleProfileWeight first+1)).elements))
  have support := congrArg (fun count : Nat => ((finListing (count+1)).elements.map
    (fun degree => electionRMTGlobalRMExplicitPoleCycleProfileCount second degree.val)).sum)
      (election_rmt_original_R_ENTIRE_profile_inventory_same_actual_weight first second same)
  exact rows.trans support

/-- The ENTIRE numeric RMT Euler block evaluator depends only on the
exact cycle inventory; no ambient maximum cycle bound is a hypothesis. -/
theorem election_rmt_global_EULER_ENTIRE_numeric_original_BLOCK_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionRMTNumericOriginalBlockCount first=electionRMTNumericOriginalBlockCount second := by
  unfold electionRMTNumericOriginalBlockCount
  rw [election_rmt_original_R_ENTIRE_profile_inventory_same_actual_weight first second same,
    election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant first second same,
    election_rmt_global_EULER_ENTIRE_numeric_M_inventory_invariant first second same,
    election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant first second same]

/-- EVERY numeric profile evaluates the full ORIGINAL fixed block
catalogue, including the bare orders and EVERY possible physical action. -/
theorem election_rmt_global_EULER_ENTIRE_EVERY_numeric_profile_original_BLOCK_count
    (profile : NumericCycleProfile) :
    finiteCardinality ⟨electionRMTOriginalPhysicalFixedGraphListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)⟩=electionRMTNumericOriginalBlockCount profile := by
  have count := election_rmt_global_EULER_ENTIRE_ALL_original_fixed_BLOCK_count_IS_numeric_RMT
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
  exact count.trans (election_rmt_global_EULER_ENTIRE_numeric_original_BLOCK_inventory_invariant _ _
    (numeric_cycle_profile_permutation_inventory profile))

/-- The numerical Euler subtraction is EXACT, not a truncated natural
subtraction standing in for an unproved stock identity. Every phase,
incidence and pole term retains its protected complete native gate. -/
theorem election_rmt_global_EULER_ENTIRE_EVERY_profile_exact_UNTRUNCATED_numeric_equation
    (profile : NumericCycleProfile) :
    electionRMTNumericOriginalBlockCount profile+electionRMTNumericGlobalOriginalRMCount profile=
      (if numericCycleProfileWeight profile=2 then 1 else 0)+
        (electionRMTNumericGlobalOriginalRCount profile+electionRMTGlobalMExplicitPoleProfileCount profile) := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have stocks := election_rmt_global_EULER_ENTIRE_ALL_original_fixed_GRAPH_stock_equation vertices permutation
  have inventory := numeric_cycle_profile_permutation_inventory profile
  rw [election_rmt_global_EULER_ENTIRE_EVERY_numeric_profile_original_BLOCK_count profile,
    election_rmt_global_EULER_ENTIRE_original_GLOBAL_RM_IS_explicit_numeric_count vertices permutation,
    election_rmt_original_R_ENTIRE_original_GLOBAL_GRAPH_R_count_IS_explicit_numeric_R_evaluator vertices permutation,
    election_rmt_pole_frames_ENTIRE_original_GLOBAL_EULER_M_IS_explicit_numeric_profile vertices permutation,
    election_rmt_global_EULER_ENTIRE_numeric_global_RM_inventory_invariant _ _ inventory,
    election_rmt_original_R_ENTIRE_global_R_numeric_evaluator_inventory_invariant _ _ inventory,
    election_rmt_global_EULER_ENTIRE_numeric_M_inventory_invariant _ _ inventory,
    numeric_cycle_profile_vertex_weight profile] at stocks
  exact stocks

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- An ACTUAL outside support component has a directed exit to its
actual block. Strong connectivity derives existence of this boundary. -/
theorem election_block_tree_ENTIRE_original_outside_HAS_actual_block_boundary {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (r : {v : V // ¬B v}) :
    ∃ a : {v : V // B v},∃ u,BlockOutsideComponent E B r.val u ∧ E u a.val := by
  obtain ⟨b,member⟩ := block.1
  obtain ⟨xs,path⟩ := reach_has_path (strong r.val b)
  obtain ⟨u,a,_,_,sender,entry,edge,_,_⟩ := path_first_block_entry r.property member path
  exact ⟨⟨a,entry⟩,u,sender,edge⟩

/-- Actual component attachment root, derived from the original graph
and maximal support block, without an independent grammar premise. -/
noncomputable def electionOriginalBlockAttachmentRoot {V : Type} {E : V→V→Prop}
    (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) (r : {v : V // ¬B v}) : {v : V // B v} :=
  Classical.choose (election_block_tree_ENTIRE_original_outside_HAS_actual_block_boundary strong block r)

theorem election_block_tree_ENTIRE_original_attachment_HAS_actual_boundary {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (r : {v : V // ¬B v}) :
    ∃ u,BlockOutsideComponent E B r.val u ∧ E u (electionOriginalBlockAttachmentRoot strong block r).val :=
  Classical.choose_spec (election_block_tree_ENTIRE_original_outside_HAS_actual_block_boundary strong block r)

/-- EVERY boundary edge in EITHER direction has exactly the derived
attachment vertex. Other outside components may attach elsewhere. -/
theorem election_block_tree_ENTIRE_original_EVERY_boundary_IS_attachment {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (r : {v : V // ¬B v}) (a : {v : V // B v}) (edge : UndirectedSupport E r.val a.val) :
    electionOriginalBlockAttachmentRoot strong block r=a := by
  obtain ⟨u,sender,exit⟩ := election_block_tree_ENTIRE_original_attachment_HAS_actual_boundary strong block r
  apply Subtype.ext
  exact support_block_boundary_unique block (electionOriginalBlockAttachmentRoot strong block r).property a.property
    sender.1 r.property (inside_support_reach_symmetric sender.2)
    ⟨(fun same => sender.1 (same ▸ (electionOriginalBlockAttachmentRoot strong block r).property)),Or.inl exit⟩ edge

/-- Attachment is constant on the ENTIRE actual outside support
component, rather than merely on a chosen path or representative. -/
theorem election_block_tree_ENTIRE_original_attachment_constant_on_outside_component {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (r s : {v : V // ¬B v})
    (connected : Reach (inside (UndirectedSupport E) (fun v => ¬B v)) r.val s.val) :
    electionOriginalBlockAttachmentRoot strong block r=electionOriginalBlockAttachmentRoot strong block s := by
  obtain ⟨u,first,exit⟩ := election_block_tree_ENTIRE_original_attachment_HAS_actual_boundary strong block r
  obtain ⟨v,second,entry⟩ := election_block_tree_ENTIRE_original_attachment_HAS_actual_boundary strong block s
  apply Subtype.ext
  exact block_outside_component_boundary_unique block first
    ⟨second.1,reach_trans connected second.2⟩
    (electionOriginalBlockAttachmentRoot strong block r).property
    (electionOriginalBlockAttachmentRoot strong block s).property exit entry

/-- Every actual physical label has its UNIQUE block owner. Block
labels own themselves; all others use their actual component attachment. -/
noncomputable def electionOriginalBlockOwner {V : Type} {E : V→V→Prop}
    (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) (v : V) : {v : V // B v} :=
  if member : B v then ⟨v,member⟩ else electionOriginalBlockAttachmentRoot strong block ⟨v,member⟩

theorem election_block_tree_ENTIRE_original_owner_AT_block_vertex {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) (v : {v : V // B v}) :
    electionOriginalBlockOwner strong block v.val=v := by
  unfold electionOriginalBlockOwner
  rw [dite_eq_left v.property]

/-- EVERY original directed arc either lies in the literal base block
or remains in ONE derived owner fibre. This excludes cross-fibre edges
by actual boundary uniqueness, not by an assumed substitution grammar. -/
theorem election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (a b : V) (edge : E a b) :
    (B a ∧ B b) ∨ electionOriginalBlockOwner strong block a=electionOriginalBlockOwner strong block b := by
  by_cases first : B a
  · by_cases last : B b
    · exact Or.inl ⟨first,last⟩
    · right
      have different : b≠a := fun same => last (same ▸ first)
      have boundary := election_block_tree_ENTIRE_original_EVERY_boundary_IS_attachment strong block ⟨b,last⟩ ⟨a,first⟩
        ⟨different,Or.inr edge⟩
      simp only [electionOriginalBlockOwner,dite_eq_left first,dite_eq_right last]
      exact boundary.symm
  · by_cases last : B b
    · right
      have different : a≠b := fun same => first (same ▸ last)
      have boundary := election_block_tree_ENTIRE_original_EVERY_boundary_IS_attachment strong block ⟨a,first⟩ ⟨b,last⟩
        ⟨different,Or.inl edge⟩
      simp only [electionOriginalBlockOwner,dite_eq_right first,dite_eq_left last]
      exact boundary
    · right
      by_cases same : a=b
      · exact congrArg (electionOriginalBlockOwner strong block) same
      · have connected : Reach (inside (UndirectedSupport E) (fun v => ¬B v)) a b :=
          .tail .refl ⟨first,last,same,Or.inl edge⟩
        simp only [electionOriginalBlockOwner,dite_eq_right first,dite_eq_right last]
        exact election_block_tree_ENTIRE_original_attachment_constant_on_outside_component strong block ⟨a,first⟩ ⟨b,last⟩ connected

/-- The original graph retracts to EACH complete owner fibre, fixing
all its actual labels and sending every other label to its block root. -/
noncomputable def electionOriginalBlockOwnerRetraction {V : Type} {E : V→V→Prop}
    (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) (root : {v : V // B v})
    (v : V) : {v : V // electionOriginalBlockOwner strong block v=root} :=
  if member : electionOriginalBlockOwner strong block v=root then ⟨v,member⟩ else
    ⟨root.val,election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block root⟩

theorem election_block_tree_ENTIRE_original_owner_retraction_FIXES_entire_fibre {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) (root : {v : V // B v})
    (v : {v : V // electionOriginalBlockOwner strong block v=root}) :
    electionOriginalBlockOwnerRetraction strong block root v.val=v := by
  unfold electionOriginalBlockOwnerRetraction
  rw [dite_eq_left v.property]

/-- Under the actual fibre retraction, EVERY edge is retained or becomes
reflexive. This provides actual strong connectivity on the whole fibre. -/
theorem election_block_tree_ENTIRE_original_owner_retraction_EVERY_arc {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) (root : {v : V // B v})
    (a b : V) (edge : E a b) :
    electionOriginalBlockOwnerRetraction strong block root a=electionOriginalBlockOwnerRetraction strong block root b ∨
      inducedRelation E (fun v => electionOriginalBlockOwner strong block v=root)
        (electionOriginalBlockOwnerRetraction strong block root a) (electionOriginalBlockOwnerRetraction strong block root b) := by
  by_cases first : electionOriginalBlockOwner strong block a=root
  · by_cases last : electionOriginalBlockOwner strong block b=root
    · right
      simpa only [electionOriginalBlockOwnerRetraction,dite_eq_left first,dite_eq_left last,inducedRelation] using edge
    · left
      have base : B a ∧ B b := (election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner strong block a b edge).resolve_right
        (fun same => last (same.symm.trans first))
      have atBase := election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block ⟨a,base.1⟩
      have rootA : a=root.val := congrArg Subtype.val (atBase.symm.trans first)
      apply Subtype.ext
      simpa only [electionOriginalBlockOwnerRetraction,dite_eq_left first,dite_eq_right last] using rootA
  · by_cases last : electionOriginalBlockOwner strong block b=root
    · left
      have base : B a ∧ B b := (election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner strong block a b edge).resolve_right
        (fun same => first (same.trans last))
      have atBase := election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block ⟨b,base.2⟩
      have rootB : root.val=b := congrArg Subtype.val (last.symm.trans atBase)
      apply Subtype.ext
      simpa only [electionOriginalBlockOwnerRetraction,dite_eq_right first,dite_eq_left last] using rootB
    · left
      simp only [electionOriginalBlockOwnerRetraction,dite_eq_right first,dite_eq_right last]

/-- EACH actual attachment fibre is a whole original strong graph,
including empty private fibres/singleton roots, with NO flow premise. -/
theorem election_block_tree_ENTIRE_original_EVERY_owner_fibre_STRONG {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) (root : {v : V // B v}) :
    Strong (inducedRelation E (fun v => electionOriginalBlockOwner strong block v=root)) := by
  let project := electionOriginalBlockOwnerRetraction strong block root
  have mapped : ∀ a b,Reach E a b→Reach (inducedRelation E (fun v => electionOriginalBlockOwner strong block v=root))
      (project a) (project b) := by
    intro a b path
    induction path with
    | refl => exact .refl
    | @tail b c path edge ih =>
      rcases election_block_tree_ENTIRE_original_owner_retraction_EVERY_arc strong block root b c edge with same | kept
      · change project b=project c at same
        rw [←same]
        exact ih
      · exact .tail ih kept
  intro a b
  have full := mapped a.val b.val (strong a.val b.val)
  dsimp only [project] at full
  simpa only [election_block_tree_ENTIRE_original_owner_retraction_FIXES_entire_fibre strong block root a,
    election_block_tree_ENTIRE_original_owner_retraction_FIXES_entire_fibre strong block root b] using full

/-- ALL roots of EVERY recovered whole child retain their original
T1/T2 validity. Neither a factor language nor its acceptance is assumed. -/
theorem election_block_tree_ENTIRE_original_EVERY_owner_fibre_ALL_root_valid {V : Type}
    (vertices : FiniteListing V) {E : V→V→Prop} (strong : Strong E)
    (valid : ∀ r,T1T2Collapse E r) {B : V→Prop} (block : SupportBlock E B) (root : {v : V // B v}) :
    ∀ r,T1T2Collapse (inducedRelation E (fun v => electionOriginalBlockOwner strong block v=root)) r :=
  everywhere_induced_strong vertices.elements vertices.complete valid
    (election_block_tree_ENTIRE_original_EVERY_owner_fibre_STRONG strong block root)

/-- ENTIRE physical original graph is EXACTLY its induced base block
plus the independent induced whole owner fibres, at EVERY directed arc. -/
theorem election_block_tree_ENTIRE_original_ENTIRE_graph_IS_base_and_owner_fibres {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) (a b : V) :
    E a b ↔ (B a ∧ B b ∧ E a b) ∨
      ∃ root : {v : V // B v},electionOriginalBlockOwner strong block a=root ∧
        electionOriginalBlockOwner strong block b=root ∧ E a b := by
  constructor
  · intro edge
    rcases election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner strong block a b edge with base | same
    · exact Or.inl ⟨base.1,base.2,edge⟩
    · exact Or.inr ⟨electionOriginalBlockOwner strong block a,rfl,same.symm,edge⟩
  · rintro (⟨_,_,edge⟩ | ⟨_,_,_,edge⟩) <;> exact edge

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent physical block/substitution allocation. The base labels
are retained as the unique roots of disjoint complete child populations. -/
structure ElectionBlockTreePhysicalFrame (V : Type) where
  base : V→Prop
  owner : V→{v : V // base v}
  pins : ∀ b : {v : V // base v},owner b.val=b

abbrev ElectionBlockTreePhysicalFibre {V : Type} (frame : ElectionBlockTreePhysicalFrame V)
    (root : {v : V // frame.base v}) := {v : V // frame.owner v=root}

def electionBlockTreePhysicalRoot {V : Type} (frame : ElectionBlockTreePhysicalFrame V)
    (root : {v : V // frame.base v}) : ElectionBlockTreePhysicalFibre frame root := ⟨root.val,frame.pins root⟩

/-- Independent genuine base block and complete rooted all-valid strong
children. There is NO premise about their assembled graph or its blocks. -/
structure ElectionBlockTreePhysicalGraft {V : Type} (frame : ElectionBlockTreePhysicalFrame V) where
  base : {v : V // frame.base v}→{v : V // frame.base v}→Prop
  baseOriginal : ElectionOriginalProperBlockCondition base
  child : (root : {v : V // frame.base v})→ElectionBlockTreePhysicalFibre frame root→ElectionBlockTreePhysicalFibre frame root→Prop
  childLoopless : ∀ root v,¬child root v v
  childStrong : ∀ root,Strong (child root)
  childValid : ∀ root r,T1T2Collapse (child root) r

def electionBlockTreePhysicalGraftGraph {V : Type} (frame : ElectionBlockTreePhysicalFrame V)
    (data : ElectionBlockTreePhysicalGraft frame) (a b : V) : Prop :=
  (∃ ha : frame.base a,∃ hb : frame.base b,data.base ⟨a,ha⟩ ⟨b,hb⟩) ∨
    ∃ root : {v : V // frame.base v},∃ ha : frame.owner a=root,∃ hb : frame.owner b=root,
      data.child root ⟨a,ha⟩ ⟨b,hb⟩

theorem election_block_tree_ENTIRE_independent_graft_EVERY_arc_base_OR_same_owner {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame) (a b : V)
    (edge : electionBlockTreePhysicalGraftGraph frame data a b) :
    (frame.base a ∧ frame.base b) ∨ frame.owner a=frame.owner b := by
  rcases edge with ⟨ha,hb,_⟩ | ⟨root,ha,hb,_⟩
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr (ha.trans hb.symm)

/-- Literal inverse on the ENTIRE base graph, not only its native type. -/
theorem election_block_tree_ENTIRE_independent_graft_BASE_restriction {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame)
    (a b : {v : V // frame.base v}) : electionBlockTreePhysicalGraftGraph frame data a.val b.val↔data.base a b := by
  constructor
  · rintro (⟨_,_,edge⟩ | ⟨root,ha,hb,edge⟩)
    · exact edge
    · have same : a=b := ((frame.pins a).symm.trans ha).trans (hb.symm.trans (frame.pins b))
      have fibreSame : (⟨a.val,ha⟩ : ElectionBlockTreePhysicalFibre frame root)=⟨b.val,hb⟩ :=
        Subtype.ext (congrArg (fun p : {v : V // frame.base v} => p.val) same)
      rw [←fibreSame] at edge
      exact False.elim (data.childLoopless root ⟨a.val,ha⟩ edge)
  · intro edge
    exact Or.inl ⟨a.property,b.property,edge⟩

/-- Literal inverse on EACH ENTIRE child graph, preserving actual roots,
all private labels, both directed flags and singleton children. -/
theorem election_block_tree_ENTIRE_independent_graft_CHILD_restriction {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame)
    (root : {v : V // frame.base v}) (a b : ElectionBlockTreePhysicalFibre frame root) :
    electionBlockTreePhysicalGraftGraph frame data a.val b.val↔data.child root a b := by
  constructor
  · rintro (⟨ha,hb,edge⟩ | ⟨other,ha,hb,edge⟩)
    · have aa : (⟨a.val,ha⟩ : {v : V // frame.base v})=root := (frame.pins ⟨a.val,ha⟩).symm.trans a.property
      have bb : (⟨b.val,hb⟩ : {v : V // frame.base v})=root := (frame.pins ⟨b.val,hb⟩).symm.trans b.property
      exact False.elim (data.baseOriginal.1.1 ⟨a.val,ha⟩ ((aa.trans bb.symm) ▸ edge))
    · have same : other=root := ha.symm.trans a.property
      cases same
      exact edge
  · intro edge
    exact Or.inr ⟨root,a.property,b.property,edge⟩

theorem election_block_tree_ENTIRE_independent_graft_LOOPLESS {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame) :
    ∀ v,¬electionBlockTreePhysicalGraftGraph frame data v v := by
  intro v edge
  rcases edge with ⟨ha,_,edge⟩ | ⟨root,ha,_,edge⟩
  · exact data.baseOriginal.1.1 ⟨v,ha⟩ edge
  · exact data.childLoopless root ⟨v,ha⟩ edge

/-- Independent complete children and the actual base give strong
connectivity of the WHOLE assembled graph, with no connectivity premise. -/
theorem election_block_tree_ENTIRE_independent_graft_STRONG {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame) :
    Strong (electionBlockTreePhysicalGraftGraph frame data) := by
  intro a b
  have first := reach_map Subtype.val (fun (u v : ElectionBlockTreePhysicalFibre frame (frame.owner a)) edge =>
    show electionBlockTreePhysicalGraftGraph frame data u.val v.val from Or.inr ⟨frame.owner a,u.property,v.property,edge⟩)
    (data.childStrong (frame.owner a) (⟨a,rfl⟩ : ElectionBlockTreePhysicalFibre frame (frame.owner a))
      (electionBlockTreePhysicalRoot frame (frame.owner a)))
  have base := reach_map Subtype.val (fun (u v : {v : V // frame.base v}) edge =>
    show electionBlockTreePhysicalGraftGraph frame data u.val v.val from Or.inl ⟨u.property,v.property,edge⟩)
    (data.baseOriginal.1.2.1 (frame.owner a) (frame.owner b))
  have last := reach_map Subtype.val (fun (u v : ElectionBlockTreePhysicalFibre frame (frame.owner b)) edge =>
    show electionBlockTreePhysicalGraftGraph frame data u.val v.val from Or.inr ⟨frame.owner b,u.property,v.property,edge⟩)
    (data.childStrong (frame.owner b) (electionBlockTreePhysicalRoot frame (frame.owner b))
      (⟨b,rfl⟩ : ElectionBlockTreePhysicalFibre frame (frame.owner b)))
  exact reach_trans first (reach_trans base last)

/-- No inseparable pair can leave an outside vertex's owner fibre.
Deleting its actual base root separates it from every other owner. -/
theorem election_block_tree_ENTIRE_owner_inseparable_outside_same_fibre {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) {E : V→V→Prop}
    (arcs : ∀ a b,E a b→(frame.base a ∧ frame.base b) ∨ frame.owner a=frame.owner b)
    (a b : V) (outside : ¬frame.base a) (pair : SupportInseparable E a b) : frame.owner a=frame.owner b := by
  apply Classical.byContradiction
  intro different
  let root := frame.owner a
  have notA : root.val≠a := fun same => outside (same ▸ root.property)
  have notB : root.val≠b := by
    intro same
    have pin := frame.pins root
    rw [same] at pin
    exact different pin.symm
  have retained : ∀ v,Reach (deleteVertex (UndirectedSupport E) root.val) a v→frame.owner v=root := by
    intro v path
    induction path with
    | refl => rfl
    | @tail u v path edge ih =>
      have step : (frame.base u ∧ frame.base v) ∨ frame.owner u=frame.owner v := by
        rcases edge.2.2.2 with forward | backward
        · exact arcs u v forward
        · rcases arcs v u backward with base | same
          · exact Or.inl base.symm
          · exact Or.inr same.symm
      rcases step with base | same
      · have uroot : u=root.val := congrArg Subtype.val ((frame.pins ⟨u,base.1⟩).symm.trans ih)
        exact False.elim (edge.1 uroot)
      · exact same.symm.trans ih
  exact different (retained b (pair root.val notA notB)).symm

/-- EVERY actual support block of the independent assembly lies wholly
in the base OR one complete child. This is derived from single-vertex
separation, not required in the input graft data. -/
theorem election_block_tree_ENTIRE_independent_graft_ALL_actual_blocks_localize {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame)
    (C : V→Prop) (block : SupportBlock (electionBlockTreePhysicalGraftGraph frame data) C) :
    (∀ v,C v→frame.base v) ∨ ∃ root : {v : V // frame.base v},∀ v,C v→frame.owner v=root := by
  by_cases all : ∀ v,C v→frame.base v
  · exact Or.inl all
  · have found : ∃ a,C a ∧ ¬frame.base a := by
      apply Classical.byContradiction
      intro absent
      exact all (fun a member => Classical.byContradiction (fun outside => absent ⟨a,member,outside⟩))
    obtain ⟨a,member,outside⟩ := found
    refine Or.inr ⟨frame.owner a,?_⟩
    intro b hit
    exact (election_block_tree_ENTIRE_owner_inseparable_outside_same_fibre frame
      (election_block_tree_ENTIRE_independent_graft_EVERY_arc_base_OR_same_owner frame data) a b outside
      (block.2.1 a b member hit)).symm

/-- Transfer all-root validity from a larger ACTUAL cell to any strong
subpopulation, allowing the two physical subtype presentations to differ. -/
theorem election_block_tree_ENTIRE_strong_subpopulation_inherits_actual_cell_valid {V : Type}
    (vertices : FiniteListing V) {E : V→V→Prop} (P Q : V→Prop)
    (included : ∀ v,P v→Q v) (H : {v : V // Q v}→{v : V // Q v}→Prop)
    (literal : ∀ a b,H a b↔E a.val b.val) (valid : ∀ r,T1T2Collapse H r)
    (strong : Strong (inducedRelation E P)) : ∀ r,T1T2Collapse (inducedRelation E P) r := by
  let iso : GraphIso (inducedRelation E P) (inducedRelation H (fun v => P v.val)) := {
    forward v := ⟨⟨v.val,included v.val v.property⟩,v.property⟩
    backward v := ⟨v.val.val,v.property⟩
    left_inverse _ := rfl
    right_inverse _ := rfl
    edge_iff a b := by
      change E a.val b.val↔H ⟨a.val,included a.val a.property⟩ ⟨b.val,included b.val b.property⟩
      exact (literal ⟨a.val,included a.val a.property⟩ ⟨b.val,included b.val b.property⟩).symm}
  intro r
  have flow := iso_flow iso (strong r)
  have inner := induced_reducible (subtypeListing vertices Q).elements (subtypeListing vertices Q).complete
    (iso.forward r) flow (valid (iso.forward r).val)
  exact (finite_graph_iso_collapse_iff (subtypeListing vertices P)
    (subtypeListing (subtypeListing vertices Q) (fun v => P v.val)) iso r (strong r)).mpr inner

/-- Independent valid children and genuine original base block imply
ALL-root validity of the ENTIRE assembly. Actual block localization and
the protected original block-locality theorem supply the reverse join. -/
theorem election_block_tree_ENTIRE_independent_graft_ALL_root_valid {V : Type}
    (vertices : FiniteListing V) (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame) :
    ∀ r,T1T2Collapse (electionBlockTreePhysicalGraftGraph frame data) r := by
  have strong := election_block_tree_ENTIRE_independent_graft_STRONG frame data
  apply (everywhere_support_blocks_iff vertices.elements vertices.complete strong).mpr
  intro C block
  have cellStrong := support_block_directed_strong strong block
  rcases election_block_tree_ENTIRE_independent_graft_ALL_actual_blocks_localize frame data C block with base | ⟨root,owner⟩
  · exact election_block_tree_ENTIRE_strong_subpopulation_inherits_actual_cell_valid vertices C frame.base base data.base
      (fun a b => (election_block_tree_ENTIRE_independent_graft_BASE_restriction frame data a b).symm)
      data.baseOriginal.1.2.2.2 cellStrong
  · exact election_block_tree_ENTIRE_strong_subpopulation_inherits_actual_cell_valid vertices C (fun v => frame.owner v=root)
      owner (data.child root) (fun a b => (election_block_tree_ENTIRE_independent_graft_CHILD_restriction frame data root a b).symm)
      (data.childValid root) cellStrong

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Robust support on the ACTUAL population and on its standalone
subtype graph are equivalent, including all empty/singleton survivors. -/
theorem election_block_tree_ENTIRE_robust_actual_population_IFF_standalone {V : Type}
    (E : V→V→Prop) (B : V→Prop) :
    RobustSupport E B↔RobustSupport (inducedRelation E B) (fun _ => True) := by
  let whole : GraphIso (inducedRelation (UndirectedSupport E) B)
      (inducedRelation (UndirectedSupport (inducedRelation E B)) (fun _ => True)) := {
    forward v := ⟨v,True.intro⟩
    backward v := v.val
    left_inverse _ := rfl
    right_inverse _ := rfl
    edge_iff a b := by
      change (a.val≠b.val ∧ (E a.val b.val ∨ E b.val a.val))↔(a≠b ∧ (E a.val b.val ∨ E b.val a.val))
      exact and_congr (not_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩) Iff.rfl}
  let survivor := fun x : {v : V // B v} =>
    ({forward := fun v : {v : V // B v ∧ v≠x.val} =>
        (⟨⟨v.val,v.property.1⟩,True.intro,fun same => v.property.2 (congrArg Subtype.val same)⟩ :
          {v : {v : V // B v} // True ∧ v≠x})
      backward := fun v => ⟨v.val.val,v.val.property,fun same => v.property.2 (Subtype.ext same)⟩
      left_inverse := fun _ => rfl
      right_inverse := fun _ => rfl
      edge_iff := by
        intro a b
        change (a.val≠b.val ∧ (E a.val b.val ∨ E b.val a.val))↔
          ((⟨a.val,a.property.1⟩ : {v : V // B v})≠⟨b.val,b.property.1⟩ ∧ (E a.val b.val ∨ E b.val a.val))
        exact and_congr (not_congr ⟨fun h => Subtype.ext h,fun h => congrArg (fun p : {v : V // B v} => p.val) h⟩) Iff.rfl} :
      GraphIso (inducedRelation (UndirectedSupport E) (fun v => B v ∧ v≠x.val))
        (inducedRelation (UndirectedSupport (inducedRelation E B)) (fun v => True ∧ v≠x)))
  have transport : ∀ {A C : Type} {G : A→A→Prop} {H : C→C→Prop},GraphIso G H→Strong G→Strong H := by
    intro A C G H iso strong a b
    have path := (iso_reach_iff iso).mp (strong (iso.backward a) (iso.backward b))
    simpa only [iso.right_inverse] using path
  constructor
  · intro robust
    refine ⟨?_,transport whole robust.2.1,?_⟩
    · obtain ⟨v,member⟩ := robust.1
      exact ⟨⟨v,member⟩,True.intro⟩
    · intro x _
      exact transport (survivor x) (robust.2.2 x.val x.property)
  · intro robust
    refine ⟨?_,transport whole.symm robust.2.1,?_⟩
    · obtain ⟨v,_⟩ := robust.1
      exact ⟨v.val,v.property⟩
    · intro x member
      exact transport (survivor ⟨x,member⟩).symm (robust.2.2 ⟨x,member⟩ True.intro)

/-- EACH actual proper marked support block supplies the EXACT original
base block domain required by the numeric RMT evaluator. -/
theorem election_block_tree_ENTIRE_original_marked_block_IS_original_RMT_base {V : Type}
    (vertices : FiniteListing V) {E : V→V→Prop} (loopless : ∀ v,¬E v v) (strong : Strong E)
    (valid : ∀ r,T1T2Collapse E r) {B : V→Prop} (block : SupportBlock E B)
    (proper : ∃ a b,B a ∧ B b ∧ a≠b) : ElectionOriginalProperBlockCondition (inducedRelation E B) := by
  refine ⟨⟨(fun v => loopless v.val),support_block_directed_strong strong block,
    (election_block_tree_ENTIRE_robust_actual_population_IFF_standalone E B).mp (support_block_robust strong block),
    everywhere_induced_strong vertices.elements vertices.complete valid (support_block_directed_strong strong block)⟩,?_⟩
  obtain ⟨a,b,ha,hb,different⟩ := proper
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,fun same => different (congrArg Subtype.val same)⟩

noncomputable def electionOriginalMarkedBlockPhysicalFrame {V : Type} {E : V→V→Prop}
    (strong : Strong E) {B : V→Prop} (block : SupportBlock E B) : ElectionBlockTreePhysicalFrame V where
  base := B
  owner := electionOriginalBlockOwner strong block
  pins := election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block

/-- Full original graph/B extraction into independently specified
physical grafts. ALL original child strong/loopless/all-root conditions
and the EXACT numeric RMT base domain are DERIVED. -/
noncomputable def electionOriginalMarkedBlockExtractGraft {V : Type}
    (vertices : FiniteListing V) {E : V→V→Prop} (loopless : ∀ v,¬E v v) (strong : Strong E)
    (valid : ∀ r,T1T2Collapse E r) {B : V→Prop} (block : SupportBlock E B)
    (proper : ∃ a b,B a ∧ B b ∧ a≠b) : ElectionBlockTreePhysicalGraft (electionOriginalMarkedBlockPhysicalFrame strong block) where
  base := inducedRelation E B
  baseOriginal := election_block_tree_ENTIRE_original_marked_block_IS_original_RMT_base vertices loopless strong valid block proper
  child root := inducedRelation E (fun v => electionOriginalBlockOwner strong block v=root)
  childLoopless _ v := loopless v.val
  childStrong := election_block_tree_ENTIRE_original_EVERY_owner_fibre_STRONG strong block
  childValid := election_block_tree_ENTIRE_original_EVERY_owner_fibre_ALL_root_valid vertices strong valid block

/-- ENTIRE original graph/B extraction followed by independent union
is literally the SAME directed graph on the SAME physical labels. -/
theorem election_block_tree_ENTIRE_original_extract_compile_ENTIRE_graph_inverse {V : Type}
    (vertices : FiniteListing V) {E : V→V→Prop} (loopless : ∀ v,¬E v v) (strong : Strong E)
    (valid : ∀ r,T1T2Collapse E r) {B : V→Prop} (block : SupportBlock E B)
    (proper : ∃ a b,B a ∧ B b ∧ a≠b) :
    electionBlockTreePhysicalGraftGraph (electionOriginalMarkedBlockPhysicalFrame strong block)
      (electionOriginalMarkedBlockExtractGraft vertices loopless strong valid block proper)=E := by
  funext a b
  apply propext
  constructor
  · rintro (⟨_,_,edge⟩ | ⟨_,_,_,edge⟩) <;> exact edge
  · intro edge
    rcases election_block_tree_ENTIRE_original_ENTIRE_graph_IS_base_and_owner_fibres strong block a b |>.mp edge with
      ⟨ha,hb,edge⟩ | ⟨root,ha,hb,edge⟩
    · exact Or.inl ⟨ha,hb,edge⟩
    · exact Or.inr ⟨root,ha,hb,edge⟩

/-- The independent genuine base is an ACTUAL maximal support block of
the assembled graph. Single-vertex owner separation derives maximality. -/
theorem election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame) :
    SupportBlock (electionBlockTreePhysicalGraftGraph frame data) frame.base := by
  let E := electionBlockTreePhysicalGraftGraph frame data
  have literal : inducedRelation E frame.base=data.base := by
    funext a b
    exact propext (election_block_tree_ENTIRE_independent_graft_BASE_restriction frame data a b)
  have robust : RobustSupport E frame.base :=
    (election_block_tree_ENTIRE_robust_actual_population_IFF_standalone E frame.base).mpr
      (literal.symm ▸ data.baseOriginal.1.2.2.1)
  refine ⟨robust.1,robust_support_clique robust,?_⟩
  intro w compatible
  apply Classical.byContradiction
  intro outside
  obtain ⟨a,b,different⟩ := data.baseOriginal.2
  have first := election_block_tree_ENTIRE_owner_inseparable_outside_same_fibre frame
    (election_block_tree_ENTIRE_independent_graft_EVERY_arc_base_OR_same_owner frame data) w a.val outside
    (compatible a.val a.property)
  have last := election_block_tree_ENTIRE_owner_inseparable_outside_same_fibre frame
    (election_block_tree_ENTIRE_independent_graft_EVERY_arc_base_OR_same_owner frame data) w b.val outside
    (compatible b.val b.property)
  rw [frame.pins a] at first
  rw [frame.pins b] at last
  exact different (first.symm.trans last)

/-- Independent owner data are uniquely recoverable from the original
graph's actual boundary. This is independent of all graph/source inverse
definitions and retains EVERY physical allocation coordinate. -/
theorem election_block_tree_ENTIRE_actual_attachment_recovers_EVERY_independent_owner {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) {E : V→V→Prop} (strong : Strong E)
    (block : SupportBlock E frame.base)
    (arcs : ∀ a b,E a b→(frame.base a ∧ frame.base b) ∨ frame.owner a=frame.owner b) :
    ∀ v,electionOriginalBlockOwner strong block v=frame.owner v := by
  intro v
  by_cases member : frame.base v
  · exact (election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block ⟨v,member⟩).trans (frame.pins ⟨v,member⟩).symm
  · obtain ⟨u,sender,edge⟩ := election_block_tree_ENTIRE_original_attachment_HAS_actual_boundary strong block ⟨v,member⟩
    have preserved : ∀ x,Reach (inside (UndirectedSupport E) (fun v => ¬frame.base v)) v x→frame.owner x=frame.owner v := by
      intro x path
      induction path with
      | refl => rfl
      | @tail a b path step ih =>
        have same : frame.owner a=frame.owner b := by
          rcases step.2.2.2 with forward | backward
          · exact (arcs a b forward).resolve_left (fun base => step.1 base.1)
          · exact ((arcs b a backward).resolve_left (fun base => step.1 base.2)).symm
        exact same.symm.trans ih
    have ownerU := preserved u sender.2
    have boundary := (arcs u (electionOriginalBlockAttachmentRoot strong block ⟨v,member⟩).val edge).resolve_left
      (fun base => sender.1 base.1)
    rw [frame.pins (electionOriginalBlockAttachmentRoot strong block ⟨v,member⟩)] at boundary
    unfold electionOriginalBlockOwner
    rw [dite_eq_right member]
    exact boundary.symm.trans ownerU

/-- Compile then recover the complete independent owner allocation,
through the ACTUAL maximal base block and original graph extraction. -/
theorem election_block_tree_ENTIRE_independent_compile_extract_ALL_physical_owners {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) (data : ElectionBlockTreePhysicalGraft frame) :
    ∀ v,electionOriginalBlockOwner (election_block_tree_ENTIRE_independent_graft_STRONG frame data)
      (election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block frame data) v=frame.owner v :=
  election_block_tree_ENTIRE_actual_attachment_recovers_EVERY_independent_owner frame
    (election_block_tree_ENTIRE_independent_graft_STRONG frame data)
    (election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block frame data)
    (election_block_tree_ENTIRE_independent_graft_EVERY_arc_base_OR_same_owner frame data)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original WHOLE all-valid strong graphs with ONE actual proper
support block marked. No source, owner allocation or representation occurs. -/
abbrev ElectionBlockTreeOriginalMarkedGraph (V : Type) :=
  Sigma (fun graph : {E : V→V→Prop // (∀ v,¬E v v) ∧ Strong E ∧ ∀ r,T1T2Collapse E r} =>
    {B : V→Prop // SupportBlock graph.val B ∧ ∃ a b,B a ∧ B b ∧ a≠b})

abbrev ElectionBlockTreeIndependentPhysicalSource (V : Type) :=
  Sigma (fun frame : ElectionBlockTreePhysicalFrame V => ElectionBlockTreePhysicalGraft frame)

/-- Independent physical union produces a WHOLE original graph and an
ACTUAL marked proper block, with every original condition derived. -/
noncomputable def electionBlockTreePhysicalCompile {V : Type} (vertices : FiniteListing V)
    (source : ElectionBlockTreeIndependentPhysicalSource V) : ElectionBlockTreeOriginalMarkedGraph V :=
  ⟨⟨electionBlockTreePhysicalGraftGraph source.fst source.snd,
    election_block_tree_ENTIRE_independent_graft_LOOPLESS source.fst source.snd,
    election_block_tree_ENTIRE_independent_graft_STRONG source.fst source.snd,
    election_block_tree_ENTIRE_independent_graft_ALL_root_valid vertices source.fst source.snd⟩,
    ⟨source.fst.base,election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block source.fst source.snd,by
      obtain ⟨a,b,different⟩ := source.snd.baseOriginal.2
      exact ⟨a.val,b.val,a.property,b.property,fun same => different (Subtype.ext same)⟩⟩⟩

/-- Canonical original extraction uses only ACTUAL block boundaries and
literal induced graphs, independently of the physical compiler's inverse. -/
noncomputable def electionBlockTreeOriginalExtract {V : Type} (vertices : FiniteListing V)
    (graph : ElectionBlockTreeOriginalMarkedGraph V) : ElectionBlockTreeIndependentPhysicalSource V :=
  ⟨electionOriginalMarkedBlockPhysicalFrame graph.fst.property.2.1 graph.snd.property.1,
    electionOriginalMarkedBlockExtractGraft vertices graph.fst.property.1 graph.fst.property.2.1
      graph.fst.property.2.2 graph.snd.property.1 graph.snd.property.2⟩

theorem election_block_tree_ENTIRE_original_marked_graph_ext {V : Type}
    (first second : ElectionBlockTreeOriginalMarkedGraph V)
    (graphs : first.fst.val=second.fst.val) (blocks : first.snd.val=second.snd.val) : first=second := by
  rcases first with ⟨⟨E,domain⟩,⟨B,block⟩⟩
  rcases second with ⟨⟨F,otherDomain⟩,⟨C,otherBlock⟩⟩
  change E=F at graphs
  change B=C at blocks
  cases graphs
  cases blocks
  rfl

theorem election_block_tree_ENTIRE_independent_graft_ext {V : Type} {frame : ElectionBlockTreePhysicalFrame V}
    (first second : ElectionBlockTreePhysicalGraft frame)
    (bases : first.base=second.base) (children : first.child=second.child) : first=second := by
  cases first
  cases second
  cases bases
  cases children
  rfl

/-- Reverse original graph/B inverse, retaining the ENTIRE graph and
the SAME actual marked block on its original physical labels. -/
theorem election_block_tree_ENTIRE_compile_extract_original_WHOLE_graph_and_block {V : Type}
    (vertices : FiniteListing V) (graph : ElectionBlockTreeOriginalMarkedGraph V) :
    electionBlockTreePhysicalCompile vertices (electionBlockTreeOriginalExtract vertices graph)=graph := by
  apply election_block_tree_ENTIRE_original_marked_graph_ext
  · exact election_block_tree_ENTIRE_original_extract_compile_ENTIRE_graph_inverse vertices graph.fst.property.1
      graph.fst.property.2.1 graph.fst.property.2.2 graph.snd.property.1 graph.snd.property.2
  · rfl

/-- The physical compiler is injective across ALL independent bases,
owner allocations, whole base graphs and complete child populations.
Actual boundary recovery supplies owner equality; literal restrictions
then recover BOTH base and EVERY child graph, including singleton cells. -/
theorem election_block_tree_ENTIRE_physical_compile_INJECTIVE {V : Type} (vertices : FiniteListing V)
    (first second : ElectionBlockTreeIndependentPhysicalSource V)
    (same : electionBlockTreePhysicalCompile vertices first=electionBlockTreePhysicalCompile vertices second) : first=second := by
  have graphs := congrArg (fun point : ElectionBlockTreeOriginalMarkedGraph V => point.fst.val) same
  have blocks := congrArg (fun point : ElectionBlockTreeOriginalMarkedGraph V => point.snd.val) same
  rcases first with ⟨⟨B,owner,pins⟩,data⟩
  rcases second with ⟨⟨C,otherOwner,otherPins⟩,otherData⟩
  change B=C at blocks
  cases blocks
  let frame : ElectionBlockTreePhysicalFrame V := ⟨B,owner,pins⟩
  let otherFrame : ElectionBlockTreePhysicalFrame V := ⟨B,otherOwner,otherPins⟩
  let E := electionBlockTreePhysicalGraftGraph frame data
  have strong := election_block_tree_ENTIRE_independent_graft_STRONG frame data
  have block := election_block_tree_ENTIRE_independent_graft_base_IS_actual_support_block frame data
  have firstOwners := election_block_tree_ENTIRE_actual_attachment_recovers_EVERY_independent_owner frame strong block
    (election_block_tree_ENTIRE_independent_graft_EVERY_arc_base_OR_same_owner frame data)
  have otherArcs : ∀ a b,E a b→(B a ∧ B b) ∨ otherOwner a=otherOwner b := by
    intro a b edge
    have actual : electionBlockTreePhysicalGraftGraph otherFrame otherData a b :=
      Eq.mp (congrArg (fun H : V→V→Prop => H a b) graphs) edge
    exact election_block_tree_ENTIRE_independent_graft_EVERY_arc_base_OR_same_owner otherFrame otherData a b actual
  have lastOwners := election_block_tree_ENTIRE_actual_attachment_recovers_EVERY_independent_owner otherFrame strong block otherArcs
  have owners : owner=otherOwner := funext (fun v => (firstOwners v).symm.trans (lastOwners v))
  cases owners
  have bases : data.base=otherData.base := by
    funext a b
    apply propext
    exact (election_block_tree_ENTIRE_independent_graft_BASE_restriction frame data a b).symm.trans
      ((Iff.of_eq (congrArg (fun H : V→V→Prop => H a.val b.val) graphs)).trans
        (election_block_tree_ENTIRE_independent_graft_BASE_restriction frame otherData a b))
  have children : data.child=otherData.child := by
    funext root a b
    apply propext
    exact (election_block_tree_ENTIRE_independent_graft_CHILD_restriction frame data root a b).symm.trans
      ((Iff.of_eq (congrArg (fun H : V→V→Prop => H a.val b.val) graphs)).trans
        (election_block_tree_ENTIRE_independent_graft_CHILD_restriction frame otherData root a b))
  have dataSame := election_block_tree_ENTIRE_independent_graft_ext data otherData bases children
  cases dataSame
  rfl

/-- BOTH independent whole physical substitution/original graph+actual
proper-block maps. No desired grammar, tree, extra root or graph/source
inverse is assumed; every population and original premise is retained. -/
noncomputable def electionBlockTreeWholeOriginalMarkedGraphGraftLabels {V : Type} (vertices : FiniteListing V) :
    LabelIso (ElectionBlockTreeIndependentPhysicalSource V) (ElectionBlockTreeOriginalMarkedGraph V) where
  forward := electionBlockTreePhysicalCompile vertices
  backward := electionBlockTreeOriginalExtract vertices
  left_inverse source := election_block_tree_ENTIRE_physical_compile_INJECTIVE vertices _ source
    (election_block_tree_ENTIRE_compile_extract_original_WHOLE_graph_and_block vertices (electionBlockTreePhysicalCompile vertices source))
  right_inverse := election_block_tree_ENTIRE_compile_extract_original_WHOLE_graph_and_block vertices

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independently fixed physical block allocation. These are literal
base-invariance/owner-covariance equations on the actual vertex labels. -/
structure ElectionBlockTreeFixedPhysicalFrame {V : Type} (permutation : LabelIso V V) where
  physical : ElectionBlockTreePhysicalFrame V
  baseInvariant : ∀ v,physical.base v↔physical.base (permutation.forward v)
  ownerCovariant : ∀ v,(physical.owner (permutation.forward v)).val=permutation.forward (physical.owner v).val

def electionBlockTreeFixedBasePermutation {V : Type} (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) : LabelIso {v : V // frame.physical.base v} {v : V // frame.physical.base v} :=
  invariantSubsetPermutation permutation ⟨frame.physical.base,frame.baseInvariant⟩

/-- A whole fixed original graph and an actual invariant block DERIVE
covariance of the canonical owner at EVERY physical label. The moved
owner allocation is defined directly on labels; uniqueness comes from
the actual original boundary, not a source-inverse definition. -/
theorem election_block_tree_fixed_ENTIRE_original_owner_COVARIANT {V : Type}
    {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    (baseInvariant : ∀ v,B v↔B (permutation.forward v)) :
    ∀ v,(electionOriginalBlockOwner strong block (permutation.forward v)).val=
      permutation.forward (electionOriginalBlockOwner strong block v).val := by
  let base := invariantSubsetPermutation permutation (⟨B,baseInvariant⟩ : InvariantPredicate permutation)
  let moved : ElectionBlockTreePhysicalFrame V := {
    base := B
    owner v := base.forward (electionOriginalBlockOwner strong block (permutation.backward v))
    pins b := by
      let old : {v : V // B v} := base.backward b
      have pin := election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block old
      change base.forward (electionOriginalBlockOwner strong block old.val)=b
      rw [pin,base.right_inverse]}
  have arcs : ∀ a b,E a b→(B a ∧ B b) ∨ moved.owner a=moved.owner b := by
    intro a b edge
    have before : E (permutation.backward a) (permutation.backward b) :=
      (invariant (permutation.backward a) (permutation.backward b)).mpr
        (by simpa only [permutation.right_inverse] using edge)
    rcases election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner strong block _ _ before with atBase | same
    · left
      exact ⟨by simpa only [permutation.right_inverse] using (baseInvariant (permutation.backward a)).mp atBase.1,
        by simpa only [permutation.right_inverse] using (baseInvariant (permutation.backward b)).mp atBase.2⟩
    · exact Or.inr (congrArg base.forward same)
  have unique := election_block_tree_ENTIRE_actual_attachment_recovers_EVERY_independent_owner moved strong block arcs
  intro v
  have actual := unique (permutation.forward v)
  change electionOriginalBlockOwner strong block (permutation.forward v)=
    base.forward (electionOriginalBlockOwner strong block (permutation.backward (permutation.forward v))) at actual
  rw [permutation.left_inverse] at actual
  exact congrArg Subtype.val actual

def electionBlockTreeFixedChildStepLabels {V : Type} (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (root : {v : V // frame.physical.base v}) :
    LabelIso (ElectionBlockTreePhysicalFibre frame.physical root)
      (ElectionBlockTreePhysicalFibre frame.physical ((electionBlockTreeFixedBasePermutation permutation frame).forward root)) where
  forward v := ⟨permutation.forward v.val,Subtype.ext
    ((frame.ownerCovariant v.val).trans (congrArg permutation.forward (congrArg Subtype.val v.property)))⟩
  backward v := ⟨permutation.backward v.val,by
    apply Subtype.ext
    apply label_iso_injective permutation
    have actual := frame.ownerCovariant (permutation.backward v.val)
    rw [permutation.right_inverse] at actual
    exact actual.symm.trans (congrArg Subtype.val v.property)⟩
  left_inverse v := Subtype.ext (permutation.left_inverse v.val)
  right_inverse v := Subtype.ext (permutation.right_inverse v.val)

/-- The actual ONE child root advances to the actual next block root. -/
theorem election_block_tree_fixed_ENTIRE_child_step_preserves_actual_root {V : Type}
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (root : {v : V // frame.physical.base v}) :
    (electionBlockTreeFixedChildStepLabels permutation frame root).forward (electionBlockTreePhysicalRoot frame.physical root)=
      electionBlockTreePhysicalRoot frame.physical ((electionBlockTreeFixedBasePermutation permutation frame).forward root) :=
  Subtype.ext rfl

/-- Only the literal base and child covariance equations; no parent
fixedness, representative or decoded graph appears in this condition. -/
def ElectionBlockTreeGraftCovariant {V : Type} (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (data : ElectionBlockTreePhysicalGraft frame.physical) : Prop :=
  PermutationInvariant (electionBlockTreeFixedBasePermutation permutation frame) data.base ∧
    ∀ root a b,data.child root a b↔
      data.child ((electionBlockTreeFixedBasePermutation permutation frame).forward root)
        ((electionBlockTreeFixedChildStepLabels permutation frame root).forward a)
        ((electionBlockTreeFixedChildStepLabels permutation frame root).forward b)

/-- ENTIRE original union fixedness is EXACTLY the independently
specified base and complete child covariance, for every fixed frame. -/
theorem election_block_tree_fixed_ENTIRE_union_FIXED_IFF_base_and_ALL_children_COVARIANT {V : Type}
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (data : ElectionBlockTreePhysicalGraft frame.physical) :
    PermutationInvariant permutation (electionBlockTreePhysicalGraftGraph frame.physical data)↔
      ElectionBlockTreeGraftCovariant permutation frame data := by
  constructor
  · intro fixed
    constructor
    · intro a b
      exact (election_block_tree_ENTIRE_independent_graft_BASE_restriction frame.physical data a b).symm.trans
        ((fixed a.val b.val).trans
          (election_block_tree_ENTIRE_independent_graft_BASE_restriction frame.physical data
            ((electionBlockTreeFixedBasePermutation permutation frame).forward a)
            ((electionBlockTreeFixedBasePermutation permutation frame).forward b)))
    · intro root a b
      exact (election_block_tree_ENTIRE_independent_graft_CHILD_restriction frame.physical data root a b).symm.trans
        ((fixed a.val b.val).trans
          (election_block_tree_ENTIRE_independent_graft_CHILD_restriction frame.physical data
            ((electionBlockTreeFixedBasePermutation permutation frame).forward root)
            ((electionBlockTreeFixedChildStepLabels permutation frame root).forward a)
            ((electionBlockTreeFixedChildStepLabels permutation frame root).forward b)))
  · intro fixed a b
    constructor
    · rintro (⟨ha,hb,edge⟩ | ⟨root,ha,hb,edge⟩)
      · exact Or.inl ⟨(frame.baseInvariant a).mp ha,(frame.baseInvariant b).mp hb,(fixed.1 ⟨a,ha⟩ ⟨b,hb⟩).mp edge⟩
      · exact Or.inr ⟨(electionBlockTreeFixedBasePermutation permutation frame).forward root,
          ((electionBlockTreeFixedChildStepLabels permutation frame root).forward ⟨a,ha⟩).property,
          ((electionBlockTreeFixedChildStepLabels permutation frame root).forward ⟨b,hb⟩).property,
          (fixed.2 root ⟨a,ha⟩ ⟨b,hb⟩).mp edge⟩
    · rintro (⟨ha,hb,edge⟩ | ⟨root,ha,hb,edge⟩)
      · have aa := (frame.baseInvariant a).mpr ha
        have bb := (frame.baseInvariant b).mpr hb
        exact Or.inl ⟨aa,bb,(fixed.1 ⟨a,aa⟩ ⟨b,bb⟩).mpr edge⟩
      · obtain ⟨old,same⟩ : ∃ old,(electionBlockTreeFixedBasePermutation permutation frame).forward old=root :=
          ⟨(electionBlockTreeFixedBasePermutation permutation frame).backward root,
            (electionBlockTreeFixedBasePermutation permutation frame).right_inverse root⟩
        cases same
        let a' := (electionBlockTreeFixedChildStepLabels permutation frame old).backward
          (⟨permutation.forward a,ha⟩)
        let b' := (electionBlockTreeFixedChildStepLabels permutation frame old).backward
          (⟨permutation.forward b,hb⟩)
        have original := (fixed.2 old a' b').mpr (by
          simpa only [a',b',LabelIso.right_inverse] using edge)
        have aa : a'.val=a := permutation.left_inverse a
        have bb : b'.val=b := permutation.left_inverse b
        have kept : electionBlockTreePhysicalGraftGraph frame.physical data a'.val b'.val :=
          Or.inr ⟨old,a'.property,b'.property,original⟩
        rw [aa,bb] at kept
        exact kept

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Original whole graph/actual proper block fixed by the physical
permutation, before choosing ANY frame, graph representation or source. -/
abbrev ElectionBlockTreeOriginalFixedMarkedGraph {V : Type} (permutation : LabelIso V V) :=
  {graph : ElectionBlockTreeOriginalMarkedGraph V // PermutationInvariant permutation graph.fst.val ∧
    ∀ v,graph.snd.val v↔graph.snd.val (permutation.forward v)}

abbrev ElectionBlockTreeIndependentFixedPhysicalSource {V : Type} (permutation : LabelIso V V) :=
  Sigma (fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    {data : ElectionBlockTreePhysicalGraft frame.physical // ElectionBlockTreeGraftCovariant permutation frame data})

def electionBlockTreeFixedSourceForget {V : Type} (permutation : LabelIso V V)
    (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) : ElectionBlockTreeIndependentPhysicalSource V :=
  ⟨source.fst.physical,source.snd.val⟩

theorem election_block_tree_fixed_ENTIRE_independent_source_FORGET_injective {V : Type}
    (permutation : LabelIso V V) (first second : ElectionBlockTreeIndependentFixedPhysicalSource permutation)
    (same : electionBlockTreeFixedSourceForget permutation first=electionBlockTreeFixedSourceForget permutation second) : first=second := by
  rcases first with ⟨⟨frame,inv,cov⟩,⟨data,fixed⟩⟩
  rcases second with ⟨⟨other,otherInv,otherCov⟩,⟨otherData,otherFixed⟩⟩
  have frames := congrArg Sigma.fst same
  change frame=other at frames
  cases frames
  have graphs : data=otherData := eq_of_heq (Sigma.mk.inj same).2
  cases graphs
  rfl

noncomputable def electionBlockTreeFixedPhysicalCompile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (source : ElectionBlockTreeIndependentFixedPhysicalSource permutation) :
    ElectionBlockTreeOriginalFixedMarkedGraph permutation :=
  ⟨electionBlockTreePhysicalCompile vertices (electionBlockTreeFixedSourceForget permutation source),
    (election_block_tree_fixed_ENTIRE_union_FIXED_IFF_base_and_ALL_children_COVARIANT permutation source.fst source.snd.val).mpr
      source.snd.property,source.fst.baseInvariant⟩

noncomputable def electionBlockTreeOriginalFixedExtract {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (graph : ElectionBlockTreeOriginalFixedMarkedGraph permutation) :
    ElectionBlockTreeIndependentFixedPhysicalSource permutation := by
  let original := graph.val
  let extracted := electionBlockTreeOriginalExtract vertices original
  let frame : ElectionBlockTreeFixedPhysicalFrame permutation := {
    physical := extracted.fst
    baseInvariant := graph.property.2
    ownerCovariant := election_block_tree_fixed_ENTIRE_original_owner_COVARIANT original.fst.property.2.1 original.snd.property.1
      permutation graph.property.1 graph.property.2}
  refine ⟨frame,⟨extracted.snd,?_⟩⟩
  apply (election_block_tree_fixed_ENTIRE_union_FIXED_IFF_base_and_ALL_children_COVARIANT permutation frame extracted.snd).mp
  have relation := election_block_tree_ENTIRE_original_extract_compile_ENTIRE_graph_inverse vertices original.fst.property.1
    original.fst.property.2.1 original.fst.property.2.2 original.snd.property.1 original.snd.property.2
  change electionBlockTreePhysicalGraftGraph extracted.fst extracted.snd=original.fst.val at relation
  change PermutationInvariant permutation (electionBlockTreePhysicalGraftGraph extracted.fst extracted.snd)
  rw [relation]
  exact graph.property.1

theorem election_block_tree_fixed_ENTIRE_forget_extract_IS_original_extract {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (graph : ElectionBlockTreeOriginalFixedMarkedGraph permutation) :
    electionBlockTreeFixedSourceForget permutation (electionBlockTreeOriginalFixedExtract vertices permutation graph)=
      electionBlockTreeOriginalExtract vertices graph.val := rfl

/-- BOTH fixed WHOLE original graph/actual block and independent fixed
physical frame/graft maps. Every original graph, base, actual root and
complete child is retained; no representative fixedness is substituted. -/
noncomputable def electionBlockTreeWholeOriginalFixedMarkedSourceLabels {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso (ElectionBlockTreeIndependentFixedPhysicalSource permutation) (ElectionBlockTreeOriginalFixedMarkedGraph permutation) where
  forward := electionBlockTreeFixedPhysicalCompile vertices permutation
  backward := electionBlockTreeOriginalFixedExtract vertices permutation
  left_inverse source := by
    apply election_block_tree_fixed_ENTIRE_independent_source_FORGET_injective permutation
    rw [election_block_tree_fixed_ENTIRE_forget_extract_IS_original_extract]
    exact (electionBlockTreeWholeOriginalMarkedGraphGraftLabels vertices).left_inverse
      (electionBlockTreeFixedSourceForget permutation source)
  right_inverse graph := by
    apply Subtype.ext
    change electionBlockTreePhysicalCompile vertices (electionBlockTreeFixedSourceForget permutation
      (electionBlockTreeOriginalFixedExtract vertices permutation graph))=graph.val
    rw [election_block_tree_fixed_ENTIRE_forget_extract_IS_original_extract]
    exact (electionBlockTreeWholeOriginalMarkedGraphGraftLabels vertices).right_inverse graph.val

noncomputable def electionBlockTreeWholeChildListing {V : Type} (vertices : FiniteListing V)
    (frame : ElectionBlockTreePhysicalFrame V) (root : {v : V // frame.base v}) :=
  rootSubsetGraphListing (subtypeListing vertices (fun v => frame.owner v=root)) (fun _ => True)

/-- Literal whole original child transport uses only the actual physical
sigma on its full fibre, including its actual fixed/pinned block root. -/
noncomputable def electionBlockTreeFixedWholeChildStep {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (root : {v : V // frame.physical.base v})
    (child : RootSubsetGraph (ElectionBlockTreePhysicalFibre frame.physical root) (fun _ => True)) :=
  electionEverywhereGraphTransport (electionBlockTreeFixedChildStepLabels permutation frame root)
    (subtypeListing vertices (fun v => frame.physical.owner v=(electionBlockTreeFixedBasePermutation permutation frame).forward root)) child

abbrev ElectionBlockTreeFixedWholeChildSection {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :=
  EquivariantSection (electionBlockTreeFixedBasePermutation permutation frame)
    (fun root => RootSubsetGraph (ElectionBlockTreePhysicalFibre frame.physical root) (fun _ => True))
    (electionBlockTreeFixedWholeChildStep vertices permutation frame)

/-- BOTH fixed graft and independent actual base-fixed GRAPH / entire
covariant child GRAPH family maps. No native-state-only family occurs. -/
noncomputable def electionBlockTreeFixedGraftBaseChildSectionLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    LabelIso {data : ElectionBlockTreePhysicalGraft frame.physical // ElectionBlockTreeGraftCovariant permutation frame data}
      ((ElectionRMTOriginalPhysicalFixedGraph (electionBlockTreeFixedBasePermutation permutation frame))×
        (ElectionBlockTreeFixedWholeChildSection vertices permutation frame)) where
  forward data :=
    (⟨⟨data.val.base,data.val.baseOriginal⟩,
      (election_sp_section_ENTIRE_transport_fixed_IFF_covariance (electionBlockTreeFixedBasePermutation permutation frame) data.val.base).mpr data.property.1⟩,
      ⟨(fun root => ⟨data.val.child root,data.val.childStrong root,data.val.childLoopless root,fun r _ => data.val.childValid root r⟩),by
        intro root
        apply Subtype.ext
        funext a b
        apply propext
        have relation := data.property.2 root
          ((electionBlockTreeFixedChildStepLabels permutation frame root).backward a)
          ((electionBlockTreeFixedChildStepLabels permutation frame root).backward b)
        change data.val.child root ((electionBlockTreeFixedChildStepLabels permutation frame root).backward a)
          ((electionBlockTreeFixedChildStepLabels permutation frame root).backward b)↔
            data.val.child ((electionBlockTreeFixedBasePermutation permutation frame).forward root) a b
        simpa only [LabelIso.right_inverse] using relation⟩)
  backward pair :=
    ⟨{base := pair.fst.val.val
      baseOriginal := pair.fst.val.property
      child root := (pair.snd.val root).val
      childLoopless root := (pair.snd.val root).property.2.1
      childStrong root := (pair.snd.val root).property.1
      childValid root r := (pair.snd.val root).property.2.2 r True.intro},
      (election_sp_section_ENTIRE_transport_fixed_IFF_covariance (electionBlockTreeFixedBasePermutation permutation frame) pair.fst.val.val).mp pair.fst.property,
      by
        intro root a b
        have same := congrArg Subtype.val (pair.snd.property root)
        have coordinates := congrArg (fun H => H
          ((electionBlockTreeFixedChildStepLabels permutation frame root).forward a)
          ((electionBlockTreeFixedChildStepLabels permutation frame root).forward b)) same
        exact ((transportedRelationIso (electionBlockTreeFixedChildStepLabels permutation frame root) (pair.snd.val root).val).edge_iff a b).trans
          (Iff.of_eq coordinates)⟩
  left_inverse data := Subtype.ext (election_block_tree_ENTIRE_independent_graft_ext _ _ rfl rfl)
  right_inverse pair := Prod.ext (Subtype.ext (Subtype.ext rfl)) (Subtype.ext (funext (fun _ => Subtype.ext rfl)))

noncomputable def electionBlockTreeFixedWholeChildSectionListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    FiniteListing (ElectionBlockTreeFixedWholeChildSection vertices permutation frame) :=
  equivariantSectionListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)
    (fun root => RootSubsetGraph (ElectionBlockTreePhysicalFibre frame.physical root) (fun _ => True))
    (electionBlockTreeWholeChildListing vertices frame.physical)
    (electionBlockTreeFixedWholeChildStep vertices permutation frame)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Physical transport of WHOLE all-valid strong graphs, with BOTH
directions and every original loop/strong/all-root premise retained. -/
noncomputable def electionBlockTreeWholeGraphActionLabels {U W : Type}
    (source : FiniteListing U) (target : FiniteListing W) (labels : LabelIso U W) :
    LabelIso (RootSubsetGraph U (fun _ => True)) (RootSubsetGraph W (fun _ => True)) where
  forward := electionEverywhereGraphTransport labels target
  backward := electionEverywhereGraphTransport labels.symm source
  left_inverse graph := Subtype.ext (transported_relation_roundtrip labels graph.val)
  right_inverse graph := Subtype.ext (transported_relation_roundtrip labels.symm graph.val)

theorem election_block_tree_return_ENTIRE_whole_graph_action_identity {U : Type}
    (vertices : FiniteListing U) (graph : RootSubsetGraph U (fun _ => True)) :
    electionEverywhereGraphTransport (LabelIso.identity U) vertices graph=graph := Subtype.ext rfl

theorem election_block_tree_return_ENTIRE_whole_graph_action_comp {U W Z : Type}
    (middle : FiniteListing W) (target : FiniteListing Z) (first : LabelIso U W) (last : LabelIso W Z)
    (graph : RootSubsetGraph U (fun _ => True)) :
    electionEverywhereGraphTransport last target (electionEverywhereGraphTransport first middle graph)=
      electionEverywhereGraphTransport (first.trans last) target graph := Subtype.ext rfl

theorem election_block_tree_return_ENTIRE_whole_graph_fibre_equality_HEq {I : Type}
    (cells : I→Type) (vertices : ∀ i,FiniteListing (cells i)) {a b : I} (same : a=b)
    (graph : RootSubsetGraph (cells a) (fun _ => True)) :
    HEq (electionEverywhereGraphTransport (fiberEqualityLabels cells same) (vertices b) graph) graph := by
  cases same
  exact heq_of_eq (election_block_tree_return_ENTIRE_whole_graph_action_identity (vertices a) graph)

abbrev ElectionBlockTreeWholeGraphOrbitSection {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (vertices : ∀ i,FiniteListing (cells i))
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) (orbit : PermutationOrbit slots) :=
  EquivariantSection (cyclicPermutation (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_positive indices slots orbit))
    (fun k => RootSubsetGraph (cells ((electionRMTGammaSlotCycleLabels indices slots).forward ⟨orbit,k⟩)) (fun _ => True))
    (fun k => reindexedSectionStep (electionRMTGammaSlotCycleLabels indices slots)
      (cyclicAtlasPermutation (finiteOrbitPeriod indices slots) (finite_orbit_period_positive indices slots)) slots
      (finite_orbit_coordinates_vertex_commutes indices slots)
      (fun i => RootSubsetGraph (cells i) (fun _ => True))
      (fun i => electionEverywhereGraphTransport (labels i) (vertices (slots.forward i))) ⟨orbit,k⟩)

/-- ONE whole ORIGINAL graph on the returned FULL physical child
population, fixed by the actual accumulated permutation. -/
abbrev ElectionBlockTreeActualReturnedWholeGraph {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) (orbit : PermutationOrbit slots) :=
  {graph : RootSubsetGraph (cells (permutationOrbitRepresentative slots orbit)) (fun _ => True) //
    transportedRelation (electionRMTGammaOrbitReturnPrivateLabels indices slots cells labels orbit) graph.val=graph.val}

/-- BOTH complete one-orbit child GRAPH-family/ONE actual returned
original GRAPH maps, with genuine accumulated physical transport. -/
noncomputable def electionBlockTreeWholeGraphOrbitActualReturnLabels {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type) (vertices : ∀ i,FiniteListing (cells i))
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) (orbit : PermutationOrbit slots) :
    LabelIso (ElectionBlockTreeWholeGraphOrbitSection indices slots cells vertices labels orbit)
      (ElectionBlockTreeActualReturnedWholeGraph indices slots cells labels orbit) := by
  let period := finiteOrbitPeriod indices slots orbit
  let positive := finite_orbit_period_positive indices slots orbit
  let origin := permutationOrbitRepresentative slots orbit
  let fiber := fun k : Fin period => RootSubsetGraph (cells ((electionRMTGammaSlotCycleLabels indices slots).forward ⟨orbit,k⟩)) (fun _ => True)
  let step := fun k => reindexedSectionStep (electionRMTGammaSlotCycleLabels indices slots)
    (cyclicAtlasPermutation (finiteOrbitPeriod indices slots) (finite_orbit_period_positive indices slots)) slots
    (finite_orbit_coordinates_vertex_commutes indices slots)
    (fun i => RootSubsetGraph (cells i) (fun _ => True))
    (fun i => electionEverywhereGraphTransport (labels i) (vertices (slots.forward i))) ⟨orbit,k⟩
  let power := fun n (graph : RootSubsetGraph (cells origin) (fun _ => True)) =>
    electionEverywhereGraphTransport (electionRMTGammaPowerPrivateLabels slots cells labels n origin)
      (vertices ((slots.power n).forward origin)) graph
  let chart := fun k : Fin period => electionBlockTreeWholeGraphActionLabels (vertices origin)
    (vertices ((slots.power k.val).forward origin)) (electionRMTGammaPowerPrivateLabels slots cells labels k.val origin)
  let returned := electionBlockTreeWholeGraphActionLabels (vertices origin) (vertices origin)
    (electionRMTGammaOrbitReturnPrivateLabels indices slots cells labels orbit)
  have next : ∀ k : Fin period,∀ graph : RootSubsetGraph (cells origin) (fun _ => True),
      HEq (step k ((chart k).forward graph)) (power (k.val+1) graph) := by
    intro k graph
    have cast : HEq (step k ((chart k).forward graph))
        (electionEverywhereGraphTransport (labels ((slots.power k.val).forward origin))
          (vertices (slots.forward ((slots.power k.val).forward origin))) (power k.val graph)) := by
      exact eqRec_heq (φ := fun i => RootSubsetGraph (cells i) (fun _ => True))
        (finite_orbit_coordinates_vertex_commutes indices slots ⟨orbit,k⟩).symm _
    exact cast.trans (heq_of_eq (election_block_tree_return_ENTIRE_whole_graph_action_comp _ _ _ _ graph))
  have close : ∀ graph : RootSubsetGraph (cells origin) (fun _ => True),
      HEq (returned.forward graph) (power period graph) := by
    intro graph
    have composed := election_block_tree_return_ENTIRE_whole_graph_action_comp
      (vertices ((slots.power period).forward origin)) (vertices origin)
      (electionRMTGammaPowerPrivateLabels slots cells labels period origin)
      (fiberEqualityLabels cells (finite_orbit_period_exact indices slots orbit).2.1) graph
    exact (heq_of_eq composed.symm).trans
      (election_block_tree_return_ENTIRE_whole_graph_fibre_equality_HEq cells vertices
        (finite_orbit_period_exact indices slots orbit).2.1 (power period graph))
  have zero : ∀ k : Fin period,k.val=0→∀ graph : RootSubsetGraph (cells origin) (fun _ => True),
      HEq ((chart k).forward graph) graph := by
    intro k atZero graph
    exact (dependent_values_heq (fun n => power n graph) atZero).trans
      (heq_of_eq (election_block_tree_return_ENTIRE_whole_graph_action_identity (vertices origin) graph))
  have advance : ∀ k : Fin period,k.val+1<period→∀ graph,step k ((chart k).forward graph)=
      (chart ((cyclicPermutation period positive).forward k)).forward graph := by
    intro k before graph
    have successor : ((cyclicPermutation period positive).forward k).val=k.val+1 := by
      rw [cyclic_permutation_value,Nat.mod_eq_of_lt before]
    exact eq_of_heq ((next k graph).trans (dependent_values_heq (fun n => power n graph) successor.symm))
  have wrap : ∀ k : Fin period,k.val+1=period→∀ graph,step k ((chart k).forward graph)=
      (chart ((cyclicPermutation period positive).forward k)).forward (returned.forward graph) := by
    intro k last graph
    have successor : ((cyclicPermutation period positive).forward k).val=0 := by
      rw [cyclic_permutation_value,last,Nat.mod_self]
    exact eq_of_heq ((next k graph).trans ((dependent_values_heq (fun n => power n graph) last).trans
      ((close graph).symm.trans (zero _ successor (returned.forward graph)).symm)))
  exact (electionRMTGammaCyclicChartReturnLabels period positive fiber step chart returned advance wrap).trans {
    forward point := ⟨point.val,congrArg Subtype.val point.property⟩
    backward point := ⟨point.val,Subtype.ext point.property⟩
    left_inverse _ := Subtype.ext rfl
    right_inverse _ := Subtype.ext rfl}

/-- BOTH global covariant whole-child graph families / independent
ONE returned original graph per actual base orbit maps. -/
noncomputable def electionBlockTreeWholeGraphFamilyActualReturnLabels {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type) (vertices : ∀ i,FiniteListing (cells i))
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i))) :
    LabelIso (EquivariantSection slots (fun i => RootSubsetGraph (cells i) (fun _ => True))
      (fun i => electionEverywhereGraphTransport (labels i) (vertices (slots.forward i))))
      ((orbit : PermutationOrbit slots)→ElectionBlockTreeActualReturnedWholeGraph indices slots cells labels orbit) := by
  let split : LabelIso (EquivariantSection slots (fun i => RootSubsetGraph (cells i) (fun _ => True))
      (fun i => electionEverywhereGraphTransport (labels i) (vertices (slots.forward i))))
      ((orbit : PermutationOrbit slots)→ElectionBlockTreeWholeGraphOrbitSection indices slots cells vertices labels orbit) :=
    (equivariantSectionReindexLabels (electionRMTGammaSlotCycleLabels indices slots)
      (cyclicAtlasPermutation (finiteOrbitPeriod indices slots) (finite_orbit_period_positive indices slots)) slots
      (finite_orbit_coordinates_vertex_commutes indices slots)
      (fun i => RootSubsetGraph (cells i) (fun _ => True))
      (fun i => electionEverywhereGraphTransport (labels i) (vertices (slots.forward i)))).trans {
        forward family orbit := ⟨fun k => family.val ⟨orbit,k⟩,fun k => family.property ⟨orbit,k⟩⟩
        backward families := ⟨fun p => (families p.fst).val p.snd,fun p => (families p.fst).property p.snd⟩
        left_inverse _ := Subtype.ext rfl
        right_inverse _ := funext (fun _ => Subtype.ext rfl)}
  exact split.trans (dependentPiFiberwiseLabels _ _ (electionBlockTreeWholeGraphOrbitActualReturnLabels indices slots cells vertices labels))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

noncomputable def electionBlockTreeFixedChildReturnLabels {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :=
  electionRMTGammaOrbitReturnPrivateLabels (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame) (ElectionBlockTreePhysicalFibre frame.physical)
    (electionBlockTreeFixedChildStepLabels permutation frame) orbit

abbrev ElectionBlockTreeActualFixedReturnedChild {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :=
  ElectionBlockTreeActualReturnedWholeGraph (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame) (ElectionBlockTreePhysicalFibre frame.physical)
    (electionBlockTreeFixedChildStepLabels permutation frame) orbit

noncomputable def electionBlockTreeActualFixedReturnedChildListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    FiniteListing (ElectionBlockTreeActualFixedReturnedChild vertices permutation frame orbit) :=
  subtypeListing (electionBlockTreeWholeChildListing vertices frame.physical
    (permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit))
    (fun graph => transportedRelation (electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit) graph.val=graph.val)

/-- Actual original block-child return product, preserving complete
whole graph fixedness on every actual returned physical population. -/
theorem election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    finiteCardinality ⟨electionBlockTreeFixedWholeChildSectionListing vertices permutation frame⟩=
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit =>
          finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod := by
  let orbits := permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)
  let graphs := electionBlockTreeActualFixedReturnedChildListing vertices permutation frame
  let labels := electionBlockTreeWholeGraphFamilyActualReturnLabels (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame) (ElectionBlockTreePhysicalFibre frame.physical)
    (fun root => subtypeListing vertices (fun v => frame.physical.owner v=root))
    (electionBlockTreeFixedChildStepLabels permutation frame)
  exact (cardinality_bijection ⟨electionBlockTreeFixedWholeChildSectionListing vertices permutation frame⟩
    ⟨generalPiListing orbits graphs⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cardinality_pi_general orbits (fun orbit => ⟨graphs orbit⟩) ⟨generalPiListing orbits graphs⟩)

/-- EVERY prefix return coordinate is the original physical sigma
power on EVERY label of the FULL child, not only its native observation. -/
theorem election_block_tree_fixed_count_ENTIRE_EVERY_child_prefix_IS_sigma_power {V : Type}
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (n : Nat)
    (root : {v : V // frame.physical.base v}) (v : ElectionBlockTreePhysicalFibre frame.physical root) :
    ((electionRMTGammaPowerPrivateLabels (electionBlockTreeFixedBasePermutation permutation frame)
      (ElectionBlockTreePhysicalFibre frame.physical) (electionBlockTreeFixedChildStepLabels permutation frame) n root).forward v).val=
      (permutation.power n).forward v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change permutation.forward ((electionRMTGammaPowerPrivateLabels (electionBlockTreeFixedBasePermutation permutation frame)
      (ElectionBlockTreePhysicalFibre frame.physical) (electionBlockTreeFixedChildStepLabels permutation frame) n root).forward v).val=_
    rw [ih]
    rfl

theorem election_block_tree_fixed_count_ENTIRE_fibre_equality_keeps_physical_label {V : Type}
    (frame : ElectionBlockTreePhysicalFrame V) {a b : {v : V // frame.base v}} (same : a=b)
    (v : ElectionBlockTreePhysicalFibre frame a) :
    ((fiberEqualityLabels (ElectionBlockTreePhysicalFibre frame) same).forward v).val=v.val := by
  cases same
  rfl

/-- The actual full returned child permutation is LITERALLY sigma to
the genuine base-orbit period, including its canonical root label. -/
theorem election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_IS_sigma_GENUINE_period {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame))
    (v : ElectionBlockTreePhysicalFibre frame.physical (permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit)) :
    ((electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit).forward v).val=
      (permutation.power (finiteOrbitPeriod (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame) orbit)).forward v.val := by
  exact (election_block_tree_fixed_count_ENTIRE_fibre_equality_keeps_physical_label frame.physical
    (finite_orbit_period_exact (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame) orbit).2.1 _).trans
      (election_block_tree_fixed_count_ENTIRE_EVERY_child_prefix_IS_sigma_power permutation frame _ _ v)

noncomputable def electionBlockTreeFixedGraftListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    FiniteListing {data : ElectionBlockTreePhysicalGraft frame.physical // ElectionBlockTreeGraftCovariant permutation frame data} := by
  let labels := electionBlockTreeFixedGraftBaseChildSectionLabels vertices permutation frame
  let population := productListing (electionRMTOriginalPhysicalFixedGraphListing (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame)) (electionBlockTreeFixedWholeChildSectionListing vertices permutation frame)
  exact listingFromCover (population.elements.map labels.backward) (fun data =>
    List.mem_map.mpr ⟨labels.forward data,population.complete _,labels.left_inverse data⟩)

/-- COMPLETE original physical-frame coefficient: genuine numeric RMT
base count times ONE actual original fixed child graph per base orbit. -/
theorem election_block_tree_fixed_count_ENTIRE_EACH_physical_frame_IS_numeric_RMT_times_return_GRAPH_PRODUCT {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    finiteCardinality ⟨electionBlockTreeFixedGraftListing vertices permutation frame⟩=
      electionRMTNumericOriginalBlockCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
        (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit =>
          finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod := by
  let base := electionRMTOriginalPhysicalFixedGraphListing (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame)
  let children := electionBlockTreeFixedWholeChildSectionListing vertices permutation frame
  let labels := electionBlockTreeFixedGraftBaseChildSectionLabels vertices permutation frame
  have source := cardinality_bijection ⟨electionBlockTreeFixedGraftListing vertices permutation frame⟩ ⟨productListing base children⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact source.trans ((cardinality_product ⟨base⟩ ⟨children⟩ ⟨productListing base children⟩).trans
    (by rw [election_rmt_global_EULER_ENTIRE_ALL_original_fixed_BLOCK_count_IS_numeric_RMT (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame),
      election_block_tree_fixed_count_ENTIRE_child_SECTION_IS_actual_return_GRAPH_PRODUCT vertices permutation frame]))

noncomputable def electionBlockTreePhysicalFrameListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionBlockTreePhysicalFrame V) := by
  let raw := sigmaListing (predicateListing vertices.elements vertices.complete) (fun B =>
    subtypeListing (generalPiListing vertices (fun _ => subtypeListing vertices B))
      (fun owner => ∀ b : {v : V // B v},owner b.val=b))
  let build := fun data : Sigma (fun B : V→Prop => {owner : V→{v : V // B v} // ∀ b,owner b.val=b}) =>
    ({base := data.fst,owner := data.snd.val,pins := data.snd.property} : ElectionBlockTreePhysicalFrame V)
  exact listingFromCover (raw.elements.map build) (fun frame =>
    List.mem_map.mpr ⟨⟨frame.base,⟨frame.owner,frame.pins⟩⟩,raw.complete _,rfl⟩)

noncomputable def electionBlockTreeFixedPhysicalFrameListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionBlockTreeFixedPhysicalFrame permutation) := by
  let raw := subtypeListing (electionBlockTreePhysicalFrameListing vertices) (fun frame =>
    (∀ v,frame.base v↔frame.base (permutation.forward v)) ∧
      ∀ v,(frame.owner (permutation.forward v)).val=permutation.forward (frame.owner v).val)
  let build := fun data : {frame : ElectionBlockTreePhysicalFrame V //
      (∀ v,frame.base v↔frame.base (permutation.forward v)) ∧
        ∀ v,(frame.owner (permutation.forward v)).val=permutation.forward (frame.owner v).val} =>
    ({physical := data.val,baseInvariant := data.property.1,ownerCovariant := data.property.2} : ElectionBlockTreeFixedPhysicalFrame permutation)
  exact listingFromCover (raw.elements.map build) (fun frame =>
    List.mem_map.mpr ⟨⟨frame.physical,frame.baseInvariant,frame.ownerCovariant⟩,raw.complete _,rfl⟩)

noncomputable def electionBlockTreeOriginalMarkedGraphListing {V : Type} (vertices : FiniteListing V) :
    FiniteListing (ElectionBlockTreeOriginalMarkedGraph V) :=
  sigmaListing (subtypeListing (relationListing vertices.elements vertices.complete)
    (fun E => (∀ v,¬E v v) ∧ Strong E ∧ ∀ r,T1T2Collapse E r))
    (fun graph => subtypeListing (predicateListing vertices.elements vertices.complete)
      (fun B => SupportBlock graph.val B ∧ ∃ a b,B a ∧ B b ∧ a≠b))

noncomputable def electionBlockTreeOriginalFixedMarkedGraphListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionBlockTreeOriginalFixedMarkedGraph permutation) :=
  subtypeListing (electionBlockTreeOriginalMarkedGraphListing vertices) (fun graph => PermutationInvariant permutation graph.fst.val ∧
    ∀ v,graph.snd.val v↔graph.snd.val (permutation.forward v))

noncomputable def electionBlockTreeIndependentFixedPhysicalSourceListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionBlockTreeIndependentFixedPhysicalSource permutation) :=
  sigmaListing (electionBlockTreeFixedPhysicalFrameListing vertices permutation) (electionBlockTreeFixedGraftListing vertices permutation)

/-- ENTIRE original fixed graph/actual-proper-block count on EVERY
physical carrier/permutation: sum over independently fixed allocations
of the genuine numeric RMT base times the COMPLETE true returned-child
GRAPH product. This is the structural substitution count; recursive child
evaluation and numeric profile grouping remain separate joins. -/
theorem election_block_tree_fixed_count_ENTIRE_ALL_original_marked_graphs_IS_numeric_RMT_return_GRAPH_frame_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩=
      ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame =>
        electionRMTNumericOriginalBlockCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit =>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let grafts := electionBlockTreeFixedGraftListing vertices permutation
  let labels := electionBlockTreeWholeOriginalFixedMarkedSourceLabels vertices permutation
  have source := cardinality_bijection ⟨electionBlockTreeIndependentFixedPhysicalSourceListing vertices permutation⟩
    ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact source.symm.trans ((cardinality_sigma frames (fun frame => ⟨grafts frame⟩)
    ⟨electionBlockTreeIndependentFixedPhysicalSourceListing vertices permutation⟩).trans
      (congrArg List.sum (List.map_congr_left (fun frame _ =>
        election_block_tree_fixed_count_ENTIRE_EACH_physical_frame_IS_numeric_RMT_times_return_GRAPH_PRODUCT vertices permutation frame))))

/-- The restricted base action retains the actual physical sigma power
on every base label, at EVERY prefix length. -/
theorem election_block_tree_fixed_count_ENTIRE_base_power_IS_physical_sigma {V : Type}
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (n : Nat)
    (root : {v : V // frame.physical.base v}) :
    (((electionBlockTreeFixedBasePermutation permutation frame).power n).forward root).val=(permutation.power n).forward root.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change permutation.forward (((electionBlockTreeFixedBasePermutation permutation frame).power n).forward root).val=_
    rw [ih]
    rfl

/-- Every actual returned whole-child population has its SAME canonical
block root fixed. No additional choice or counted root is introduced. -/
theorem election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_fixes_original_root {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    (electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit).forward
      (electionBlockTreePhysicalRoot frame.physical (permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit))=
    electionBlockTreePhysicalRoot frame.physical (permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit) := by
  apply Subtype.ext
  rw [election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_IS_sigma_GENUINE_period]
  have period := (finite_orbit_period_exact (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame) orbit).2.1
  exact (election_block_tree_fixed_count_ENTIRE_base_power_IS_physical_sigma permutation frame _ _).symm.trans
    (congrArg Subtype.val period)

/-- Each full child of a genuine proper base omits another ACTUAL base
vertex. Its strict physical size descent is derived, never a cutoff. -/
theorem election_block_tree_fixed_count_ENTIRE_proper_base_EVERY_child_STRICTLY_smaller {V : Type}
    (vertices : FiniteListing V) (frame : ElectionBlockTreePhysicalFrame V)
    (proper : ∃ a b : {v : V // frame.base v},a≠b) (root : {v : V // frame.base v}) :
    (subtypeListing vertices (fun v => frame.owner v=root)).elements.length<vertices.elements.length := by
  obtain ⟨a,b,different⟩ := proper
  have other : ∃ other : {v : V // frame.base v},other≠root := by
    by_cases same : a=root
    · exact ⟨b,fun hit => different (same.trans hit.symm)⟩
    · exact ⟨a,same⟩
  obtain ⟨other,absent⟩ := other
  have missing : frame.owner other.val≠root := by rw [frame.pins other];exact absent
  let remainder := subtypeListing vertices (fun v => frame.owner v≠root)
  have positive : 0<remainder.elements.length := List.length_pos_of_mem (remainder.complete ⟨other.val,missing⟩)
  have split := subset_and_complement_size vertices (fun v => frame.owner v=root)
  change (subtypeListing vertices (fun v => frame.owner v=root)).elements.length+remainder.elements.length=vertices.elements.length at split
  omega

/-- EVERY potentially nonzero RMT-base term has strictly smaller full
returned child arguments. The premise is the genuine numeric base count,
so invalid one/zero-vertex base allocations contribute zero instead. -/
theorem election_block_tree_fixed_count_ENTIRE_NONZERO_numeric_RMT_base_EVERY_returned_child_STRICTLY_smaller {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (nonzero : electionRMTNumericOriginalBlockCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))≠0)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    (subtypeListing vertices (fun v => frame.physical.owner v=
      permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit)).elements.length<vertices.elements.length := by
  let bases := electionRMTOriginalPhysicalFixedGraphListing (subtypeListing vertices frame.physical.base)
    (electionBlockTreeFixedBasePermutation permutation frame)
  have count := election_rmt_global_EULER_ENTIRE_ALL_original_fixed_BLOCK_count_IS_numeric_RMT
    (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)
  have existsBase : Nonempty (ElectionRMTOriginalPhysicalFixedGraph (electionBlockTreeFixedBasePermutation permutation frame)) := by
    cases same : bases.elements with
    | nil =>
      have zero : finiteCardinality ⟨bases⟩=0 := (cardinality_from_listing ⟨bases⟩ bases).trans (by rw [same];rfl)
      exact False.elim (nonzero (count.symm.trans zero))
    | cons graph tail => exact ⟨graph⟩
  obtain ⟨base⟩ := existsBase
  exact election_block_tree_fixed_count_ENTIRE_proper_base_EVERY_child_STRICTLY_smaller vertices frame.physical base.val.property.2 _

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The exact private return profile is the FULL actual child return
inventory with ONE actual canonical fixed root removed, at ALL lengths. -/
noncomputable def electionBlockTreeReturnedChildPrivateProfile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) : NumericCycleProfile :=
  numericCycleProfileRemoveUnit (actualPermutationNumericProfile
    (subtypeListing vertices (fun v => frame.physical.owner v=
      permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit))
    (electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit))

/-- Every actual returned whole child graph reduces to the SAME true
rooted all-valid graph primitive already bound to literal F(C), without
choosing an extra root or introducing a fixed-point multiplicity. -/
theorem election_block_tree_child_source_ENTIRE_actual_returned_GRAPH_count_IS_true_rooted_private_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩=
      electionNumericRootedAllValidFixedNumber (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit) := by
  let root := permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit
  let population := subtypeListing vertices (fun v => frame.physical.owner v=root)
  let action := electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit
  let graphs := subtypeListing (rootSubsetGraphListing population (fun _ => True))
    (fun graph => PermutationInvariant action graph.val)
  let labels : LabelIso (ElectionBlockTreeActualFixedReturnedChild vertices permutation frame orbit)
      {graph : RootSubsetGraph (ElectionBlockTreePhysicalFibre frame.physical root) (fun _ => True) // PermutationInvariant action graph.val} := {
    forward graph := ⟨graph.val,(election_sp_section_ENTIRE_transport_fixed_IFF_covariance action graph.val.val).mp graph.property⟩
    backward graph := ⟨graph.val,(election_sp_section_ENTIRE_transport_fixed_IFF_covariance action graph.val.val).mpr graph.property⟩
    left_inverse _ := Subtype.ext rfl
    right_inverse _ := Subtype.ext rfl}
  have counted := cardinality_bijection ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩ ⟨graphs⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have original := election_all_valid_ENTIRE_original_fixed_vertex_numeric_derived population action
    (actualPermutationNumericProfile population action) rfl (electionBlockTreePhysicalRoot frame.physical root)
    (election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_fixes_original_root vertices permutation frame orbit)
  exact counted.trans original

/-- The profile is literally the original full returned population
minus its actual root, not a formal fixed-point deletion assumption. -/
theorem election_block_tree_child_source_ENTIRE_private_profile_IS_actual_root_complement {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    let root := permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit
    let population := subtypeListing vertices (fun v => frame.physical.owner v=root)
    let action := electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit
    PermutationOrbitInventory (subtypeListing population (fun v => v≠electionBlockTreePhysicalRoot frame.physical root))
      (fixedRootComplementPermutation action (electionBlockTreePhysicalRoot frame.physical root)
        (election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_fixes_original_root vertices permutation frame orbit))=
      (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit).multiplicity :=
  numeric_unit_cycle_removal_complement_profile _ _ _ rfl _
    (election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_fixes_original_root vertices permutation frame orbit)

/-- EVERY source child argument fits the ORIGINAL parent order minus
ONE, even on invalid small-base frames. No zero-weight short circuit or
desired grammar is assumed to justify these literal source calls. -/
theorem election_block_tree_child_source_ENTIRE_EVERY_private_call_fits_parent_MINUS_ONE {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    numericCycleProfileWeight (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit)≤vertices.elements.length-1 := by
  let root := permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit
  let population := subtypeListing vertices (fun v => frame.physical.owner v=root)
  let action := electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit
  have weight := numeric_unit_cycle_removal_weight_model population action (actualPermutationNumericProfile population action) rfl
    (electionBlockTreePhysicalRoot frame.physical root)
    (election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_fixes_original_root vertices permutation frame orbit)
  rw [actual_permutation_numeric_profile_weight population action] at weight
  have split := subset_and_complement_size vertices (fun v => frame.physical.owner v=root)
  change numericCycleProfileWeight (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit)=population.elements.length-1 at weight
  change population.elements.length+_=vertices.elements.length at split
  omega

/-- Exact native integer extraction from the ACTUAL literal rooted
source table; this is a getter adapter, not a new production body. -/
def electionBlockTreeRootedSourceCount (bound : Nat) (profile : NumericCycleProfile) : Nat :=
  (electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile)*
    (numericCycleCentralizerFactor profile : Rat)).floor.toNat

theorem election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles (bound : Nat) (profile : NumericCycleProfile) :
    electionBlockTreeRootedSourceCount bound profile=
      if numericCycleProfileWeight profile≤bound then electionNumericRootedAllValidFixedNumber profile else 0 := by
  unfold electionBlockTreeRootedSourceCount
  rw [election_original_rooted_ENTIRE_actual_source_result_count]
  by_cases within : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    unfold electionOriginalRootedCycleCoefficient
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),
      Rat.floor_intCast,Int.toNat_natCast]
  · rw [ite_eq_right within,ite_eq_right within,Rat.zero_mul]
    rfl

/-- ENTIRE actual returned original child GRAPH count is evaluated by
the actual literal rooted source at parent-minus-one cutoff. -/
theorem election_block_tree_child_source_ENTIRE_actual_returned_GRAPH_IS_literal_source_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩=
      electionBlockTreeRootedSourceCount (vertices.elements.length-1) (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit) := by
  rw [election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles,
    ite_eq_left (election_block_tree_child_source_ENTIRE_EVERY_private_call_fits_parent_MINUS_ONE vertices permutation frame orbit)]
  exact election_block_tree_child_source_ENTIRE_actual_returned_GRAPH_count_IS_true_rooted_private_profile vertices permutation frame orbit

/-- Native integer extraction from the ACTUAL shared rooted-source
cache reply, retaining the source's exact cold/hit/grow/query semantics. -/
def electionBlockTreeRootedCachedCount (state : ElectionRootedCycleCache) (bound : Nat) (profile : NumericCycleProfile) : Nat :=
  (electionRationalCycleGet (electionRootedCycleCacheQuery state bound).value (unrestrictedCycleProfileWord profile)*
    (numericCycleCentralizerFactor profile : Rat)).floor.toNat

theorem election_block_tree_child_source_ENTIRE_actual_cached_rooted_getter_ALL_profiles
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedCycleCacheCanonical state) (bound : Nat) (profile : NumericCycleProfile) :
    electionBlockTreeRootedCachedCount state bound profile=
      if numericCycleProfileWeight profile≤bound then electionNumericRootedAllValidFixedNumber profile else 0 := by
  unfold electionBlockTreeRootedCachedCount
  rw [election_rooted_cache_ENTIRE_query_actual_original_graph_get state canonical bound profile]
  by_cases within : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    unfold electionOriginalRootedCycleCoefficient
    rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),
      Rat.floor_intCast,Int.toNat_natCast]
  · rw [ite_eq_right within,ite_eq_right within,Rat.zero_mul]
    rfl

theorem election_block_tree_child_source_ENTIRE_EVERY_actual_returned_GRAPH_IS_shared_cached_source {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame))
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedCycleCacheCanonical state) :
    finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩=
      electionBlockTreeRootedCachedCount state (vertices.elements.length-1) (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit) := by
  rw [election_block_tree_child_source_ENTIRE_actual_cached_rooted_getter_ALL_profiles state canonical,
    ite_eq_left (election_block_tree_child_source_ENTIRE_EVERY_private_call_fits_parent_MINUS_ONE vertices permutation frame orbit)]
  exact election_block_tree_child_source_ENTIRE_actual_returned_GRAPH_count_IS_true_rooted_private_profile vertices permutation frame orbit

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Explicit derived fixed-substitution evaluator. Its base is the
genuine numeric RMT formula and EVERY child is an ACTUAL literal rooted
F(C) source getter. It never enumerates original graph relations. -/
noncomputable def electionBlockTreeFixedMarkedLiteralSourceCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  ((electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements.map (fun frame =>
    electionRMTNumericOriginalBlockCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
    ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit =>
        electionBlockTreeRootedSourceCount (vertices.elements.length-1)
          (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit))).prod)).sum

/-- ENTIRE original fixed graph/actual-proper-block stock is evaluated
by the numeric RMT base and actual literal rooted-source child calls,
including ALL physical allocations, actual periods and zero terms. -/
theorem election_block_tree_source_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_actual_rooted_SOURCE_frame_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩=
      electionBlockTreeFixedMarkedLiteralSourceCount vertices permutation := by
  refine (election_block_tree_fixed_count_ENTIRE_ALL_original_marked_graphs_IS_numeric_RMT_return_GRAPH_frame_SUM vertices permutation).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply congrArg (fun count => electionRMTNumericOriginalBlockCount
    (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*count)
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_block_tree_child_source_ENTIRE_actual_returned_GRAPH_IS_literal_source_count vertices permutation frame orbit

/-- Sequential shared-cache execution of the derived whole-child
product. EVERY step is the protected ACTUAL rooted cache query, followed
by its exact source getter, centralizer multiplication and integer read. -/
noncomputable def electionBlockTreeChildSourceCacheRun {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    List (PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame))→ElectionRootedCycleCache→Nat→ElectionRootedCycleCache×Nat
  | [],state,value => (state,value)
  | orbit::rest,state,value =>
      let reply := electionRootedCycleCacheQuery state (vertices.elements.length-1)
      electionBlockTreeChildSourceCacheRun vertices permutation frame rest reply.cache
        (value*electionBlockTreeRootedCachedCount state (vertices.elements.length-1)
          (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit))

/-- Entire sequential child fold preserves the ACTUAL cache-state
invariant and computes the complete true returned-original-GRAPH product
from ANY prior actual source cache state, without correctness assumptions
on lookups or warm contents. -/
theorem election_block_tree_source_ENTIRE_actual_child_cache_fold_original_GRAPH_product {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbits : List (PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)))
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedCycleCacheCanonical state) (value : Nat) :
    ElectionRootedCycleCacheCanonical (electionBlockTreeChildSourceCacheRun vertices permutation frame orbits state value).fst ∧
      (electionBlockTreeChildSourceCacheRun vertices permutation frame orbits state value).snd=
        value*(orbits.map (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod := by
  induction orbits generalizing state value with
  | nil => exact ⟨canonical,(Nat.mul_one value).symm⟩
  | cons orbit rest ih =>
    have next := election_rooted_cache_ENTIRE_query_preserves_actual_source_state state canonical (vertices.elements.length-1)
    have tail := ih (electionRootedCycleCacheQuery state (vertices.elements.length-1)).cache next
      (value*electionBlockTreeRootedCachedCount state (vertices.elements.length-1)
        (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit))
    refine ⟨tail.1,tail.2.trans ?_⟩
    rw [←election_block_tree_child_source_ENTIRE_EVERY_actual_returned_GRAPH_IS_shared_cached_source vertices permutation frame orbit state canonical]
    simp only [List.map_cons,List.prod_cons,Nat.mul_assoc]

noncomputable def electionBlockTreeEntireChildSourceCacheRun {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (state : ElectionRootedCycleCache) :=
  electionBlockTreeChildSourceCacheRun vertices permutation frame
    (permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements state 1

theorem election_block_tree_source_ENTIRE_actual_whole_child_cache_original_GRAPH_product {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedCycleCacheCanonical state) :
    ElectionRootedCycleCacheCanonical (electionBlockTreeEntireChildSourceCacheRun vertices permutation frame state).fst ∧
      (electionBlockTreeEntireChildSourceCacheRun vertices permutation frame state).snd=
        ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit =>
            finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod := by
  have full := election_block_tree_source_ENTIRE_actual_child_cache_fold_original_GRAPH_product vertices permutation frame
    (permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements state canonical 1
  exact ⟨full.1,(by simpa only [electionBlockTreeEntireChildSourceCacheRun,Nat.one_mul] using full.2)⟩

/-- Derived physical frame evaluator with ONE shared ACTUAL rooted
cache across ALL child calls and ALL frames, preserving literal query
state transitions. The independently proved base is evaluated numerically. -/
noncomputable def electionBlockTreePhysicalFrameSourceCacheRun {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : List (ElectionBlockTreeFixedPhysicalFrame permutation)→ElectionRootedCycleCache→Nat→ElectionRootedCycleCache×Nat
  | [],state,total => (state,total)
  | frame::rest,state,total =>
      let children := electionBlockTreeEntireChildSourceCacheRun vertices permutation frame state
      electionBlockTreePhysicalFrameSourceCacheRun vertices permutation rest children.fst
        (total+electionRMTNumericOriginalBlockCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
          (electionBlockTreeFixedBasePermutation permutation frame))*children.snd)

theorem election_block_tree_source_ENTIRE_actual_frame_cache_fold_original_GRAPH_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frames : List (ElectionBlockTreeFixedPhysicalFrame permutation))
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedCycleCacheCanonical state) (total : Nat) :
    ElectionRootedCycleCacheCanonical (electionBlockTreePhysicalFrameSourceCacheRun vertices permutation frames state total).fst ∧
      (electionBlockTreePhysicalFrameSourceCacheRun vertices permutation frames state total).snd=
        total+(frames.map (fun frame => electionRMTNumericOriginalBlockCount
          (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame))*
          ((permutationOrbitListing (subtypeListing vertices frame.physical.base)
            (electionBlockTreeFixedBasePermutation permutation frame)).elements.map (fun orbit =>
              finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod)).sum := by
  induction frames generalizing state total with
  | nil => exact ⟨canonical,(Nat.add_zero total).symm⟩
  | cons frame rest ih =>
    have children := election_block_tree_source_ENTIRE_actual_whole_child_cache_original_GRAPH_product vertices permutation frame state canonical
    have tail := ih (electionBlockTreeEntireChildSourceCacheRun vertices permutation frame state).fst children.1
      (total+electionRMTNumericOriginalBlockCount
        (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame))*
        (electionBlockTreeEntireChildSourceCacheRun vertices permutation frame state).snd)
    refine ⟨tail.1,tail.2.trans ?_⟩
    rw [children.2]
    simp only [List.map_cons,List.sum_cons,Nat.add_assoc]

noncomputable def electionBlockTreeEntireMarkedSourceCacheRun {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (state : ElectionRootedCycleCache) : ElectionRootedCycleCache×Nat :=
  electionBlockTreePhysicalFrameSourceCacheRun vertices permutation (electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements state 0

/-- End-to-end ENTIRE original fixed graph/actual-block count through
the explicit numeric RMT base and sequential shared ACTUAL rooted source
cache calls at parent-minus-one. Source loop producers, complete F/C
getters, arbitrary actual prior cache states, integer normalization and
ALL independent populations remain joined. Profile grouping and the
remaining unmarked block-tree/whole original PROGRAM are separate gates. -/
theorem election_block_tree_source_ENTIRE_WHOLE_shared_actual_cache_run_original_fixed_GRAPH_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (state : ElectionRootedCycleCache)
    (canonical : ElectionRootedCycleCacheCanonical state) :
    ElectionRootedCycleCacheCanonical (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation state).fst ∧
      (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation state).snd=
        finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩ := by
  have full := election_block_tree_source_ENTIRE_actual_frame_cache_fold_original_GRAPH_SUM vertices permutation
    (electionBlockTreeFixedPhysicalFrameListing vertices permutation).elements state canonical 0
  refine ⟨full.1,full.2.trans ?_⟩
  rw [Nat.zero_add]
  exact (election_block_tree_fixed_count_ENTIRE_ALL_original_marked_graphs_IS_numeric_RMT_return_GRAPH_frame_SUM vertices permutation).symm

theorem election_block_tree_source_ENTIRE_WHOLE_shared_actual_cache_run_IS_literal_frame_evaluator {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (state : ElectionRootedCycleCache)
    (canonical : ElectionRootedCycleCacheCanonical state) :
    (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation state).snd=
      electionBlockTreeFixedMarkedLiteralSourceCount vertices permutation :=
  (election_block_tree_source_ENTIRE_WHOLE_shared_actual_cache_run_original_fixed_GRAPH_count vertices permutation state canonical).2.trans
    (election_block_tree_source_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_actual_rooted_SOURCE_frame_SUM vertices permutation)

/-- After EVERY actual mixed rooted-cache history, the sequential
physical substitution adapter returns the full original marked graph
count. The input cache invariant is DERIVED from the literal history. -/
theorem election_block_tree_source_ENTIRE_ALL_actual_prior_histories_WHOLE_original_fixed_GRAPH_count {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (requests : List Nat) :
    ElectionRootedCycleCacheCanonical
      (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation (electionRootedCycleCacheHistory requests)).fst ∧
    (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation (electionRootedCycleCacheHistory requests)).snd=
      finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩ :=
  election_block_tree_source_ENTIRE_WHOLE_shared_actual_cache_run_original_fixed_GRAPH_count vertices permutation
    (electionRootedCycleCacheHistory requests) (election_rooted_cache_ENTIRE_ALL_histories_actual_source_state requests)

/-- Actual normalized source extraction depends only on the complete
private inventory, including different unused numeric profile bounds. -/
theorem election_block_tree_child_source_ENTIRE_literal_source_getter_inventory_invariant
    (bound : Nat) (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionBlockTreeRootedSourceCount bound first=electionBlockTreeRootedSourceCount bound second := by
  rw [election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles,
    election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles,
    election_rmt_original_R_ENTIRE_profile_inventory_same_actual_weight first second same]
  by_cases within : numericCycleProfileWeight second≤bound
  · rw [ite_eq_left within,ite_eq_left within]
    exact election_numeric_rooted_all_valid_ENTIRE_profile_invariant first second same
  · rw [ite_eq_right within,ite_eq_right within]

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionBlockTreePrivatePermutation {V : Type} (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :=
  invariantSubsetPermutation permutation (complementInvariantPredicate permutation ⟨frame.physical.base,frame.baseInvariant⟩)

def electionBlockTreeActualPrivateOwner {V : Type} (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :
    ElectionSPActualEquivariantFunction (electionBlockTreePrivatePermutation permutation frame)
      (electionBlockTreeFixedBasePermutation permutation frame) :=
  ⟨fun v => frame.physical.owner v.val,fun v => Subtype.ext (frame.ownerCovariant v.val)⟩

/-- BOTH actual private owner fibre / actual whole-child root-complement
maps, fixing EVERY original private physical coordinate. -/
def electionBlockTreePrivateOwnerChildComplementLabels {V : Type} (permutation : LabelIso V V)
    (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (root : {v : V // frame.physical.base v}) :
    LabelIso (ElectionSPActualFunctionFiber (electionBlockTreePrivatePermutation permutation frame)
      (electionBlockTreeFixedBasePermutation permutation frame) (electionBlockTreeActualPrivateOwner permutation frame) root)
      {v : ElectionBlockTreePhysicalFibre frame.physical root // v≠electionBlockTreePhysicalRoot frame.physical root} where
  forward v := ⟨⟨v.val.val,v.property⟩,by
    intro same
    have actual : v.val.val=root.val := congrArg (fun p : ElectionBlockTreePhysicalFibre frame.physical root => p.val) same
    exact v.val.property (actual.symm ▸ root.property)⟩
  backward v := ⟨⟨v.val.val,by
    intro member
    have atBase := frame.physical.pins ⟨v.val.val,member⟩
    have same : (⟨v.val.val,member⟩ : {v : V // frame.physical.base v})=root := atBase.symm.trans v.val.property
    exact v.property (Subtype.ext (congrArg (fun r : {v : V // frame.physical.base v} => r.val) same))⟩,v.val.property⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

theorem election_block_tree_histogram_ENTIRE_private_power_keeps_original_sigma {V : Type}
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) (n : Nat)
    (v : {v : V // ¬frame.physical.base v}) :
    (((electionBlockTreePrivatePermutation permutation frame).power n).forward v).val=(permutation.power n).forward v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change permutation.forward (((electionBlockTreePrivatePermutation permutation frame).power n).forward v).val=_
    rw [ih]
    rfl

/-- The SAME original sigma^period acts on the independent private
owner fibre and the actual returned whole-child root complement. -/
theorem election_block_tree_histogram_ENTIRE_private_owner_return_commutes_actual_child_complement {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame))
    (v : ElectionSPActualFunctionFiber (electionBlockTreePrivatePermutation permutation frame)
      (electionBlockTreeFixedBasePermutation permutation frame) (electionBlockTreeActualPrivateOwner permutation frame)
      (permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit)) :
    let root := permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit
    let period := finiteOrbitPeriod (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame) orbit
    let returns := (finite_orbit_period_exact (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame) orbit).2.1
    (electionBlockTreePrivateOwnerChildComplementLabels permutation frame root).forward
      ((electionSPActualFunctionFiberReturn (electionBlockTreePrivatePermutation permutation frame)
        (electionBlockTreeFixedBasePermutation permutation frame) (electionBlockTreeActualPrivateOwner permutation frame) root period returns).forward v)=
    (fixedRootComplementPermutation (electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit)
      (electionBlockTreePhysicalRoot frame.physical root)
      (election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_fixes_original_root vertices permutation frame orbit)).forward
        ((electionBlockTreePrivateOwnerChildComplementLabels permutation frame root).forward v) := by
  dsimp only
  apply Subtype.ext
  apply Subtype.ext
  exact (election_block_tree_histogram_ENTIRE_private_power_keeps_original_sigma permutation frame _ v.val).trans
    (election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_IS_sigma_GENUINE_period vertices permutation frame orbit
      ⟨v.val.val,v.property⟩).symm

noncomputable def electionBlockTreePrivateOwnerMatrix {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation) :=
  electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬frame.physical.base v))
    (electionBlockTreePrivatePermutation permutation frame) (electionBlockTreeFixedBasePermutation permutation frame)
    (electionBlockTreeActualPrivateOwner permutation frame)

/-- Pure unrestricted private matrix column for one genuine base orbit.
No graph, decoded owner or realization premise is stored in this profile. -/
noncomputable def electionBlockTreePrivateMatrixColumnProfile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (matrix : ElectionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬frame.physical.base v))
      (electionBlockTreePrivatePermutation permutation frame) (electionBlockTreeFixedBasePermutation permutation frame))
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) : NumericCycleProfile :=
  electionRMTUnrestrictedOwnerHistogramColumnProfile (subtypeListing vertices (fun v => ¬frame.physical.base v))
    (electionBlockTreePrivatePermutation permutation frame) (electionBlockTreeFixedBasePermutation permutation frame) matrix
    (permutationOrbitOf (electionBlockTreeFixedBasePermutation permutation frame)
      (permutationOrbitRepresentative (electionBlockTreeFixedBasePermutation permutation frame) orbit))
    (finiteOrbitPeriod (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame) orbit)
    (finite_orbit_period_positive (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame) orbit)

/-- ALL natural-length child source multiplicities are the exact
unrestricted private-owner matrix column, including zero/outside lengths
and empty private fibres. The unused profile bounds may differ. -/
theorem election_block_tree_histogram_ENTIRE_actual_child_SOURCE_private_profile_IS_unrestricted_MATRIX_column {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    (electionBlockTreeReturnedChildPrivateProfile vertices permutation frame orbit).multiplicity=
      (electionBlockTreePrivateMatrixColumnProfile vertices permutation frame (electionBlockTreePrivateOwnerMatrix vertices permutation frame) orbit).multiplicity := by
  let remaining := subtypeListing vertices (fun v => ¬frame.physical.base v)
  let source := electionBlockTreePrivatePermutation permutation frame
  let target := electionBlockTreeFixedBasePermutation permutation frame
  let owner := electionBlockTreeActualPrivateOwner permutation frame
  let root := permutationOrbitRepresentative target orbit
  let period := finiteOrbitPeriod (subtypeListing vertices frame.physical.base) target orbit
  let exactTarget := finite_orbit_period_exact (subtypeListing vertices frame.physical.base) target orbit
  let points := electionSPActualFunctionFiberListing remaining source target owner root
  let whole := subtypeListing vertices (fun v => frame.physical.owner v=root)
  let labels := electionBlockTreePrivateOwnerChildComplementLabels permutation frame root
  have moved := permutation_orbit_inventory_relabel points
    (subtypeListing whole (fun v => v≠electionBlockTreePhysicalRoot frame.physical root)) labels
    (electionSPActualFunctionFiberReturn source target owner root period exactTarget.2.1)
    (fixedRootComplementPermutation (electionBlockTreeFixedChildReturnLabels vertices permutation frame orbit)
      (electionBlockTreePhysicalRoot frame.physical root)
      (election_block_tree_fixed_count_ENTIRE_actual_child_RETURN_fixes_original_root vertices permutation frame orbit))
    (election_block_tree_histogram_ENTIRE_private_owner_return_commutes_actual_child_complement vertices permutation frame orbit)
  have histogram : PermutationOrbitInventory points
      (electionSPActualFunctionFiberReturn source target owner root period exactTarget.2.1)=
      (electionSPActualOwnerHistogramReturnProfile remaining source target owner root period exactTarget).multiplicity :=
    funext (election_sp_owner_histogram_ENTIRE_actual_returned_inventory_IS_histogram_column remaining source target owner root period exactTarget)
  have column := congrArg NumericCycleProfile.multiplicity
    (election_rmt_literal_matrix_ENTIRE_actual_owner_return_profile_IS_numeric_MATRIX_column remaining source target owner root period exactTarget)
  have actual := election_block_tree_child_source_ENTIRE_private_profile_IS_actual_root_complement vertices permutation frame orbit
  exact actual.symm.trans (moved.symm.trans (histogram.trans column))

/-- The ACTUAL literal child source getter depends only on that numeric
matrix column. This binds each whole physical child count to a graph-free
histogram argument while preserving the actual parent-minus-one cutoff. -/
theorem election_block_tree_histogram_ENTIRE_actual_child_GRAPH_count_IS_literal_SOURCE_MATRIX_column {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (frame : ElectionBlockTreeFixedPhysicalFrame permutation)
    (orbit : PermutationOrbit (electionBlockTreeFixedBasePermutation permutation frame)) :
    finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩=
      electionBlockTreeRootedSourceCount (vertices.elements.length-1)
        (electionBlockTreePrivateMatrixColumnProfile vertices permutation frame (electionBlockTreePrivateOwnerMatrix vertices permutation frame) orbit) :=
  (election_block_tree_child_source_ENTIRE_actual_returned_GRAPH_IS_literal_source_count vertices permutation frame orbit).trans
    (election_block_tree_child_source_ENTIRE_literal_source_getter_inventory_invariant _ _ _
      (election_block_tree_histogram_ENTIRE_actual_child_SOURCE_private_profile_IS_unrestricted_MATRIX_column vertices permutation frame orbit))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

def electionBlockTreeSelectedPrivatePermutation {V : Type} (permutation : LabelIso V V)
    (base : InvariantPredicate permutation) :=
  invariantSubsetPermutation permutation (complementInvariantPredicate permutation base)

abbrev ElectionBlockTreeSelectedPrivateOwner {V : Type} (permutation : LabelIso V V)
    (base : InvariantPredicate permutation) :=
  ElectionSPActualEquivariantFunction (electionBlockTreeSelectedPrivatePermutation permutation base)
    (invariantSubsetPermutation permutation base)

abbrev ElectionBlockTreeIndependentBasePrivateOwners {V : Type} (permutation : LabelIso V V) :=
  Sigma (fun base : InvariantPredicate permutation => ElectionBlockTreeSelectedPrivateOwner permutation base)

/-- Independent private owner function extended by the REQUIRED literal
base pins. No original graph, source decoder or chosen frame occurs. -/
noncomputable def electionBlockTreeSelectedOwnerPhysicalFrame {V : Type} (permutation : LabelIso V V)
    (base : InvariantPredicate permutation) (owner : ElectionBlockTreeSelectedPrivateOwner permutation base) :
    ElectionBlockTreeFixedPhysicalFrame permutation where
  physical := {
    base := base.val
    owner v := if member : base.val v then ⟨v,member⟩ else owner.val ⟨v,member⟩
    pins b := by rw [dite_eq_left b.property]}
  baseInvariant := base.property
  ownerCovariant v := by
    by_cases member : base.val v
    · have next := (base.property v).mp member
      simp only [dite_eq_left member,dite_eq_left next]
    · have next : ¬base.val (permutation.forward v) := fun hit => member ((base.property v).mpr hit)
      have actual := congrArg Subtype.val (owner.property ⟨v,member⟩)
      change (owner.val ⟨permutation.forward v,next⟩).val=permutation.forward (owner.val ⟨v,member⟩).val at actual
      simpa only [dite_eq_right member,dite_eq_right next] using actual

theorem election_block_tree_histogram_ENTIRE_fixed_physical_frame_ext {V : Type}
    (permutation : LabelIso V V) (first second : ElectionBlockTreeFixedPhysicalFrame permutation)
    (bases : first.physical.base=second.physical.base)
    (owners : ∀ v,(first.physical.owner v).val=(second.physical.owner v).val) : first=second := by
  rcases first with ⟨⟨B,owner,pins⟩,inv,cov⟩
  rcases second with ⟨⟨C,otherOwner,otherPins⟩,otherInv,otherCov⟩
  change B=C at bases
  cases bases
  have same : owner=otherOwner := funext (fun v => Subtype.ext (owners v))
  cases same
  rfl

theorem election_block_tree_histogram_ENTIRE_reconstructed_frame_private_owner_IS_independent {V : Type}
    (permutation : LabelIso V V) (base : InvariantPredicate permutation)
    (owner : ElectionBlockTreeSelectedPrivateOwner permutation base) :
    electionBlockTreeActualPrivateOwner permutation (electionBlockTreeSelectedOwnerPhysicalFrame permutation base owner)=owner := by
  apply Subtype.ext
  funext v
  change (if member : base.val v.val then ⟨v.val,member⟩ else owner.val ⟨v.val,member⟩)=owner.val v
  have outside : ¬base.val v.val := v.property
  exact dite_eq_right outside


/-- BOTH fixed physical allocations / independent invariant BASE and
complete actual private equivariant owner-function maps. Every original
base pin and every physical private label is recovered in BOTH directions. -/
noncomputable def electionBlockTreeFixedFrameBasePrivateOwnerLabels {V : Type} (permutation : LabelIso V V) :
    LabelIso (ElectionBlockTreeFixedPhysicalFrame permutation) (ElectionBlockTreeIndependentBasePrivateOwners permutation) where
  forward frame := ⟨⟨frame.physical.base,frame.baseInvariant⟩,electionBlockTreeActualPrivateOwner permutation frame⟩
  backward data := electionBlockTreeSelectedOwnerPhysicalFrame permutation data.fst data.snd
  left_inverse frame := by
    apply election_block_tree_histogram_ENTIRE_fixed_physical_frame_ext permutation
    · rfl
    · intro v
      by_cases member : frame.physical.base v
      · have actual := congrArg Subtype.val (frame.physical.pins ⟨v,member⟩)
        simpa only [electionBlockTreeSelectedOwnerPhysicalFrame,dite_eq_left member] using actual.symm
      · simp only [electionBlockTreeSelectedOwnerPhysicalFrame,dite_eq_right member]
        rfl
  right_inverse data := by
    have owners := election_block_tree_histogram_ENTIRE_reconstructed_frame_private_owner_IS_independent permutation data.fst data.snd
    change (⟨data.fst,electionBlockTreeActualPrivateOwner permutation
      (electionBlockTreeSelectedOwnerPhysicalFrame permutation data.fst data.snd)⟩ : ElectionBlockTreeIndependentBasePrivateOwners permutation)=data
    exact congrArg (fun f : ElectionBlockTreeSelectedPrivateOwner permutation data.fst =>
      (⟨data.fst,f⟩ : ElectionBlockTreeIndependentBasePrivateOwners permutation)) owners


noncomputable def electionBlockTreeSelectedPrivateOwnerListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) :
    FiniteListing (ElectionBlockTreeSelectedPrivateOwner permutation base) :=
  electionRMTAllPhaseEquivariantOwnerListing (subtypeListing vertices (fun v => ¬base.val v)) (subtypeListing vertices base.val)
    (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base)

noncomputable def electionBlockTreeIndependentBasePrivateOwnerListing {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : FiniteListing (ElectionBlockTreeIndependentBasePrivateOwners permutation) :=
  sigmaListing (invariantPredicateListing vertices permutation) (electionBlockTreeSelectedPrivateOwnerListing vertices permutation)

/-- Matrix-only source profile at a selected ACTUAL base and one of its
genuine cycle orbits. Every bounded matrix is admitted; impossible rows
have guarded zero multinomial/divisor coefficient in the complete sum. -/
noncomputable def electionBlockTreeSelectedMatrixColumnProfile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation)
    (matrix : ElectionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
      (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base))
    (orbit : PermutationOrbit (invariantSubsetPermutation permutation base)) : NumericCycleProfile :=
  electionRMTUnrestrictedOwnerHistogramColumnProfile (subtypeListing vertices (fun v => ¬base.val v))
    (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) matrix
    (permutationOrbitOf (invariantSubsetPermutation permutation base) (permutationOrbitRepresentative (invariantSubsetPermutation permutation base) orbit))
    (finiteOrbitPeriod (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base) orbit)
    (finite_orbit_period_positive (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base) orbit)

/-- COMPLETE original child graph count for an independently allocated
private owner is the literal F(C) getter at its unrestricted matrix column. -/
theorem election_block_tree_histogram_ENTIRE_independent_owner_child_GRAPH_IS_literal_MATRIX_SOURCE {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (base : InvariantPredicate permutation)
    (owner : ElectionBlockTreeSelectedPrivateOwner permutation base)
    (orbit : PermutationOrbit (invariantSubsetPermutation permutation base)) :
    finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation
      (electionBlockTreeSelectedOwnerPhysicalFrame permutation base owner) orbit⟩=
      electionBlockTreeRootedSourceCount (vertices.elements.length-1)
        (electionBlockTreeSelectedMatrixColumnProfile vertices permutation base
          (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
            (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner) orbit) := by
  have actual := election_block_tree_histogram_ENTIRE_actual_child_GRAPH_count_IS_literal_SOURCE_MATRIX_column vertices permutation
    (electionBlockTreeSelectedOwnerPhysicalFrame permutation base owner) orbit
  unfold electionBlockTreePrivateOwnerMatrix at actual
  rw [election_block_tree_histogram_ENTIRE_reconstructed_frame_private_owner_IS_independent] at actual
  exact actual

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Entire source-product weight of an unrestricted private matrix.
Only the actual literal rooted F(C) getter and genuine base-orbit column
profiles are used, without any recovered owner or graph payload. -/
noncomputable def electionBlockTreeSelectedHistogramSourceWeight {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation)
    (matrix : ElectionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
      (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base)) : Nat :=
  ((permutationOrbitListing (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base)).elements.map
    (fun orbit => electionBlockTreeRootedSourceCount (vertices.elements.length-1)
      (electionBlockTreeSelectedMatrixColumnProfile vertices permutation base matrix orbit))).prod

/-- Explicit ALL-matrix guarded multinomial/divisor-phase owner kernel.
Impossible rows and occupied forbidden cells retain their true zero;
empty cells retain 0^0=ONE. Every full source column is present. -/
noncomputable def electionBlockTreeSelectedHistogramSourceOperator {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  ((electionRMTAllPhaseOwnerHistogramListing (subtypeListing vertices (fun v => ¬base.val v)) (subtypeListing vertices base.val)
    (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base)).elements.map (fun matrix =>
      electionRMTAllPhaseOwnerHistogramMultinomialFactor (subtypeListing vertices (fun v => ¬base.val v)) (subtypeListing vertices base.val)
        (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) matrix*
        electionBlockTreeSelectedHistogramSourceWeight vertices permutation base matrix)).sum

noncomputable def electionBlockTreeSelectedNumericBaseCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (base : InvariantPredicate permutation) : Nat :=
  electionRMTNumericOriginalBlockCount (actualPermutationNumericProfile (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base))

/-- Full fixed physical-substitution operator with private allocations
eliminated: sum over invariant actual bases of numeric RMT base times the
unrestricted guarded histogram/ACTUAL rooted-source product kernel. -/
noncomputable def electionBlockTreeWholePrivateHistogramSourceCount {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  ((invariantPredicateListing vertices permutation).elements.map (fun base =>
    electionBlockTreeSelectedNumericBaseCount vertices permutation base*
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum

theorem election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (base : InvariantPredicate permutation)
    (owner : ElectionBlockTreeSelectedPrivateOwner permutation base) :
    ((permutationOrbitListing (subtypeListing vertices base.val) (invariantSubsetPermutation permutation base)).elements.map (fun orbit =>
      finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation
        (electionBlockTreeSelectedOwnerPhysicalFrame permutation base owner) orbit⟩)).prod=
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner) := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_block_tree_histogram_ENTIRE_independent_owner_child_GRAPH_IS_literal_MATRIX_SOURCE vertices permutation base owner orbit

/-- ALL private equivariant allocations at one actual invariant base
are counted by the guarded multinomial/divisor-phase sum of full literal
source products. Every matrix is allowed, without realization premises. -/
theorem election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (base : InvariantPredicate permutation) :
    ((electionBlockTreeSelectedPrivateOwnerListing vertices permutation base).elements.map (fun owner =>
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).sum=
      electionBlockTreeSelectedHistogramSourceOperator vertices permutation base :=
  election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM
    (subtypeListing vertices (fun v => ¬base.val v)) (subtypeListing vertices base.val)
    (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base)
    (electionBlockTreeSelectedHistogramSourceWeight vertices permutation base)

/-- ENTIRE original fixed graph/ACTUAL proper-block count is the
explicit guarded private-histogram/source operator. BOTH independent
base/private-owner maps eliminate all full owner allocations; the
genuine numeric RMT base, actual return periods and ALL rooted-source
profiles remain. Outer invariant-base cycle-profile grouping and the
unmarked block-cut-tree/source ports are separate remaining gates. -/
theorem election_block_tree_histogram_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_explicit_MATRIX_SOURCE_base_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩=
      electionBlockTreeWholePrivateHistogramSourceCount vertices permutation := by
  let frames := electionBlockTreeFixedPhysicalFrameListing vertices permutation
  let bases := invariantPredicateListing vertices permutation
  let owners := electionBlockTreeSelectedPrivateOwnerListing vertices permutation
  let labels := electionBlockTreeFixedFrameBasePrivateOwnerLabels permutation
  let sourceWeight := fun frame : ElectionBlockTreeFixedPhysicalFrame permutation =>
    electionRMTNumericOriginalBlockCount (actualPermutationNumericProfile (subtypeListing vertices frame.physical.base)
      (electionBlockTreeFixedBasePermutation permutation frame))*
      ((permutationOrbitListing (subtypeListing vertices frame.physical.base) (electionBlockTreeFixedBasePermutation permutation frame)).elements.map
        (fun orbit => finiteCardinality ⟨electionBlockTreeActualFixedReturnedChildListing vertices permutation frame orbit⟩)).prod
  let targetWeight := fun data : ElectionBlockTreeIndependentBasePrivateOwners permutation =>
    electionBlockTreeSelectedNumericBaseCount vertices permutation data.fst*
      electionBlockTreeSelectedHistogramSourceWeight vertices permutation data.fst
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation data.fst) (invariantSubsetPermutation permutation data.fst) data.snd)
  have row : ∀ data : ElectionBlockTreeIndependentBasePrivateOwners permutation,
      sourceWeight (labels.backward data)=targetWeight data := by
    intro data
    exact congrArg (fun count => electionBlockTreeSelectedNumericBaseCount vertices permutation data.fst*count)
      (election_block_tree_histogram_ENTIRE_independent_owner_GRAPH_product_IS_matrix_SOURCE_weight vertices permutation data.fst data.snd)
  have moved := weighted_sum_relabel frames (electionBlockTreeIndependentBasePrivateOwnerListing vertices permutation) labels sourceWeight targetWeight
    (fun frame => (congrArg sourceWeight (labels.left_inverse frame)).symm.trans (row (labels.forward frame)))
  have grouped : ((sigmaListing bases owners).elements.map targetWeight).sum=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        electionBlockTreeSelectedNumericBaseCount vertices permutation base*electionBlockTreeSelectedHistogramSourceOperator vertices permutation base)).sum := by
    refine (weighted_sigma_sum bases owners targetWeight).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact (sum_map_mul_left_nat (owners base).elements (electionBlockTreeSelectedNumericBaseCount vertices permutation base)
      (fun owner => electionBlockTreeSelectedHistogramSourceWeight vertices permutation base
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬base.val v))
          (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) owner))).trans
      (congrArg (fun total => electionBlockTreeSelectedNumericBaseCount vertices permutation base*total)
        (election_block_tree_histogram_ENTIRE_ALL_private_owner_SOURCE_SUM_IS_explicit_guarded_MATRIX_operator vertices permutation base))
  exact (election_block_tree_fixed_count_ENTIRE_ALL_original_marked_graphs_IS_numeric_RMT_return_GRAPH_frame_SUM vertices permutation).trans
    (moved.trans grouped)

/-- Complete original sequential shared-cache evaluation and the pure
guarded matrix/source operator give the SAME whole count after EVERY
actual prior cache history. No cache-model or graph oracle is assumed. -/
theorem election_block_tree_histogram_ENTIRE_WHOLE_actual_shared_cache_IS_explicit_MATRIX_SOURCE_operator {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (requests : List Nat) :
    (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation (electionRootedCycleCacheHistory requests)).snd=
      electionBlockTreeWholePrivateHistogramSourceCount vertices permutation :=
  (election_block_tree_source_ENTIRE_ALL_actual_prior_histories_WHOLE_original_fixed_GRAPH_count vertices permutation requests).2.trans
    (election_block_tree_histogram_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_explicit_MATRIX_SOURCE_base_SUM vertices permutation)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- BOTH complete private-owner maps under independent conjugacies of
its source and its base. Every physical owner value is transported. -/
def electionBlockTreeTwoPopulationOwnerLabels {U U' I I' : Type}
    (source : LabelIso U U) (source' : LabelIso U' U')
    (target : LabelIso I I) (target' : LabelIso I' I')
    (privateLabels : LabelIso U U') (baseLabels : LabelIso I I')
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=source'.forward (privateLabels.forward v))
    (baseCommutes : ∀ i,baseLabels.forward (target.forward i)=target'.forward (baseLabels.forward i)) :
    LabelIso (ElectionSPActualEquivariantFunction source target) (ElectionSPActualEquivariantFunction source' target') where
  forward owner := ⟨fun v => baseLabels.forward (owner.val (privateLabels.backward v)),fun v =>
    (congrArg (fun w => baseLabels.forward (owner.val w))
      (conjugate_backward_commutes privateLabels source source' privateCommutes v)).trans
      ((congrArg baseLabels.forward (owner.property _)).trans (baseCommutes _))⟩
  backward owner := ⟨fun v => baseLabels.backward (owner.val (privateLabels.forward v)),fun v =>
    (congrArg (fun w => baseLabels.backward (owner.val w)) (privateCommutes v)).trans
      ((congrArg baseLabels.backward (owner.property _)).trans
        (conjugate_backward_commutes baseLabels target target' baseCommutes _))⟩
  left_inverse owner := Subtype.ext (funext (fun v =>
    (baseLabels.left_inverse _).trans (congrArg owner.val (privateLabels.left_inverse v))))
  right_inverse owner := Subtype.ext (funext (fun v =>
    (baseLabels.right_inverse _).trans (congrArg owner.val (privateLabels.right_inverse v))))

/-- The complete transported owner agrees at EVERY private label. -/
theorem election_block_tree_profiles_ENTIRE_two_population_owner_EVERY_value {U U' I I' : Type}
    (source : LabelIso U U) (source' : LabelIso U' U')
    (target : LabelIso I I) (target' : LabelIso I' I')
    (privateLabels : LabelIso U U') (baseLabels : LabelIso I I')
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=source'.forward (privateLabels.forward v))
    (baseCommutes : ∀ i,baseLabels.forward (target.forward i)=target'.forward (baseLabels.forward i))
    (owner : ElectionSPActualEquivariantFunction source target) (v : U) :
    ((electionBlockTreeTwoPopulationOwnerLabels source source' target target' privateLabels baseLabels privateCommutes baseCommutes).forward owner).val
      (privateLabels.forward v)=baseLabels.forward (owner.val v) :=
  congrArg (fun w => baseLabels.forward (owner.val w)) (privateLabels.left_inverse v)

/-- BOTH complete actual private fibre maps, with the original root
transported by the independent base map. -/
def electionBlockTreeTwoPopulationOwnerFiberLabels {U U' I I' : Type}
    (source : LabelIso U U) (source' : LabelIso U' U')
    (target : LabelIso I I) (target' : LabelIso I' I')
    (privateLabels : LabelIso U U') (baseLabels : LabelIso I I')
    (first : ElectionSPActualEquivariantFunction source target)
    (second : ElectionSPActualEquivariantFunction source' target')
    (owners : ∀ v,second.val (privateLabels.forward v)=baseLabels.forward (first.val v)) (i : I) :
    LabelIso (ElectionSPActualFunctionFiber source target first i)
      (ElectionSPActualFunctionFiber source' target' second (baseLabels.forward i)) :=
  markedSubtypeLabels privateLabels (fun v => first.val v=i) (fun v => second.val v=baseLabels.forward i)
    (fun v => (Iff.of_eq (congrArg (fun w => w=baseLabels.forward i) (owners v))).trans
      ⟨fun same => label_iso_injective baseLabels same,fun same => congrArg baseLabels.forward same⟩)

/-- Genuine return powers commute on EVERY actual private vertex. -/
theorem election_block_tree_profiles_ENTIRE_two_population_fiber_return_commutes {U U' I I' : Type}
    (source : LabelIso U U) (source' : LabelIso U' U')
    (target : LabelIso I I) (target' : LabelIso I' I')
    (privateLabels : LabelIso U U') (baseLabels : LabelIso I I')
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=source'.forward (privateLabels.forward v))
    (first : ElectionSPActualEquivariantFunction source target)
    (second : ElectionSPActualEquivariantFunction source' target')
    (owners : ∀ v,second.val (privateLabels.forward v)=baseLabels.forward (first.val v))
    (i : I) (period : Nat) (returns : (target.power period).forward i=i)
    (returns' : (target'.power period).forward (baseLabels.forward i)=baseLabels.forward i)
    (v : ElectionSPActualFunctionFiber source target first i) :
    (electionBlockTreeTwoPopulationOwnerFiberLabels source source' target target' privateLabels baseLabels first second owners i).forward
      ((electionSPActualFunctionFiberReturn source target first i period returns).forward v)=
      (electionSPActualFunctionFiberReturn source' target' second (baseLabels.forward i) period returns').forward
        ((electionBlockTreeTwoPopulationOwnerFiberLabels source source' target target' privateLabels baseLabels first second owners i).forward v) :=
  Subtype.ext (equivariant_labels_power privateLabels source source' privateCommutes period v.val)

/-- An unrestricted matrix column at one genuine base orbit. Every matrix,
including forbidden and unrealizable rows, remains in the source operator. -/
noncomputable def electionBlockTreeHistogramSourceColumn {U I : Type}
    (vertices : FiniteListing U) (bases : FiniteListing I) (source : LabelIso U U) (target : LabelIso I I)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source target) (orbit : PermutationOrbit target) : NumericCycleProfile :=
  electionRMTUnrestrictedOwnerHistogramColumnProfile vertices source target matrix orbit
    (finiteOrbitPeriod bases target orbit) (finite_orbit_period_positive bases target orbit)

/-- Every actual returned private inventory is its unrestricted column,
at ANY physical point of its base orbit and at ALL natural lengths. -/
theorem election_block_tree_profiles_ENTIRE_actual_private_return_IS_unrestricted_column {U I : Type}
    (vertices : FiniteListing U) (bases : FiniteListing I) (source : LabelIso U U) (target : LabelIso I I)
    (owner : ElectionSPActualEquivariantFunction source target) (orbit : PermutationOrbit target)
    (i : I) (member : permutationOrbitOf target i=orbit)
    (exactTarget : ExactPermutationPeriod target i (finiteOrbitPeriod bases target orbit)) :
    PermutationOrbitInventory (electionSPActualFunctionFiberListing vertices source target owner i)
      (electionSPActualFunctionFiberReturn source target owner i (finiteOrbitPeriod bases target orbit) exactTarget.2.1)=
      (electionBlockTreeHistogramSourceColumn vertices bases source target
        (electionSPActualOwnerHistogramMatrix vertices source target owner) orbit).multiplicity := by
  have actual := congrArg NumericCycleProfile.multiplicity
    (election_rmt_literal_matrix_ENTIRE_actual_owner_return_profile_IS_numeric_MATRIX_column
      vertices source target owner i (finiteOrbitPeriod bases target orbit) exactTarget)
  change (electionSPActualOwnerHistogramReturnProfile vertices source target owner i _ exactTarget).multiplicity=
    (electionRMTUnrestrictedOwnerHistogramColumnProfile vertices source target
      (electionSPActualOwnerHistogramMatrix vertices source target owner) (permutationOrbitOf target i)
      (finiteOrbitPeriod bases target orbit) exactTarget.1).multiplicity at actual
  rw [member] at actual
  exact (funext (election_sp_owner_histogram_ENTIRE_actual_returned_inventory_IS_histogram_column
    vertices source target owner i (finiteOrbitPeriod bases target orbit) exactTarget)).trans actual

noncomputable def electionBlockTreeHistogramSourceWeight {U I : Type}
    (vertices : FiniteListing U) (bases : FiniteListing I) (source : LabelIso U U) (target : LabelIso I I)
    (bound : Nat) (matrix : ElectionSPActualOwnerHistogramMatrix vertices source target) : Nat :=
  ((permutationOrbitListing bases target).elements.map (fun orbit => electionBlockTreeRootedSourceCount bound
    (electionBlockTreeHistogramSourceColumn vertices bases source target matrix orbit))).prod

/-- Complete guarded matrix/source operator for independent private and base
populations. There is no physical frame, recovered owner, or realized-matrix
premise in this numeric kernel. -/
noncomputable def electionBlockTreeHistogramSourceOperator {U I : Type}
    (vertices : FiniteListing U) (bases : FiniteListing I) (source : LabelIso U U) (target : LabelIso I I) (bound : Nat) : Nat :=
  ((electionRMTAllPhaseOwnerHistogramListing vertices bases source target).elements.map (fun matrix =>
    electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices bases source target matrix*
      electionBlockTreeHistogramSourceWeight vertices bases source target bound matrix)).sum

/-- The ENTIRE unrestricted guarded matrix/source operator is the sum over
ALL complete independent private-owner functions, with the same source weight. -/
theorem election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator {U I : Type}
    (vertices : FiniteListing U) (bases : FiniteListing I) (source : LabelIso U U) (target : LabelIso I I) (bound : Nat) :
    ((electionRMTAllPhaseEquivariantOwnerListing vertices bases source target).elements.map (fun owner =>
      electionBlockTreeHistogramSourceWeight vertices bases source target bound
        (electionSPActualOwnerHistogramMatrix vertices source target owner))).sum=
      electionBlockTreeHistogramSourceOperator vertices bases source target bound :=
  election_rmt_all_phase_histogram_ENTIRE_actual_OWNER_weighted_GUARDED_MULTINOMIAL_PHASE_SUM vertices bases source target _

/-- Complete source weights are preserved by BOTH independent population
conjugacies. Canonical base representatives may change; the actual returned
private inventory is compared before using its unrestricted column. -/
theorem election_block_tree_profiles_ENTIRE_owner_source_weight_TWO_population_conjugacy {U U' I I' : Type}
    (vertices : FiniteListing U) (vertices' : FiniteListing U') (bases : FiniteListing I) (bases' : FiniteListing I')
    (source : LabelIso U U) (source' : LabelIso U' U') (target : LabelIso I I) (target' : LabelIso I' I')
    (privateLabels : LabelIso U U') (baseLabels : LabelIso I I')
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=source'.forward (privateLabels.forward v))
    (baseCommutes : ∀ i,baseLabels.forward (target.forward i)=target'.forward (baseLabels.forward i))
    (bound : Nat) (owner : ElectionSPActualEquivariantFunction source target) :
    electionBlockTreeHistogramSourceWeight vertices bases source target bound (electionSPActualOwnerHistogramMatrix vertices source target owner)=
      electionBlockTreeHistogramSourceWeight vertices' bases' source' target' bound
        (electionSPActualOwnerHistogramMatrix vertices' source' target'
          ((electionBlockTreeTwoPopulationOwnerLabels source source' target target' privateLabels baseLabels privateCommutes baseCommutes).forward owner)) := by
  let second := (electionBlockTreeTwoPopulationOwnerLabels source source' target target' privateLabels baseLabels privateCommutes baseCommutes).forward owner
  have owners := election_block_tree_profiles_ENTIRE_two_population_owner_EVERY_value source source' target target'
    privateLabels baseLabels privateCommutes baseCommutes owner
  let orbitLabels := equivariantOrbitLabels baseLabels target target' baseCommutes
  refine weighted_product_relabel (permutationOrbitListing bases target) (permutationOrbitListing bases' target') orbitLabels _ _ ?_
  intro orbit
  apply election_block_tree_child_source_ENTIRE_literal_source_getter_inventory_invariant
  let movedOrbit := orbitLabels.forward orbit
  let i := permutationOrbitRepresentative target orbit
  let period := finiteOrbitPeriod bases target orbit
  have member : permutationOrbitOf target' (baseLabels.forward i)=movedOrbit :=
    congrArg orbitLabels.forward (permutation_orbit_representative_member target orbit)
  have periods : period=finiteOrbitPeriod bases' target' movedOrbit :=
    (finite_orbit_length_eq_period bases target orbit).symm.trans
      ((equivariant_orbit_length_preserved bases bases' target target' baseLabels.forward (label_iso_injective baseLabels) baseCommutes orbit).trans
        (finite_orbit_length_eq_period bases' target' movedOrbit))
  have exactFirst := finite_orbit_period_exact bases target orbit
  have exactSecond := election_sp_actual_return_ENTIRE_EVERY_physical_vertex_original_exact_period bases' target' (baseLabels.forward i)
  rw [member,← periods] at exactSecond
  let labels := electionBlockTreeTwoPopulationOwnerFiberLabels source source' target target' privateLabels baseLabels owner second owners i
  have moved := permutation_orbit_inventory_relabel
    (electionSPActualFunctionFiberListing vertices source target owner i)
    (electionSPActualFunctionFiberListing vertices' source' target' second (baseLabels.forward i)) labels
    (electionSPActualFunctionFiberReturn source target owner i period exactFirst.2.1)
    (electionSPActualFunctionFiberReturn source' target' second (baseLabels.forward i) period exactSecond.2.1)
    (election_block_tree_profiles_ENTIRE_two_population_fiber_return_commutes source source' target target'
      privateLabels baseLabels privateCommutes owner second owners i period exactFirst.2.1 exactSecond.2.1)
  have firstColumn := election_block_tree_profiles_ENTIRE_actual_private_return_IS_unrestricted_column vertices bases source target owner orbit i
    (permutation_orbit_representative_member target orbit) exactFirst
  have secondInventory : PermutationOrbitInventory
      (electionSPActualFunctionFiberListing vertices' source' target' second (baseLabels.forward i))
      (electionSPActualFunctionFiberReturn source' target' second (baseLabels.forward i) period exactSecond.2.1)=
      (electionSPActualOwnerHistogramReturnProfile vertices' source' target' second (baseLabels.forward i) period exactSecond).multiplicity :=
    funext (election_sp_owner_histogram_ENTIRE_actual_returned_inventory_IS_histogram_column
      vertices' source' target' second (baseLabels.forward i) period exactSecond)
  have secondColumn := congrArg NumericCycleProfile.multiplicity
    (election_rmt_literal_matrix_ENTIRE_actual_owner_return_profile_IS_numeric_MATRIX_column
      vertices' source' target' second (baseLabels.forward i) period exactSecond)
  refine firstColumn.symm.trans (moved.trans (secondInventory.trans (secondColumn.trans ?_)))
  funext q
  change (if within : period*q≤vertices'.elements.length then
    ((electionSPActualOwnerHistogramMatrix vertices' source' target' second) ⟨period*q,Nat.lt_succ_of_le within⟩
      (permutationOrbitOf target' (baseLabels.forward i))).val else 0)=
    (if within : finiteOrbitPeriod bases' target' movedOrbit*q≤vertices'.elements.length then
      ((electionSPActualOwnerHistogramMatrix vertices' source' target' second)
        ⟨finiteOrbitPeriod bases' target' movedOrbit*q,Nat.lt_succ_of_le within⟩ movedOrbit).val else 0)
  rw [member,periods]

/-- The ENTIRE guarded unrestricted matrix/source operator depends only on
its TWO actual permutation populations. All matrices, zero guards, phases,
empty fibres and complete literal rooted getters are retained. -/
theorem election_block_tree_profiles_ENTIRE_guarded_source_operator_TWO_population_conjugacy {U U' I I' : Type}
    (vertices : FiniteListing U) (vertices' : FiniteListing U') (bases : FiniteListing I) (bases' : FiniteListing I')
    (source : LabelIso U U) (source' : LabelIso U' U') (target : LabelIso I I) (target' : LabelIso I' I')
    (privateLabels : LabelIso U U') (baseLabels : LabelIso I I')
    (privateCommutes : ∀ v,privateLabels.forward (source.forward v)=source'.forward (privateLabels.forward v))
    (baseCommutes : ∀ i,baseLabels.forward (target.forward i)=target'.forward (baseLabels.forward i)) (bound : Nat) :
    electionBlockTreeHistogramSourceOperator vertices bases source target bound=
      electionBlockTreeHistogramSourceOperator vertices' bases' source' target' bound := by
  let owners := electionBlockTreeTwoPopulationOwnerLabels source source' target target' privateLabels baseLabels privateCommutes baseCommutes
  refine (election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator vertices bases source target bound).symm.trans
    ((weighted_sum_relabel (electionRMTAllPhaseEquivariantOwnerListing vertices bases source target)
      (electionRMTAllPhaseEquivariantOwnerListing vertices' bases' source' target') owners _ _
      (election_block_tree_profiles_ENTIRE_owner_source_weight_TWO_population_conjugacy vertices vertices' bases bases'
        source source' target target' privateLabels baseLabels privateCommutes baseCommutes bound)).trans
      (election_block_tree_profiles_ENTIRE_ALL_owner_sum_IS_guarded_source_operator vertices' bases' source' target' bound))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Pure cycle-profile guarded matrix/source kernel on independent canonical
private and base cycles. Only the actual literal rooted F(C) getter is used. -/
noncomputable def electionBlockTreeNumericHistogramSourceOperator (bound : Nat)
    (privateProfile baseProfile : NumericCycleProfile) : Nat :=
  electionBlockTreeHistogramSourceOperator (numericCycleProfileVertexListing privateProfile) (numericCycleProfileVertexListing baseProfile)
    (numericCycleProfilePermutation privateProfile) (numericCycleProfilePermutation baseProfile) bound

/-- EVERY actual pair of private/base permutations has the same complete
unrestricted matrix/source sum as its two numeric inventory models. -/
theorem election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles {U I : Type}
    (vertices : FiniteListing U) (bases : FiniteListing I) (source : LabelIso U U) (target : LabelIso I I)
    (bound : Nat) (privateProfile baseProfile : NumericCycleProfile)
    (privateInventory : PermutationOrbitInventory vertices source=privateProfile.multiplicity)
    (baseInventory : PermutationOrbitInventory bases target=baseProfile.multiplicity) :
    electionBlockTreeHistogramSourceOperator vertices bases source target bound=
      electionBlockTreeNumericHistogramSourceOperator bound privateProfile baseProfile :=
  election_block_tree_profiles_ENTIRE_guarded_source_operator_TWO_population_conjugacy vertices (numericCycleProfileVertexListing privateProfile)
    bases (numericCycleProfileVertexListing baseProfile) source (numericCycleProfilePermutation privateProfile) target (numericCycleProfilePermutation baseProfile)
    (numericCycleProfileSourceLabels vertices source privateProfile privateInventory) (numericCycleProfileSourceLabels bases target baseProfile baseInventory)
    (numeric_cycle_profile_source_labels_commutes vertices source privateProfile privateInventory)
    (numeric_cycle_profile_source_labels_commutes bases target baseProfile baseInventory) bound

/-- The ENTIRE guarded numeric source kernel is independent of unused profile
support bounds in BOTH populations, with all empty and forbidden cells retained. -/
theorem election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant
    (bound : Nat) (privateFirst privateSecond baseFirst baseSecond : NumericCycleProfile)
    (privateInventory : privateFirst.multiplicity=privateSecond.multiplicity)
    (baseInventory : baseFirst.multiplicity=baseSecond.multiplicity) :
    electionBlockTreeNumericHistogramSourceOperator bound privateFirst baseFirst=
      electionBlockTreeNumericHistogramSourceOperator bound privateSecond baseSecond := by
  exact election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles
    (numericCycleProfileVertexListing privateFirst) (numericCycleProfileVertexListing baseFirst)
    (numericCycleProfilePermutation privateFirst) (numericCycleProfilePermutation baseFirst) bound privateSecond baseSecond
    ((numeric_cycle_profile_permutation_inventory privateFirst).trans privateInventory)
    ((numeric_cycle_profile_permutation_inventory baseFirst).trans baseInventory)

/-- The protected ACTUAL-base matrix operator is the generic independent
private/base kernel; its representative normalization changes no column. -/
theorem election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_independent_source_operator {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (base : InvariantPredicate permutation) :
    electionBlockTreeSelectedHistogramSourceOperator vertices permutation base=
      electionBlockTreeHistogramSourceOperator (subtypeListing vertices (fun v => ¬base.val v)) (subtypeListing vertices base.val)
        (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) (vertices.elements.length-1) := by
  unfold electionBlockTreeSelectedHistogramSourceOperator electionBlockTreeHistogramSourceOperator
  apply congrArg List.sum
  apply List.map_congr_left
  intro matrix _
  apply congrArg (fun weight => electionRMTAllPhaseOwnerHistogramMultinomialFactor
    (subtypeListing vertices (fun v => ¬base.val v)) (subtypeListing vertices base.val)
    (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base) matrix*weight)
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  apply congrArg (electionBlockTreeRootedSourceCount (vertices.elements.length-1))
  unfold electionBlockTreeSelectedMatrixColumnProfile electionBlockTreeHistogramSourceColumn
  rw [permutation_orbit_representative_member]

/-- The full source operator at an actual invariant base depends ONLY on
its complete marked/unmarked inventories, with the actual parent call bound. -/
theorem election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (base : InvariantPredicate permutation) :
    electionBlockTreeSelectedHistogramSourceOperator vertices permutation base=
      electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1)
        (actualUnmarkedNumericProfile vertices permutation base) (actualMarkedNumericProfile vertices permutation base) :=
  (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_independent_source_operator vertices permutation base).trans
    (election_block_tree_profiles_ENTIRE_guarded_source_operator_IS_TWO_numeric_profiles
      (subtypeListing vertices (fun v => ¬base.val v)) (subtypeListing vertices base.val)
      (electionBlockTreeSelectedPrivatePermutation permutation base) (invariantSubsetPermutation permutation base)
      (vertices.elements.length-1) (actualUnmarkedNumericProfile vertices permutation base) (actualMarkedNumericProfile vertices permutation base) rfl rfl)

/-- ENTIRE pure cycle-profile block-marked count: exact cycle-binomial BASE
selection, genuine numeric RMT base, and unrestricted guarded matrix products
of actual literal rooted F(C) calls. No physical base or owner is enumerated. -/
noncomputable def electionBlockTreeNumericMarkedSourceCount (profile : NumericCycleProfile) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    electionRMTSupportCycleBinomial profile selected*
      (electionRMTNumericOriginalBlockCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)))).sum

/-- ALL actual invariant bases are replaced by the exact cycle-binomial
profile sum. The private allocations have already been eliminated by the
complete guarded multinomial/divisor-phase matrix sum, not by an oracle. -/
theorem election_block_tree_profiles_ENTIRE_ALL_actual_BASES_IS_cycle_BINOMIAL_MATRIX_SOURCE_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    electionBlockTreeWholePrivateHistogramSourceCount vertices permutation=
      electionBlockTreeNumericMarkedSourceCount (actualPermutationNumericProfile vertices permutation) := by
  let weight := fun base privateProfile => electionRMTNumericOriginalBlockCount base*
    electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) privateProfile base
  have invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d := by
    intro a b c d bases privateInventory
    exact (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator (vertices.elements.length-1) c a)
      (election_rmt_global_EULER_ENTIRE_numeric_original_BLOCK_inventory_invariant a b bases)).trans
      (congrArg (fun count => electionRMTNumericOriginalBlockCount b*count)
        (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant (vertices.elements.length-1) c d a b privateInventory bases))
  have grouped := election_rmt_native_profile_ENTIRE_actual_invariant_selection_NAT_binomial_SUM vertices permutation weight invariant
  have normalized : electionBlockTreeWholePrivateHistogramSourceCount vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionBlockTreeSelectedNumericBaseCount vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  refine normalized.trans (grouped.trans ?_)
  unfold electionBlockTreeNumericMarkedSourceCount
  rw [actual_permutation_numeric_profile_weight]

/-- ENTIRE original fixed whole GRAPH / ACTUAL proper-block count equals
its pure cycle-binomial, RMT, unrestricted guarded-matrix and ACTUAL rooted
source operator, for EVERY original permutation and every population size. -/
theorem election_block_tree_profiles_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_numeric_cycle_SOURCE_operator {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩=
      electionBlockTreeNumericMarkedSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_block_tree_histogram_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_explicit_MATRIX_SOURCE_base_SUM vertices permutation).trans
    (election_block_tree_profiles_ENTIRE_ALL_actual_BASES_IS_cycle_BINOMIAL_MATRIX_SOURCE_sum vertices permutation)

/-- The ORIGINAL sequential ONE shared rooted-cache evaluator, after EVERY
actual prior history, has the SAME complete count as the pure cycle-profile
source operator. No supplied cache model or finite-prefix assertion occurs. -/
theorem election_block_tree_profiles_ENTIRE_WHOLE_actual_shared_cache_ALL_histories_IS_numeric_cycle_SOURCE_operator {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (requests : List Nat) :
    (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation (electionRootedCycleCacheHistory requests)).snd=
      electionBlockTreeNumericMarkedSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_block_tree_histogram_ENTIRE_WHOLE_actual_shared_cache_IS_explicit_MATRIX_SOURCE_operator vertices permutation requests).trans
    (election_block_tree_profiles_ENTIRE_ALL_actual_BASES_IS_cycle_BINOMIAL_MATRIX_SOURCE_sum vertices permutation)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- All ACTUAL maximal proper support blocks, including bridge blocks.
There is no block-tree or decomposition premise in this population. -/
abbrev ElectionActualProperSupportBlock {V : Type} (E : V→V→Prop) :=
  {B : V→Prop // SupportBlock E B ∧ ∃ a b,B a ∧ B b ∧ a≠b}

abbrev ElectionActualBlockCutNode {V : Type} (E : V→V→Prop) :=
  Sum V (ElectionActualProperSupportBlock E)

/-- The complete ACTUAL vertex/block incidence graph. All physical vertices
are retained, rather than only the articulation points. -/
def ElectionActualBlockCutEdge {V : Type} (E : V→V→Prop) : ElectionActualBlockCutNode E→ElectionActualBlockCutNode E→Prop
  | .inl v,.inr B => B.val v
  | .inr B,.inl v => B.val v
  | _,_ => False

noncomputable def electionActualBlockCutNodeListing {V : Type} (vertices : FiniteListing V) (E : V→V→Prop) :
    FiniteListing (ElectionActualBlockCutNode E) :=
  sumListing vertices (subtypeListing (predicateListing vertices.elements vertices.complete)
    (fun B => SupportBlock E B ∧ ∃ a b,B a ∧ B b ∧ a≠b))

/-- Inclusion between ACTUAL maximal support blocks is equality. -/
theorem election_block_cut_ENTIRE_actual_block_inclusion_IS_equality {V : Type} {E : V→V→Prop}
    {B C : V→Prop} (first : SupportBlock E B) (second : SupportBlock E C)
    (included : ∀ v,C v→B v) : C=B := by
  funext v
  apply propext
  exact ⟨included v,fun member => second.2.2 v (fun w hit => first.2.1 v w member (included w hit))⟩

/-- EVERY other actual support block lies in ONE derived owner fibre.
The owner and the fibre restriction follow from the original graph. -/
theorem election_block_cut_ENTIRE_distinct_actual_block_ONE_original_owner {V : Type} {E : V→V→Prop}
    (strong : Strong E) {B C : V→Prop} (first : SupportBlock E B) (second : SupportBlock E C)
    (different : C≠B) (a b : V) (left : C a) (right : C b) :
    electionOriginalBlockOwner strong first a=electionOriginalBlockOwner strong first b := by
  have found : ∃ x,C x ∧ ¬B x := by
    apply Classical.byContradiction
    intro absent
    apply different
    apply election_block_cut_ENTIRE_actual_block_inclusion_IS_equality first second
    intro v hit
    exact Classical.byContradiction (fun outside => absent ⟨v,hit,outside⟩)
  obtain ⟨x,member,outside⟩ := found
  let frame : ElectionBlockTreePhysicalFrame V := {
    base := B
    owner := electionOriginalBlockOwner strong first
    pins := election_block_tree_ENTIRE_original_owner_AT_block_vertex strong first}
  have firstOwner := election_block_tree_ENTIRE_owner_inseparable_outside_same_fibre frame
    (election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner strong first) x a outside (second.2.1 x a member left)
  have secondOwner := election_block_tree_ENTIRE_owner_inseparable_outside_same_fibre frame
    (election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner strong first) x b outside (second.2.1 x b member right)
  exact firstOwner.symm.trans secondOwner

/-- Every original directed arc lifts through an ACTUAL proper block in
the complete incidence graph. Reflexive arcs contribute the empty path. -/
theorem election_block_cut_ENTIRE_original_arc_HAS_actual_incidence_path {V : Type}
    (vertices : FiniteListing V) {E : V→V→Prop} {a b : V} (edge : E a b) :
    Reach (ElectionActualBlockCutEdge E) (.inl a) (.inl b) := by
  by_cases same : a=b
  · subst b
    exact .refl
  · have pair : SupportInseparable E a b := fun x notA notB =>
      .tail .refl ⟨Ne.symm notA,Ne.symm notB,same,Or.inl edge⟩
    have clique : SupportClique E (fun v => v=a ∨ v=b) := by
      intro u v first second
      rcases first with rfl | rfl <;> rcases second with rfl | rfl
      · exact support_inseparable_refl _ _
      · exact pair
      · exact support_inseparable_symm pair
      · exact support_inseparable_refl _ _
    obtain ⟨B,block,contains⟩ := support_block_containing_clique vertices.elements vertices.complete ⟨a,Or.inl rfl⟩ clique
    let node : ElectionActualProperSupportBlock E := ⟨B,block,a,b,contains a (Or.inl rfl),contains b (Or.inr rfl),same⟩
    exact .tail (.tail .refl (show ElectionActualBlockCutEdge E (.inl a) (.inr node) from contains a (Or.inl rfl)))
      (show ElectionActualBlockCutEdge E (.inr node) (.inl b) from contains b (Or.inr rfl))

/-- The full original incidence graph is connected, derived from original
strong connectivity and actual maximal-block existence. -/
theorem election_block_cut_ENTIRE_actual_incidence_graph_CONNECTED {V : Type}
    (vertices : FiniteListing V) {E : V→V→Prop} (strong : Strong E) : Strong (ElectionActualBlockCutEdge E) := by
  have physical : ∀ a b,Reach (ElectionActualBlockCutEdge E) (.inl a) (.inl b) := by
    intro a b
    have original := strong a b
    induction original with
    | refl => exact .refl
    | tail path edge ih => exact reach_trans ih (election_block_cut_ENTIRE_original_arc_HAS_actual_incidence_path vertices edge)
  intro first second
  cases first with
  | inl a =>
    cases second with
    | inl b => exact physical a b
    | inr B =>
      obtain ⟨b,member⟩ := B.property.1.1
      exact .tail (physical a b) member
  | inr A =>
    obtain ⟨a,member⟩ := A.property.1.1
    have initial : Reach (ElectionActualBlockCutEdge E) (.inr A) (.inl a) := .tail .refl member
    cases second with
    | inl b => exact reach_trans initial (physical a b)
    | inr B =>
      obtain ⟨b,hit⟩ := B.property.1.1
      exact .tail (reach_trans initial (physical a b)) hit

/-- The derived original branch on the vertex side of an incidence edge.
The distinguished block itself is on the other side. -/
noncomputable def ElectionActualBlockCutIncidenceSide {V : Type} {E : V→V→Prop} (strong : Strong E)
    (B : ElectionActualProperSupportBlock E) (root : {v : V // B.val v}) : ElectionActualBlockCutNode E→Prop
  | .inl v => electionOriginalBlockOwner strong B.property.1 v=root
  | .inr C => C≠B ∧ ∀ v,C.val v→electionOriginalBlockOwner strong B.property.1 v=root

/-- The ACTUAL incidence graph with precisely one undirected incidence
removed. Both orientations are removed, without deleting any other edge. -/
def ElectionActualBlockCutWithoutIncidence {V : Type} (E : V→V→Prop)
    (B : ElectionActualProperSupportBlock E) (root : {v : V // B.val v}) (a b : ElectionActualBlockCutNode E) : Prop :=
  ElectionActualBlockCutEdge E a b ∧
    ¬((a=.inl root.val ∧ b=.inr B) ∨ (a=.inr B ∧ b=.inl root.val))

/-- At EVERY retained incidence, both endpoints lie on the SAME derived
original side. The only crossing incidence is exactly the one removed. -/
theorem election_block_cut_ENTIRE_retained_incidence_preserves_original_SIDE {V : Type}
    {E : V→V→Prop} (strong : Strong E) (B : ElectionActualProperSupportBlock E) (root : {v : V // B.val v})
    {a b : ElectionActualBlockCutNode E} (edge : ElectionActualBlockCutWithoutIncidence E B root a b) :
    ElectionActualBlockCutIncidenceSide strong B root a↔ElectionActualBlockCutIncidenceSide strong B root b := by
  have membership : ∀ (v : V) (C : ElectionActualProperSupportBlock E),C.val v→
      ¬(v=root.val ∧ C=B)→
      (ElectionActualBlockCutIncidenceSide strong B root (.inl v)↔ElectionActualBlockCutIncidenceSide strong B root (.inr C)) := by
    intro v C hit kept
    by_cases same : C=B
    · subst C
      have absent : ¬ElectionActualBlockCutIncidenceSide strong B root (.inl v) := by
        intro side
        have atRoot := election_block_tree_ENTIRE_original_owner_AT_block_vertex strong B.property.1 ⟨v,hit⟩
        exact kept ⟨congrArg Subtype.val (atRoot.symm.trans side),rfl⟩
      exact ⟨fun side => False.elim (absent side),fun side => False.elim (side.1 rfl)⟩
    · have distinct : C.val≠B.val := fun equal => same (Subtype.ext equal)
      exact ⟨fun side => ⟨same,fun w member =>
        (election_block_cut_ENTIRE_distinct_actual_block_ONE_original_owner strong B.property.1 C.property.1 distinct w v member hit).trans side⟩,
        fun side => side.2 v hit⟩
  cases a with
  | inl v =>
    cases b with
    | inl w => exact False.elim edge.1
    | inr C => exact membership v C edge.1 (fun same => edge.2 (Or.inl ⟨congrArg Sum.inl same.1,congrArg Sum.inr same.2⟩))
  | inr C =>
    cases b with
    | inl v => exact (membership v C edge.1 (fun same => edge.2 (Or.inr ⟨congrArg Sum.inr same.2,congrArg Sum.inl same.1⟩))).symm
    | inr D => exact False.elim edge.1

/-- EVERY original incidence is a bridge of the COMPLETE actual block-cut
population. Removing just that incidence disconnects its actual endpoints.
This derives the tree property rather than postulating a block-cut grammar. -/
theorem election_block_cut_ENTIRE_EVERY_actual_incidence_IS_BRIDGE {V : Type}
    {E : V→V→Prop} (strong : Strong E) (B : ElectionActualProperSupportBlock E) (root : {v : V // B.val v}) :
    ¬Reach (ElectionActualBlockCutWithoutIncidence E B root) (.inl root.val) (.inr B) := by
  intro path
  have sameSide : ∀ target,Reach (ElectionActualBlockCutWithoutIncidence E B root) (.inl root.val) target→
      ElectionActualBlockCutIncidenceSide strong B root target := by
    intro target reached
    induction reached with
    | refl => exact election_block_tree_ENTIRE_original_owner_AT_block_vertex strong B.property.1 root
    | tail previous edge ih => exact (election_block_cut_ENTIRE_retained_incidence_preserves_original_SIDE strong B root edge).mp ih
  exact (sameSide _ path).1 rfl

/-- End-to-end ACTUAL finite block-cut tree interface: every original
node is enumerated, all nodes are connected, and EVERY actual incidence
is a bridge. Strong connectivity is the only original graph hypothesis. -/
theorem election_block_cut_ENTIRE_original_graph_HAS_actual_finite_TREE {V : Type}
    (vertices : FiniteListing V) {E : V→V→Prop} (strong : Strong E) :
    (∀ node : ElectionActualBlockCutNode E,node∈(electionActualBlockCutNodeListing vertices E).elements) ∧
      Strong (ElectionActualBlockCutEdge E) ∧
      ∀ (B : ElectionActualProperSupportBlock E) (root : {v : V // B.val v}),
        ¬Reach (ElectionActualBlockCutWithoutIncidence E B root) (.inl root.val) (.inr B) :=
  ⟨(electionActualBlockCutNodeListing vertices E).complete,
    election_block_cut_ENTIRE_actual_incidence_graph_CONNECTED vertices strong,
    election_block_cut_ENTIRE_EVERY_actual_incidence_IS_BRIDGE strong⟩

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Actual graph automorphisms preserve full support inseparability,
including all deleted-vertex reachability tests. -/
theorem election_block_cut_ENTIRE_original_automorphism_preserves_inseparable {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    {a b : V} (pair : SupportInseparable E a b) :
    SupportInseparable E (permutation.forward a) (permutation.forward b) := by
  intro x notA notB
  have first : permutation.backward x≠a := fun same => notA ((permutation.right_inverse x).symm.trans (congrArg permutation.forward same))
  have second : permutation.backward x≠b := fun same => notB ((permutation.right_inverse x).symm.trans (congrArg permutation.forward same))
  exact reach_map permutation.forward (fun u v edge =>
    ⟨fun same => edge.1 (label_iso_injective permutation (same.trans (permutation.right_inverse x).symm)),
      fun same => edge.2.1 (label_iso_injective permutation (same.trans (permutation.right_inverse x).symm)),
      fun same => edge.2.2.1 (label_iso_injective permutation same),by
        rcases edge.2.2.2 with forward | backward
        · exact Or.inl ((invariant u v).mp forward)
        · exact Or.inr ((invariant v u).mp backward)⟩) (pair (permutation.backward x) first second)

/-- The inverse is the inverse of the SAME actual original graph action. -/
theorem election_block_cut_ENTIRE_original_inverse_automorphism {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E) :
    PermutationInvariant permutation.symm E := by
  intro a b
  have original := invariant (permutation.backward a) (permutation.backward b)
  change E a b↔E (permutation.backward a) (permutation.backward b)
  simpa only [permutation.right_inverse] using original.symm

/-- Every moved ACTUAL maximal block is again an ACTUAL maximal block.
No supplied action on an abstract block-tree is used. -/
theorem election_block_cut_ENTIRE_original_automorphism_preserves_actual_block {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    {B : V→Prop} (block : SupportBlock E B) : SupportBlock E (fun v => B (permutation.backward v)) := by
  have backwards := election_block_cut_ENTIRE_original_inverse_automorphism permutation invariant
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,member⟩ := block.1
    exact ⟨permutation.forward a,by simpa only [permutation.left_inverse] using member⟩
  · intro a b first second
    have moved := election_block_cut_ENTIRE_original_automorphism_preserves_inseparable permutation invariant (block.2.1 _ _ first second)
    simpa only [permutation.right_inverse] using moved
  · intro w compatible
    apply block.2.2 (permutation.backward w)
    intro b member
    have target : B (permutation.backward (permutation.forward b)) := by simpa only [permutation.left_inverse] using member
    have old := election_block_cut_ENTIRE_original_automorphism_preserves_inseparable permutation.symm backwards (compatible (permutation.forward b) target)
    change SupportInseparable E (permutation.backward w) (permutation.backward (permutation.forward b)) at old
    simpa only [permutation.left_inverse] using old

/-- Literal movement of an ACTUAL proper block on original physical labels. -/
def electionActualProperSupportBlockMove {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    (B : ElectionActualProperSupportBlock E) : ElectionActualProperSupportBlock E :=
  ⟨fun v => B.val (permutation.backward v),
    election_block_cut_ENTIRE_original_automorphism_preserves_actual_block permutation invariant B.property.1,by
      obtain ⟨a,b,first,second,different⟩ := B.property.2
      exact ⟨permutation.forward a,permutation.forward b,by simpa only [permutation.left_inverse] using first,
        by simpa only [permutation.left_inverse] using second,fun same => different (label_iso_injective permutation same)⟩⟩

/-- BOTH actual proper-block action maps retain all physical members. -/
def electionActualProperSupportBlockPermutation {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E) :
    LabelIso (ElectionActualProperSupportBlock E) (ElectionActualProperSupportBlock E) where
  forward := electionActualProperSupportBlockMove permutation invariant
  backward := electionActualProperSupportBlockMove permutation.symm (election_block_cut_ENTIRE_original_inverse_automorphism permutation invariant)
  left_inverse B := by
    apply Subtype.ext
    funext v
    exact congrArg B.val (permutation.left_inverse v)
  right_inverse B := by
    apply Subtype.ext
    funext v
    exact congrArg B.val (permutation.right_inverse v)

/-- The actual original permutation on ALL physical incidence nodes. -/
def electionActualBlockCutPermutation {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E) :
    LabelIso (ElectionActualBlockCutNode E) (ElectionActualBlockCutNode E) :=
  coloredSumLabelIso permutation (electionActualProperSupportBlockPermutation permutation invariant)

/-- This is an automorphism of the ENTIRE derived original block-cut tree. -/
theorem election_block_cut_ENTIRE_actual_permutation_preserves_EVERY_incidence {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E) (a b : ElectionActualBlockCutNode E) :
    ElectionActualBlockCutEdge E a b↔ElectionActualBlockCutEdge E
      ((electionActualBlockCutPermutation permutation invariant).forward a) ((electionActualBlockCutPermutation permutation invariant).forward b) := by
  cases a with
  | inl v =>
    cases b with
    | inl w => exact Iff.rfl
    | inr B =>
      change B.val v↔B.val (permutation.backward (permutation.forward v))
      rw [permutation.left_inverse]
  | inr B =>
    cases b with
    | inl v =>
      change B.val v↔B.val (permutation.backward (permutation.forward v))
      rw [permutation.left_inverse]
    | inr C => exact Iff.rfl

/-- An actual original automorphism cannot invert ANY block-cut edge:
it preserves the original vertex and original block populations separately. -/
theorem election_block_cut_ENTIRE_actual_permutation_has_NO_incidence_inversions {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    {a b : ElectionActualBlockCutNode E} (edge : ElectionActualBlockCutEdge E a b) :
    ¬((electionActualBlockCutPermutation permutation invariant).forward a=b ∧
      (electionActualBlockCutPermutation permutation invariant).forward b=a) := by
  intro same
  cases a with
  | inl v =>
    cases b with
    | inl w => exact edge
    | inr B => cases same.1
  | inr B =>
    cases b with
    | inl v => cases same.1
    | inr C => exact edge

/-- A fixed ACTUAL block node is exactly an invariant proper support block
of the original graph, without any representative or native-code condition. -/
theorem election_block_cut_ENTIRE_fixed_actual_BLOCK_node_IFF_original_block_invariant {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E) (B : ElectionActualProperSupportBlock E) :
    (electionActualBlockCutPermutation permutation invariant).forward (.inr B)=.inr B↔
      ∀ v,B.val v↔B.val (permutation.forward v) := by
  constructor
  · intro same v
    have blocks := Sum.inr.inj same
    have members := congrArg (fun C : ElectionActualProperSupportBlock E => C.val (permutation.forward v)) blocks
    change B.val (permutation.backward (permutation.forward v))=B.val (permutation.forward v) at members
    rw [permutation.left_inverse] at members
    exact Iff.of_eq members
  · intro members
    apply congrArg Sum.inr
    apply Subtype.ext
    funext v
    apply propext
    have old := members (permutation.backward v)
    change B.val (permutation.backward v)↔B.val v
    simpa only [permutation.right_inverse] using old

/-- Every fixed incidence-tree node under a physical vertex derangement is
an ACTUAL invariant proper block. No tree fixed-point existence is assumed. -/
theorem election_block_cut_ENTIRE_derangement_FIXED_node_IS_actual_invariant_BLOCK {V : Type} {E : V→V→Prop}
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    (derangement : ∀ v,permutation.forward v≠v) (node : ElectionActualBlockCutNode E)
    (fixed : (electionActualBlockCutPermutation permutation invariant).forward node=node) :
    ∃ B : ElectionActualProperSupportBlock E,node=.inr B ∧ ∀ v,B.val v↔B.val (permutation.forward v) := by
  cases node with
  | inl v => exact False.elim (derangement v (Sum.inl.inj fixed))
  | inr B => exact ⟨B,rfl,(election_block_cut_ENTIRE_fixed_actual_BLOCK_node_IFF_original_block_invariant permutation invariant B).mp fixed⟩

/-- Two distinct invariant ACTUAL blocks force a fixed ORIGINAL physical
vertex: their canonical attachment owner is constant on the second block. -/
theorem election_block_cut_ENTIRE_two_distinct_invariant_actual_BLOCKS_FORCE_original_FIXED_vertex {V : Type}
    {E : V→V→Prop} (strong : Strong E) (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    {B C : V→Prop} (first : SupportBlock E B) (second : SupportBlock E C)
    (baseInvariant : ∀ v,B v↔B (permutation.forward v)) (otherInvariant : ∀ v,C v↔C (permutation.forward v))
    (different : C≠B) : ∃ v,permutation.forward v=v := by
  obtain ⟨a,member⟩ := second.1
  have sameOwner := election_block_cut_ENTIRE_distinct_actual_block_ONE_original_owner strong first second different
    (permutation.forward a) a ((otherInvariant a).mp member) member
  have covariance := election_block_tree_fixed_ENTIRE_original_owner_COVARIANT strong first permutation invariant baseInvariant a
  exact ⟨(electionOriginalBlockOwner strong first a).val,covariance.symm.trans (congrArg Subtype.val sameOwner)⟩

/-- Under an original vertex derangement there is AT MOST ONE invariant
ACTUAL proper block. Existence still requires the finite-tree fixed-point step. -/
theorem election_block_cut_ENTIRE_derangement_original_invariant_BLOCK_UNIQUE {V : Type}
    {E : V→V→Prop} (strong : Strong E) (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    (derangement : ∀ v,permutation.forward v≠v)
    (B C : ElectionActualProperSupportBlock E)
    (baseInvariant : ∀ v,B.val v↔B.val (permutation.forward v))
    (otherInvariant : ∀ v,C.val v↔C.val (permutation.forward v)) : B=C := by
  apply Classical.byContradiction
  intro different
  have distinct : C.val≠B.val := fun equal => different (Subtype.ext equal.symm)
  obtain ⟨v,fixed⟩ := election_block_cut_ENTIRE_two_distinct_invariant_actual_BLOCKS_FORCE_original_FIXED_vertex strong permutation invariant
    B.property.1 C.property.1 baseInvariant otherInvariant distinct
  exact derangement v fixed

/-- On the ENTIRE original all-valid graph stock, forgetting the actual
invariant proper block is INJECTIVE under a physical derangement. No graph
or block existence, grammar, counting equality or evaluator is assumed. -/
theorem election_block_cut_ENTIRE_derangement_WHOLE_original_marked_GRAPH_FORGET_injective {V : Type}
    (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v)
    (first second : ElectionBlockTreeOriginalFixedMarkedGraph permutation)
    (graphs : first.val.fst.val=second.val.fst.val) : first=second := by
  rcases first with ⟨⟨⟨E,domain⟩,⟨B,block⟩⟩,fixed⟩
  rcases second with ⟨⟨⟨F,otherDomain⟩,⟨C,otherBlock⟩⟩,otherFixed⟩
  change E=F at graphs
  cases graphs
  have same := election_block_cut_ENTIRE_derangement_original_invariant_BLOCK_UNIQUE domain.2.1 permutation fixed.1 derangement
    (⟨B,block⟩ : ElectionActualProperSupportBlock E) (⟨C,otherBlock⟩ : ElectionActualProperSupportBlock E) fixed.2 otherFixed.2
  apply Subtype.ext
  exact election_block_tree_ENTIRE_original_marked_graph_ext
    (⟨⟨E,domain⟩,⟨B,block⟩⟩ : ElectionBlockTreeOriginalMarkedGraph V)
    (⟨⟨E,otherDomain⟩,⟨C,otherBlock⟩⟩ : ElectionBlockTreeOriginalMarkedGraph V) rfl (congrArg Subtype.val same)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Deleting just ONE undirected edge of an arbitrary physical graph. -/
def ElectionTreeEdgeDeleted {V : Type} (T : V→V→Prop) (a b u v : V) : Prop :=
  T u v ∧ ¬((u=a ∧ v=b) ∨ (u=b ∧ v=a))

theorem election_tree_fixed_point_ENTIRE_deleted_edge_orientation_independent {V : Type}
    (T : V→V→Prop) (a b : V) : ElectionTreeEdgeDeleted T a b=ElectionTreeEdgeDeleted T b a := by
  funext u v
  apply propext
  exact ⟨fun edge => ⟨edge.1,fun pair => edge.2 pair.symm⟩,fun edge => ⟨edge.1,fun pair => edge.2 pair.symm⟩⟩

theorem election_tree_fixed_point_ENTIRE_deleted_edge_reach_symmetric {V : Type}
    {T : V→V→Prop} (symmetric : ∀ a b,T a b→T b a) (a b : V) {u v : V}
    (path : Reach (ElectionTreeEdgeDeleted T a b) u v) : Reach (ElectionTreeEdgeDeleted T a b) v u :=
  reach_mono (fun _ _ edge => ⟨symmetric _ _ edge.1,fun pair => edge.2
    (pair.elim (fun hit => Or.inr ⟨hit.2,hit.1⟩) (fun hit => Or.inl ⟨hit.2,hit.1⟩))⟩) (reach_reverse path)

/-- A genuine simple path supplies its first step and the ENTIRE suffix
with that undirected edge removed. No metric or chosen-path premise is supplied. -/
theorem election_tree_fixed_point_ENTIRE_path_supplies_first_deleted_edge_suffix {V : Type}
    {T : V→V→Prop} {a target : V} (path : Reach T a target) (different : a≠target) :
    ∃ b,T a b ∧ Reach (ElectionTreeEdgeDeleted T a b) b target := by
  obtain ⟨xs,simple⟩ := reach_has_path path
  cases simple with
  | nil => exact False.elim (different rfl)
  | @cons a b target xs edge suffix fresh =>
    refine ⟨b,edge,?_⟩
    exact reach_mono (fun u v retained => ⟨retained.2.2,fun pair => pair.elim
      (fun hit => retained.1 hit.1) (fun hit => retained.2.1 hit.2)⟩)
      (walk_to_reach (walk_avoiding_vertex (path_to_walk suffix) fresh))

/-- The actual directed edge pointing towards the image of its own tail. -/
def ElectionTreeTowardOwnImage {V : Type} (T : V→V→Prop) (permutation : LabelIso V V) (a b : V) : Prop :=
  T a b ∧ Reach (ElectionTreeEdgeDeleted T a b) b (permutation.forward a)

/-- Bridge separation and no actual edge inversion exclude opposite
orientations toward the original automorphism images. -/
theorem election_tree_fixed_point_ENTIRE_own_image_orientation_has_NO_opposites {V : Type}
    {T : V→V→Prop} (symmetric : ∀ a b,T a b→T b a)
    (bridge : ∀ a b,T a b→¬Reach (ElectionTreeEdgeDeleted T a b) a b)
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation T)
    (noInversion : ∀ a b,T a b→¬(permutation.forward a=b ∧ permutation.forward b=a))
    (a b : V) (first : ElectionTreeTowardOwnImage T permutation a b)
    (second : ElectionTreeTowardOwnImage T permutation b a) : False := by
  have firstNotFixed : permutation.forward a≠a := by
    intro fixed
    have back := first.2
    rw [fixed] at back
    exact bridge a b first.1 (election_tree_fixed_point_ENTIRE_deleted_edge_reach_symmetric symmetric a b back)
  have image : ElectionTreeEdgeDeleted T a b (permutation.forward b) (permutation.forward a) := by
    refine ⟨(invariant b a).mp (symmetric a b first.1),?_⟩
    intro pair
    rcases pair with inverted | fixed
    · exact noInversion a b first.1 ⟨inverted.2,inverted.1⟩
    · exact firstNotFixed fixed.2
  have left := second.2
  rw [election_tree_fixed_point_ENTIRE_deleted_edge_orientation_independent T b a] at left
  have right := election_tree_fixed_point_ENTIRE_deleted_edge_reach_symmetric symmetric a b first.2
  exact bridge a b first.1 (reach_trans (reach_trans left (.tail .refl image)) right)

/-- EVERY orientation of a graph whose edges are bridges is acyclic as
soon as opposite directed edges are excluded. No abstract tree premise. -/
theorem election_tree_fixed_point_ENTIRE_bridge_orientation_IS_acyclic {V : Type}
    {T F : V→V→Prop} (symmetric : ∀ a b,T a b→T b a) (loopless : ∀ a,¬T a a)
    (bridge : ∀ a b,T a b→¬Reach (ElectionTreeEdgeDeleted T a b) a b)
    (included : ∀ a b,F a b→T a b) (noOpposite : ∀ a b,F a b→F b a→False) : Acyclic F := by
  intro a b edge reached
  have different : a≠b := fun same => loopless b (same ▸ included a b edge)
  obtain ⟨xs,path⟩ := reach_has_path reached
  have retained : Reach (ElectionTreeEdgeDeleted T b a) b a := by
    cases path with
    | nil => exact False.elim (different rfl)
    | @cons b c a xs first suffix fresh =>
      have initial : ElectionTreeEdgeDeleted T b a b c := by
        refine ⟨included _ _ first,?_⟩
        intro pair
        rcases pair with closes | repeated
        · have opposite : F b a := closes.2 ▸ first
          exact noOpposite a b edge opposite
        · exact different repeated.1.symm
      have remaining : Reach (ElectionTreeEdgeDeleted T b a) c a :=
        reach_mono (fun u v hit => ⟨included _ _ hit.2.2,fun pair => pair.elim
          (fun close => hit.1 close.1) (fun close => hit.2.1 close.2)⟩)
          (walk_to_reach (walk_avoiding_vertex (path_to_walk suffix) fresh))
      exact reach_trans (.tail .refl initial) remaining
  have reverse := election_tree_fixed_point_ENTIRE_deleted_edge_reach_symmetric symmetric b a retained
  rw [election_tree_fixed_point_ENTIRE_deleted_edge_orientation_independent T b a] at reverse
  exact bridge a b (included a b edge) reverse

/-- Every actual automorphism without edge inversions of a NONEMPTY finite
connected graph whose EVERY edge is a bridge fixes an actual node. The
proof uses the orientation toward each node's own image and a finite sink. -/
theorem election_tree_fixed_point_ENTIRE_finite_connected_BRIDGES_NO_inversions_HAS_fixed_node {V : Type}
    (vertices : FiniteListing V) (nonempty : Nonempty V) {T : V→V→Prop}
    (symmetric : ∀ a b,T a b→T b a) (loopless : ∀ a,¬T a a) (connected : Strong T)
    (bridge : ∀ a b,T a b→¬Reach (ElectionTreeEdgeDeleted T a b) a b)
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation T)
    (noInversion : ∀ a b,T a b→¬(permutation.forward a=b ∧ permutation.forward b=a)) :
    ∃ v,permutation.forward v=v := by
  apply Classical.byContradiction
  intro missing
  let F := ElectionTreeTowardOwnImage T permutation
  have noOpposite : ∀ a b,F a b→F b a→False :=
    election_tree_fixed_point_ENTIRE_own_image_orientation_has_NO_opposites symmetric bridge permutation invariant noInversion
  have acyclic : Acyclic F := election_tree_fixed_point_ENTIRE_bridge_orientation_IS_acyclic symmetric loopless bridge (fun _ _ edge => edge.1) noOpposite
  have backwards : Acyclic (fun a b => F b a) := fun a b edge path => acyclic b a edge (reach_reverse path)
  obtain ⟨sink,noOutgoing⟩ := finite_acyclic_has_source vertices backwards nonempty
  have moved : sink≠permutation.forward sink := fun same => missing ⟨sink,same.symm⟩
  obtain ⟨next,edge,retained⟩ := election_tree_fixed_point_ENTIRE_path_supplies_first_deleted_edge_suffix (connected sink (permutation.forward sink)) moved
  exact noOutgoing next ⟨edge,retained⟩

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- EVERY actual incidence satisfies the generic bridge condition, in
BOTH physical edge orientations and with precisely that edge removed. -/
theorem election_block_cut_fixed_point_ENTIRE_actual_incidence_GENERIC_bridge {V : Type}
    {E : V→V→Prop} (strong : Strong E) (a b : ElectionActualBlockCutNode E)
    (edge : ElectionActualBlockCutEdge E a b) :
    ¬Reach (ElectionTreeEdgeDeleted (ElectionActualBlockCutEdge E) a b) a b := by
  have symmetric : ∀ u v,ElectionActualBlockCutEdge E u v→ElectionActualBlockCutEdge E v u := by
    intro u v
    cases u <;> cases v <;> exact id
  cases a with
  | inl v =>
    cases b with
    | inl w => exact False.elim edge
    | inr B => exact election_block_cut_ENTIRE_EVERY_actual_incidence_IS_BRIDGE strong B ⟨v,edge⟩
  | inr B =>
    cases b with
    | inr C => exact False.elim edge
    | inl v =>
      intro path
      have reversed := election_tree_fixed_point_ENTIRE_deleted_edge_reach_symmetric symmetric (.inr B) (.inl v) path
      rw [election_tree_fixed_point_ENTIRE_deleted_edge_orientation_independent (ElectionActualBlockCutEdge E) (.inr B) (.inl v)] at reversed
      exact election_block_cut_ENTIRE_EVERY_actual_incidence_IS_BRIDGE strong B ⟨v,edge⟩ reversed

/-- EVERY nonempty original strong graph has an ACTUAL fixed block-cut node
under its original automorphism. The finite tree and no-inversion hypotheses
are all DERIVED from the actual graph, not supplied by a grammar. -/
theorem election_block_cut_fixed_point_ENTIRE_NONEMPTY_original_GRAPH_HAS_actual_FIXED_node {V : Type}
    (vertices : FiniteListing V) (nonempty : Nonempty V) {E : V→V→Prop} (strong : Strong E)
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E) :
    ∃ node : ElectionActualBlockCutNode E,(electionActualBlockCutPermutation permutation invariant).forward node=node := by
  have symmetric : ∀ u v,ElectionActualBlockCutEdge E u v→ElectionActualBlockCutEdge E v u := by
    intro u v
    cases u <;> cases v <;> exact id
  have loopless : ∀ u,¬ElectionActualBlockCutEdge E u u := by
    intro u
    cases u <;> exact id
  obtain ⟨v⟩ := nonempty
  exact election_tree_fixed_point_ENTIRE_finite_connected_BRIDGES_NO_inversions_HAS_fixed_node
    (electionActualBlockCutNodeListing vertices E) ⟨.inl v⟩ symmetric loopless
    (election_block_cut_ENTIRE_actual_incidence_graph_CONNECTED vertices strong)
    (election_block_cut_fixed_point_ENTIRE_actual_incidence_GENERIC_bridge strong)
    (electionActualBlockCutPermutation permutation invariant)
    (election_block_cut_ENTIRE_actual_permutation_preserves_EVERY_incidence permutation invariant)
    (fun a b edge => election_block_cut_ENTIRE_actual_permutation_has_NO_incidence_inversions permutation invariant edge)

/-- A physical vertex derangement of EVERY NONEMPTY original strong graph
has exactly ONE invariant ACTUAL maximal proper support block, bridges
included. Both existence and uniqueness are original-graph theorems. -/
theorem election_block_cut_fixed_point_ENTIRE_NONEMPTY_original_DERANGEMENT_HAS_UNIQUE_actual_BLOCK {V : Type}
    (vertices : FiniteListing V) (nonempty : Nonempty V) {E : V→V→Prop} (strong : Strong E)
    (permutation : LabelIso V V) (invariant : PermutationInvariant permutation E)
    (derangement : ∀ v,permutation.forward v≠v) :
    ∃ B : ElectionActualProperSupportBlock E,(∀ v,B.val v↔B.val (permutation.forward v)) ∧
      ∀ C : ElectionActualProperSupportBlock E,(∀ v,C.val v↔C.val (permutation.forward v))→C=B := by
  obtain ⟨node,fixed⟩ := election_block_cut_fixed_point_ENTIRE_NONEMPTY_original_GRAPH_HAS_actual_FIXED_node vertices nonempty strong permutation invariant
  obtain ⟨B,_,baseInvariant⟩ := election_block_cut_ENTIRE_derangement_FIXED_node_IS_actual_invariant_BLOCK permutation invariant derangement node fixed
  exact ⟨B,baseInvariant,fun C otherInvariant => election_block_cut_ENTIRE_derangement_original_invariant_BLOCK_UNIQUE
    strong permutation invariant derangement C B otherInvariant baseInvariant⟩

/-- The literal original everywhere-valid fixed graph stock, before
choosing any block, frame, representation or source data. -/
abbrev ElectionBlockCutOriginalFixedGraph {V : Type} (permutation : LabelIso V V) :=
  {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant permutation graph.val}

/-- Forgetting the marked block keeps the ENTIRE original graph. -/
def electionBlockCutOriginalForgetMarked {V : Type} (permutation : LabelIso V V)
    (graph : ElectionBlockTreeOriginalFixedMarkedGraph permutation) : ElectionBlockCutOriginalFixedGraph permutation :=
  ⟨⟨graph.val.fst.val,graph.val.fst.property.2.1,graph.val.fst.property.1,
    fun r _ => graph.val.fst.property.2.2 r⟩,graph.property.1⟩

/-- Extract the uniquely DERIVED invariant ACTUAL block from the whole
original graph, independently of every allocation/source representation. -/
noncomputable def electionBlockCutDerangementMarkOriginal {V : Type} (vertices : FiniteListing V)
    (nonempty : Nonempty V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v)
    (graph : ElectionBlockCutOriginalFixedGraph permutation) : ElectionBlockTreeOriginalFixedMarkedGraph permutation :=
  let block := election_block_cut_fixed_point_ENTIRE_NONEMPTY_original_DERANGEMENT_HAS_UNIQUE_actual_BLOCK
    vertices nonempty graph.val.property.1 permutation graph.property derangement
  ⟨⟨⟨graph.val.val,graph.val.property.2.1,graph.val.property.1,fun r => graph.val.property.2.2 r True.intro⟩,
    Classical.choose block⟩,graph.property,(Classical.choose_spec block).1⟩

/-- BOTH full original unmarked/actual-block-marked graph maps under a
physical derangement. Every graph arc is the identity at BOTH ends; no
weaker graph stock, extra mark or assumed block-tree premise occurs. -/
noncomputable def electionBlockCutDerangementWholeOriginalGraphLabels {V : Type} (vertices : FiniteListing V)
    (nonempty : Nonempty V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v) :
    LabelIso (ElectionBlockCutOriginalFixedGraph permutation) (ElectionBlockTreeOriginalFixedMarkedGraph permutation) where
  forward := electionBlockCutDerangementMarkOriginal vertices nonempty permutation derangement
  backward := electionBlockCutOriginalForgetMarked permutation
  left_inverse _graph := Subtype.ext (Subtype.ext rfl)
  right_inverse graph := election_block_cut_ENTIRE_derangement_WHOLE_original_marked_GRAPH_FORGET_injective permutation derangement _ graph rfl

/-- ENTIRE original unmarked count equals the ENTIRE actual-block-marked
count for EVERY nonempty physical derangement, by BOTH whole graph inverses. -/
theorem election_block_cut_fixed_point_ENTIRE_NONEMPTY_DERANGEMENT_original_UNMARKED_GRAPH_count_IS_actual_BLOCK_count {V : Type}
    (vertices : FiniteListing V) (nonempty : Nonempty V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v) :
    actualAllValidStrongFixedNumber vertices permutation=
      finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩ := by
  let labels := electionBlockCutDerangementWholeOriginalGraphLabels vertices nonempty permutation derangement
  exact cardinality_bijection
    ⟨subtypeListing (rootSubsetGraphListing vertices (fun _ => True)) (fun graph => PermutationInvariant permutation graph.val)⟩
    ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- ENTIRE original unmarked derangement count is the exact pure cycle-profile
operator: cycle-binomial BASE selections, genuine RMT base, full guarded
matrix/phase products and ACTUAL literal rooted F(C) getters. -/
theorem election_block_cut_fixed_point_ENTIRE_NONEMPTY_DERANGEMENT_original_UNMARKED_GRAPH_count_IS_numeric_SOURCE_operator {V : Type}
    (vertices : FiniteListing V) (nonempty : Nonempty V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v) :
    actualAllValidStrongFixedNumber vertices permutation=
      electionBlockTreeNumericMarkedSourceCount (actualPermutationNumericProfile vertices permutation) :=
  (election_block_cut_fixed_point_ENTIRE_NONEMPTY_DERANGEMENT_original_UNMARKED_GRAPH_count_IS_actual_BLOCK_count vertices nonempty permutation derangement).trans
    (election_block_tree_profiles_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_numeric_cycle_SOURCE_operator vertices permutation)

/-- The ACTUAL sequential ONE shared rooted-cache execution after EVERY
prior history counts the ENTIRE original unmarked graph stock under a
nonempty physical derangement. No cache-model premise or graph oracle. -/
theorem election_block_cut_fixed_point_ENTIRE_NONEMPTY_DERANGEMENT_actual_SHARED_CACHE_ALL_histories_IS_original_UNMARKED_GRAPH_count {V : Type}
    (vertices : FiniteListing V) (nonempty : Nonempty V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v)
    (requests : List Nat) :
    (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation (electionRootedCycleCacheHistory requests)).snd=
      actualAllValidStrongFixedNumber vertices permutation :=
  (election_block_tree_source_ENTIRE_ALL_actual_prior_histories_WHOLE_original_fixed_GRAPH_count vertices permutation requests).2.trans
    (election_block_cut_fixed_point_ENTIRE_NONEMPTY_DERANGEMENT_original_UNMARKED_GRAPH_count_IS_actual_BLOCK_count vertices nonempty permutation derangement).symm

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The empty original carrier has ONE entire fixed all-valid graph.
This literal stock boundary is kept separate from invariant proper blocks. -/
theorem election_block_cut_fixed_point_ENTIRE_EMPTY_original_UNMARKED_GRAPH_count_ONE {V : Type}
    (vertices : FiniteListing V) (empty : ∀ _v : V,False) (permutation : LabelIso V V) :
    actualAllValidStrongFixedNumber vertices permutation=1 := by
  let graph : ElectionBlockCutOriginalFixedGraph permutation :=
    ⟨⟨fun _ _ => False,fun a _ => False.elim (empty a),fun a => False.elim (empty a),fun r _ => False.elim (empty r)⟩,
      fun a _ => False.elim (empty a)⟩
  have unique : ∀ other : ElectionBlockCutOriginalFixedGraph permutation,graph=other := by
    intro other
    apply Subtype.ext
    apply Subtype.ext
    funext a
    exact False.elim (empty a)
  have count := cardinality_bijection
    ⟨subtypeListing (rootSubsetGraphListing vertices (fun _ => True)) (fun graph => PermutationInvariant permutation graph.val)⟩
    ⟨unitListing⟩ (fun _ => ()) (fun _ => graph) unique (fun value => by cases value;rfl)
  exact count.trans (cardinality_from_listing ⟨unitListing⟩ unitListing)

/-- The empty carrier has NO actual proper block and ZERO marked graphs.
It is never sent through the nonempty fixed-block existence theorem. -/
theorem election_block_cut_fixed_point_ENTIRE_EMPTY_original_MARKED_GRAPH_count_ZERO {V : Type}
    (vertices : FiniteListing V) (empty : ∀ _v : V,False) (permutation : LabelIso V V) :
    finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩=0 := by
  apply cardinality_empty
  intro graph
  obtain ⟨v,_⟩ := graph.val.snd.property.1.1
  exact empty v

/-- The numeric marked source operator retains its actual empty ZERO,
rather than being relabeled as the unmarked empty graph. -/
theorem election_block_cut_fixed_point_ENTIRE_EMPTY_numeric_MARKED_SOURCE_operator_ZERO {V : Type}
    (vertices : FiniteListing V) (empty : ∀ _v : V,False) (permutation : LabelIso V V) :
    electionBlockTreeNumericMarkedSourceCount (actualPermutationNumericProfile vertices permutation)=0 :=
  (election_block_tree_profiles_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_numeric_cycle_SOURCE_operator vertices permutation).symm.trans
    (election_block_cut_fixed_point_ENTIRE_EMPTY_original_MARKED_GRAPH_count_ZERO vertices empty permutation)

/-- Exact mathematical derangement graph count using the derived complete
block-marked source operator, with the ORIGINAL empty graph stock explicit.
This is not a claim of the separate whole literal PROGRAM certificate. -/
noncomputable def electionBlockTreeNumericDerangementGraphCount (profile : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight profile=0 then 1 else electionBlockTreeNumericMarkedSourceCount profile

/-- ENTIRE original unmarked derangement graph census at EVERY order,
including the actual empty carrier, is the exact numeric cycle-profile
block/source formula with its separate original empty-stock boundary. -/
theorem election_block_cut_fixed_point_ENTIRE_ALL_original_DERANGEMENT_GRAPH_count_IS_numeric_cycle_profile_formula {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v) :
    actualAllValidStrongFixedNumber vertices permutation=
      electionBlockTreeNumericDerangementGraphCount (actualPermutationNumericProfile vertices permutation) := by
  by_cases nonempty : Nonempty V
  · obtain ⟨v⟩ := nonempty
    have positive : 0<numericCycleProfileWeight (actualPermutationNumericProfile vertices permutation) := by
      rw [actual_permutation_numeric_profile_weight]
      exact List.length_pos_of_mem (vertices.complete v)
    unfold electionBlockTreeNumericDerangementGraphCount
    rw [ite_eq_right (Nat.ne_of_gt positive)]
    exact election_block_cut_fixed_point_ENTIRE_NONEMPTY_DERANGEMENT_original_UNMARKED_GRAPH_count_IS_numeric_SOURCE_operator vertices ⟨v⟩ permutation derangement
  · have empty : ∀ _v : V,False := fun v => nonempty ⟨v⟩
    have none : vertices.elements=[] := by
      cases same : vertices.elements with
      | nil => rfl
      | cons v rest => exact False.elim (empty v)
    have zero : numericCycleProfileWeight (actualPermutationNumericProfile vertices permutation)=0 := by
      rw [actual_permutation_numeric_profile_weight,none]
      rfl
    unfold electionBlockTreeNumericDerangementGraphCount
    rw [ite_eq_left zero]
    exact election_block_cut_fixed_point_ENTIRE_EMPTY_original_UNMARKED_GRAPH_count_ONE vertices empty permutation

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The complete cycle-binomial grouping for EVERY numeric profile,
including arbitrary unused support bounds and empty populations. -/
theorem election_block_cycle_profiles_ENTIRE_numeric_selection_NAT_binomial_SUM
    (profile : NumericCycleProfile) (weight : NumericCycleProfile→NumericCycleProfile→Nat)
    (invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d) :
    ((invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.map (fun selected =>
      weight (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
        (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected))).sum=
    ((numericCycleSelectionVectorListing profile).elements.map (fun selected => electionRMTSupportCycleBinomial profile selected*
      weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum := by
  apply Int.ofNat_inj.mp
  have grouped := numeric_invariant_selection_profile_sum profile (fun first last => (weight first last : Int))
    (fun a b c d first last => congrArg Int.ofNat (invariant a b c d first last))
  have left := sum_map_nat_cast (invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements
    (fun selected => weight (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
      (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected))
  have right := sum_map_nat_cast (numericCycleSelectionVectorListing profile).elements
    (fun selected => electionRMTSupportCycleBinomial profile selected*
      weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))
  refine left.symm.trans (grouped.trans (Eq.trans ?_ right))
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [election_focus_SET_ENTIRE_binomial_nat_cast]
  exact (Int.natCast_mul _ _).symm

/-- The ENTIRE actual invariant-base sum can be grouped into ANY numeric
presentation of the SAME original cycle inventory, not only its current bound. -/
theorem election_block_cycle_profiles_ENTIRE_actual_selection_ANY_numeric_profile_NAT_binomial_SUM {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity)
    (weight : NumericCycleProfile→NumericCycleProfile→Nat)
    (invariant : ∀ a b c d,a.multiplicity=b.multiplicity→c.multiplicity=d.multiplicity→weight a c=weight b d) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      weight (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected))).sum=
    ((numericCycleSelectionVectorListing profile).elements.map (fun selected => electionRMTSupportCycleBinomial profile selected*
      weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum := by
  let target := numericCycleProfileVertexListing profile
  let phi := numericCycleProfilePermutation profile
  let labels := numericCycleProfileSourceLabels vertices permutation profile same
  let commutes := numeric_cycle_profile_source_labels_commutes vertices permutation profile same
  let marks := invariantPredicateRelabelLabels labels permutation phi commutes
  have transported := weighted_sum_relabel (invariantPredicateListing vertices permutation) (invariantPredicateListing target phi) marks
    (fun selected => weight (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected))
    (fun selected => weight (actualMarkedNumericProfile target phi selected) (actualUnmarkedNumericProfile target phi selected)) (by
      intro selected
      have compatible : ∀ v,selected.val v↔(marks.forward selected).val (labels.forward v) := by
        intro v
        change selected.val v↔selected.val (labels.backward (labels.forward v))
        rw [labels.left_inverse]
      exact invariant _ _ _ _
        (actual_marked_numeric_profile_relabel vertices target labels permutation phi commutes selected (marks.forward selected) compatible)
        (actual_unmarked_numeric_profile_relabel vertices target labels permutation phi commutes selected (marks.forward selected) compatible))
  exact transported.trans (election_block_cycle_profiles_ENTIRE_numeric_selection_NAT_binomial_SUM profile weight invariant)

/-- Complete numeric base/private source weight at the original parent call
bound. It includes the genuine original RMT count and every guarded matrix. -/
noncomputable def electionBlockTreeNumericSelectionSourceWeight (bound : Nat) (base privateProfile : NumericCycleProfile) : Nat :=
  electionRMTNumericOriginalBlockCount base*electionBlockTreeNumericHistogramSourceOperator bound privateProfile base

theorem election_block_cycle_profiles_ENTIRE_selection_source_weight_TWO_inventory_invariant
    (bound : Nat) (a b c d : NumericCycleProfile) (bases : a.multiplicity=b.multiplicity) (privateInventory : c.multiplicity=d.multiplicity) :
    electionBlockTreeNumericSelectionSourceWeight bound a c=electionBlockTreeNumericSelectionSourceWeight bound b d :=
  (congrArg (fun count => count*electionBlockTreeNumericHistogramSourceOperator bound c a)
    (election_rmt_global_EULER_ENTIRE_numeric_original_BLOCK_inventory_invariant a b bases)).trans
    (congrArg (fun count => electionRMTNumericOriginalBlockCount b*count)
      (election_block_tree_profiles_ENTIRE_numeric_guarded_source_operator_TWO_inventory_invariant bound c d a b privateInventory bases))

/-- Every actual whole physical allocation/source sum is the complete numeric
cycle-binomial operator in ANY presentation of its true inventory. Neither
support-bound equality nor a realized matrix is an input premise. -/
theorem election_block_cycle_profiles_ENTIRE_WHOLE_actual_source_sum_IS_ANY_numeric_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionBlockTreeWholePrivateHistogramSourceCount vertices permutation=electionBlockTreeNumericMarkedSourceCount profile := by
  let weight := electionBlockTreeNumericSelectionSourceWeight (vertices.elements.length-1)
  have normalized : electionBlockTreeWholePrivateHistogramSourceCount vertices permutation=
      ((invariantPredicateListing vertices permutation).elements.map (fun base =>
        weight (actualMarkedNumericProfile vertices permutation base) (actualUnmarkedNumericProfile vertices permutation base))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro base _
    exact congrArg (fun source => electionBlockTreeSelectedNumericBaseCount vertices permutation base*source)
      (election_block_tree_profiles_ENTIRE_selected_actual_BASE_IS_TWO_numeric_profiles vertices permutation base)
  have grouped := election_block_cycle_profiles_ENTIRE_actual_selection_ANY_numeric_profile_NAT_binomial_SUM vertices permutation profile same weight
    (election_block_cycle_profiles_ENTIRE_selection_source_weight_TWO_inventory_invariant (vertices.elements.length-1))
  have size : numericCycleProfileWeight profile=vertices.elements.length :=
    (numeric_cycle_profile_weight_invariant profile (actualPermutationNumericProfile vertices permutation) same.symm).trans
      (actual_permutation_numeric_profile_weight vertices permutation)
  refine normalized.trans (grouped.trans ?_)
  unfold electionBlockTreeNumericMarkedSourceCount
  rw [size]
  rfl

/-- ENTIRE original block-marked fixed graph count has the same complete
numeric source formula in EVERY presentation of the original cycle inventory. -/
theorem election_block_cycle_profiles_ENTIRE_original_MARKED_GRAPH_count_IS_ANY_numeric_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩=electionBlockTreeNumericMarkedSourceCount profile :=
  (election_block_tree_histogram_ENTIRE_ALL_original_fixed_marked_GRAPH_count_IS_explicit_MATRIX_SOURCE_base_SUM vertices permutation).trans
    (election_block_cycle_profiles_ENTIRE_WHOLE_actual_source_sum_IS_ANY_numeric_profile vertices permutation profile same)

/-- The WHOLE cycle-binomial/RMT/guarded-matrix/actual rooted-source operator
is independent of ALL unused profile support bounds, including empty data. -/
theorem election_block_cycle_profiles_ENTIRE_WHOLE_numeric_MARKED_SOURCE_operator_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionBlockTreeNumericMarkedSourceCount first=electionBlockTreeNumericMarkedSourceCount second :=
  (election_block_cycle_profiles_ENTIRE_original_MARKED_GRAPH_count_IS_ANY_numeric_profile
    (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first) first (numeric_cycle_profile_permutation_inventory first)).symm.trans
    (election_block_cycle_profiles_ENTIRE_original_MARKED_GRAPH_count_IS_ANY_numeric_profile
      (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same))

/-- The complete derangement graph formula, including its ORIGINAL empty
boundary, depends only on the full inventory and not unused support bounds. -/
theorem election_block_cycle_profiles_ENTIRE_WHOLE_numeric_DERANGEMENT_GRAPH_formula_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionBlockTreeNumericDerangementGraphCount first=electionBlockTreeNumericDerangementGraphCount second := by
  unfold electionBlockTreeNumericDerangementGraphCount
  rw [numeric_cycle_profile_weight_invariant first second same,
    election_block_cycle_profiles_ENTIRE_WHOLE_numeric_MARKED_SOURCE_operator_inventory_invariant first second same]

/-- EVERY-order original unmarked derangement graph count equals the full
numeric formula in ANY presentation of its exact full original inventory. -/
theorem election_block_cycle_profiles_ENTIRE_ALL_original_DERANGEMENT_GRAPH_count_IS_ANY_numeric_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (derangement : ∀ v,permutation.forward v≠v)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    actualAllValidStrongFixedNumber vertices permutation=electionBlockTreeNumericDerangementGraphCount profile :=
  (election_block_cut_fixed_point_ENTIRE_ALL_original_DERANGEMENT_GRAPH_count_IS_numeric_cycle_profile_formula vertices permutation derangement).trans
    (election_block_cycle_profiles_ENTIRE_WHOLE_numeric_DERANGEMENT_GRAPH_formula_inventory_invariant
      (actualPermutationNumericProfile vertices permutation) profile same)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The canonical action of EVERY profile without unit cycles is a genuine
physical vertex derangement, including the empty carrier. -/
theorem election_block_cycle_profiles_ENTIRE_absent_unit_IS_canonical_DERANGEMENT
    (profile : NumericCycleProfile) (absent : profile.multiplicity 1=0) :
    ∀ v : NumericCycleProfileVertex profile,(numericCycleProfilePermutation profile).forward v≠v := by
  intro v fixed
  have positive := permutation_fixed_header_has_unit_cycle (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) v fixed
  rw [congrFun (numeric_cycle_profile_permutation_inventory profile) 1,absent] at positive
  exact Nat.lt_irrefl 0 positive

/-- EVERY numeric derangement profile, with arbitrary unused support bounds,
has the complete original unmarked census and separate original empty boundary. -/
theorem election_block_cycle_profiles_ENTIRE_ALL_numeric_DERANGEMENT_GRAPH_count
    (profile : NumericCycleProfile) (absent : profile.multiplicity 1=0) :
    electionNumericAllValidStrongCount profile=electionBlockTreeNumericDerangementGraphCount profile :=
  election_block_cycle_profiles_ENTIRE_ALL_original_DERANGEMENT_GRAPH_count_IS_ANY_numeric_profile
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
    (election_block_cycle_profiles_ENTIRE_absent_unit_IS_canonical_DERANGEMENT profile absent) profile
    (numeric_cycle_profile_permutation_inventory profile)

/-- A complete derived all-class graph formula: fixed-unit profiles use the
ACTUAL literal rooted F(C) getter after removing ONE original fixed label;
derangements use the full cycle-binomial/RMT/guarded-matrix/source operator.
The original empty graph boundary is retained explicitly. -/
noncomputable def electionBlockTreeNumericAllValidGraphCount (profile : NumericCycleProfile) : Nat :=
  if 0<profile.multiplicity 1 then
    electionBlockTreeRootedSourceCount (numericCycleProfileWeight profile-1) (numericCycleProfileRemoveUnit profile)
  else electionBlockTreeNumericDerangementGraphCount profile

/-- ENTIRE TRUE original unmarked graph count for EVERY numeric cycle profile
is the complete derived rooted-source/RMT/matrix formula at ALL orders.
Identification with the whole literal unrooted source is still separate. -/
theorem election_block_cycle_profiles_ENTIRE_ALL_numeric_original_UNMARKED_GRAPH_count_IS_complete_derived_SOURCE_formula
    (profile : NumericCycleProfile) :
    electionNumericAllValidStrongCount profile=electionBlockTreeNumericAllValidGraphCount profile := by
  unfold electionBlockTreeNumericAllValidGraphCount
  by_cases present : 0<profile.multiplicity 1
  · rw [ite_eq_left present,election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles]
    have fits : numericCycleProfileWeight (numericCycleProfileRemoveUnit profile)≤numericCycleProfileWeight profile-1 :=
      Nat.le_of_eq (numeric_unit_cycle_removal_weight profile present)
    rw [ite_eq_left fits]
    exact election_numeric_all_valid_ENTIRE_unit_removed_derived_count profile present
  · rw [ite_eq_right present]
    exact election_block_cycle_profiles_ENTIRE_ALL_numeric_DERANGEMENT_GRAPH_count profile (by omega)

/-- EVERY original physical permutation, fixed points or derangements, has
the SAME whole graph count as the complete derived formula in ANY numeric
presentation of the exact original inventory. -/
theorem election_block_cycle_profiles_ENTIRE_ALL_original_UNMARKED_GRAPH_count_IS_ANY_complete_numeric_SOURCE_formula {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    actualAllValidStrongFixedNumber vertices permutation=electionBlockTreeNumericAllValidGraphCount profile :=
  (election_all_valid_strong_ENTIRE_numeric_profile_model vertices permutation profile same).trans
    (election_block_cycle_profiles_ENTIRE_ALL_numeric_original_UNMARKED_GRAPH_count_IS_complete_derived_SOURCE_formula profile)

/-- The full two-branch source formula is invariant under ALL unused bounds,
including branch selection, empty data and the actual rooted query bound. -/
theorem election_block_cycle_profiles_ENTIRE_complete_numeric_SOURCE_formula_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionBlockTreeNumericAllValidGraphCount first=electionBlockTreeNumericAllValidGraphCount second :=
  (election_block_cycle_profiles_ENTIRE_ALL_numeric_original_UNMARKED_GRAPH_count_IS_complete_derived_SOURCE_formula first).symm.trans
    ((election_numeric_all_valid_ENTIRE_profile_invariant first second same).trans
      (election_block_cycle_profiles_ENTIRE_ALL_numeric_original_UNMARKED_GRAPH_count_IS_complete_derived_SOURCE_formula second))

/-- The ORIGINAL full source-word getter is now the complete derived formula
on EVERY positive word, including repetitions, empty words and both branches. -/
theorem election_block_cycle_profiles_ENTIRE_original_SOURCE_word_getter_ALL_positive_words
    (word : List Nat) (positive : ∀ length,length∈word→0<length) :
    electionAllValidSourceWordCount word=electionBlockTreeNumericAllValidGraphCount (standaloneUnlabeledWordProfile word positive) := by
  unfold electionAllValidSourceWordCount
  rw [dite_eq_left positive]
  exact election_block_cycle_profiles_ENTIRE_ALL_numeric_original_UNMARKED_GRAPH_count_IS_complete_derived_SOURCE_formula _

/-- The literal source-word semantic getter, including its actual rejected
nonpositive branch, is the complete explicit two-branch derived source formula.
This does not assert the remaining whole literal cycle-index PROGRAM port. -/
theorem election_block_cycle_profiles_ENTIRE_original_SOURCE_word_getter_ALL_words
    (word : List Nat) : electionAllValidSourceWordCount word=
      if positive : ∀ length,length∈word→0<length then
        electionBlockTreeNumericAllValidGraphCount (standaloneUnlabeledWordProfile word positive) else 0 := by
  by_cases positive : ∀ length,length∈word→0<length
  · rw [dite_eq_left positive]
    exact election_block_cycle_profiles_ENTIRE_original_SOURCE_word_getter_ALL_positive_words word positive
  · unfold electionAllValidSourceWordCount
    rw [dite_eq_right positive,dite_eq_right positive]

/-- The ORIGINAL normalized unrooted cycle coefficient is identified with the
complete derived graph formula divided by the ACTUAL whole cycle centralizer.
The remaining B-substitution coefficient/source PROGRAM join is separate. -/
theorem election_block_cycle_profiles_ENTIRE_original_UNROOTED_cycle_coefficient_IS_complete_SOURCE_formula
    (profile : NumericCycleProfile) : electionOriginalUnrootedCycleCoefficient profile=
      mkRat (electionBlockTreeNumericAllValidGraphCount profile : Int) (numericCycleCentralizerFactor profile) := by
  unfold electionOriginalUnrootedCycleCoefficient
  rw [election_block_cycle_profiles_ENTIRE_ALL_numeric_original_UNMARKED_GRAPH_count_IS_complete_derived_SOURCE_formula]

/-- The actual Counter-based cycle centralizer and native rational-to-integer
extraction recover the ENTIRE original unmarked source-word graph count from
the independently derived whole graph formula at EVERY profile/order. -/
theorem election_block_cycle_profiles_ENTIRE_native_CENTRALIZER_integer_extraction_ALL_profiles
    (profile : NumericCycleProfile) :
    (mkRat (electionBlockTreeNumericAllValidGraphCount profile : Int) (numericCycleCentralizerFactor profile)*
      (electionSourceCycleCentralizer (unrestrictedCycleProfileWord profile) : Rat)).floor.toNat=
      electionAllValidSourceWordCount (unrestrictedCycleProfileWord profile) := by
  rw [election_source_cycle_centralizer_ENTIRE_numeric_profile,
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)),
    Rat.floor_intCast,Int.toNat_natCast,election_all_valid_source_word_ENTIRE_numeric_profile,
    election_block_cycle_profiles_ENTIRE_ALL_numeric_original_UNMARKED_GRAPH_count_IS_complete_derived_SOURCE_formula]

/-- The ORIGINAL shared rooted-cache run after EVERY prior history agrees
with the numeric WHOLE marked source operator in ANY presentation of its
original physical inventory, including changed unused support bounds. -/
theorem election_block_cycle_profiles_ENTIRE_actual_SHARED_CACHE_ALL_histories_ANY_numeric_profile {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (requests : List Nat) :
    (electionBlockTreeEntireMarkedSourceCacheRun vertices permutation (electionRootedCycleCacheHistory requests)).snd=
      electionBlockTreeNumericMarkedSourceCount profile :=
  (election_block_tree_source_ENTIRE_ALL_actual_prior_histories_WHOLE_original_fixed_GRAPH_count vertices permutation requests).2.trans
    (election_block_cycle_profiles_ENTIRE_original_MARKED_GRAPH_count_IS_ANY_numeric_profile vertices permutation profile same)

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The complete private matrix/source kernel divided by its ACTUAL private
cycle centralizer. This retains all phase and impossible-matrix guards. -/
noncomputable def electionBlockTreeNormalizedPrivateSourceKernel (bound : Nat) (privateProfile base : NumericCycleProfile) : Rat :=
  mkRat (electionBlockTreeNumericHistogramSourceOperator bound privateProfile base : Int) (numericCycleCentralizerFactor privateProfile)

/-- Normalized genuine original RMT block coefficient at its actual base
inventory, before the separate literal unrooted producer identification. -/
noncomputable def electionBlockTreeOriginalBlockCycleCoefficient (base : NumericCycleProfile) : Rat :=
  mkRat (electionRMTNumericOriginalBlockCount base : Int) (numericCycleCentralizerFactor base)

/-- Full outer block-substitution convolution. The private kernel is the
ENTIRE guarded owner/matrix/actual rooted-source sum, not a supplied product. -/
noncomputable def electionBlockTreeNormalizedBlockSourceConvolution (profile : NumericCycleProfile) : Rat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    electionBlockTreeOriginalBlockCycleCoefficient (numericCycleSelectedProfile profile selected)*
      electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
        (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))).sum

/-- EVERY original base-cycle binomial cancels against BOTH complete selected
and remaining centralizers. All repeated cycles and full phase weights remain. -/
theorem election_block_substitution_ENTIRE_cycle_BINOMIAL_FULL_centralizer_cell
    (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    mkRat ((electionRMTSupportCycleBinomial profile selected*
      (electionRMTNumericOriginalBlockCount (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected)) : Nat) : Int)
      (numericCycleCentralizerFactor profile)=
      electionBlockTreeOriginalBlockCycleCoefficient (numericCycleSelectedProfile profile selected)*
        electionBlockTreeNormalizedPrivateSourceKernel (numericCycleProfileWeight profile-1)
          (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) := by
  have cell := election_full_profile_ENTIRE_binomial_centralizer_integer_cell profile selected
    (electionRMTNumericOriginalBlockCount (numericCycleSelectedProfile profile selected) : Int)
    (electionBlockTreeNumericHistogramSourceOperator (numericCycleProfileWeight profile-1)
      (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected) : Int)
  rw [election_focus_SET_ENTIRE_binomial_nat_cast] at cell
  simpa only [electionRMTSupportCycleBinomial,electionBlockTreeOriginalBlockCycleCoefficient,
    electionBlockTreeNormalizedPrivateSourceKernel,Int.natCast_mul,Int.mul_assoc] using cell

/-- ENTIRE normalized original marked graph/source count is the full outer
block coefficient / private source-kernel convolution. No conditional Adams
product or source composition correctness is an input premise. -/
theorem election_block_substitution_ENTIRE_WHOLE_marked_SOURCE_count_FULL_normalized_convolution
    (profile : NumericCycleProfile) :
    mkRat (electionBlockTreeNumericMarkedSourceCount profile : Int) (numericCycleCentralizerFactor profile)=
      electionBlockTreeNormalizedBlockSourceConvolution profile := by
  unfold electionBlockTreeNumericMarkedSourceCount electionBlockTreeNormalizedBlockSourceConvolution
  rw [←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact election_block_substitution_ENTIRE_cycle_BINOMIAL_FULL_centralizer_cell profile selected

/-- The normalized count of EVERY actual original fixed marked graph equals
the complete normalized block/private source convolution in ANY true inventory
presentation. No original graph, slot, phase or population is omitted. -/
theorem election_block_substitution_ENTIRE_original_MARKED_GRAPH_FULL_normalized_convolution {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    mkRat (finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩ : Int)
      (numericCycleCentralizerFactor profile)=electionBlockTreeNormalizedBlockSourceConvolution profile := by
  rw [election_block_cycle_profiles_ENTIRE_original_MARKED_GRAPH_count_IS_ANY_numeric_profile vertices permutation profile same]
  exact election_block_substitution_ENTIRE_WHOLE_marked_SOURCE_count_FULL_normalized_convolution profile

/-- The original normalized unrooted derangement coefficient is the ENTIRE
block/private convolution at EVERY positive original order. Its original
empty graph is retained as a distinct ONE boundary, not made into a block. -/
theorem election_block_substitution_ENTIRE_original_DERANGEMENT_coefficient_FULL_convolution_EMPTY_boundary
    (profile : NumericCycleProfile) (absent : profile.multiplicity 1=0) :
    electionOriginalUnrootedCycleCoefficient profile=
      if numericCycleProfileWeight profile=0 then 1 else electionBlockTreeNormalizedBlockSourceConvolution profile := by
  unfold electionOriginalUnrootedCycleCoefficient
  rw [election_block_cycle_profiles_ENTIRE_ALL_numeric_DERANGEMENT_GRAPH_count profile absent]
  unfold electionBlockTreeNumericDerangementGraphCount
  by_cases empty : numericCycleProfileWeight profile=0
  · rw [ite_eq_left empty,ite_eq_left empty]
    have denominator : numericCycleCentralizerFactor profile=1 := by
      have shape : profile.multiplicity=(fun _ => 0) := by
        have verticesEmpty : (numericCycleProfileVertexListing profile).elements=[] :=
          List.length_eq_zero_iff.mp ((numeric_cycle_profile_vertex_weight profile).trans empty)
        funext length
        have inventory := congrFun (numeric_cycle_profile_permutation_inventory profile) length
        rw [← inventory]
        unfold PermutationOrbitInventory
        have noOrbit : (permutationOrbitListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro orbit _
          have point := permutationOrbitRepresentative (numericCycleProfilePermutation profile) orbit
          have member := (numericCycleProfileVertexListing profile).complete point
          rw [verticesEmpty] at member
          exact List.not_mem_nil member
        rw [noOrbit]
        rfl
      rw [election_numeric_centralizer_ENTIRE_compound_product]
      have term : ∀ length : Fin (profile.bound+1),length.val^(profile.multiplicity length.val)*Factorial (profile.multiplicity length.val)=1 := by
        intro length
        rw [congrFun shape length.val]
        rfl
      have product : ∀ labels : List (Fin (profile.bound+1)),
          (labels.map (fun length => length.val^(profile.multiplicity length.val)*Factorial (profile.multiplicity length.val))).prod=1 := by
        intro labels
        induction labels with
        | nil => rfl
        | cons length rest ih => simp only [List.map_cons,List.prod_cons,term length,ih,Nat.one_mul]
      exact product _
    rw [denominator,mk_rat_integer]
    rfl
  · rw [ite_eq_right empty,ite_eq_right empty]
    exact election_block_substitution_ENTIRE_WHOLE_marked_SOURCE_count_FULL_normalized_convolution profile

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- ALL actual orbits of a genuine finite cyclic roster are the same.
This is derived from its literal cyclic power action. -/
theorem election_block_adams_ENTIRE_cyclic_actual_orbits_ALL_equal (period : Nat) (positive : 0<period)
    (first second : PermutationOrbit (cyclicPermutation period positive)) : first=second := by
  induction first using Quotient.inductionOn with
  | h a =>
    induction second using Quotient.inductionOn with
    | h b => exact permutation_orbit_eq_iff.mpr (cyclic_single_orbit period positive a b)

/-- BOTH actual cyclic-orbit / singleton maps. No source-period assumption. -/
def electionBlockCyclicOrbitUnitLabels (period : Nat) (positive : 0<period) :
    LabelIso (PermutationOrbit (cyclicPermutation period positive)) Unit where
  forward _ := ()
  backward _ := permutationOrbitOf (cyclicPermutation period positive) ⟨0,positive⟩
  left_inverse orbit := election_block_adams_ENTIRE_cyclic_actual_orbits_ALL_equal period positive _ orbit
  right_inverse value := by cases value;rfl

/-- EVERY actual cyclic roster orbit has its genuine literal period. -/
theorem election_block_adams_ENTIRE_cyclic_actual_orbit_PERIOD (period : Nat) (positive : 0<period)
    (orbit : PermutationOrbit (cyclicPermutation period positive)) :
    finiteOrbitPeriod (finListing period) (cyclicPermutation period positive) orbit=period :=
  exact_permutation_period_unique _ _ _ _ (finite_orbit_period_exact _ _ orbit)
    ⟨positive,cyclic_power_returns period positive _,cyclic_power_no_earlier_return period positive _⟩

/-- A one-color matrix row contains EVERY original source cycle in that
length class, even when no equivariant owner realizes the color matrix. -/
theorem election_block_adams_ENTIRE_cyclic_color_matrix_ENTRY_full_original_inventory {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (period : Nat) (positive : 0<period)
    (colors : PermutationOrbit source→PermutationOrbit (cyclicPermutation period positive))
    (length : Fin (vertices.elements.length+1)) (color : PermutationOrbit (cyclicPermutation period positive)) :
    (electionRMTAllPhaseOwnerColorMatrix vertices source (cyclicPermutation period positive) colors length color).val=
      PermutationOrbitInventory vertices source length.val := by
  let rows := tagFiberListing (permutationOrbitListing vertices source) (electionSPActualOwnerHistogramLengthTag vertices source) length
  let split := splitFiberFunction (electionSPActualOwnerHistogramLengthTag vertices source)
    (fun _ => PermutationOrbit (cyclicPermutation period positive)) colors length
  let labels : LabelIso (TagFiber split color) (TagFiber (electionSPActualOwnerHistogramLengthTag vertices source) length) := {
    forward point := point.val
    backward point := ⟨point,election_block_adams_ENTIRE_cyclic_actual_orbits_ALL_equal period positive _ _⟩
    left_inverse _ := Subtype.ext rfl
    right_inverse _ := rfl }
  exact (bijection_listing_length (tagFiberListing rows split color) rows labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (election_rmt_boundary_cycles_ENTIRE_source_period_class_fiber_length_IS_inventory vertices source length)

/-- The ENTIRE unrestricted cyclic source column is the full original
private inventory divided by its genuine target period at ALL lengths.
No divisibility or matrix-realization premise is imposed here. -/
theorem election_block_adams_ENTIRE_cyclic_color_SOURCE_column_ALL_lengths {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity) (period : Nat) (positive : 0<period)
    (colors : PermutationOrbit source→PermutationOrbit (cyclicPermutation period positive))
    (orbit : PermutationOrbit (cyclicPermutation period positive)) :
    (electionBlockTreeHistogramSourceColumn vertices (finListing period) source (cyclicPermutation period positive)
      (electionRMTAllPhaseOwnerColorMatrix vertices source (cyclicPermutation period positive) colors) orbit).multiplicity=
      (numericCycleProfileQuotient profile period positive).multiplicity := by
  have periods := election_block_adams_ENTIRE_cyclic_actual_orbit_PERIOD period positive orbit
  funext q
  change (if within : finiteOrbitPeriod (finListing period) (cyclicPermutation period positive) orbit*q≤vertices.elements.length then
    (electionRMTAllPhaseOwnerColorMatrix vertices source (cyclicPermutation period positive) colors
      ⟨finiteOrbitPeriod (finListing period) (cyclicPermutation period positive) orbit*q,Nat.lt_succ_of_le within⟩ orbit).val else 0)=profile.multiplicity (period*q)
  rw [periods]
  by_cases within : period*q≤vertices.elements.length
  · rw [dite_eq_left within,election_block_adams_ENTIRE_cyclic_color_matrix_ENTRY_full_original_inventory]
    exact congrFun same _
  · rw [dite_eq_right within]
    exact ((congrFun same _).symm.trans ((actualPermutationNumericProfile vertices source).outside (period*q) (by change vertices.elements.length<period*q;omega))).symm

/-- ALL actual cyclic color-matrix source products have ONE genuine full
rooted source factor on the complete period-divided private inventory. -/
theorem election_block_adams_ENTIRE_cyclic_color_WHOLE_source_weight {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity) (period : Nat) (positive : 0<period)
    (bound : Nat) (colors : PermutationOrbit source→PermutationOrbit (cyclicPermutation period positive)) :
    electionBlockTreeHistogramSourceWeight vertices (finListing period) source (cyclicPermutation period positive) bound
      (electionRMTAllPhaseOwnerColorMatrix vertices source (cyclicPermutation period positive) colors)=
      electionBlockTreeRootedSourceCount bound (numericCycleProfileQuotient profile period positive) := by
  let labels := electionBlockCyclicOrbitUnitLabels period positive
  have product := weighted_product_relabel (permutationOrbitListing (finListing period) (cyclicPermutation period positive)) unitListing labels
    (fun orbit => electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn vertices (finListing period) source
      (cyclicPermutation period positive) (electionRMTAllPhaseOwnerColorMatrix vertices source (cyclicPermutation period positive) colors) orbit))
    (fun _ => electionBlockTreeRootedSourceCount bound (numericCycleProfileQuotient profile period positive))
    (fun orbit => election_block_tree_child_source_ENTIRE_literal_source_getter_inventory_invariant _ _ _
      (election_block_adams_ENTIRE_cyclic_color_SOURCE_column_ALL_lengths vertices source profile same period positive colors orbit))
  exact product.trans (by change _*1=_;exact Nat.mul_one _)

/-- BOTH complete one-color assignment maps, retaining EVERY source cycle. -/
def electionBlockCyclicColorAssignmentUnitLabels {U : Type} (source : LabelIso U U) (period : Nat) (positive : 0<period) :
    LabelIso (PermutationOrbit source→PermutationOrbit (cyclicPermutation period positive)) Unit where
  forward _ := ()
  backward _ _ := permutationOrbitOf (cyclicPermutation period positive) ⟨0,positive⟩
  left_inverse colors := funext (fun _ => election_block_adams_ENTIRE_cyclic_actual_orbits_ALL_equal period positive _ _)
  right_inverse value := by cases value;rfl

/-- ENTIRE guarded all-matrix cyclic source kernel equals the exact physical
phase product times ONE actual rooted-source quotient factor. Forbidden
source periods contribute ZERO; empty phase products retain ONE. -/
theorem election_block_adams_ENTIRE_cyclic_WHOLE_guarded_SOURCE_operator_IS_full_PHASE_product {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity) (period : Nat) (positive : 0<period) (bound : Nat) :
    electionBlockTreeHistogramSourceOperator vertices (finListing period) source (cyclicPermutation period positive) bound=
      (((permutationOrbitListing vertices source).elements.map (fun orbit =>
        if period∣finiteOrbitPeriod vertices source orbit then period else 0)).prod)*
        electionBlockTreeRootedSourceCount bound (numericCycleProfileQuotient profile period positive) := by
  let weight := electionBlockTreeHistogramSourceWeight vertices (finListing period) source (cyclicPermutation period positive) bound
  have grouped := election_rmt_all_phase_histogram_ENTIRE_actual_color_GUARDED_MULTINOMIAL_SUM vertices (finListing period) source
    (cyclicPermutation period positive) weight
  have rows : ∀ colors : PermutationOrbit source→PermutationOrbit (cyclicPermutation period positive),
      ((permutationOrbitListing vertices source).elements.map (fun orbit => electionRMTAllPhaseOwnerDivisorCoefficient
        (finListing period) (cyclicPermutation period positive) (finiteOrbitPeriod vertices source orbit) (colors orbit))).prod*
        weight (electionRMTAllPhaseOwnerColorMatrix vertices source (cyclicPermutation period positive) colors)=
      (((permutationOrbitListing vertices source).elements.map (fun orbit => if period∣finiteOrbitPeriod vertices source orbit then period else 0)).prod)*
        electionBlockTreeRootedSourceCount bound (numericCycleProfileQuotient profile period positive) := by
    intro colors
    dsimp only [weight]
    rw [election_block_adams_ENTIRE_cyclic_color_WHOLE_source_weight vertices source profile same period positive bound colors]
    apply congrArg (fun phase => phase*electionBlockTreeRootedSourceCount bound (numericCycleProfileQuotient profile period positive))
    apply congrArg List.prod
    apply List.map_congr_left
    intro orbit _
    unfold electionRMTAllPhaseOwnerDivisorCoefficient
    rw [election_block_adams_ENTIRE_cyclic_actual_orbit_PERIOD]
  have reindex := weighted_sum_relabel
    (generalPiListing (permutationOrbitListing vertices source) (fun _ => permutationOrbitListing (finListing period) (cyclicPermutation period positive)))
    unitListing (electionBlockCyclicColorAssignmentUnitLabels source period positive) _ (fun _ =>
      (((permutationOrbitListing vertices source).elements.map (fun orbit => if period∣finiteOrbitPeriod vertices source orbit then period else 0)).prod)*
        electionBlockTreeRootedSourceCount bound (numericCycleProfileQuotient profile period positive)) rows
  exact grouped.symm.trans (reindex.trans (by change _+0=_;exact Nat.add_zero _))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Complete physical cyclic phase product is its exact divisor-guarded
power on EVERY original inventory, including empty source cycles. -/
theorem election_block_adams_ENTIRE_actual_cyclic_PHASE_product_IS_divisor_POWER {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity) (period : Nat) :
    ((permutationOrbitListing vertices source).elements.map (fun orbit =>
      if period∣finiteOrbitPeriod vertices source orbit then period else 0)).prod=
      if NumericCycleProfileDivisible profile period then period^numericCycleProfileCycleCount profile else 0 := by
  let cycles := permutationOrbitListing vertices source
  let sizes := finiteOrbitPeriod vertices source
  let positive := finite_orbit_period_positive vertices source
  let atlas := finitePermutationCycleAtlas vertices source
  have inventory : CycleIndexLengthInventory cycles sizes=profile.multiplicity :=
    (permutation_orbit_inventory_atlas vertices cycles source sizes positive atlas).symm.trans same
  have divisibility := numeric_cycle_profile_divisible_model cycles sizes profile inventory period
  by_cases divisible : NumericCycleProfileDivisible profile period
  · rw [ite_eq_left divisible]
    have all := divisibility.mp divisible
    have rows : (cycles.elements.map (fun orbit => if period∣sizes orbit then period else 0)).prod=
        (cycles.elements.map (fun _ => period)).prod :=
      congrArg List.prod (List.map_congr_left (l := cycles.elements) (fun orbit _ => ite_eq_left (all orbit)))
    exact rows.trans ((list_product_constant_nat cycles.elements period).trans
      (congrArg (fun count => period^count) (numeric_cycle_profile_atlas_cycle_count vertices cycles source sizes positive atlas profile inventory).symm))
  · rw [ite_eq_right divisible]
    have failed : ∃ orbit : PermutationOrbit source,¬period∣sizes orbit := by
      apply Classical.byContradiction
      intro absent
      apply divisible
      exact divisibility.mpr (fun orbit => Classical.byContradiction (fun bad => absent ⟨orbit,bad⟩))
    obtain ⟨orbit,bad⟩ := failed
    exact list_product_zero_member (List.mem_map.mpr ⟨orbit,cycles.complete orbit,ite_eq_right bad⟩)

/-- The FULL independent cyclic source kernel has the complete all-order
phase power, exact forbidden-period ZERO and actual rooted quotient getter. -/
theorem election_block_adams_ENTIRE_cyclic_WHOLE_SOURCE_kernel_IS_explicit_DIVISOR_POWER {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity) (period : Nat) (positive : 0<period) (bound : Nat) :
    electionBlockTreeHistogramSourceOperator vertices (finListing period) source (cyclicPermutation period positive) bound=
      (if NumericCycleProfileDivisible profile period then period^numericCycleProfileCycleCount profile else 0)*
        electionBlockTreeRootedSourceCount bound (numericCycleProfileQuotient profile period positive) := by
  rw [election_block_adams_ENTIRE_cyclic_WHOLE_guarded_SOURCE_operator_IS_full_PHASE_product vertices source profile same,
    election_block_adams_ENTIRE_actual_cyclic_PHASE_product_IS_divisor_POWER vertices source profile same]

/-- Zero actual cycle count is the ALL-length zero inventory. -/
theorem election_block_adams_ENTIRE_ZERO_cycle_count_ALL_inventory_ZERO
    (profile : NumericCycleProfile) (empty : numericCycleProfileCycleCount profile=0) :
    profile.multiplicity=(fun _ => 0) := by
  let vertices := numericCycleProfileVertexListing profile
  let source := numericCycleProfilePermutation profile
  let cycles := permutationOrbitListing vertices source
  have counts := (actual_numeric_cycle_profile_cycle_count vertices source).symm.trans
    (numeric_cycle_profile_cycle_count_invariant (actualPermutationNumericProfile vertices source) profile (numeric_cycle_profile_permutation_inventory profile))
  have none : cycles.elements=[] := List.length_eq_zero_iff.mp (counts.trans empty)
  funext length
  rw [←congrFun (numeric_cycle_profile_permutation_inventory profile) length]
  change (cycles.elements.map (fun orbit => if PermutationOrbitLength vertices source orbit=length then 1 else 0)).sum=0
  rw [none]
  rfl

/-- An empty numeric inventory has its genuine centralizer ONE at EVERY
unused bound, derived from the complete compound factorial/power product. -/
theorem election_block_adams_ENTIRE_ZERO_inventory_centralizer_ONE
    (profile : NumericCycleProfile) (empty : profile.multiplicity=(fun _ => 0)) : numericCycleCentralizerFactor profile=1 := by
  rw [election_numeric_centralizer_ENTIRE_compound_product,empty]
  change ((List.finRange (profile.bound+1)).map (fun _ => (1 : Nat))).prod=1
  rw [list_product_constant_nat,Nat.one_pow]

/-- The full centralizer dilation includes the actual EMPTY profile; no
nonempty private stock premise is carried into a source Adams factor. -/
theorem election_block_adams_ENTIRE_ALL_profiles_FULL_centralizer_quotient_dilation
    (profile : NumericCycleProfile) (length : Nat) (divisible : NumericCycleProfileDivisible profile (length+1)) :
    numericCycleCentralizerFactor profile=(length+1)^numericCycleProfileCycleCount profile*
      numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) := by
  by_cases empty : numericCycleProfileCycleCount profile=0
  · have none := election_block_adams_ENTIRE_ZERO_cycle_count_ALL_inventory_ZERO profile empty
    have quotientNone : (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)).multiplicity=(fun _ => 0) :=
      funext (fun q => congrFun none ((length+1)*q))
    rw [election_block_adams_ENTIRE_ZERO_inventory_centralizer_ONE profile none,
      election_block_adams_ENTIRE_ZERO_inventory_centralizer_ONE _ quotientNone,empty,Nat.pow_zero,Nat.one_mul]
  · exact numeric_centralizer_quotient_dilation profile length empty divisible

/-- ENTIRE cyclic kernel normalized by its actual original centralizer is
ONE full rooted-source quotient coefficient, with exact divisibility ZERO. -/
theorem election_block_adams_ENTIRE_cyclic_WHOLE_SOURCE_kernel_FULL_normalization {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity) (length bound : Nat) :
    mkRat (electionBlockTreeHistogramSourceOperator vertices (finListing (length+1)) source
      (cyclicPermutation (length+1) (Nat.zero_lt_succ length)) bound : Int) (numericCycleCentralizerFactor profile)=
      if NumericCycleProfileDivisible profile (length+1) then
        mkRat (electionBlockTreeRootedSourceCount bound (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) : Int)
          (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))) else 0 := by
  rw [election_block_adams_ENTIRE_cyclic_WHOLE_SOURCE_kernel_IS_explicit_DIVISOR_POWER vertices source profile same]
  by_cases divisible : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divisible,ite_eq_left divisible,
      election_block_adams_ENTIRE_ALL_profiles_FULL_centralizer_quotient_dilation profile length divisible,Int.natCast_mul]
    exact Rat.mkRat_mul_left (Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_succ length)))
  · rw [ite_eq_right divisible,ite_eq_right divisible,Nat.zero_mul,Int.natCast_zero,Rat.zero_mkRat]

/-- The ACTUAL rooted F(C) rational source getter is exactly the normalized
native integer source count, including every original overflow-zero case. -/
theorem election_block_adams_ENTIRE_actual_rooted_SOURCE_get_IS_normalized_native_count (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile)=
      mkRat (electionBlockTreeRootedSourceCount bound profile : Int) (numericCycleCentralizerFactor profile) := by
  rw [election_original_rooted_ENTIRE_actual_source_result_count,
    election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles]
  by_cases fits : numericCycleProfileWeight profile≤bound
  · rw [ite_eq_left fits,ite_eq_left fits]
    rfl
  · rw [ite_eq_right fits,ite_eq_right fits,Int.natCast_zero,Rat.zero_mkRat]

/-- ENTIRE normalized guarded cyclic matrix/source kernel equals the ACTUAL
literal sparse Adams getter on the complete original private inventory.
The prefix-product cutoff and rooted query bound are INDEPENDENT; all
empty/divisibility/overflow cases are retained. No product grammar premise. -/
theorem election_block_adams_ENTIRE_cyclic_WHOLE_guarded_MATRIX_SOURCE_kernel_IS_ACTUAL_literal_ADAMS_getter {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity) (length productBound rootedBound : Nat)
    (bounded : numericCycleProfileWeight profile≤productBound) :
    mkRat (electionBlockTreeHistogramSourceOperator vertices (finListing (length+1)) source
      (cyclicPermutation (length+1) (Nat.zero_lt_succ length)) rootedBound : Int) (numericCycleCentralizerFactor profile)=
      electionRationalCycleGet (electionRationalCycleAdams productBound (electionRationalCycleAllValidRootedResult rootedBound) (length+1))
        (unrestrictedCycleProfileWord profile) := by
  have unique : electionRationalCycleUnique (electionRationalCycleAllValidRootedResult rootedBound) :=
    election_rational_cycle_ENTIRE_compose_unique _ _ _
  rw [election_block_adams_ENTIRE_cyclic_WHOLE_SOURCE_kernel_FULL_normalization vertices source profile same,
    election_rational_cycle_ENTIRE_Adams_FULL_get productBound _ unique (length+1) (Nat.zero_lt_succ length) _ (ggf_profile_word_ordered profile)]
  have wordBound : (unrestrictedCycleProfileWord profile).sum≤productBound := by rw [unrestricted_profile_word_weight];exact bounded
  by_cases divisible : NumericCycleProfileDivisible profile (length+1)
  · have wordDivides := standalone_unlabeled_profile_word_divisible profile (length+1) divisible
    rw [ite_eq_left divisible,ite_eq_left ⟨wordBound,wordDivides⟩,
      standalone_unlabeled_quotient_word_native profile (length+1) (Nat.zero_lt_succ length) divisible,
      election_block_adams_ENTIRE_actual_rooted_SOURCE_get_IS_normalized_native_count]
  · have notWord : ¬(∀ size,size∈unrestrictedCycleProfileWord profile→length+1∣size) := by
      intro all
      apply divisible
      intro index occupied
      exact all index.val (List.count_pos_iff.mp ((unrestricted_profile_word_multiplicity profile index.val).symm ▸ occupied))
    rw [ite_eq_right divisible,ite_eq_right (fun both => notWord both.2)]

/-- The ACTUAL prefix-product loop on one original cyclic roster is the
ENTIRE independently counted guarded kernel, with all source cutoffs and
empty/default cases. This is the load-bearing single-factor prefix interface. -/
theorem election_block_adams_ENTIRE_cyclic_WHOLE_guarded_SOURCE_kernel_IS_ACTUAL_prefix_PRODUCT_getter {U : Type}
    (vertices : FiniteListing U) (source : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices source=profile.multiplicity) (length productBound rootedBound : Nat)
    (bounded : numericCycleProfileWeight profile≤productBound) :
    mkRat (electionBlockTreeHistogramSourceOperator vertices (finListing (length+1)) source
      (cyclicPermutation (length+1) (Nat.zero_lt_succ length)) rootedBound : Int) (numericCycleCentralizerFactor profile)=
      electionRationalCycleGet (electionRationalCyclePrefixProduct productBound (electionRationalCycleAllValidRootedResult rootedBound) [length+1])
        (unrestrictedCycleProfileWord profile) := by
  let content := electionRationalCycleAllValidRootedResult rootedBound
  let atom := electionRationalCycleAdams productBound content (length+1)
  let key := unrestrictedCycleProfileWord profile
  let observe := fun candidate => if candidate=key then (1 : Rat) else 0
  have unique : electionRationalCycleUnique content := election_rational_cycle_ENTIRE_compose_unique _ _ _
  have ordered : ElectionRationalCycleOrdered content := election_rational_cycle_ENTIRE_compose_ordered _ _ _
  have atomUnique := election_rational_cycle_ENTIRE_Adams_unique productBound content unique (length+1) (Nat.zero_lt_succ length)
  have atomOrdered := election_rational_cycle_ENTIRE_Adams_ordered productBound content ordered (length+1)
  have atomBounded : ElectionRationalCycleBounded productBound atom := election_rational_cycle_ENTIRE_clean_bounded _ _
  have identity : electionRationalCycleGet
      (electionRationalCyclePrefixProduct productBound content [length+1]) key=electionRationalCycleGet atom key :=
    (election_rational_cycle_ENTIRE_observation_actual_get (electionRationalCycleMul productBound electionRationalCycleOne atom)
      (election_rational_cycle_ENTIRE_mul_unique _ _ _) key).symm.trans
      ((election_rational_cycle_ENTIRE_mul_comm_observation productBound electionRationalCycleOne atom observe).trans
        ((election_rational_cycle_ENTIRE_mul_one_bounded_ordered_observation productBound atom atomBounded atomOrdered observe).trans
          (election_rational_cycle_ENTIRE_observation_actual_get atom atomUnique key)))
  exact (election_block_adams_ENTIRE_cyclic_WHOLE_guarded_MATRIX_SOURCE_kernel_IS_ACTUAL_literal_ADAMS_getter
    vertices source profile same length productBound rootedBound bounded).trans identity.symm

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- The physical left owner value, with its literal tag witness. -/
def electionBlockOwnerLeftValue {I J : Type} (value : Sum I J) (left : sumLeftPredicate value) : I :=
  match value,left with
  | .inl i,_ => i
  | .inr _,impossible => False.elim impossible

def electionBlockOwnerRightValue {I J : Type} (value : Sum I J) (right : ¬sumLeftPredicate value) : J :=
  match value,right with
  | .inl _,impossible => False.elim (impossible True.intro)
  | .inr j,_ => j

theorem election_block_kernel_split_ENTIRE_left_projection_keeps_original_owner {I J : Type}
    (value : Sum I J) (left : sumLeftPredicate value) : Sum.inl (electionBlockOwnerLeftValue value left)=value := by
  cases value with
  | inl i => rfl
  | inr j => exact False.elim left

theorem election_block_kernel_split_ENTIRE_right_projection_keeps_original_owner {I J : Type}
    (value : Sum I J) (right : ¬sumLeftPredicate value) : Sum.inr (electionBlockOwnerRightValue value right)=value := by
  cases value with
  | inl i => exact False.elim (right True.intro)
  | inr j => rfl

/-- The actual original private selection owned by the LEFT target stock. -/
def electionBlockOwnerLeftSelection {U I J : Type} (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (owner : ElectionSPActualEquivariantFunction source (first.sum second)) : InvariantPredicate source :=
  ⟨fun v => sumLeftPredicate (owner.val v),by
    intro v
    change sumLeftPredicate (owner.val v)↔sumLeftPredicate (owner.val (source.forward v))
    rw [owner.property v]
    cases owner.val v <;> exact Iff.rfl⟩

/-- The COMPLETE independent left owner, on its ACTUAL original selection. -/
def electionBlockOwnerRestrictLeft {U I J : Type} (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (owner : ElectionSPActualEquivariantFunction source (first.sum second)) :
    ElectionSPActualEquivariantFunction (invariantSubsetPermutation source (electionBlockOwnerLeftSelection source first second owner)) first :=
  ⟨fun v => electionBlockOwnerLeftValue (owner.val v.val) v.property,by
    intro v
    apply Sum.inl.inj
    exact (election_block_kernel_split_ENTIRE_left_projection_keeps_original_owner _ _).trans
      ((owner.property v.val).trans
        (congrArg (first.sum second).forward (election_block_kernel_split_ENTIRE_left_projection_keeps_original_owner _ v.property).symm))⟩

/-- The COMPLETE independent right owner on the literal complement. -/
def electionBlockOwnerRestrictRight {U I J : Type} (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (owner : ElectionSPActualEquivariantFunction source (first.sum second)) :
    ElectionSPActualEquivariantFunction (invariantSubsetPermutation source (complementInvariantPredicate source
      (electionBlockOwnerLeftSelection source first second owner))) second :=
  ⟨fun v => electionBlockOwnerRightValue (owner.val v.val) v.property,by
    intro v
    apply Sum.inr.inj
    exact (election_block_kernel_split_ENTIRE_right_projection_keeps_original_owner _ _).trans
      ((owner.property v.val).trans
        (congrArg (first.sum second).forward (election_block_kernel_split_ENTIRE_right_projection_keeps_original_owner _ v.property).symm))⟩

abbrev ElectionBlockIndependentSplitOwners {U I J : Type} (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J) :=
  Sigma (fun selected : InvariantPredicate source =>
    ElectionSPActualEquivariantFunction (invariantSubsetPermutation source selected) first ×
    ElectionSPActualEquivariantFunction (invariantSubsetPermutation source (complementInvariantPredicate source selected)) second)

/-- Independently join the two complete private owners on ALL original labels. -/
noncomputable def electionBlockJoinSplitOwners {U I J : Type} (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (data : ElectionBlockIndependentSplitOwners source first second) : ElectionSPActualEquivariantFunction source (first.sum second) :=
  ⟨fun v => if member : data.fst.val v then Sum.inl (data.snd.fst.val ⟨v,member⟩) else Sum.inr (data.snd.snd.val ⟨v,member⟩),by
    intro v
    by_cases member : data.fst.val v
    · have next := (data.fst.property v).mp member
      simp only [dite_eq_left member,dite_eq_left next]
      exact congrArg Sum.inl (data.snd.fst.property ⟨v,member⟩)
    · have next : ¬data.fst.val (source.forward v) := fun yes => member ((data.fst.property v).mpr yes)
      simp only [dite_eq_right member,dite_eq_right next]
      exact congrArg Sum.inr (data.snd.snd.property ⟨v,member⟩)⟩

def electionBlockExtractSplitOwners {U I J : Type} (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (owner : ElectionSPActualEquivariantFunction source (first.sum second)) : ElectionBlockIndependentSplitOwners source first second :=
  ⟨electionBlockOwnerLeftSelection source first second owner,
    electionBlockOwnerRestrictLeft source first second owner,electionBlockOwnerRestrictRight source first second owner⟩

/-- Joining extraction recovers EVERY original physical owner value. -/
theorem election_block_kernel_split_ENTIRE_join_extract_EVERY_original_owner {U I J : Type}
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (owner : ElectionSPActualEquivariantFunction source (first.sum second)) :
    electionBlockJoinSplitOwners source first second (electionBlockExtractSplitOwners source first second owner)=owner := by
  apply Subtype.ext
  funext v
  change (if member : sumLeftPredicate (owner.val v) then Sum.inl (electionBlockOwnerLeftValue (owner.val v) member)
    else Sum.inr (electionBlockOwnerRightValue (owner.val v) member))=owner.val v
  by_cases member : sumLeftPredicate (owner.val v)
  · rw [dite_eq_left member]
    exact election_block_kernel_split_ENTIRE_left_projection_keeps_original_owner _ member
  · rw [dite_eq_right member]
    exact election_block_kernel_split_ENTIRE_right_projection_keeps_original_owner _ member

/-- Literal target tags recover ALL original source membership decisions. -/
theorem election_block_kernel_split_ENTIRE_join_recovers_ENTIRE_original_selection {U I J : Type}
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (data : ElectionBlockIndependentSplitOwners source first second) :
    electionBlockOwnerLeftSelection source first second (electionBlockJoinSplitOwners source first second data)=data.fst := by
  apply Subtype.ext
  funext v
  apply propext
  change sumLeftPredicate (if member : data.fst.val v then Sum.inl (data.snd.fst.val ⟨v,member⟩)
    else Sum.inr (data.snd.snd.val ⟨v,member⟩))↔data.fst.val v
  by_cases member : data.fst.val v
  · rw [dite_eq_left member]
    exact ⟨fun _ => member,fun _ => True.intro⟩
  · rw [dite_eq_right member]
    exact ⟨fun impossible => False.elim impossible,fun yes => False.elim (member yes)⟩

/-- Independent complete split owners have an INJECTIVE literal join. -/
theorem election_block_kernel_split_ENTIRE_independent_join_INJECTIVE {U I J : Type}
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (a b : ElectionBlockIndependentSplitOwners source first second)
    (same : electionBlockJoinSplitOwners source first second a=electionBlockJoinSplitOwners source first second b) : a=b := by
  have selected := (election_block_kernel_split_ENTIRE_join_recovers_ENTIRE_original_selection source first second a).symm.trans
    ((congrArg (electionBlockOwnerLeftSelection source first second) same).trans
      (election_block_kernel_split_ENTIRE_join_recovers_ENTIRE_original_selection source first second b))
  rcases a with ⟨P,left,right⟩
  rcases b with ⟨Q,otherLeft,otherRight⟩
  change P=Q at selected
  cases selected
  have leftSame : left=otherLeft := by
    apply Subtype.ext
    funext v
    have values := congrArg (fun owner => owner.val v.val) same
    change (if member : P.val v.val then Sum.inl (left.val ⟨v.val,member⟩) else Sum.inr (right.val ⟨v.val,member⟩))=
      (if member : P.val v.val then Sum.inl (otherLeft.val ⟨v.val,member⟩) else Sum.inr (otherRight.val ⟨v.val,member⟩)) at values
    rw [dite_eq_left v.property,dite_eq_left v.property] at values
    exact Sum.inl.inj values
  have rightSame : right=otherRight := by
    apply Subtype.ext
    funext v
    have values := congrArg (fun owner => owner.val v.val) same
    change (if member : P.val v.val then Sum.inl (left.val ⟨v.val,member⟩) else Sum.inr (right.val ⟨v.val,member⟩))=
      (if member : P.val v.val then Sum.inl (otherLeft.val ⟨v.val,member⟩) else Sum.inr (otherRight.val ⟨v.val,member⟩)) at values
    rw [dite_eq_right v.property,dite_eq_right v.property] at values
    exact Sum.inr.inj values
  cases leftSame
  cases rightSame
  rfl

/-- BOTH complete original equivariant owner / independently selected left
and right owner maps. Every original label and membership decision is recovered. -/
noncomputable def electionBlockIndependentTargetSplitOwnerLabels {U I J : Type}
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J) :
    LabelIso (ElectionSPActualEquivariantFunction source (first.sum second)) (ElectionBlockIndependentSplitOwners source first second) where
  forward := electionBlockExtractSplitOwners source first second
  backward := electionBlockJoinSplitOwners source first second
  left_inverse := election_block_kernel_split_ENTIRE_join_extract_EVERY_original_owner source first second
  right_inverse data := election_block_kernel_split_ENTIRE_independent_join_INJECTIVE source first second _ data
    (election_block_kernel_split_ENTIRE_join_extract_EVERY_original_owner source first second (electionBlockJoinSplitOwners source first second data))

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Independent direct-sum owners on BOTH complete original populations. -/
def electionBlockDirectSumOwner {A B I J : Type}
    (leftSource : LabelIso A A) (rightSource : LabelIso B B) (leftTarget : LabelIso I I) (rightTarget : LabelIso J J)
    (left : ElectionSPActualEquivariantFunction leftSource leftTarget) (right : ElectionSPActualEquivariantFunction rightSource rightTarget) :
    ElectionSPActualEquivariantFunction (leftSource.sum rightSource) (leftTarget.sum rightTarget) :=
  ⟨Sum.elim (fun a => Sum.inl (left.val a)) (fun b => Sum.inr (right.val b)),by
    intro v
    cases v with
    | inl a => exact congrArg Sum.inl (left.property a)
    | inr b => exact congrArg Sum.inr (right.property b)⟩

/-- All powers of the SAME original sum action retain each physical side. -/
theorem election_block_kernel_split_ENTIRE_sum_source_power_EVERY_original_coordinate {A B : Type}
    (left : LabelIso A A) (right : LabelIso B B) (n : Nat) (v : Sum A B) :
    ((left.sum right).power n).forward v=Sum.map (left.power n).forward (right.power n).forward v := by
  induction n with
  | zero => cases v <;> rfl
  | succ n ih =>
    rw [label_power_succ_apply,ih]
    cases v <;> rfl

/-- BOTH complete left actual private-fibre maps; the physical coordinate
is the literal original sum inclusion and its inverse. -/
def electionBlockDirectSumOwnerLeftFiberLabels {A B I J : Type}
    (leftSource : LabelIso A A) (rightSource : LabelIso B B) (leftTarget : LabelIso I I) (rightTarget : LabelIso J J)
    (left : ElectionSPActualEquivariantFunction leftSource leftTarget) (right : ElectionSPActualEquivariantFunction rightSource rightTarget) (i : I) :
    LabelIso (ElectionSPActualFunctionFiber leftSource leftTarget left i)
      (ElectionSPActualFunctionFiber (leftSource.sum rightSource) (leftTarget.sum rightTarget)
        (electionBlockDirectSumOwner leftSource rightSource leftTarget rightTarget left right) (.inl i)) where
  forward v := ⟨.inl v.val,congrArg Sum.inl v.property⟩
  backward v := by
    rcases v with ⟨v,member⟩
    cases v with
    | inl a => exact ⟨a,Sum.inl.inj member⟩
    | inr b => cases member
  left_inverse _ := Subtype.ext rfl
  right_inverse v := by
    rcases v with ⟨v,member⟩
    cases v with
    | inl a => rfl
    | inr b => cases member

/-- BOTH right fibre maps retain the entire independent right population. -/
def electionBlockDirectSumOwnerRightFiberLabels {A B I J : Type}
    (leftSource : LabelIso A A) (rightSource : LabelIso B B) (leftTarget : LabelIso I I) (rightTarget : LabelIso J J)
    (left : ElectionSPActualEquivariantFunction leftSource leftTarget) (right : ElectionSPActualEquivariantFunction rightSource rightTarget) (j : J) :
    LabelIso (ElectionSPActualFunctionFiber rightSource rightTarget right j)
      (ElectionSPActualFunctionFiber (leftSource.sum rightSource) (leftTarget.sum rightTarget)
        (electionBlockDirectSumOwner leftSource rightSource leftTarget rightTarget left right) (.inr j)) where
  forward v := ⟨.inr v.val,congrArg Sum.inr v.property⟩
  backward v := by
    rcases v with ⟨v,member⟩
    cases v with
    | inl a => cases member
    | inr b => exact ⟨b,Sum.inr.inj member⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse v := by
    rcases v with ⟨v,member⟩
    cases v with
    | inl a => cases member
    | inr b => rfl

/-- The whole rooted-source value of an actual column is transported by
BOTH genuine private-fibre maps, at the SAME actual target return period.
Canonical representatives and unused ambient source bounds may differ. -/
theorem election_block_kernel_split_ENTIRE_actual_COLUMN_SOURCE_value_fiber_transport {A B I J : Type}
    (vertices : FiniteListing A) (vertices' : FiniteListing B) (bases : FiniteListing I) (bases' : FiniteListing J)
    (source : LabelIso A A) (source' : LabelIso B B) (target : LabelIso I I) (target' : LabelIso J J)
    (owner : ElectionSPActualEquivariantFunction source target) (owner' : ElectionSPActualEquivariantFunction source' target')
    (orbit : PermutationOrbit target) (orbit' : PermutationOrbit target') (i : I) (j : J)
    (member : permutationOrbitOf target i=orbit) (member' : permutationOrbitOf target' j=orbit')
    (periods : finiteOrbitPeriod bases target orbit=finiteOrbitPeriod bases' target' orbit')
    (exactFirst : ExactPermutationPeriod target i (finiteOrbitPeriod bases target orbit))
    (exactSecond : ExactPermutationPeriod target' j (finiteOrbitPeriod bases target orbit))
    (labels : LabelIso (ElectionSPActualFunctionFiber source target owner i) (ElectionSPActualFunctionFiber source' target' owner' j))
    (commutes : ∀ v,labels.forward
      ((electionSPActualFunctionFiberReturn source target owner i (finiteOrbitPeriod bases target orbit) exactFirst.2.1).forward v)=
      (electionSPActualFunctionFiberReturn source' target' owner' j (finiteOrbitPeriod bases target orbit) exactSecond.2.1).forward (labels.forward v))
    (bound : Nat) :
    electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn vertices bases source target
      (electionSPActualOwnerHistogramMatrix vertices source target owner) orbit)=
      electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn vertices' bases' source' target'
        (electionSPActualOwnerHistogramMatrix vertices' source' target' owner') orbit') := by
  apply election_block_tree_child_source_ENTIRE_literal_source_getter_inventory_invariant
  have firstColumn := election_block_tree_profiles_ENTIRE_actual_private_return_IS_unrestricted_column vertices bases source target owner orbit i member exactFirst
  have moved := permutation_orbit_inventory_relabel
    (electionSPActualFunctionFiberListing vertices source target owner i)
    (electionSPActualFunctionFiberListing vertices' source' target' owner' j) labels
    (electionSPActualFunctionFiberReturn source target owner i (finiteOrbitPeriod bases target orbit) exactFirst.2.1)
    (electionSPActualFunctionFiberReturn source' target' owner' j (finiteOrbitPeriod bases target orbit) exactSecond.2.1) commutes
  have secondInventory : PermutationOrbitInventory (electionSPActualFunctionFiberListing vertices' source' target' owner' j)
      (electionSPActualFunctionFiberReturn source' target' owner' j (finiteOrbitPeriod bases target orbit) exactSecond.2.1)=
      (electionSPActualOwnerHistogramReturnProfile vertices' source' target' owner' j (finiteOrbitPeriod bases target orbit) exactSecond).multiplicity :=
    funext (election_sp_owner_histogram_ENTIRE_actual_returned_inventory_IS_histogram_column
      vertices' source' target' owner' j (finiteOrbitPeriod bases target orbit) exactSecond)
  have secondColumn := congrArg NumericCycleProfile.multiplicity
    (election_rmt_literal_matrix_ENTIRE_actual_owner_return_profile_IS_numeric_MATRIX_column
      vertices' source' target' owner' j (finiteOrbitPeriod bases target orbit) exactSecond)
  refine firstColumn.symm.trans (moved.trans (secondInventory.trans (secondColumn.trans ?_)))
  funext q
  change (if within : finiteOrbitPeriod bases target orbit*q≤vertices'.elements.length then
    (electionSPActualOwnerHistogramMatrix vertices' source' target' owner' ⟨finiteOrbitPeriod bases target orbit*q,Nat.lt_succ_of_le within⟩
      (permutationOrbitOf target' j)).val else 0)=
    (if within : finiteOrbitPeriod bases' target' orbit'*q≤vertices'.elements.length then
      (electionSPActualOwnerHistogramMatrix vertices' source' target' owner' ⟨finiteOrbitPeriod bases' target' orbit'*q,Nat.lt_succ_of_le within⟩ orbit').val else 0)
  rw [member',periods]

/-- EVERY original source factor on a left target orbit is preserved by
literal private/target inclusions into the complete independent sum stock. -/
theorem election_block_kernel_split_ENTIRE_direct_sum_LEFT_actual_source_factor {A B I J : Type}
    (lefts : FiniteListing A) (rights : FiniteListing B) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (leftSource : LabelIso A A) (rightSource : LabelIso B B) (leftTarget : LabelIso I I) (rightTarget : LabelIso J J)
    (left : ElectionSPActualEquivariantFunction leftSource leftTarget) (right : ElectionSPActualEquivariantFunction rightSource rightTarget)
    (orbit : PermutationOrbit leftTarget) (bound : Nat) :
    electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn lefts firsts leftSource leftTarget
      (electionSPActualOwnerHistogramMatrix lefts leftSource leftTarget left) orbit)=
      electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn (sumListing lefts rights) (sumListing firsts seconds)
        (leftSource.sum rightSource) (leftTarget.sum rightTarget)
        (electionSPActualOwnerHistogramMatrix (sumListing lefts rights) (leftSource.sum rightSource) (leftTarget.sum rightTarget)
          (electionBlockDirectSumOwner leftSource rightSource leftTarget rightTarget left right))
        ((sumPermutationOrbitLabels leftTarget rightTarget).forward (.inl orbit))) := by
  let bigOrbit := (sumPermutationOrbitLabels leftTarget rightTarget).forward (.inl orbit)
  let i := permutationOrbitRepresentative leftTarget orbit
  have member : permutationOrbitOf (leftTarget.sum rightTarget) (.inl i)=bigOrbit :=
    congrArg (fun O => (sumPermutationOrbitLabels leftTarget rightTarget).forward (.inl O)) (permutation_orbit_representative_member leftTarget orbit)
  have periods : finiteOrbitPeriod firsts leftTarget orbit=finiteOrbitPeriod (sumListing firsts seconds) (leftTarget.sum rightTarget) bigOrbit :=
    (finite_orbit_length_eq_period firsts leftTarget orbit).symm.trans
      ((sum_permutation_left_orbit_length firsts seconds leftTarget rightTarget orbit).trans (finite_orbit_length_eq_period _ _ bigOrbit))
  have exactFirst := finite_orbit_period_exact firsts leftTarget orbit
  have exactSecond := election_sp_actual_return_ENTIRE_EVERY_physical_vertex_original_exact_period (sumListing firsts seconds) (leftTarget.sum rightTarget) (.inl i)
  rw [member,←periods] at exactSecond
  refine election_block_kernel_split_ENTIRE_actual_COLUMN_SOURCE_value_fiber_transport lefts (sumListing lefts rights) firsts (sumListing firsts seconds)
    leftSource (leftSource.sum rightSource) leftTarget (leftTarget.sum rightTarget) left
    (electionBlockDirectSumOwner leftSource rightSource leftTarget rightTarget left right) orbit bigOrbit i (.inl i)
    (permutation_orbit_representative_member leftTarget orbit) member periods exactFirst exactSecond
    (electionBlockDirectSumOwnerLeftFiberLabels leftSource rightSource leftTarget rightTarget left right i) ?_ bound
  intro v
  apply Subtype.ext
  exact (election_block_kernel_split_ENTIRE_sum_source_power_EVERY_original_coordinate leftSource rightSource _ (.inl v.val)).symm

/-- EVERY right source factor is retained on its literal original labels. -/
theorem election_block_kernel_split_ENTIRE_direct_sum_RIGHT_actual_source_factor {A B I J : Type}
    (lefts : FiniteListing A) (rights : FiniteListing B) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (leftSource : LabelIso A A) (rightSource : LabelIso B B) (leftTarget : LabelIso I I) (rightTarget : LabelIso J J)
    (left : ElectionSPActualEquivariantFunction leftSource leftTarget) (right : ElectionSPActualEquivariantFunction rightSource rightTarget)
    (orbit : PermutationOrbit rightTarget) (bound : Nat) :
    electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn rights seconds rightSource rightTarget
      (electionSPActualOwnerHistogramMatrix rights rightSource rightTarget right) orbit)=
      electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn (sumListing lefts rights) (sumListing firsts seconds)
        (leftSource.sum rightSource) (leftTarget.sum rightTarget)
        (electionSPActualOwnerHistogramMatrix (sumListing lefts rights) (leftSource.sum rightSource) (leftTarget.sum rightTarget)
          (electionBlockDirectSumOwner leftSource rightSource leftTarget rightTarget left right))
        ((sumPermutationOrbitLabels leftTarget rightTarget).forward (.inr orbit))) := by
  let bigOrbit := (sumPermutationOrbitLabels leftTarget rightTarget).forward (.inr orbit)
  let j := permutationOrbitRepresentative rightTarget orbit
  have member : permutationOrbitOf (leftTarget.sum rightTarget) (.inr j)=bigOrbit :=
    congrArg (fun O => (sumPermutationOrbitLabels leftTarget rightTarget).forward (.inr O)) (permutation_orbit_representative_member rightTarget orbit)
  have periods : finiteOrbitPeriod seconds rightTarget orbit=finiteOrbitPeriod (sumListing firsts seconds) (leftTarget.sum rightTarget) bigOrbit :=
    (finite_orbit_length_eq_period seconds rightTarget orbit).symm.trans
      ((sum_permutation_right_orbit_length firsts seconds leftTarget rightTarget orbit).trans (finite_orbit_length_eq_period _ _ bigOrbit))
  have exactFirst := finite_orbit_period_exact seconds rightTarget orbit
  have exactSecond := election_sp_actual_return_ENTIRE_EVERY_physical_vertex_original_exact_period (sumListing firsts seconds) (leftTarget.sum rightTarget) (.inr j)
  rw [member,←periods] at exactSecond
  refine election_block_kernel_split_ENTIRE_actual_COLUMN_SOURCE_value_fiber_transport rights (sumListing lefts rights) seconds (sumListing firsts seconds)
    rightSource (leftSource.sum rightSource) rightTarget (leftTarget.sum rightTarget) right
    (electionBlockDirectSumOwner leftSource rightSource leftTarget rightTarget left right) orbit bigOrbit j (.inr j)
    (permutation_orbit_representative_member rightTarget orbit) member periods exactFirst exactSecond
    (electionBlockDirectSumOwnerRightFiberLabels leftSource rightSource leftTarget rightTarget left right j) ?_ bound
  intro v
  apply Subtype.ext
  exact (election_block_kernel_split_ENTIRE_sum_source_power_EVERY_original_coordinate leftSource rightSource _ (.inr v.val)).symm

/-- ENTIRE independent sum-owner source weight is the product of BOTH full
source weights on its original populations, for EVERY common rooted bound. -/
theorem election_block_kernel_split_ENTIRE_direct_sum_WHOLE_source_WEIGHT_product {A B I J : Type}
    (lefts : FiniteListing A) (rights : FiniteListing B) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (leftSource : LabelIso A A) (rightSource : LabelIso B B) (leftTarget : LabelIso I I) (rightTarget : LabelIso J J)
    (left : ElectionSPActualEquivariantFunction leftSource leftTarget) (right : ElectionSPActualEquivariantFunction rightSource rightTarget)
    (bound : Nat) :
    electionBlockTreeHistogramSourceWeight (sumListing lefts rights) (sumListing firsts seconds) (leftSource.sum rightSource) (leftTarget.sum rightTarget) bound
      (electionSPActualOwnerHistogramMatrix (sumListing lefts rights) (leftSource.sum rightSource) (leftTarget.sum rightTarget)
        (electionBlockDirectSumOwner leftSource rightSource leftTarget rightTarget left right))=
      electionBlockTreeHistogramSourceWeight lefts firsts leftSource leftTarget bound (electionSPActualOwnerHistogramMatrix lefts leftSource leftTarget left)*
        electionBlockTreeHistogramSourceWeight rights seconds rightSource rightTarget bound (electionSPActualOwnerHistogramMatrix rights rightSource rightTarget right) := by
  let leftWeight := fun orbit => electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn lefts firsts leftSource leftTarget
    (electionSPActualOwnerHistogramMatrix lefts leftSource leftTarget left) orbit)
  let rightWeight := fun orbit => electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn rights seconds rightSource rightTarget
    (electionSPActualOwnerHistogramMatrix rights rightSource rightTarget right) orbit)
  let wholeWeight := fun orbit => electionBlockTreeRootedSourceCount bound (electionBlockTreeHistogramSourceColumn (sumListing lefts rights) (sumListing firsts seconds)
    (leftSource.sum rightSource) (leftTarget.sum rightTarget)
    (electionSPActualOwnerHistogramMatrix (sumListing lefts rights) (leftSource.sum rightSource) (leftTarget.sum rightTarget)
      (electionBlockDirectSumOwner leftSource rightSource leftTarget rightTarget left right)) orbit)
  have product := weighted_product_relabel
    (sumListing (permutationOrbitListing firsts leftTarget) (permutationOrbitListing seconds rightTarget))
    (permutationOrbitListing (sumListing firsts seconds) (leftTarget.sum rightTarget))
    (sumPermutationOrbitLabels leftTarget rightTarget) (Sum.elim leftWeight rightWeight) wholeWeight (by
      intro orbit
      cases orbit with
      | inl orbit => exact election_block_kernel_split_ENTIRE_direct_sum_LEFT_actual_source_factor lefts rights firsts seconds leftSource rightSource leftTarget rightTarget left right orbit bound
      | inr orbit => exact election_block_kernel_split_ENTIRE_direct_sum_RIGHT_actual_source_factor lefts rights firsts seconds leftSource rightSource leftTarget rightTarget left right orbit bound)
  refine product.symm.trans ?_
  change (((permutationOrbitListing firsts leftTarget).elements.map Sum.inl++(permutationOrbitListing seconds rightTarget).elements.map Sum.inr).map
    (Sum.elim leftWeight rightWeight)).prod=_
  rw [List.map_append,List.prod_append,List.map_map,List.map_map]
  rfl

end ReducibleFlow.Formal



set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

/-- Literal whole-owner joining and the independent physical sum transport
have exactly the SAME full source weight, on every original private label. -/
theorem election_block_kernel_split_ENTIRE_independent_JOIN_WHOLE_source_WEIGHT_product {U I J : Type}
    (vertices : FiniteListing U) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J)
    (data : ElectionBlockIndependentSplitOwners source first second) (bound : Nat) :
    electionBlockTreeHistogramSourceWeight vertices (sumListing firsts seconds) source (first.sum second) bound
      (electionSPActualOwnerHistogramMatrix vertices source (first.sum second) (electionBlockJoinSplitOwners source first second data))=
      electionBlockTreeHistogramSourceWeight (subtypeListing vertices data.fst.val) firsts (invariantSubsetPermutation source data.fst) first bound
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices data.fst.val) (invariantSubsetPermutation source data.fst) first data.snd.fst)*
      electionBlockTreeHistogramSourceWeight (subtypeListing vertices (fun v => ¬data.fst.val v)) seconds
        (invariantSubsetPermutation source (complementInvariantPredicate source data.fst)) second bound
        (electionSPActualOwnerHistogramMatrix (subtypeListing vertices (fun v => ¬data.fst.val v))
          (invariantSubsetPermutation source (complementInvariantPredicate source data.fst)) second data.snd.snd) := by
  let P := data.fst
  let lefts := subtypeListing vertices P.val
  let rights := subtypeListing vertices (fun v => ¬P.val v)
  let leftSource := invariantSubsetPermutation source P
  let rightSource := invariantSubsetPermutation source (complementInvariantPredicate source P)
  let joined := electionBlockJoinSplitOwners source first second data
  let privateLabels := predicateLabelIso P.val
  let baseLabels := LabelIso.identity (Sum I J)
  let moved := (electionBlockTreeTwoPopulationOwnerLabels source (leftSource.sum rightSource) (first.sum second) (first.sum second)
    privateLabels baseLabels (invariant_subset_split_commutes source P) (fun _ => rfl)).forward joined
  have movedOwner : moved=electionBlockDirectSumOwner leftSource rightSource first second data.snd.fst data.snd.snd := by
    apply Subtype.ext
    funext v
    cases v with
    | inl a =>
      change (if member : P.val a.val then Sum.inl (data.snd.fst.val ⟨a.val,member⟩) else Sum.inr (data.snd.snd.val ⟨a.val,member⟩))=Sum.inl (data.snd.fst.val a)
      rw [dite_eq_left a.property]
    | inr b =>
      change (if member : P.val b.val then Sum.inl (data.snd.fst.val ⟨b.val,member⟩) else Sum.inr (data.snd.snd.val ⟨b.val,member⟩))=Sum.inr (data.snd.snd.val b)
      rw [dite_eq_right b.property]
  have transported := election_block_tree_profiles_ENTIRE_owner_source_weight_TWO_population_conjugacy vertices (sumListing lefts rights)
    (sumListing firsts seconds) (sumListing firsts seconds) source (leftSource.sum rightSource) (first.sum second) (first.sum second)
    privateLabels baseLabels (invariant_subset_split_commutes source P) (fun _ => rfl) bound joined
  change electionBlockTreeHistogramSourceWeight vertices (sumListing firsts seconds) source (first.sum second) bound
      (electionSPActualOwnerHistogramMatrix vertices source (first.sum second) joined)=
    electionBlockTreeHistogramSourceWeight (sumListing lefts rights) (sumListing firsts seconds) (leftSource.sum rightSource) (first.sum second) bound
      (electionSPActualOwnerHistogramMatrix (sumListing lefts rights) (leftSource.sum rightSource) (first.sum second) moved) at transported
  rw [movedOwner] at transported
  exact transported.trans (election_block_kernel_split_ENTIRE_direct_sum_WHOLE_source_WEIGHT_product lefts rights firsts seconds
    leftSource rightSource first second data.snd.fst data.snd.snd bound)

noncomputable def electionBlockIndependentSplitOwnerListing {U I J : Type}
    (vertices : FiniteListing U) (firsts : FiniteListing I) (seconds : FiniteListing J)
    (source : LabelIso U U) (first : LabelIso I I) (second : LabelIso J J) :
    FiniteListing (ElectionBlockIndependentSplitOwners source first second) :=
  sigmaListing (invariantPredicateListing vertices source) (fun selected => productListing
    (electionRMTAllPhaseEquivariantOwnerListing (subtypeListing vertices selected.val) firsts (invariantSubsetPermutation source selected) first)
    (electionRMTAllPhaseEquivariantOwnerListing (subtypeListing vertices (fun v => ¬selected.val v)) seconds
      (invariantSubsetPermutation source (complementInvariantPredicate source selected)) second))

end ReducibleFlow.Formal
