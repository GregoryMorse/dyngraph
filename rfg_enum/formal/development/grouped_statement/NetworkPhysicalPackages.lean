module
public import NetworkPhysicalModels
public import NetworkCellPackages
public import WeightedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
local instance : DecidableEq ElectionSPFiniteNetworkState := electionSPEffectiveGeneratedStates.equality

theorem network_pole_action_bridge {V : Type} (exchange : Bool) (action : LabelIso V V) :
    networkPoleAction exchange action = electionSPPhysicalPoleActionLabels exchange action := by
  cases exchange <;> rfl

theorem generated_network_realizes_iff {V : Type} (vertices : FiniteListing V)
    (edges : Sum (Fin 2) V → Sum (Fin 2) V → Prop)
    (domain : ElectionPhysicalTwoTerminalDomain edges) (state : ElectionSPFiniteNetworkState) :
    NetworkRealizes generatedNetworkAlgebra edges state ↔
      electionOriginalBlockFiniteCode edges (Sum.inl 0) (Sum.inl 1) = state.val := by
  constructor
  · rintro ⟨model, same⟩
    exact (election_sp_physical_ENTIRE_original_native_code model).trans
      ((generated_network_evaluation model.expression).symm.trans (congrArg Subtype.val same))
  · intro same
    obtain ⟨model⟩ := election_sp_physical_ENTIRE_ALL_original_support_domain_coverage vertices edges domain
    exact ⟨model, Subtype.ext ((generated_network_evaluation model.expression).trans
      ((election_sp_physical_ENTIRE_original_native_code model).symm.trans same))⟩

theorem native_fiber_count_iff {A : Type} (listing : FiniteListing A) (first second : A → Prop)
    (same : ∀ a, first a ↔ second a) :
    Nat.card {a : A // first a} = finiteCardinality ⟨subtypeListing listing second⟩ := by
  let labels : {a : A // first a} ≃ {a : A // second a} :=
    ⟨fun a => ⟨a.val, (same a.val).mp a.property⟩,
     fun a => ⟨a.val, (same a.val).mpr a.property⟩,
     fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  exact (Nat.card_congr labels).trans (native_card_eq_nat_card _).symm

theorem generated_physical_series_bridge {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (exchange : Bool) (state : ElectionSPFiniteNetworkState) :
    networkPhysicalSeries generatedNetworkAlgebra action exchange state =
      electionSPActualSeriesNativeCount vertices action exchange state.val := by
  unfold networkPhysicalSeries NetworkFixedFactors
  rw [network_pole_action_bridge]
  exact native_fiber_count_iff (electionSPActualSeriesFixedGraphListing vertices action exchange) _ _
    (fun graph => generated_network_realizes_iff vertices graph.val.val graph.val.property.1 state)

theorem generated_physical_gamma_bridge {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (exchange : Bool) (state : ElectionSPFiniteNetworkState) :
    networkPhysicalGamma generatedNetworkAlgebra action exchange state =
      electionSPActualGammaNativeCount vertices action exchange state.val := by
  unfold networkPhysicalGamma NetworkFixedFactors
  rw [network_pole_action_bridge]
  exact native_fiber_count_iff (electionSPActualGammaFixedGraphListing vertices action exchange) _ _
    (fun graph => generated_network_realizes_iff vertices graph.val.val graph.val.property.1 state)

theorem generated_physical_set_bridge {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (exchange : Bool) (state : ElectionSPFiniteNetworkState) :
    networkPhysicalSet generatedNetworkAlgebra action exchange state =
      electionSPActualSetNativeCount vertices action exchange state := by
  unfold networkPhysicalSet NetworkFixedFactors
  rw [network_pole_action_bridge]
  let labels := electionRMTBranchSetPoleFreeGraphLabels vertices action exchange
  let maps := restrictedLabelIso labels
    (fun data => electionSPBranchSetFiniteNative vertices data = state)
    (fun graph => NetworkRealizes generatedNetworkAlgebra graph.val.val.val state) (by
      intro data
      rw [generated_network_realizes_iff vertices _ (labels.forward data).val.val.property]
      change electionSPBranchSetFiniteNative vertices data = state ↔
        electionOriginalBlockFiniteCode
          (electionSPParallelSeriesProfileEvaluate (electionSPBranchSetZeroProfile data))
          (Sum.inl 0) (Sum.inl 1) = state.val
      rw [election_rmt_adjacent_ENTIRE_zero_profile_SAME_full_native]
      exact Subtype.ext_iff)
  have count := Nat.card_congr (show {data : ElectionSPBranchSetData action exchange //
      electionSPBranchSetFiniteNative vertices data = state} ≃
      {graph : ElectionRMTPoleFreeFixedGraph action exchange //
        NetworkRealizes generatedNetworkAlgebra graph.val.val.val state} from
    ⟨maps.forward, maps.backward, maps.left_inverse, maps.right_inverse⟩)
  exact count.symm.trans (native_card_eq_nat_card _).symm

theorem empty_network_representation {V : Type} (empty : ∀ v : V, False) :
    Nonempty (ElectionSPPhysicalRepresentation (fun (_ _ : Sum (Fin 2) V) => False)) := by
  let labels : LabelIso V (Fin 0) :=
    ⟨fun v => False.elim (empty v), Fin.elim0,
      fun v => False.elim (empty v), fun v => Fin.elim0 v⟩
  refine ⟨⟨.unit, labels, ?_⟩⟩
  intro a b
  cases a with
  | inr v => exact False.elim (empty v)
  | inl pole =>
    cases b with
    | inr v => exact False.elim (empty v)
    | inl other => change False ↔ (false = true); simp

theorem generated_physical_unit_bridge {V : Type} (vertices : FiniteListing V)
    (action : LabelIso V V) (exchange : Bool) (state : ElectionSPFiniteNetworkState) :
    electionSPAuxiliaryUnitNativeCount vertices action exchange state.val =
      (if Nat.card V = 0 ∧ electionSPFiniteUnit = state then 1 else 0) := by
  classical
  have empty_iff : (∀ v : V, False) ↔ Nat.card V = 0 := by
    rw [listing_nat_card vertices]
    constructor
    · intro empty
      exact congrArg List.length (List.eq_nil_iff_forall_not_mem.mpr (fun v _ => empty v))
    · intro zero v
      have absent : vertices.elements = [] := List.length_eq_zero_iff.mp zero
      have member := vertices.complete v
      rw [absent] at member
      exact List.not_mem_nil member
  have condition : ((∀ v : V, False) ∧ electionOriginalBlockFiniteCode
      (fun (_ _ : Sum (Fin 2) V) => False) (Sum.inl 0) (Sum.inl 1) = state.val) ↔
      Nat.card V = 0 ∧ electionSPFiniteUnit = state := by
    constructor
    · rintro ⟨empty, same⟩
      have empty_code : electionOriginalBlockFiniteCode
          (fun (_ _ : Sum (Fin 2) V) => False) (Sum.inl 0) (Sum.inl 1) = electionSPFiniteUnit.val := by
        let labels : LabelIso V (Fin 0) :=
          ⟨fun v => False.elim (empty v), Fin.elim0,
            fun v => False.elim (empty v), fun v => Fin.elim0 v⟩
        let direct : ElectionSPPhysicalRepresentation (fun (_ _ : Sum (Fin 2) V) => False) :=
          ⟨.unit, labels, by
            intro a b
            cases a with
            | inr v => exact False.elim (empty v)
            | inl pole =>
              cases b with
              | inr v => exact False.elim (empty v)
              | inl other => change False ↔ (false = true); simp⟩
        exact election_sp_physical_ENTIRE_original_native_code direct
      exact ⟨empty_iff.mp empty, Subtype.ext (empty_code.symm.trans same)⟩
    · rintro ⟨zero, same⟩
      have empty := empty_iff.mpr zero
      let labels : LabelIso V (Fin 0) :=
        ⟨fun v => False.elim (empty v), Fin.elim0,
          fun v => False.elim (empty v), fun v => Fin.elim0 v⟩
      let direct : ElectionSPPhysicalRepresentation (fun (_ _ : Sum (Fin 2) V) => False) :=
        ⟨.unit, labels, by
          intro a b
          cases a with
          | inr v => exact False.elim (empty v)
          | inl pole =>
            cases b with
            | inr v => exact False.elim (empty v)
            | inl other => change False ↔ (false = true); simp⟩
      exact ⟨empty, (election_sp_physical_ENTIRE_original_native_code direct).trans (congrArg Subtype.val same)⟩
  rw [election_sp_gamma_SET_ENTIRE_actual_UNIT_native_count_EXACT]
  exact if_congr condition rfl rfl

theorem generated_network_physical_package : NetworkPhysicalSpecification generatedNetworkAlgebra := by
  constructor
  · intro V finite edges domain
    exact election_sp_physical_ENTIRE_ALL_original_support_domain_coverage (ordinaryListing V) edges domain
  · intro V edges first second
    apply Subtype.ext
    exact (generated_network_evaluation first.expression).trans
      ((election_sp_physical_ENTIRE_original_native_code first).symm.trans
        ((election_sp_physical_ENTIRE_original_native_code second).trans
          (generated_network_evaluation second.expression).symm))
  · intro V finite action exchange state
    let vertices := ordinaryListing V
    have series : networkPhysicalSeries generatedNetworkAlgebra action exchange =
        (fun state => electionSPActualSeriesNativeCount vertices action exchange state.val) := by
      funext state
      exact generated_physical_series_bridge vertices action exchange state
    have sets : networkPhysicalSet generatedNetworkAlgebra action exchange =
        electionSPActualSetNativeCount vertices action exchange := by
      funext state
      exact generated_physical_set_bridge vertices action exchange state
    rw [series, sets, generated_physical_gamma_bridge vertices]
    unfold networkGammaCell
    rw [generated_closure_total_bridge]
    have split := election_sp_gamma_SET_ENTIRE_WHOLE_domain_disjoint_S_Gamma_UNIT_native_count
      vertices action exchange state.val
    have flags := election_sp_gamma_SET_ENTIRE_WHOLE_native_FLAG_SET_SUM vertices action exchange state.val
    have unit := generated_physical_unit_bridge vertices action exchange state
    change _ = _ at flags
    rw [← flags, split, unit]
    dsimp only [generatedNetworkAlgebra]
    split_ifs <;> omega

theorem finite_physical_counting_algebra_package : FinitePhysicalCountingAlgebra :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws,
    generated_network_algebra_semantics, generated_network_physical_package⟩

#print axioms finite_physical_counting_algebra_package
end ReducibleFlow.Statement
