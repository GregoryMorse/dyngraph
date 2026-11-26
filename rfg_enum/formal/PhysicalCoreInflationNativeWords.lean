module
public import PhysicalCoreWholeMultinomialCounts
public import StandaloneValidHeaderElectionArrays
public import ColorPopulationRealizer

@[expose] public section

/-! Executable inflation factors use the ACTUAL native positive W row.
All profile sizes fit the original physical graph bound. No graph
cardinality appears in the native word evaluator or numeric coefficient. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def physicalCoreInflationNativeWord (W : List Int) (coordinates : List (Nat × Nat)) : Int :=
  (coordinates.map (fun coordinate =>
    W.getD (coordinate.1 - 1) 0 * ((2 ^ coordinate.1 - 1 : Nat) : Int) ^ coordinate.2)).prod

def physicalCoreInflationNativeCoefficient (added : Nat) (counts : List Nat) : Nat :=
  if counts.sum = added then Factorial added / (counts.map Factorial).prod else 0

theorem physical_core_inflation_native_word_count (bound : Nat) (coordinates : List (Nat × Nat))
    (sizes : ∀ coordinate, coordinate ∈ coordinates → 0 < coordinate.1 ∧ coordinate.1 ≤ bound) :
    physicalCoreInflationNativeWord (standaloneValidHeaderElectionW bound) coordinates =
      (((coordinates.map (fun coordinate =>
        (StrongRootNumber coordinate.1 * (2 ^ coordinate.1 - 1) ^ coordinate.2 : Nat))).prod : Nat) : Int) := by
  unfold physicalCoreInflationNativeWord
  have factors : (coordinates.map (fun coordinate =>
      (standaloneValidHeaderElectionW bound).getD (coordinate.1 - 1) 0 *
        ((2 ^ coordinate.1 - 1 : Nat) : Int) ^ coordinate.2)) =
      coordinates.map (fun coordinate =>
        ((StrongRootNumber coordinate.1 * (2 ^ coordinate.1 - 1) ^ coordinate.2 : Nat) : Int)) := by
    apply List.map_congr_left
    intro coordinate member
    have proper := sizes coordinate member
    rw [standalone_valid_header_election_W_read bound coordinate.1 proper.1 proper.2,
      Int.natCast_mul, Int.natCast_pow]
  rw [factors]
  exact product_map_nat_cast coordinates _

theorem physical_core_profile_size_bounds {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks)
    (counts : ColorPopulationVector (physicalCoreAddedLabelListing core)
      {q // CanonicalInflatablePosition core.state q}) (q : core.state.carrier) :
    0 < inflationProfileCellSize core.state (physicalCoreAddedLabelListing core) counts q ∧
      inflationProfileCellSize core.state (physicalCoreAddedLabelListing core) counts q ≤ vertices.elements.length := by
  classical
  let survivors := subtypeListing vertices core.survivors
  let extras := physicalCoreAddedLabelListing core
  have nonempty : 0 < survivors.elements.length := finite_listing_positive survivors ⟨h, core.headerIn⟩
  have split := cardinality_predicate_split ⟨vertices⟩ core.survivors ⟨survivors⟩ ⟨extras⟩
  rw [cardinality_from_listing _ vertices, cardinality_from_listing _ survivors,
    cardinality_from_listing _ extras] at split
  unfold inflationProfileCellSize
  by_cases position : CanonicalInflatablePosition core.state q
  · rw [dite_eq_left position]
    have limit := (counts ⟨q, position⟩).isLt
    change (counts ⟨q, position⟩).val < extras.elements.length + 1 at limit
    omega
  · rw [dite_eq_right position]
    omega

/-- Every actual profile factor queries the already-proved native W
row at its genuine positive size, with the original graph size as bound. -/
theorem physical_core_profile_native_word_count {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks)
    (counts : ColorPopulationVector (physicalCoreAddedLabelListing core)
      {q // CanonicalInflatablePosition core.state q}) :
    physicalCoreInflationNativeWord (standaloneValidHeaderElectionW vertices.elements.length)
      (core.state.vertices.elements.map (fun q =>
        (inflationProfileCellSize core.state (physicalCoreAddedLabelListing core) counts q,
          graphOutDegree core.state.vertices core.state.relation q))) =
      (canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core) counts : Int) := by
  have actual := physical_core_inflation_native_word_count vertices.elements.length
    (core.state.vertices.elements.map (fun q =>
      (inflationProfileCellSize core.state (physicalCoreAddedLabelListing core) counts q,
        graphOutDegree core.state.vertices core.state.relation q))) (by
      intro coordinate member
      obtain ⟨q, _, same⟩ := List.mem_map.mp member
      rw [← same]
      exact physical_core_profile_size_bounds core counts q)
  simpa only [List.map_map, Function.comp_def, canonicalInflationProfileWeight] using actual

theorem physical_core_profile_native_coefficient [DecidableEq V]
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks)
    (counts : ColorPopulationVector (physicalCoreAddedLabelListing core)
      {q // CanonicalInflatablePosition core.state q}) :
    colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core) (inflationPositionListing core.state) counts =
      physicalCoreInflationNativeCoefficient (physicalCoreAddedLabelListing core).elements.length
        ((inflationPositionListing core.state).elements.map (fun q => (counts q).val)) := by
  classical
  have actual := color_population_vector_coefficient_numeric (physicalCoreAddedLabelListing core)
    (inflationPositionListing core.state) counts
  exact actual.trans (by
    unfold numericColorPopulationCoefficient physicalCoreInflationNativeCoefficient
    rw [List.map_map]
    rfl)

def physicalCoreInflationNativeTerm (W : List Int) (added : Nat)
    (counts : List Nat) (coordinates : List (Nat × Nat)) : Int :=
  (physicalCoreInflationNativeCoefficient added counts : Int) * physicalCoreInflationNativeWord W coordinates

theorem physical_core_native_profile_term [DecidableEq V]
    {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks)
    (counts : ColorPopulationVector (physicalCoreAddedLabelListing core)
      {q // CanonicalInflatablePosition core.state q}) :
    physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length)
      (physicalCoreAddedLabelListing core).elements.length
      ((inflationPositionListing core.state).elements.map (fun q => (counts q).val))
      (core.state.vertices.elements.map (fun q =>
        (inflationProfileCellSize core.state (physicalCoreAddedLabelListing core) counts q,
          graphOutDegree core.state.vertices core.state.relation q))) =
      (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core)
        (inflationPositionListing core.state) counts : Int) *
        (canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core) counts : Int) := by
  unfold physicalCoreInflationNativeTerm
  rw [← physical_core_profile_native_coefficient core counts, physical_core_profile_native_word_count core counts]

theorem original_marked_strong_core_native_terms [DecidableEq V]
    (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    (finiteCardinality ⟨originalMarkedStrongGraphListing vertices h marks⟩ : Int) =
      ((physicalCoreDescriptorListing vertices h marks).elements.map (fun core =>
        ((colorPopulationVectorListing (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)).elements.map
          (fun counts => physicalCoreInflationNativeTerm (standaloneValidHeaderElectionW vertices.elements.length)
            (physicalCoreAddedLabelListing core).elements.length
            ((inflationPositionListing core.state).elements.map (fun q => (counts q).val))
            (core.state.vertices.elements.map (fun q =>
              (inflationProfileCellSize core.state (physicalCoreAddedLabelListing core) counts q,
                graphOutDegree core.state.vertices core.state.relation q))))).sum)).sum := by
  apply (original_marked_strong_core_multinomial_sum vertices h marks).trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  exact congrArg List.sum (List.map_congr_left (fun counts _ =>
    (physical_core_native_profile_term core counts).symm))

end ReducibleFlow.Formal

