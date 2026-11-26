module
public import PhysicalCoreOwnerLabelProfiles

@[expose] public section

/-! Whole original marked-family count grouped by genuine core
inflatable positions and exact added-label multinomial profiles. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def physicalCorePositionTagListing {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : FiniteListing (PhysicalCorePositionTags core) :=
  generalPiListing (physicalCoreAddedLabelListing core) (fun _ => inflationPositionListing core.state)

noncomputable def physicalCoreOwnerWeight {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) : Nat :=
  (core.state.vertices.elements.map (fun q =>
    StrongRootNumber (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length *
    (2 ^ (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length - 1) ^
      graphOutDegree core.state.vertices core.state.relation q)).prod

theorem physical_core_owner_weighted_tag_sum {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    ((physicalCoreOwnerListing core).elements.map (physicalCoreOwnerWeight core)).sum =
      ((physicalCorePositionTagListing core).elements.map (fun tags =>
        canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core)
          (colorPopulationVector (physicalCoreAddedLabelListing core) tags))).sum := by
  apply weighted_sum_relabel (physicalCoreOwnerListing core) (physicalCorePositionTagListing core)
    (physicalCoreOwnerTagLabels core) (physicalCoreOwnerWeight core)
    (fun tags => canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core)
      (colorPopulationVector (physicalCoreAddedLabelListing core) tags))
  intro owner
  unfold physicalCoreOwnerWeight canonicalInflationProfileWeight
  apply congrArg List.prod
  apply List.map_congr_left
  intro q _
  have size := (physical_core_owner_cell_size core owner q).trans
    (inflation_label_profile_cell_size core.state (physicalCoreAddedLabelListing core)
      (physicalCoreOwnerToTags owner) q)
  exact congrArg (fun n => StrongRootNumber n * (2 ^ n - 1) ^
    graphOutDegree core.state.vertices core.state.relation q) size

theorem physical_core_owner_multinomial_sum {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :
    (((physicalCoreOwnerListing core).elements.map (physicalCoreOwnerWeight core)).sum : Int) =
      ((colorPopulationVectorListing (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)).elements.map
        (fun counts => (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core)
          (inflationPositionListing core.state) counts : Int) *
          (canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core) counts : Int))).sum := by
  have actual := congrArg (fun n : Nat => (n : Int)) (physical_core_owner_weighted_tag_sum core)
  have cast := (sum_map_nat_cast (physicalCorePositionTagListing core).elements
    (fun tags => canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core)
      (colorPopulationVector (physicalCoreAddedLabelListing core) tags))).symm
  exact actual.trans (cast.trans (color_population_vector_weighted_grouping (physicalCoreAddedLabelListing core)
    (inflationPositionListing core.state) (fun counts =>
      (canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core) counts : Int))))

/-- Original core-reduction whole-family count with the exact surviving
physical labels, marked-valid labeled core, multinomial label budget and
W(1+a)*(2^(1+a)-1)^FULL-outdegree factor. No original graph is omitted or
multiply represented, and impossible profile vectors have zero weight. -/
theorem original_marked_strong_core_multinomial_sum (vertices : FiniteListing V) (h : V) (marks : V → Prop) :
    (finiteCardinality ⟨originalMarkedStrongGraphListing vertices h marks⟩ : Int) =
      ((physicalCoreDescriptorListing vertices h marks).elements.map (fun core =>
        ((colorPopulationVectorListing (physicalCoreAddedLabelListing core) (inflationPositionListing core.state)).elements.map
          (fun counts => (colorPopulationVectorCoefficient (physicalCoreAddedLabelListing core)
            (inflationPositionListing core.state) counts : Int) *
            (canonicalInflationProfileWeight core.state (physicalCoreAddedLabelListing core) counts : Int))).sum)).sum := by
  have whole := original_marked_strong_physical_core_sum vertices h marks
  change finiteCardinality ⟨originalMarkedStrongGraphListing vertices h marks⟩ =
    ((physicalCoreDescriptorListing vertices h marks).elements.map (fun core =>
      ((physicalCoreOwnerListing core).elements.map (physicalCoreOwnerWeight core)).sum)).sum at whole
  have signed := congrArg (fun n : Nat => (n : Int)) whole
  have cast := (sum_map_nat_cast (physicalCoreDescriptorListing vertices h marks).elements (fun core =>
    ((physicalCoreOwnerListing core).elements.map (physicalCoreOwnerWeight core)).sum)).symm
  apply signed.trans (cast.trans ?_)
  exact congrArg List.sum (List.map_congr_left (fun core _ => physical_core_owner_multinomial_sum core))

end ReducibleFlow.Formal

