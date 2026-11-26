module
public import ElectionHeaderCrossBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ElectionPartitionCrossGraph (partition : Setoid V) :=
  {cross : V → V → Prop // (∀ a b, cross a b → ¬ partition.r a b) ∧
    Acyclic (BlockCross cross (Quotient.mk partition))}

noncomputable def electionPartitionCrossGraphListing (vertices : FiniteListing V) (partition : Setoid V) :
    FiniteListing (ElectionPartitionCrossGraph partition) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

def electionPartitionAssembly (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (cross : ElectionPartitionCrossGraph partition) : ElectionSCCAssembly V :=
  ⟨partition, regions, cross.val, cross.property.1, cross.property.2⟩

abbrev ElectionAssemblyFiberRows (V : Type u) :=
  Sigma (fun partition : Setoid V => Sigma (fun _ : ElectionPartitionRegions partition =>
    ElectionPartitionCrossGraph partition))

def electionAssemblyFiberLabels (V : Type u) : LabelIso (ElectionSCCAssembly V) (ElectionAssemblyFiberRows V) where
  forward := fun data => ⟨data.partition, data.regions, ⟨data.cross, data.cross_outside, data.cross_acyclic⟩⟩
  backward := fun data => electionPartitionAssembly data.fst data.snd.fst data.snd.snd
  left_inverse := fun data => by cases data; rfl
  right_inverse := fun data => by rcases data with ⟨partition, regions, cross, outside, acyclic⟩; rfl

noncomputable def electionAssemblyFiberListing (vertices : FiniteListing V) :
    FiniteListing (ElectionAssemblyFiberRows V) :=
  sigmaListing (unrootedPartitionListing vertices) (fun partition =>
    sigmaListing (electionPartitionRegionListing vertices partition)
      (fun _ => electionPartitionCrossGraphListing vertices partition))

theorem election_assembly_fiber_integer_sum (vertices : FiniteListing V) (weight : ElectionSCCAssembly V → Int) :
    ((electionAssemblyListing vertices).elements.map weight).sum =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        ((electionPartitionRegionListing vertices partition).elements.map (fun regions =>
          ((electionPartitionCrossGraphListing vertices partition).elements.map
            (fun cross => weight (electionPartitionAssembly partition regions cross))).sum)).sum)).sum := by
  have transport := weighted_sum_relabel_integer (electionAssemblyListing vertices)
    (electionAssemblyFiberListing vertices) (electionAssemblyFiberLabels V) weight
    (fun data => weight (electionPartitionAssembly data.fst data.snd.fst data.snd.snd)) (fun _ => rfl)
  refine transport.trans ?_
  rw [electionAssemblyFiberListing, weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact weighted_sigma_sum_integer _ _ _

def ElectionMarkedCrossSources (partition : Setoid V) (marked : Quotient partition → Prop)
    (cross : ElectionPartitionCrossGraph partition) : Prop :=
  ∀ C, marked C → Source (BlockCross cross.val (Quotient.mk partition)) C

abbrev ElectionMarkedCrossGraph (partition : Setoid V) (marked : Quotient partition → Prop) :=
  {cross : ElectionPartitionCrossGraph partition // ElectionMarkedCrossSources partition marked cross}

noncomputable def electionMarkedCrossGraphListing (vertices : FiniteListing V) (partition : Setoid V)
    (marked : Quotient partition → Prop) : FiniteListing (ElectionMarkedCrossGraph partition marked) :=
  subtypeListing (electionPartitionCrossGraphListing vertices partition) _

abbrev ElectionUnmarkedAcceptedSystem (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) (cross : ElectionMarkedCrossGraph partition marked) :=
  ∀ C : {C : Quotient partition // ¬ marked C},
    ElectionAcceptedHeader (electionPartitionAssembly partition regions cross.val) C.val

noncomputable def electionUnmarkedAcceptedSystemListing (vertices : FiniteListing V) (partition : Setoid V)
    (regions : ElectionPartitionRegions partition) (marked : Quotient partition → Prop)
    (cross : ElectionMarkedCrossGraph partition marked) :
    FiniteListing (ElectionUnmarkedAcceptedSystem partition regions marked cross) :=
  generalPiListing (subtypeListing (quotientListing vertices partition) (fun C => ¬ marked C))
    (fun C => electionAcceptedHeaderListing vertices (electionPartitionAssembly partition regions cross.val) C.val)

abbrev ElectionMarkedAcceptedRows (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) :=
  Sigma (fun cross : ElectionMarkedCrossGraph partition marked =>
    ElectionUnmarkedAcceptedSystem partition regions marked cross)

abbrev ElectionSelectedHeaderRows (partition : Setoid V) (regions : ElectionPartitionRegions partition)
    (marked : Quotient partition → Prop) :=
  Sigma (fun headers : ElectionUnmarkedHeaderSystem partition regions marked =>
    ElectionHeaderCrossGraph partition regions marked headers)

end ReducibleFlow.Formal

