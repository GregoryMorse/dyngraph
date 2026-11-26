module
public import LevelAssemblyAllLabelTransport
public import LevelPartialGraftPartitionRecovery

@[expose] public section

/-! Complete canonical extraction over the partial partition's literal
original label fibers, retaining the original assembly and escape bits. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "partition" => levelOrbitPartialPartition (seeds := seeds) (strong h)
local notation "roots" => levelOrbitPartialRootLabels (seeds := seeds) (strong h)
local notation "frees" => levelOrbitPartialFreeLabels (seeds := seeds) (strong h)
local notation "original" => levelOrbitCanonicalGraftData vertices complete strong flat seedValid

noncomputable def levelOrbitFixedContentLabels (c : LevelPartialRoot partition) :
    LabelIso (LevelConeContentVertex E h ((roots).backward c).val) (LevelPartialFiber partition c) :=
  levelOrbitPartialContentLabels (strong h) ((roots).backward c)

theorem level_orbit_fixed_content_root (c : LevelPartialRoot partition) :
    (levelOrbitFixedContentLabels strong c).forward (levelConeContentRoot E h ((roots).backward c).val) =
      levelPartialFiberRoot partition c := rfl

noncomputable def levelOrbitFixedGraftData :
    LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) where
  assembly := transportAllLevelAssemblyData (roots) (frees) (original).assembly
  root := levelPartialFiberRoot partition
  content := fun c => transportedRelation (levelOrbitFixedContentLabels strong c) ((original).content ((roots).backward c))
  ownEscape := fun c => (original).ownEscape ((roots).backward c)
  freeEscape := fun f => (original).freeEscape ((frees).backward f)

local notation "data" => levelOrbitFixedGraftData vertices complete strong flat seedValid

noncomputable def levelOrbitFixedAssemblyReturn (ret : Option V) : Option (LevelPartialFree partition) :=
  (levelOrbitAssemblyFreeReturn E h seeds ret).map (frees).forward

theorem level_orbit_fixed_graft_roots (c : LevelPartialRoot partition) :
    (data).root c = levelPartialFiberRoot partition c := rfl

noncomputable def levelOrbitFixedContentIso (c : LevelPartialRoot partition) :
    GraphIso ((original).content ((roots).backward c)) ((data).content c) :=
  transportedRelationIso (levelOrbitFixedContentLabels strong c) _

theorem level_orbit_fixed_graft_content_spec : LevelGraftContentSpec data := by
  intro c
  let iso := levelOrbitFixedContentIso vertices complete strong flat seedValid c
  have oldSpec := level_orbit_canonical_graft_content_spec vertices complete strong flat seedValid ((roots).backward c)
  refine ⟨graph_iso_strong iso oldSpec.1, ?_, ?_, ?_⟩
  · have checked := graph_iso_acyclic (iso.deleted ((original).root ((roots).backward c))) oldSpec.2.1
    change Acyclic (deleteVertex ((data).content c)
      ((levelOrbitFixedContentLabels strong c).forward (levelConeContentRoot E h ((roots).backward c).val))) at checked
    rw [level_orbit_fixed_content_root strong c] at checked
    exact checked
  · intro a edge
    exact oldSpec.2.2.1 _ edge
  · intro zero
    apply oldSpec.2.2.2
    intro b edge
    have mapped := (iso.edge_iff ((original).root ((roots).backward c)) b).mp edge
    change (data).content c
      ((levelOrbitFixedContentLabels strong c).forward (levelConeContentRoot E h ((roots).backward c).val))
      ((levelOrbitFixedContentLabels strong c).forward b) at mapped
    rw [level_orbit_fixed_content_root strong c] at mapped
    exact zero _ mapped

theorem level_orbit_fixed_graft_seed_valid (listing : FiniteListing V)
    (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) (seed : seeds a.val) :
    T1T2Collapse ((data).content c) a := by
  let labels := levelOrbitFixedContentLabels strong c
  let iso := levelOrbitFixedContentIso vertices complete strong flat seedValid c
  have originalSeed : seeds (labels.backward a).val := seed
  have originalValid := level_orbit_canonical_graft_seed_valid vertices complete strong flat seedValid listing
    ((roots).backward c) (labels.backward a) originalSeed
  have hu := iso_hu iso (collapse_hu originalValid)
  change HUreducible ((data).content c) (labels.forward (labels.backward a)) at hu
  rw [labels.right_inverse] at hu
  have contentStrong := (level_orbit_fixed_graft_content_spec vertices complete strong flat seedValid c).1
  exact (finite_collapse_iff_hu (levelPartialFiberListing listing partition c).elements
    (levelPartialFiberListing listing partition c).complete (contentStrong a)).mpr hu

theorem level_orbit_fixed_graft_assembly_spec (ret : Option V)
    (returnOnlyRoot : ∀ r, ret = some r → ∀ v, v ≠ h → ¬ E r v) :
    LevelAssemblySpec (data).assembly (levelGraftAllowedRoots data (fun _ a => seeds a.val))
      (levelOrbitFixedAssemblyReturn strong ret) := by
  apply level_all_transport_spec (roots) (frees) (original).assembly
    (levelGraftAllowedRoots original (fun _ a => seeds a.val))
    (levelGraftAllowedRoots data (fun _ a => seeds a.val)) (levelOrbitAssemblyFreeReturn E h seeds ret)
    (level_orbit_canonical_graft_assembly_spec vertices complete strong flat seedValid ret returnOnlyRoot)
  intro c
  exact Iff.rfl

end ReducibleFlow.Formal

