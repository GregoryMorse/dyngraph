module
public import LevelOrbitFixedGraftGraph
public import LevelAssemblyPhysicalLabelTransport

@[expose] public section

/-! The fixed extraction supplies the original escape and physical-return
constraints, expressed entirely in its independent partial-partition fibers. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

noncomputable def levelPartialAssemblyReturn (partition : LevelPartialPartition V h) (ret : Option V) :
    Option (LevelPartialFree partition) := by
  classical
  exact ret.bind (fun r => if free : r ≠ h ∧ partition.owner r = none then some ⟨r, free⟩ else none)

theorem level_partial_content_survives_iff (partition : LevelPartialPartition V h)
    (c : LevelPartialRoot partition) (a : LevelPartialFiber partition c) (r : V) :
    (levelGraftConeVertex c a : LevelPartialGraftVertex partition) ≠ levelPartialGraftEncode partition r ↔ a.val ≠ r := by
  constructor
  · intro surviving same
    apply surviving
    rw [← level_partial_graft_encode_cone partition c a, same]
  · intro surviving same
    have decoded := congrArg (levelPartialGraftDecode partition) same
    rw [level_partial_graft_decode_encode] at decoded
    exact surviving decoded

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "partition" => levelOrbitPartialPartition (seeds := seeds) (strong h)
local notation "roots" => levelOrbitPartialRootLabels (seeds := seeds) (strong h)
local notation "frees" => levelOrbitPartialFreeLabels (seeds := seeds) (strong h)
local notation "original" => levelOrbitCanonicalGraftData vertices complete strong flat seedValid
local notation "data" => levelOrbitFixedGraftData vertices complete strong flat seedValid

theorem level_orbit_fixed_return_flag (ret : Option V) :
    levelOrbitFixedAssemblyReturn strong ret = levelPartialAssemblyReturn partition ret := by
  classical
  cases ret with
  | none => exact rfl
  | some r =>
      by_cases free : LevelOrbitFree E h seeds r
      · have actual : levelOrbitAssemblyFreeReturn E h seeds (some r) = some ⟨r, free⟩ :=
          (level_orbit_assembly_free_return_some_iff (some r) ⟨r, free⟩).mpr rfl
        have fixed : r ≠ h ∧ (partition).owner r = none := (level_orbit_partial_free_iff (strong h)).mpr free
        rw [levelOrbitFixedAssemblyReturn, actual, Option.map_some,
          levelPartialAssemblyReturn, Option.bind_some, dite_eq_left fixed]
        rfl
      · have fixed : ¬ (r ≠ h ∧ (partition).owner r = none) :=
          fun hit => free ((level_orbit_partial_free_iff (strong h)).mp hit)
        rw [levelOrbitFixedAssemblyReturn, levelOrbitAssemblyFreeReturn, Option.bind_some,
          dite_eq_right free, Option.map_none, levelPartialAssemblyReturn, Option.bind_some,
          dite_eq_right fixed]

theorem level_orbit_fixed_graft_free_escape_rule (listing : FiniteListing V) (ret : Option V)
    (physical : ∀ r, ret = some r → h ≠ r ∧
      Strong (inducedRelation E (fun v => v ≠ r)) ∧ (∀ v, v ≠ h → ¬ E r v)) :
    LevelFreeEscapeRule (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      (data).assembly (levelPartialAssemblyReturn partition ret) (data).freeEscape := by
  rw [← level_orbit_fixed_return_flag strong ret]
  exact level_all_transport_free_escape_rule (levelOrbitConeRootListing listing E h seeds)
    (levelPartialRootListing listing partition) (subtypeListing listing (LevelOrbitFree E h seeds))
    (levelPartialFreeListing listing partition) (roots) (frees) (original).assembly
    (levelOrbitAssemblyFreeReturn E h seeds ret) (original).freeEscape
    (level_orbit_canonical_graft_free_escape_rule vertices complete strong flat seedValid
      (levelOrbitConeRootListing listing E h seeds) (subtypeListing listing (LevelOrbitFree E h seeds)) ret physical)

theorem level_orbit_fixed_graft_old_content_spec (r : V) (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (seedNotReturn : ∀ s, seeds s → s ≠ r) :
    LevelGraftOldContentSpec data (levelPartialGraftEncode partition r) := by
  intro c
  let labels := levelOrbitFixedContentLabels strong c
  let oldRoot := (roots).backward c
  let iso := levelOrbitFixedContentIso vertices complete strong flat seedValid c
  have oldSpec := level_orbit_canonical_graft_old_content_spec vertices complete strong flat seedValid
    r rootSurvives oldStrong seedNotReturn oldRoot
  refine ⟨?_, ?_, ?_⟩
  · apply (level_partial_content_survives_iff partition c ((data).root c) r).mpr
    exact (level_orbit_graft_content_survives_iff (strong h) oldRoot ((original).root oldRoot) r).mp oldSpec.1
  · intro a b
    have atA : levelGraftConeVertex oldRoot (labels.backward a.val) ≠ levelOrbitGraftEncode E h seeds r :=
      (level_orbit_graft_content_survives_iff (strong h) oldRoot (labels.backward a.val) r).mpr
        ((level_partial_content_survives_iff partition c a.val r).mp a.property)
    have atB : levelGraftConeVertex oldRoot (labels.backward b.val) ≠ levelOrbitGraftEncode E h seeds r :=
      (level_orbit_graft_content_survives_iff (strong h) oldRoot (labels.backward b.val) r).mpr
        ((level_partial_content_survives_iff partition c b.val r).mp b.property)
    have oldPath := (reach_induced_iff
      (⟨labels.backward a.val, atA⟩ : LevelGraftOldContentVertex (levelOrbitGraftEncode E h seeds r) oldRoot)
      ⟨labels.backward b.val, atB⟩).mp (oldSpec.2.1 ⟨labels.backward a.val, atA⟩ ⟨labels.backward b.val, atB⟩)
    have mapped : Reach (inside ((data).content c)
        (fun v => levelGraftConeVertex c v ≠ levelPartialGraftEncode partition r))
        (labels.forward (labels.backward a.val)) (labels.forward (labels.backward b.val)) :=
      reach_map labels.forward (fun p q edge =>
        ⟨(level_partial_content_survives_iff partition c (labels.forward p) r).mpr
            ((level_orbit_graft_content_survives_iff (strong h) oldRoot p r).mp edge.1),
          (level_partial_content_survives_iff partition c (labels.forward q) r).mpr
            ((level_orbit_graft_content_survives_iff (strong h) oldRoot q r).mp edge.2.1),
          (iso.edge_iff p q).mp edge.2.2⟩) oldPath
    apply (reach_induced_iff a b).mpr
    simpa only [labels.right_inverse] using mapped
  · intro zero
    apply oldSpec.2.2
    intro b edge
    have surviving := (level_orbit_graft_content_survives_iff (strong h) oldRoot b.val r).mp b.property
    have newSurviving := (level_partial_content_survives_iff partition c (labels.forward b.val) r).mpr surviving
    have mapped := (iso.edge_iff ((original).root oldRoot) b.val).mp edge
    change (data).content c
      ((levelOrbitFixedContentLabels strong c).forward (levelConeContentRoot E h oldRoot.val))
      (labels.forward b.val) at mapped
    rw [level_orbit_fixed_content_root strong c] at mapped
    exact zero ⟨labels.forward b.val, newSurviving⟩ mapped

end ReducibleFlow.Formal

