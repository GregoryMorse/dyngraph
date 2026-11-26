module
public import LevelOrbitGraphTransport

@[expose] public section

/-! The fixed-label graft's actual marked-orbit cones and canonical
partial owner are exactly the independent input partition. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_partial_graft_entry_flow (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (contents : LevelGraftContentSpec data) (seeds : V → Prop) (ret : Option (LevelPartialFree partition))
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data (fun _ a => seeds a.val)) ret) :
    Flow (levelPartialGraftRelation partition data) h :=
  iso_flow (levelPartialGraftIso partition data).symm
    (level_graft_flow data contents assembly.2.2.2.2.1)

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (contents : LevelGraftContentSpec data) (seeds : V → Prop) (ret : Option (LevelPartialFree partition))
  (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data (fun _ a => seeds a.val)) ret)
  (seedNonroot : ∀ s, seeds s → s ≠ h) (covered : ∀ s, seeds s → partition.owner s ≠ none)
  (roots : ∀ c, data.root c = levelPartialFiberRoot partition c)

local notation "relation" => levelPartialGraftRelation partition data
local notation "flow" => level_partial_graft_entry_flow partition data contents seeds ret assembly

include listing contents seeds ret assembly seedNonroot covered roots

theorem level_partial_graft_maximal_cone_iff (a : V) :
    LevelMaximalOrbitCone relation h seeds a ↔ ∃ c : LevelPartialRoot partition, a = c.val := by
  let iso := levelPartialGraftIso partition data
  have transport : LevelMaximalOrbitCone relation h seeds a ↔
      LevelMaximalOrbitCone (levelGraftRelation data) none (levelGraftSeeds (fun _ v => seeds v.val))
        (levelPartialGraftEncode partition a) := by
    have original := iso_level_maximal_marked_orbit_iff iso (h := h)
      (level_partial_graft_seed_encode_iff partition seeds seedNonroot covered) (x := a)
    simpa only [iso, levelPartialGraftIso, level_partial_graft_encode_root] using original
  constructor
  · intro selected
    obtain ⟨c, same⟩ := (level_graft_maximal_marked_orbit_iff (levelPartialRootListing listing partition)
      data contents (fun _ v => seeds v.val) ret assembly _).mp (transport.mp selected)
    rw [roots c] at same
    have decoded := congrArg (levelPartialGraftDecode partition) same
    rw [level_partial_graft_decode_encode] at decoded
    exact ⟨c, decoded⟩
  · rintro ⟨c, same⟩
    subst a
    apply transport.mpr
    have image : levelPartialGraftEncode partition c.val = levelGraftConeVertex c (data.root c) := by
      rw [roots c]
      exact level_partial_graft_encode_cone partition c (levelPartialFiberRoot partition c)
    rw [image]
    exact level_graft_cone_root_maximal_marked_orbit (levelPartialRootListing listing partition)
      data contents (fun _ v => seeds v.val) ret assembly c

omit listing seedNonroot covered in
theorem level_partial_graft_dominator_cone_iff (c : LevelPartialRoot partition) (a : V) :
    DominatorCone relation h c.val a ↔ partition.owner a = some c.val := by
  let iso := levelPartialGraftIso partition data
  have image : levelPartialGraftEncode partition c.val = levelGraftConeVertex c (data.root c) := by
    rw [roots c]
    exact level_partial_graft_encode_cone partition c (levelPartialFiberRoot partition c)
  change Dominates relation h c.val a ↔ _
  rw [iso_dominates_iff iso]
  change Dominates (levelGraftRelation data) (levelPartialGraftEncode partition h)
    (levelPartialGraftEncode partition c.val) (levelPartialGraftEncode partition a) ↔ _
  rw [level_partial_graft_encode_root, image]
  change DominatorCone (levelGraftRelation data) none (levelGraftConeVertex c (data.root c))
    (levelPartialGraftEncode partition a) ↔ _
  rw [level_graft_dominator_cone_exact data contents assembly.2.2.2.2 c]
  exact level_partial_graft_fiber_encode_iff partition c a

theorem level_partial_graft_owner_some_iff (a c : V) :
    levelOrbitPartialOwner relation h seeds a = some c ↔ partition.owner a = some c := by
  constructor
  · intro owned
    obtain ⟨x, same, member⟩ := (level_orbit_partial_owner_cone_iff flow).mp owned
    obtain ⟨d, rootEq⟩ := (level_partial_graft_maximal_cone_iff listing partition data contents seeds ret assembly
      seedNonroot covered roots x.val).mp x.property
    have actualDom : DominatorCone relation h d.val a := rootEq ▸ member
    have recovered := (level_partial_graft_dominator_cone_iff partition data contents seeds ret assembly roots d a).mp actualDom
    have rootSame : d.val = c := rootEq.symm.trans same
    exact rootSame ▸ recovered
  · intro owned
    let d : LevelPartialRoot partition := ⟨c, (partition.assigned a c owned).2⟩
    have selected : LevelMaximalOrbitCone relation h seeds c :=
      (level_partial_graft_maximal_cone_iff listing partition data contents seeds ret assembly seedNonroot covered roots c).mpr
        ⟨d, rfl⟩
    have member : DominatorCone relation h c a :=
      (level_partial_graft_dominator_cone_iff partition data contents seeds ret assembly roots d a).mpr owned
    exact (level_orbit_partial_owner_cone_iff flow).mpr ⟨⟨c, selected⟩, rfl, member⟩

theorem level_partial_graft_owner_recovered : levelOrbitPartialOwner relation h seeds = partition.owner := by
  funext a
  cases actual : levelOrbitPartialOwner relation h seeds a with
  | none =>
      cases given : partition.owner a with
      | none => rfl
      | some c =>
          have impossible := (level_partial_graft_owner_some_iff listing partition data contents seeds ret assembly
            seedNonroot covered roots a c).mpr given
          rw [actual] at impossible
          cases impossible
  | some c =>
      exact ((level_partial_graft_owner_some_iff listing partition data contents seeds ret assembly
        seedNonroot covered roots a c).mp actual).symm

theorem level_partial_graft_partition_recovered :
    levelOrbitPartialPartition (seeds := seeds) flow = partition := by
  apply level_partial_partition_ext
  exact level_partial_graft_owner_recovered listing partition data contents seeds ret assembly seedNonroot covered roots

end ReducibleFlow.Formal

