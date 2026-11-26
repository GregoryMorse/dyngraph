module
public import LevelOrbitPartialPartition
public import LevelConeGraftValidity
public import GraphRelabeling

@[expose] public section

/-! Pull an independent partial-partition graft back to the fixed label
carrier. Strongness, flatness and marked-root validity are consequences. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

noncomputable def levelPartialRootListing (listing : FiniteListing V) (partition : LevelPartialPartition V h) :
    FiniteListing (LevelPartialRoot partition) := subtypeListing listing _

noncomputable def levelPartialFreeListing (listing : FiniteListing V) (partition : LevelPartialPartition V h) :
    FiniteListing (LevelPartialFree partition) := subtypeListing listing _

noncomputable def levelPartialFiberListing (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (c : LevelPartialRoot partition) : FiniteListing (LevelPartialFiber partition c) := subtypeListing listing _

noncomputable def levelPartialGraftRelation (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (a b : V) : Prop :=
  levelGraftRelation data (levelPartialGraftEncode partition a) (levelPartialGraftEncode partition b)

noncomputable def levelPartialGraftIso (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition)) :
    GraphIso (levelPartialGraftRelation partition data) (levelGraftRelation data) where
  forward := levelPartialGraftEncode partition
  backward := levelPartialGraftDecode partition
  left_inverse := level_partial_graft_decode_encode partition
  right_inverse := level_partial_graft_encode_decode partition
  edge_iff := fun _ _ => Iff.rfl

theorem level_partial_graft_seed_decode_iff (partition : LevelPartialPartition V h) (seeds : V → Prop)
    (seedNonroot : ∀ s, seeds s → s ≠ h) (covered : ∀ s, seeds s → partition.owner s ≠ none)
    (a : LevelPartialGraftVertex partition) :
    levelGraftSeeds (fun _ v => seeds v.val) a ↔ seeds (levelPartialGraftDecode partition a) := by
  cases a with
  | none =>
      constructor
      · exact False.elim
      · intro seed
        exact False.elim (seedNonroot h seed rfl)
  | some a =>
      cases a with
      | inl pair => exact Iff.rfl
      | inr f =>
          constructor
          · exact False.elim
          · intro seed
            exact False.elim (covered f.val seed f.property.2)

theorem level_partial_graft_seed_encode_iff (partition : LevelPartialPartition V h) (seeds : V → Prop)
    (seedNonroot : ∀ s, seeds s → s ≠ h) (covered : ∀ s, seeds s → partition.owner s ≠ none) (a : V) :
    levelGraftSeeds (fun _ v => seeds v.val) (levelPartialGraftEncode partition a) ↔ seeds a := by
  have result := level_partial_graft_seed_decode_iff partition seeds seedNonroot covered
    (levelPartialGraftEncode partition a)
  simpa only [level_partial_graft_decode_encode] using result

theorem level_partial_graft_fiber_encode_iff (partition : LevelPartialPartition V h)
    (c : LevelPartialRoot partition) (a : V) :
    LevelGraftFiber c (levelPartialGraftEncode partition a) ↔ partition.owner a = some c.val := by
  constructor
  · intro member
    obtain ⟨v, same⟩ := (level_graft_fiber_iff c _).mp member
    have original : a = v.val := by
      have decoded := congrArg (levelPartialGraftDecode partition) same
      rw [level_partial_graft_decode_encode] at decoded
      exact decoded
    exact original.symm ▸ v.property
  · intro owned
    rw [level_partial_graft_encode_cone partition c ⟨a, owned⟩]
    rfl

variable (listing : FiniteListing V) (partition : LevelPartialPartition V h)
  (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
  (contents : LevelGraftContentSpec data) (seeds : V → Prop) (ret : Option (LevelPartialFree partition))
  (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data (fun _ a => seeds a.val)) ret)
  (escapeRule : LevelFreeEscapeRule (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
    data.assembly ret data.freeEscape)

include listing contents seeds ret assembly escapeRule in
theorem level_partial_graft_strong : Strong (levelPartialGraftRelation partition data) :=
  graph_iso_strong (levelPartialGraftIso partition data).symm
    (level_graft_strong (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data (levelGraftAllowedRoots data (fun _ a => seeds a.val)) ret assembly contents escapeRule)

include contents seeds ret assembly in
theorem level_partial_graft_flat : Acyclic (deleteVertex (levelPartialGraftRelation partition data) h) :=
  graph_iso_acyclic ((levelPartialGraftIso partition data).symm.deleted none)
    (level_graft_flat data assembly.1 assembly.2.1 (fun c => (contents c).2.1))

include contents seeds ret assembly in
theorem level_partial_graft_loopless : ∀ a, ¬ levelPartialGraftRelation partition data a a := by
  have flat := level_graft_flat data assembly.1 assembly.2.1 (fun c => (contents c).2.1)
  intro a edge
  exact level_graft_loopless data flat (levelPartialGraftEncode partition a) edge

include listing contents seeds ret assembly escapeRule in
theorem level_partial_graft_seed_valid (seedNonroot : ∀ s, seeds s → s ≠ h)
    (covered : ∀ s, seeds s → partition.owner s ≠ none)
    (markedValid : ∀ c a, seeds a.val → T1T2Collapse (data.content c) a) :
    ∀ s, seeds s → T1T2Collapse (levelPartialGraftRelation partition data) s := by
  have strong := level_partial_graft_strong listing partition data contents seeds ret assembly escapeRule
  intro s seed
  have inGraft := (level_partial_graft_seed_encode_iff partition seeds seedNonroot covered s).mpr seed
  have actualValid := level_graft_seed_valid (levelPartialRootListing listing partition)
    (levelPartialFreeListing listing partition) (levelPartialFiberListing listing partition)
    data contents (fun _ a => seeds a.val) ret assembly escapeRule markedValid _ inGraft
  have hu := iso_hu (levelPartialGraftIso partition data).symm (collapse_hu actualValid)
  change HUreducible (levelPartialGraftRelation partition data)
    (levelPartialGraftDecode partition (levelPartialGraftEncode partition s)) at hu
  rw [level_partial_graft_decode_encode] at hu
  exact (finite_collapse_iff_hu listing.elements listing.complete (strong s)).mpr hu

end ReducibleFlow.Formal

