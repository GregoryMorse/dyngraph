module
public import LevelConeGraftDataInjectivity

@[expose] public section

/-! The actual marked-flat graph family and independent fixed-label
decorations, including both physical-return positions. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure LevelMarkedFlatSpec (E : V → V → Prop) (h : V) (seeds : V → Prop) (ret : Option V) : Prop where
  seedNonroot : ∀ s, seeds s → s ≠ h
  properReturn : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r
  strong : Strong E
  flat : Acyclic (deleteVertex E h)
  loopless : Loopless E
  marked : ∀ s, seeds s → T1T2Collapse E s
  physical : ∀ r, ret = some r → Strong (inducedRelation E (fun v => v ≠ r)) ∧
    (∀ v, E r v ↔ v = h)

abbrev LevelMarkedFlatGraph (V : Type u) (h : V) (seeds : V → Prop) (ret : Option V) :=
  {E : V → V → Prop // LevelMarkedFlatSpec E h seeds ret}

def LevelPartialPhysicalReturnSpec {h : V} (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (ret : Option V) : Prop :=
  ∀ r, ret = some r → ∀ c : LevelPartialRoot partition, ∀ member : partition.owner r = some c.val,
    data.assembly.focus c = none ∧
    (∀ b, data.content c ⟨r, member⟩ b ↔ b = data.root c) ∧
    LevelGraftOldContentSpec data (levelPartialGraftEncode partition r)

structure LevelMarkedDecorationSpec (listing : FiniteListing V) {h : V} (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) : Prop where
  seedNonroot : ∀ s, seeds s → s ≠ h
  properReturn : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r
  roots : ∀ c, data.root c = levelPartialFiberRoot partition c
  covered : ∀ s, seeds s → partition.owner s ≠ none
  contents : LevelGraftContentSpec data
  assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data (fun _ a => seeds a.val))
    (levelPartialAssemblyReturn partition ret)
  freeEscape : LevelFreeEscapeRule (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
    data.assembly (levelPartialAssemblyReturn partition ret) data.freeEscape
  marked : ∀ c a, seeds a.val → T1T2Collapse (data.content c) a
  physical : LevelPartialPhysicalReturnSpec partition data ret

abbrev LevelMarkedDecoration (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V) :=
  Sigma (fun partition : LevelPartialPartition V h =>
    {data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) //
      LevelMarkedDecorationSpec listing partition data seeds ret})

theorem level_partial_return_flag_free {h : V} (partition : LevelPartialPartition V h) (r : V)
    (free : r ≠ h ∧ partition.owner r = none) :
    levelPartialAssemblyReturn partition (some r) = some ⟨r, free⟩ := by
  classical
  rw [levelPartialAssemblyReturn, Option.bind_some, dite_eq_left free]

theorem level_partial_return_flag_absorbed {h : V} (partition : LevelPartialPartition V h) (r : V)
    (c : LevelPartialRoot partition) (member : partition.owner r = some c.val) :
    levelPartialAssemblyReturn partition (some r) = none := by
  classical
  have notFree : ¬ (r ≠ h ∧ partition.owner r = none) := by
    intro free
    have impossible := free.2.symm.trans member
    cases impossible
  rw [levelPartialAssemblyReturn, Option.bind_some, dite_eq_right notFree]

end ReducibleFlow.Formal

