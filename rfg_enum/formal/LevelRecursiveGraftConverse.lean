module
public import LevelRecursiveGraftOldContents

@[expose] public section

/-! The FULL original decoration spec is equivalent to independent
recursive input graphs, original assembly and literal escape/exit rules.
The converse assumes no already valid decoration or source certificate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

theorem level_recursive_graft_physical (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (recursive : LevelRecursiveGraftContentSpec partition data seeds ret)
    (own : ∀ root, ¬ LevelConeNonReturnOut partition data ret root → data.ownEscape root = true)
    (exits : ∀ r, ret = some r → ∀ root : LevelPartialRoot partition,
      partition.owner r = some root.val → data.assembly.focus root = none) :
    LevelPartialPhysicalReturnSpec partition data ret := by
  intro r returned root member
  have localReturn := (level_partial_content_return_some_iff partition ret root
    (⟨r, member⟩ : LevelPartialFiber partition root)).mpr returned
  refine ⟨exits r returned root member, ((recursive root).physical ⟨r, member⟩ localReturn).2,
    level_recursive_graft_old_contents partition data seeds ret recursive own r returned⟩

theorem level_recursive_graft_decoration_spec (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (canonical : ∀ root, data.root root = levelPartialFiberRoot partition root)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (recursive : LevelRecursiveGraftContentSpec partition data seeds ret)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data (fun _ vertex => seeds vertex.val))
      (levelPartialAssemblyReturn partition ret))
    (own : ∀ root, ¬ LevelConeNonReturnOut partition data ret root → data.ownEscape root = true)
    (free : LevelFreeEscapeRule (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      data.assembly (levelPartialAssemblyReturn partition ret) data.freeEscape)
    (exits : ∀ r, ret = some r → ∀ root : LevelPartialRoot partition,
      partition.owner r = some root.val → data.assembly.focus root = none) :
    LevelMarkedDecorationSpec listing partition data seeds ret where
  seedNonroot := nonroot
  properReturn := proper
  roots := canonical
  covered := covered
  contents := level_recursive_graft_contents partition data seeds ret recursive own
  assembly := assembly
  freeEscape := free
  marked := level_recursive_graft_marked listing partition data seeds ret recursive
  physical := level_recursive_graft_physical partition data seeds ret recursive own exits

theorem level_marked_decoration_recursive_iff (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) :
    LevelMarkedDecorationSpec listing partition data seeds ret ↔
      (∀ vertex, seeds vertex → vertex ≠ h) ∧
      (∀ r, ret = some r → h ≠ r ∧ ¬ seeds r) ∧
      (∀ root, data.root root = levelPartialFiberRoot partition root) ∧
      (∀ vertex, seeds vertex → partition.owner vertex ≠ none) ∧
      LevelRecursiveGraftContentSpec partition data seeds ret ∧
      LevelAssemblySpec data.assembly (levelGraftAllowedRoots data (fun _ vertex => seeds vertex.val))
        (levelPartialAssemblyReturn partition ret) ∧
      (∀ root, ¬ LevelConeNonReturnOut partition data ret root → data.ownEscape root = true) ∧
      LevelFreeEscapeRule (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        data.assembly (levelPartialAssemblyReturn partition ret) data.freeEscape ∧
      (∀ r, ret = some r → ∀ root : LevelPartialRoot partition,
        partition.owner r = some root.val → data.assembly.focus root = none) := by
  constructor
  · intro spec
    refine ⟨spec.seedNonroot, spec.properReturn, spec.roots, spec.covered,
      (fun root => level_marked_recursive_content_spec listing partition data seeds ret spec root),
      spec.assembly, level_marked_cone_escape_rule listing partition data seeds ret spec,
      spec.freeEscape, ?_⟩
    intro r returned root member
    exact (spec.physical r returned root member).1
  · rintro ⟨nonroot, proper, canonical, covered, recursive, assembly, own, free, exits⟩
    exact level_recursive_graft_decoration_spec listing partition data seeds ret nonroot proper canonical covered
      recursive assembly own free exits

end ReducibleFlow.Formal

