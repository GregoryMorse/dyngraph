module
public import LevelRecursiveComponentKeyCorrectness

@[expose] public section

/-! The ORIGINAL graph-key query equals the independent arithmetic
component query. Free escape bits do not occur in this proved query. -/
namespace ReducibleFlow.Formal

universe u w
variable {R : Type u} {V : Type w} {h : V}
open Classical

def levelRecursiveArithmeticSelection (roots : List R) (assemblyKey : Nat × Nat × Bool)
    (isChild : R → Bool) (contentKey : R → Nat × Bool) (interior : R → (Nat × Bool) → Nat)
    (contentReturn : R → Nat) (ownEscape : R → Bool)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) : Prop :=
  levelRecursiveArithmeticEntry assemblyKey = entryKey ∧
    (∀ tag, levelRecursiveArithmeticChildren roots isChild contentKey interior ownEscape tag = childHistogram tag) ∧
    levelRecursiveArithmeticReturn roots assemblyKey contentReturn = returnIn

def levelPartialRecursiveArithmeticSelection (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (assembly : LevelPartialRecursiveAssembly partition seeds ret) (contents : LevelPartialRecursiveContents partition seeds ret)
    (ownEscape : LevelPartialRoot partition → Bool)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) : Prop :=
  levelRecursiveArithmeticSelection (levelPartialRootListing listing partition).elements
    (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      assembly.val (levelPartialAssemblyReturn partition ret)) (fun root => decide (children root.val))
    (levelPartialRecursiveEntryCoefficient listing partition seeds ret contents)
    (levelPartialRecursiveChildCoefficient listing partition seeds children ret contents)
    (levelPartialRecursiveReturnCoefficient listing partition seeds ret contents) ownEscape entryKey childHistogram returnIn

theorem level_recursive_component_arithmetic_query (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (childIsSeed : ∀ vertex, children vertex → seeds vertex)
    (components : LevelPartialRecursiveComponents listing partition seeds ret)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn
      (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret components)) ↔
    levelPartialRecursiveArithmeticSelection listing partition seeds children ret components.fst components.snd.fst
      components.snd.snd.1.val entryKey childHistogram returnIn := by
  simp only [levelActualRefinedKeySelection, levelPartialRecursiveArithmeticSelection, levelRecursiveArithmeticSelection,
    level_recursive_components_entry_key listing partition seeds ret nonroot proper covered components,
    level_recursive_components_child_keys listing partition seeds children ret nonroot proper covered childIsSeed components,
    level_recursive_components_return_key listing partition seeds ret nonroot proper covered components]

end ReducibleFlow.Formal

