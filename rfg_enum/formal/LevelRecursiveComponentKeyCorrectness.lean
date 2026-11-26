module
public import LevelRecursiveContentCoefficients

@[expose] public section

/-! The ORIGINAL graft's keys are the arithmetic combination of actual
independent assembly and recursive coefficients. The valid-spec proof is
derived by the converse, never assumed as a component certificate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
open Classical

theorem level_recursive_components_entry_key (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (components : LevelPartialRecursiveComponents listing partition seeds ret) :
    (bipartiteOutDegree listing (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret components)) h,
      levelActualReturnShot (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret components)) ret h) =
    levelRecursiveArithmeticEntry (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
      components.fst.val (levelPartialAssemblyReturn partition ret)) :=
  level_marked_entry_key listing partition (levelPartialRecursiveComponentsData listing partition seeds ret components) seeds ret
    (level_partial_recursive_components_spec listing partition seeds ret nonroot proper covered components)

theorem level_recursive_components_child_keys (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds children : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (childIsSeed : ∀ vertex, children vertex → seeds vertex)
    (components : LevelPartialRecursiveComponents listing partition seeds ret) (tag : Nat × Bool) :
    levelActualChildKeyHistogram listing
      (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret components)) ret children tag =
    levelRecursiveArithmeticChildren (levelPartialRootListing listing partition).elements (fun root => decide (children root.val))
      (levelPartialRecursiveEntryCoefficient listing partition seeds ret components.snd.fst)
      (levelPartialRecursiveChildCoefficient listing partition seeds children ret components.snd.fst) components.snd.snd.1.val tag := by
  have spec := level_partial_recursive_components_spec listing partition seeds ret nonroot proper covered components
  have checked := level_marked_child_key_histogram_convolution listing partition
    (levelPartialRecursiveComponentsData listing partition seeds ret components) seeds ret spec children childIsSeed tag
  have matched (root : LevelPartialRoot partition) :
      levelRecursiveArithmeticRootKey (levelPartialRecursiveEntryCoefficient listing partition seeds ret components.snd.fst root)
        (components.snd.snd.1.val root) =
      levelConeChildRootKey listing partition (levelPartialRecursiveComponentsData listing partition seeds ret components) ret root := by
    rw [level_partial_recursive_entry_coefficient listing partition seeds ret components.fst.val components.snd.fst
      components.snd.snd.1.val components.snd.snd.2.val root]
    rfl
  have each (root : LevelPartialRoot partition) :
      levelConeInteriorChildKeyHistogram listing partition (levelPartialRecursiveComponentsData listing partition seeds ret components)
        ret children root tag + bitValue (decide (children root.val ∧
          levelConeChildRootKey listing partition (levelPartialRecursiveComponentsData listing partition seeds ret components) ret root = tag)) =
      levelPartialRecursiveChildCoefficient listing partition seeds children ret components.snd.fst root tag +
        bitValue (decide (decide (children root.val) = true ∧
          levelRecursiveArithmeticRootKey (levelPartialRecursiveEntryCoefficient listing partition seeds ret components.snd.fst root)
            (components.snd.snd.1.val root) = tag)) := by
    have interior : levelConeInteriorChildKeyHistogram listing partition
        (levelPartialRecursiveComponentsData listing partition seeds ret components) ret children root tag =
        levelPartialRecursiveChildCoefficient listing partition seeds children ret components.snd.fst root tag :=
      level_partial_recursive_child_coefficient listing partition seeds children ret components.fst.val components.snd.fst
        components.snd.snd.1.val components.snd.snd.2.val root tag
    rw [interior]
    apply congrArg (fun bit => levelPartialRecursiveChildCoefficient listing partition seeds children ret components.snd.fst root tag + bitValue bit)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [matched]
  simp only [each] at checked
  exact checked

theorem level_recursive_components_return_key (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (components : LevelPartialRecursiveComponents listing partition seeds ret) :
    levelActualReturnInDegree listing
      (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret components)) ret =
    levelRecursiveArithmeticReturn (levelPartialRootListing listing partition).elements
      (levelAssemblyPlainKey (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
        components.fst.val (levelPartialAssemblyReturn partition ret))
      (levelPartialRecursiveReturnCoefficient listing partition seeds ret components.snd.fst) :=
  level_marked_return_in_degree_decomposition listing partition (levelPartialRecursiveComponentsData listing partition seeds ret components) seeds ret
    (level_partial_recursive_components_spec listing partition seeds ret nonroot proper covered components)

end ReducibleFlow.Formal

