module
public import LevelPartialRecursiveComponentMaps

@[expose] public section

/-! BOTH full original decoration/component inverses. Every assembly,
recursive graph and escape bit is retained, including literal return rules. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}
variable (listing : FiniteListing V) (partition : LevelPartialPartition V h) (seeds : V → Prop) (ret : Option V)
  (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
  (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
  (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)

theorem level_partial_recursive_decoration_roundtrip
    (decoration : {data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) //
      LevelMarkedDecorationSpec listing partition data seeds ret}) :
    levelPartialRecursiveComponentsDecoration listing partition seeds ret nonroot proper covered
      (levelPartialRecursiveComponentsExtract listing partition seeds ret decoration) = decoration := by
  apply Subtype.ext
  apply level_graft_data_ext
  · rfl
  · funext root
    exact (decoration.property.roots root).symm
  · rfl
  · rfl
  · rfl

theorem level_partial_recursive_components_roundtrip (components : LevelPartialRecursiveComponents listing partition seeds ret) :
    levelPartialRecursiveComponentsExtract listing partition seeds ret
      (levelPartialRecursiveComponentsDecoration listing partition seeds ret nonroot proper covered components) = components := by
  rfl

def levelPartialRecursiveComponentLabels :
    LabelIso
      {data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) //
        LevelMarkedDecorationSpec listing partition data seeds ret}
      (LevelPartialRecursiveComponents listing partition seeds ret) where
  forward := levelPartialRecursiveComponentsExtract listing partition seeds ret
  backward := levelPartialRecursiveComponentsDecoration listing partition seeds ret nonroot proper covered
  left_inverse := level_partial_recursive_decoration_roundtrip listing partition seeds ret nonroot proper covered
  right_inverse := level_partial_recursive_components_roundtrip listing partition seeds ret nonroot proper covered

end ReducibleFlow.Formal

