module
public import LevelPartialRecursiveComponentListings

@[expose] public section

/-! Every literal graph filter is retained by the ORIGINAL
decoration/component representation inverses, on the same original labels. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

def levelPartialRecursiveSelectedLabels (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (seeds : V → Prop) (ret : Option V)
    (nonroot : ∀ vertex, seeds vertex → vertex ≠ h)
    (proper : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r)
    (covered : ∀ vertex, seeds vertex → partition.owner vertex ≠ none)
    (selected : (V → V → Prop) → Prop) :
    LabelIso
      {decoration : {data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition) //
        LevelMarkedDecorationSpec listing partition data seeds ret} // selected (levelPartialGraftRelation partition decoration.val)}
      {components : LevelPartialRecursiveComponents listing partition seeds ret //
        selected (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret components))} := by
  refine markedSubtypeLabels (levelPartialRecursiveComponentLabels listing partition seeds ret nonroot proper covered)
    (fun decoration => selected (levelPartialGraftRelation partition decoration.val))
    (fun components => selected (levelPartialGraftRelation partition
      (levelPartialRecursiveComponentsData listing partition seeds ret components))) ?_
  intro decoration
  have recovered := congrArg Subtype.val
    (level_partial_recursive_decoration_roundtrip listing partition seeds ret nonroot proper covered decoration)
  change levelPartialRecursiveComponentsData listing partition seeds ret
    (levelPartialRecursiveComponentsExtract listing partition seeds ret decoration) = decoration.val at recovered
  change selected (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition seeds ret
    (levelPartialRecursiveComponentsExtract listing partition seeds ret decoration))) ↔
      selected (levelPartialGraftRelation partition decoration.val)
  rw [recovered]

end ReducibleFlow.Formal

