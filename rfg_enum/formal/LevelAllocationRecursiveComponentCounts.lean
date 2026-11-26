module
public import LevelPartialRecursiveSelectedSums

@[expose] public section

/-! Every ORIGINAL refined allocation fiber is exactly the independent
assembly/recursive-content/escape family. Global premises are derived from
the original colors and complete allocation, not supplied certificates. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (allocation : LevelColoredSlotArray h marks children ret c)
  (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)

local notation "indexed" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) allocation
local notation "query" => levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn
local notation "selected" => levelMarkedRefinedGraphSelection listing h marks children ret entryKey childHistogram returnIn

noncomputable def levelAllocationRecursiveFiberLabels :
    LabelIso (LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors allocation)
      {components : LevelPartialRecursiveComponents listing (indexed).val.partition (fun vertex => marks vertex ∨ children vertex) ret //
        query (levelPartialGraftRelation (indexed).val.partition
          (levelPartialRecursiveComponentsData listing (indexed).val.partition (fun vertex => marks vertex ∨ children vertex) ret components))} :=
  levelPartialRecursiveSelectedLabels listing (indexed).val.partition (fun vertex => marks vertex ∨ children vertex) ret
    (fun vertex seed => seed.elim (colors.markNonroot vertex) (colors.childNonroot vertex))
    (fun r returned => ⟨(colors.properReturn r returned).1.symm,
      fun seed => seed.elim (colors.properReturn r returned).2.1 (colors.properReturn r returned).2.2⟩)
    (indexed).property.2 query

theorem level_allocation_recursive_component_count :
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation⟩ =
      finiteCardinality ⟨levelPartialRecursiveSelectedListing listing (indexed).val.partition
        (fun vertex => marks vertex ∨ children vertex) ret query⟩ :=
  cardinality_bijection _ _
    (levelAllocationRecursiveFiberLabels listing colors allocation entryKey childHistogram returnIn).forward
    (levelAllocationRecursiveFiberLabels listing colors allocation entryKey childHistogram returnIn).backward
    (levelAllocationRecursiveFiberLabels listing colors allocation entryKey childHistogram returnIn).left_inverse
    (levelAllocationRecursiveFiberLabels listing colors allocation entryKey childHistogram returnIn).right_inverse

theorem level_allocation_recursive_assembly_content_sum :
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation⟩ =
      ((levelPartialRecursiveAssemblyListing listing (indexed).val.partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map
        (fun assembly =>
          ((levelPartialRecursiveContentsListing listing (indexed).val.partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map
            (fun contents => finiteCardinality ⟨levelPartialRecursiveSelectedBitsListing listing (indexed).val.partition
              (fun vertex => marks vertex ∨ children vertex) ret query assembly contents⟩)).sum)).sum :=
  (level_allocation_recursive_component_count listing colors allocation entryKey childHistogram returnIn).trans
    (level_partial_recursive_selected_sum listing (indexed).val.partition (fun vertex => marks vertex ∨ children vertex) ret query)

end ReducibleFlow.Formal

