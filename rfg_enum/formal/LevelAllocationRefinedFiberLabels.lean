module
public import LevelAllocationGraftKeyTransport

@[expose] public section

/-! The original independent fibers filtered by ACTUAL entry, complete
child-histogram and full physical-return keys have BOTH inverse label maps.
No invariance of an arbitrary graph-selection predicate is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def levelActualRefinedKeySelection (listing : FiniteListing V) (h : V) (children : V → Prop) (ret : Option V)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) (E : V → V → Prop) : Prop :=
  (bipartiteOutDegree listing E h, levelActualReturnShot E ret h) = entryKey ∧
    (∀ tag, levelActualChildKeyHistogram listing E ret children tag = childHistogram tag) ∧
    levelActualReturnInDegree listing E ret = returnIn

def levelMarkedRefinedGraphSelection (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
    (graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret) : Prop :=
  levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn graph.val

variable {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val

theorem level_allocation_graft_refined_selection
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition))
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn
      (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data)) ↔
    levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn
      (levelPartialGraftRelation (source).val.partition data) := by
  simp only [levelActualRefinedKeySelection,
    level_allocation_graft_entry_key_transport listing colors signatures first second data,
    level_allocation_graft_child_histogram_transport listing colors signatures first second data,
    level_allocation_graft_return_indegree_transport listing colors signatures first second data]

variable (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)
local notation "selected" => levelMarkedRefinedGraphSelection listing h marks children ret entryKey childHistogram returnIn
local notation "validLabels" => levelAllocationValidGraftLabels listing colors signatures first second

noncomputable def levelAllocationRefinedFiberLabels :
    LabelIso (LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors first.val)
      (LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors second.val) where
  forward := fun decoration => ⟨(validLabels).forward decoration.val,
    (level_allocation_graft_refined_selection listing colors signatures first second decoration.val.val
      entryKey childHistogram returnIn).mpr decoration.property⟩
  backward := fun decoration => ⟨(validLabels).backward decoration.val,
    (level_allocation_graft_refined_selection listing colors signatures second first decoration.val.val
      entryKey childHistogram returnIn).mpr decoration.property⟩
  left_inverse := fun decoration => Subtype.ext ((validLabels).left_inverse decoration.val)
  right_inverse := fun decoration => Subtype.ext ((validLabels).right_inverse decoration.val)

theorem level_allocation_refined_fiber_count :
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors first.val⟩ =
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors second.val⟩ :=
  cardinality_bijection _ _
    (levelAllocationRefinedFiberLabels listing colors signatures first second entryKey childHistogram returnIn).forward
    (levelAllocationRefinedFiberLabels listing colors signatures first second entryKey childHistogram returnIn).backward
    (levelAllocationRefinedFiberLabels listing colors signatures first second entryKey childHistogram returnIn).left_inverse
    (levelAllocationRefinedFiberLabels listing colors signatures first second entryKey childHistogram returnIn).right_inverse

end ReducibleFlow.Formal

