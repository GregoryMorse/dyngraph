module
public import LevelFiniteRefinedKeyExecutableListings

@[expose] public section

/-! Executable original recursive inputs s-1, m-[e=m], x-[e=c], r,
with exact bridges to root-removed original allocation fiber counts. -/
namespace ReducibleFlow.Formal

def levelSlotRootMarkFlag : LevelSlotRootColor → Bool
  | .mark => true
  | .child => false
  | .filler => false

def levelSlotRootChildFlag : LevelSlotRootColor → Bool
  | .mark => false
  | .child => true
  | .filler => false

def levelSlotRecursiveMarkBudget (signature : LevelSlotSignature) : Nat :=
  signature.markCount - bitValue (levelSlotRootMarkFlag signature.rootColor)

def levelSlotRecursiveChildBudget (signature : LevelSlotSignature) : Nat :=
  signature.childCount - bitValue (levelSlotRootChildFlag signature.rootColor)

abbrev LevelSlotRecursiveKey (signature : LevelSlotSignature) :=
  LevelFiniteRefinedKey (signature.size - 1) (levelSlotRecursiveChildBudget signature)

def levelSlotRecursiveKeyListing (signature : LevelSlotSignature) : FiniteListing (LevelSlotRecursiveKey signature) :=
  levelFiniteRefinedKeyExecutableListing (signature.size - 1) (levelSlotRecursiveChildBudget signature)

def levelSlotRecursiveKeyWordListing {c : Nat} (signatures : Fin c → LevelSlotSignature) :
    FiniteListing (∀ i, LevelSlotRecursiveKey (signatures i)) :=
  levelFiniteRefinedKeyExecutableWordListing (finListing c) (fun i => (signatures i).size - 1)
    (fun i => levelSlotRecursiveChildBudget (signatures i))

theorem level_slot_root_mark_flag (color : LevelSlotRootColor) : levelSlotRootMarkFlag color = true ↔ color = .mark := by
  cases color <;> simp [levelSlotRootMarkFlag]

theorem level_slot_root_child_flag (color : LevelSlotRootColor) : levelSlotRootChildFlag color = true ↔ color = .child := by
  cases color <;> simp [levelSlotRootChildFlag]

open Classical

theorem level_slot_recursive_mark_budget (signature : LevelSlotSignature) :
    levelSlotRecursiveMarkBudget signature = signature.markCount - bitValue (decide (signature.rootColor = .mark)) := by
  cases same : signature.rootColor <;> simp [levelSlotRecursiveMarkBudget, levelSlotRootMarkFlag, same]

theorem level_slot_recursive_child_budget (signature : LevelSlotSignature) :
    levelSlotRecursiveChildBudget signature = signature.childCount - bitValue (decide (signature.rootColor = .child)) := by
  cases same : signature.rootColor <;> simp [levelSlotRecursiveChildBudget, levelSlotRootChildFlag, same]

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

theorem level_recursive_signature_actual_mark_budget (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (i : Fin c) :
    selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (levelRecursiveAllocationRoot colors allocation.val i)).elements (fun vertex => marks vertex.val ∧
        vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i)) = levelSlotRecursiveMarkBudget (signatures i) := by
  rw [level_recursive_signature_removed_mark_size listing colors signatures allocation i]
  exact (level_slot_recursive_mark_budget (signatures i)).symm

theorem level_recursive_signature_actual_child_budget (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature) (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (i : Fin c) :
    selectionSize (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (levelRecursiveAllocationRoot colors allocation.val i)).elements (fun vertex => children vertex.val ∧
        vertex ≠ levelPartialFiberRoot (levelRecursiveAllocationIndexed colors allocation.val).val.partition
          (levelRecursiveAllocationRoot colors allocation.val i)) = levelSlotRecursiveChildBudget (signatures i) := by
  rw [level_recursive_signature_removed_child_size listing colors signatures allocation i]
  exact (level_slot_recursive_child_budget (signatures i)).symm

end ReducibleFlow.Formal

