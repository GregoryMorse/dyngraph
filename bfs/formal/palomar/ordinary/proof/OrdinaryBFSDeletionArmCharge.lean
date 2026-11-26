module
public import OrdinaryBFSDeletionDispatch
public import OrdinaryBFSTreeUnits

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. Meter both repair arms at each visited
list cell, including rejected offers. The fixed charges cover the
flag/index lookups, branches, and numbering/register writes around
the existing charged tree and row-size primitives. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionArmCharge
open OrdinaryBFSDeletionDispatch OrdinaryBFSRowCounts OrdinaryBFSTreeUnits
variable {α : Type} [DecidableEq α]

def childCounted (r owner : α) (level : Nat) (monitor : α → Bool) (s : Body α) (v : α) :
    Option (Body α) × Nat :=
  if s.unreachable v || monitor v then
    if VirtualTree.parent r s.tree v = some owner then
      let keep := VirtualLevels.setLevel s.tree v level
      (some (writeVertex {selectVertex s v with tree := keep.1} v),24+keep.2)
    else (none,8)
  else (some (writeVertex s v),12)

def offerCounted (r owner : α) (level : Nat) (s : Body α) (v : α) : Option (Body α) × Nat :=
  if s.excluded v then (none,4) else
    let parent := VirtualTree.parent r s.tree v
    if parent = some owner then
      let keep := VirtualLevels.setLevel s.tree v level
      (some (writeVertex {selectVertex s v with tree := keep.1} v),24+keep.2)
    else
      let attached := VirtualReparent.reparent r s.tree owner v
      (some (writeVertex {selectVertex s v with
          tree := attached.1, sizes := moveCounts s.sizes parent (some owner)} v),
        24+attached.2+sizeChangeUnits parent (some owner))

theorem child_refines_cost (r owner : α) (level : Nat) (monitor : α → Bool) (s : Body α) (v : α) :
    (childCounted r owner level monitor s v).1 = child r owner level monitor s v ∧
      (childCounted r owner level monitor s v).2 ≤ 26 := by
  by_cases watched : (s.unreachable v || monitor v) = true
  · by_cases same : VirtualTree.parent r s.tree v = some owner
    · simp [childCounted,child,watched,same,VirtualLevels.setLevel]
    · simp [childCounted,child,watched,same]
  · simp [childCounted,child,watched]

theorem offer_refines_cost (r owner : α) (level : Nat) (s : Body α) (v : α) :
    (offerCounted r owner level s v).1 = offer r owner level s v ∧
      (offerCounted r owner level s v).2 ≤ 69 := by
  by_cases rejected : s.excluded v = true
  · simp [offerCounted,offer,rejected]
  · by_cases same : VirtualTree.parent r s.tree v = some owner
    · simp [offerCounted,offer,rejected,same,VirtualLevels.setLevel]
    · simp only [offerCounted,offer,ite_eq_right rejected,ite_eq_right same]
      refine ⟨by trivial,?_⟩
      have attached := reparent_units r owner v s.tree
      have sizes := size_charge (VirtualTree.parent r s.tree v) (some owner)
      change 24+(VirtualReparent.reparent r s.tree owner v).2 +
        sizeChangeUnits (VirtualTree.parent r s.tree v) (some owner) ≤ 69
      omega

omit [DecidableEq α] in
def runArmCounted (step : Body α → α → Option (Body α) × Nat) :
    Body α → List α → Result α × Nat
  | s, [] => (⟨s,[]⟩,1)
  | s, v::tail =>
    let taken := step s v
    match taken.1 with
    | none =>
      let rest := runArmCounted step s tail
      (rest.1,taken.2+rest.2+4)
    | some next =>
      let rest := runArmCounted step next tail
      (⟨rest.1.body,v::rest.1.written⟩,taken.2+rest.2+4)

omit [DecidableEq α] in
theorem run_arm_refines_cost (counted : Body α → α → Option (Body α) × Nat)
    (step : Body α → α → Option (Body α)) (limit : Nat)
    (sound : ∀ s v, (counted s v).1 = step s v ∧ (counted s v).2 ≤ limit)
    (s : Body α) (row : List α) :
    let result := runArmCounted counted s row
    result.1 = runArm step s row ∧ result.2 ≤ (limit+4)*row.length+1 := by
  induction row generalizing s with
  | nil => simp [runArmCounted,runArm]
  | cons v row ih =>
    have cast := (sound s v).1
    have one := (sound s v).2
    cases result : step s v with
    | none =>
      have projected : (counted s v).1 = none := cast.trans result
      have sub := ih s
      refine ⟨by simp [runArmCounted,runArm,projected,result,sub.1],?_⟩
      simp only [runArmCounted,projected,List.length_cons,Nat.mul_succ]
      have tail := sub.2
      change (counted s v).2 + (runArmCounted counted s row).2 + 4 ≤ (limit+4)*row.length+(limit+4)+1
      omega
    | some next =>
      have projected : (counted s v).1 = some next := cast.trans result
      have sub := ih next
      refine ⟨by simp [runArmCounted,runArm,projected,result,sub.1],?_⟩
      simp only [runArmCounted,projected,List.length_cons,Nat.mul_succ]
      have tail := sub.2
      change (counted s v).2 + (runArmCounted counted next row).2 + 4 ≤ (limit+4)*row.length+(limit+4)+1
      omega

open OrdinaryBFSDeletionLinkedScan

theorem linked_length (heap : OwnedChildLists.Heap α) (owner : α) (fuel : Nat)
    (prev : OwnedChildLists.Address α) (row : List α)
    (ran : readLinks heap owner fuel prev = some row) : row.length = fuel := by
  induction fuel generalizing prev row with
  | zero =>
    by_cases tail : heap.next prev = OwnedChildLists.sentinel owner
    · have shape : [] = row := by simpa [readLinks,tail] using ran
      rw [←shape]
      rfl
    · simp [readLinks,tail] at ran
  | succ fuel ih =>
    cases next : heap.next prev with
    | inl _ => simp [readLinks,next] at ran
    | inr pair =>
      obtain ⟨p,v⟩ := pair
      cases tail : readLinks heap owner fuel (.inr (p,v)) with
      | none => simp [readLinks,next,tail] at ran
      | some rest =>
        have shape : v::rest = row := by simpa [readLinks,next,tail] using ran
        simp [←shape,ih _ rest tail]

end DynamicLexBFS.OrdinaryBFSDeletionArmCharge
