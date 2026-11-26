module
public import OrdinaryBFSDeletionEntry
public import OrdinaryBFSDeletionFlagPartition

@[expose] public section

set_option autoImplicit false

/-! BFS:28. One repair owner reads its actual linked row, processes those
children, and then examines its candidate row. Each emission writes the
two numbering entries. The first arm retains the child link, while the
second arm may attach the candidate to this owner. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionDispatch
open OrdinaryBFSNumberingSweep OrdinaryBFSRowCounts OrdinaryBFSDeletionLinkedScan
open OrdinaryBFSDeletionScan
variable {α : Type} [DecidableEq α]

structure Body (α : Type) where
  tree : VirtualTree.State α
  sizes : α → Nat
  numbering : Numbering α
  excluded : α → Bool
  unreachable : α → Bool

def clear (set : α → Bool) (v : α) : α → Bool :=
  fun q => if q = v then false else set q

def selectVertex (s : Body α) (v : α) : Body α :=
  {s with excluded := mark s.excluded v, unreachable := clear s.unreachable v}

def writeVertex (s : Body α) (v : α) : Body α :=
  {s with numbering := place s.numbering v}

def child (r owner : α) (level : Nat) (monitor : α → Bool) (s : Body α) (v : α) :
    Option (Body α) :=
  if s.unreachable v || monitor v then
    if VirtualTree.parent r s.tree v = some owner then
      let keep := VirtualLevels.setLevel s.tree v level
      some (writeVertex {selectVertex s v with tree := keep.1} v)
    else none
  else some (writeVertex s v)

def offer (r owner : α) (level : Nat) (s : Body α) (v : α) : Option (Body α) :=
  if s.excluded v then none else
    let parent := VirtualTree.parent r s.tree v
    if parent = some owner then
      let keep := VirtualLevels.setLevel s.tree v level
      some (writeVertex {selectVertex s v with tree := keep.1} v)
    else
      let attached := VirtualReparent.reparent r s.tree owner v
      some (writeVertex {selectVertex s v with
        tree := attached.1, sizes := moveCounts s.sizes parent (some owner)} v)

structure Result (α : Type) where
  body : Body α
  written : List α

def runArm (step : Body α → α → Option (Body α)) : Body α → List α → Result α
  | s, [] => ⟨s,[]⟩
  | s, v::row =>
    match step s v with
    | none => runArm step s row
    | some next =>
      let rest := runArm step next row
      ⟨rest.body,v::rest.written⟩

def dispatch (r owner : α) (level : Nat) (scan : Scan α) (s : Body α) : Option (Result α) := do
  let row ← readRow r s.tree s.sizes owner
  let kept := runArm (child r owner level scan.monitor) s row
  let added := runArm (offer r owner level) kept.body (scan.candidates owner)
  return ⟨added.body,kept.written ++ added.written⟩

/-- Which initially flagged vertices have yet to be emitted. -/
def Pending (scan : Scan α) (s : Body α) : Prop :=
  ∀ v, s.unreachable v = (scan.unreachable v && !s.excluded v)

theorem select_pending (scan : Scan α) (s : Body α) (v : α) (h : Pending scan s) :
    Pending scan (selectVertex s v) := by
  intro q
  by_cases same : q = v
  · simp [selectVertex,clear,mark,same]
  · simp [selectVertex,clear,mark,same,h q]

theorem child_out (r owner : α) (level : Nat) (monitor : α → Bool) (s out : Body α) (v : α)
    (taken : child r owner level monitor s v = some out) :
    VirtualTree.parent r out.tree = VirtualTree.parent r s.tree ∧
    out.numbering = place s.numbering v ∧
    ((out.excluded,out.unreachable) = (s.excluded,s.unreachable) ∨
      (out.excluded,out.unreachable) = (mark s.excluded v,clear s.unreachable v)) := by
  unfold child at taken
  split at taken
  · split at taken
    · simp only [Option.some.injEq] at taken
      subst out
      exact ⟨rfl,rfl,.inr rfl⟩
    · simp at taken
  · simp only [Option.some.injEq] at taken
    subst out
    exact ⟨rfl,rfl,.inl rfl⟩

theorem offer_out (r owner : α) (level : Nat) (s out : Body α) (v : α) :
    offer r owner level s v = some out →
    s.excluded v = false ∧ out.numbering = place s.numbering v ∧
      (out.excluded,out.unreachable) = (mark s.excluded v,clear s.unreachable v) := by
  intro taken
  unfold offer at taken
  by_cases done : s.excluded v = true
  · simp [done] at taken
  · have openSlot : s.excluded v = false := by cases flag : s.excluded v <;> simp_all
    simp only [ite_eq_right done] at taken
    split at taken <;> simp only [Option.some.injEq] at taken <;> subst out
      <;> exact ⟨openSlot,rfl,rfl⟩

theorem offer_skipped (r owner : α) (level : Nat) (s : Body α) (v : α) :
    offer r owner level s v = none ↔ s.excluded v = true := by
  by_cases excluded : s.excluded v = true
  · simp [offer,excluded]
  · simp only [offer,ite_eq_right excluded]
    split <;> simp [excluded]

theorem emit_append (s : Numbering α) (a b : List α) :
    emit s (a ++ b) = emit (emit s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons v vs ih => exact ih (place s v)

theorem arm_numbers (step : Body α → α → Option (Body α))
    (number : ∀ s v o, step s v = some o → o.numbering = place s.numbering v)
    (s : Body α) (xs : List α) :
    let out := runArm step s xs
    out.body.numbering = emit s.numbering out.written := by
  induction xs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    cases stepCase : step s v with
    | none => simpa [runArm,stepCase] using ih s
    | some next =>
      simpa only [runArm,stepCase,emit,number s v next stepCase] using ih next

end DynamicLexBFS.OrdinaryBFSDeletionDispatch
