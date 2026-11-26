module
public import OrdinaryBFSDeletionRepairState

@[expose] public section

set_option autoImplicit false

/-! BFS:28. A completed owner's emissions all have that owner as
parent. All other parents retain their value. Later owners can use this
frame together with exclusion to avoid a second emission. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionParentFrame
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionBlocks
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionRepairState OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

theorem offered_parent (r owner : α) (level : Nat) (s out : Body α) (v : α)
    (ready : TreeReady r s) (nonroot : v ≠ r) (distinct : owner ≠ v)
    (present : s.tree.present owner = true)
    (taken : offer r owner level s v = some out) (q : α) :
    VirtualTree.parent r out.tree q =
      if q = v then some owner else VirtualTree.parent r s.tree q := by
  unfold offer at taken
  split at taken
  · simp at taken
  · simp only at taken
    split at taken
    · rename_i chosen
      simp only [Option.some.injEq] at taken
      subst out
      change VirtualTree.parent r s.tree q = if q = v then some owner else VirtualTree.parent r s.tree q
      by_cases target : q = v
      · subst q
        simpa only [ite_true] using chosen
      · simp only [ite_eq_right target]
    · simp only [Option.some.injEq] at taken
      subst out
      have h := VirtualReparent.reparent_correct_cost r s.tree owner v ready.model nonroot distinct present
      have fields := congrArg (fun f : AuxFields.State α => f.parent q) h.2.1
      change VirtualTree.parent r (VirtualReparent.reparent r s.tree owner v).1 q = _
      simpa [VirtualTree.fields,AuxFields.put] using fields

theorem offer_arm_parents (r owner : α) (level : Nat) (s : Body α) (row : List α)
    (ready : TreeReady r s) (ownerPresent : s.tree.present owner = true)
    (admitted : ∀ v ∈ row, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (q : α) :
    let result := runArm (offer r owner level) s row
    VirtualTree.parent r result.body.tree q =
      if q ∈ result.written then some owner else VirtualTree.parent r s.tree q := by
  induction row generalizing s with
  | nil => simp [runArm]
  | cons v tail ih =>
    cases work : offer r owner level s v with
    | none =>
      simpa [runArm,work] using ih s ready ownerPresent
        (fun w mem => admitted w (List.mem_cons_of_mem v mem))
    | some first =>
      obtain ⟨notRoot,separate,present⟩ := admitted v (by simp)
      obtain ⟨pruned,domain⟩ := offer_ready r owner level s first v ready notRoot separate present ownerPresent work
      have frame := offered_parent r owner level s first v ready notRoot separate ownerPresent work q
      have inherited (w : α) (mem : w ∈ tail) : w ≠ r ∧ owner ≠ w ∧ first.tree.present w = true := by
        rw [domain]
        exact admitted w (List.mem_cons_of_mem v mem)
      have rest := ih first pruned ((congrFun domain owner).trans ownerPresent) inherited
      simp only [runArm,work]
      change VirtualTree.parent r (runArm (offer r owner level) first tail).body.tree q =
        if q ∈ v :: (runArm (offer r owner level) first tail).written then some owner else VirtualTree.parent r s.tree q
      rw [rest,frame]
      simp only [List.mem_cons]
      by_cases earlier : q = v <;> by_cases later : q ∈ (runArm (offer r owner level) first tail).written
        <;> simp [earlier,later]

theorem dispatch_parent_frame (r owner : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ q, inside q ↔ scan.monitor q = true ∨ scan.unreachable q = true)
    (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (ownerPresent : s.tree.present owner = true)
    (admitted : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (out : Result α) (returned : dispatch r owner level scan s = some out) (q : α) :
    VirtualTree.parent r out.body.tree q =
      if q ∈ out.written then some owner else VirtualTree.parent r s.tree q := by
  obtain ⟨row,physical,count⟩ := ready.counts owner
  have read := read_row r s.tree owner s.sizes row physical count
  have member := (row_spec r s.tree ready.model owner row physical).2
  let kept := runArm (child r owner level scan.monitor) s row
  let added := runArm (offer r owner level) kept.body (scan.candidates owner)
  have carried := child_arm r owner level scan inside scope s row pending (fun v h => (member v).1 h)
  obtain ⟨keptReady,domain⟩ := arm_ready r (child r owner level scan.monitor) s row ready
    (fun before out v _ valid _ exec => child_ready r owner level scan.monitor before out v valid exec)
  have assigned := offer_arm_parents r owner level kept.body (scan.candidates owner) keptReady
    ((congrFun domain owner).trans ownerPresent) (fun v mem => by rw [domain]; exact admitted v mem) q
  have result : ⟨added.body,kept.written ++ added.written⟩ = out := by
    simpa [dispatch,read,kept,added] using returned
  subst out
  change VirtualTree.parent r added.body.tree q =
    if q ∈ kept.written ++ added.written then some owner else VirtualTree.parent r s.tree q
  rw [assigned,carried.parents,carried.written]
  change (if q ∈ added.written then some owner else VirtualTree.parent r s.tree q) =
    if q ∈ row ++ added.written then some owner else VirtualTree.parent r s.tree q
  simp only [List.mem_append]
  by_cases onOffer : q ∈ added.written
  · simp [onOffer]
  · by_cases onRow : q ∈ row
    · simp [onOffer,onRow,(member q).1 onRow]
    · simp [onOffer,onRow]

end DynamicLexBFS.OrdinaryBFSDeletionParentFrame
