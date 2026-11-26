module
public import OrdinaryBFSDeletionRepairState

@[expose] public section

set_option autoImplicit false

/-! BFS:28. A repair owner writes the promised label on its emitted
vertices, and leaves every other stored label alone. The read-only
condition on its own label is transported through the child and offer
arms. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionDispatchLevels
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionBlocks
open OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionLinkedScan OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

theorem child_label (r owner : α) (level : Nat) (scan : Scan α) (s out : Body α) (v : α)
    (returned : child r owner level scan.monitor s v = some out) :
    (∀ q, q ≠ v → out.tree.level q = s.tree.level q) ∧
    ((s.unreachable v || scan.monitor v) = true ∨ s.tree.level v = some level →
        out.tree.level v = some level) := by
  unfold child at returned
  split at returned
  · split at returned
    · simp only [Option.some.injEq] at returned
      subst out
      exact ⟨fun q different => VirtualLevels.set_frame s.tree v q level different,
        fun _ => VirtualLevels.set_value s.tree v level⟩
    · simp at returned
  · rename_i inactive
    simp only [Option.some.injEq] at returned
    subst out
    exact ⟨fun _ _ => rfl,fun either => either.resolve_left inactive⟩

theorem offered_label (r owner : α) (depth : Nat) (s out : Body α) (v : α)
    (ready : TreeReady r s) (nonroot : v ≠ r) (distinct : owner ≠ v)
    (active : s.tree.present owner = true) (ownerLabel : s.tree.level owner = some depth)
    (returned : offer r owner (depth+1) s v = some out) :
    (∀ q, q ≠ v → out.tree.level q = s.tree.level q) ∧ out.tree.level v = some (depth+1) := by
  unfold offer at returned
  split at returned
  · simp at returned
  · simp only at returned
    split at returned
    · simp only [Option.some.injEq] at returned
      subst out
      exact ⟨fun q different => VirtualLevels.set_frame s.tree v q (depth+1) different,
        VirtualLevels.set_value s.tree v (depth+1)⟩
    · simp only [Option.some.injEq] at returned
      subst out
      have assigned := (VirtualReparent.reparent_correct_cost r s.tree owner v ready.model nonroot distinct active).2.1
      constructor
      · intro q different
        have h := congrArg (fun fields : AuxFields.State α => fields.level q) assigned
        change (VirtualReparent.reparent r s.tree owner v).1.level q = _
        simpa [VirtualTree.fields,AuxFields.put,different] using h
      · have h := congrArg (fun fields : AuxFields.State α => fields.level v) assigned
        change (VirtualReparent.reparent r s.tree owner v).1.level v = _
        simpa [VirtualTree.fields,AuxFields.put,ownerLabel] using h

theorem child_arm_labels (r owner : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ q, inside q ↔ scan.monitor q = true ∨ scan.unreachable q = true)
    (s : Body α) (row : List α) (pending : Pending scan s) (unique : row.Nodup)
    (parents : ∀ v ∈ row, VirtualTree.parent r s.tree v = some owner)
    (labels : ∀ v ∈ row, s.tree.level v = some level ∨ (inside v ∧ s.excluded v = false))
    (q : α) :
    (runArm (child r owner level scan.monitor) s row).body.tree.level q =
      if q ∈ row then some level else s.tree.level q := by
  induction row generalizing s with
  | nil => simp [runArm]
  | cons v row ih =>
    have atParent := parents v (by simp)
    obtain ⟨next,step⟩ := child_can_write r owner level scan s v atParent
    obtain ⟨nextPending,flags⟩ := child_flags r owner level scan inside scope s next v pending atParent step
    have frame := (child_out r owner level scan.monitor s next v step).1
    obtain ⟨kept,updated⟩ := child_label r owner level scan s next v step
    obtain ⟨fresh,tailUnique⟩ := List.nodup_cons.mp unique
    have nextParents (w : α) (inRow : w ∈ row) : VirtualTree.parent r next.tree w = some owner := by
      rw [frame]
      exact parents w (List.mem_cons_of_mem v inRow)
    have nextLabels (w : α) (inRow : w ∈ row) :
        next.tree.level w = some level ∨ (inside w ∧ next.excluded w = false) := by
      have separate : w ≠ v := fun eq => fresh (eq ▸ inRow)
      rw [kept w separate]
      rcases labels w (List.mem_cons_of_mem v inRow) with correct | ⟨mem,openSlot⟩
      · exact .inl correct
      · refine .inr ⟨mem,?_⟩
        cases flag : next.excluded w with
        | false => rfl
        | true =>
          rcases (flags w).1 flag with was | found
          · rw [openSlot] at was
            cases was
          · exact (separate found.1).elim
    simp only [runArm,step]
    rw [ih next nextPending tailUnique nextParents nextLabels]
    by_cases tail : q ∈ row
    · simp [tail]
    · by_cases here : q = v
      · subst q
        have written : next.tree.level v = some level := by
          rcases labels v (by simp) with old | ⟨affected,openSlot⟩
          · exact updated (.inr old)
          · exact updated (.inl (active_of_unwritten scan s inside scope pending v affected openSlot))
        simp [tail,written]
      · simp [tail,here,kept q here]

theorem offer_arm_labels (r owner : α) (depth : Nat) (s : Body α) (row : List α)
    (ready : TreeReady r s) (ownerPresent : s.tree.present owner = true)
    (ownerLabel : s.tree.level owner = some depth)
    (admitted : ∀ v ∈ row, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true) (q : α) :
    let out := runArm (offer r owner (depth+1)) s row
    out.body.tree.level q = if q ∈ out.written then some (depth+1) else s.tree.level q := by
  induction row generalizing s with
  | nil => simp [runArm]
  | cons v row ih =>
    cases taken : offer r owner (depth+1) s v with
    | none =>
      simpa [runArm,taken] using ih s ready ownerPresent ownerLabel
        (fun w h => admitted w (List.mem_cons_of_mem v h))
    | some first =>
      obtain ⟨nonroot,different,present⟩ := admitted v (by simp)
      obtain ⟨next,domain⟩ :=
        offer_ready r owner (depth+1) s first v ready nonroot different present ownerPresent taken
      obtain ⟨frame,assigned⟩ :=
        offered_label r owner depth s first v ready nonroot different ownerPresent ownerLabel taken
      have allowed (w : α) (mem : w ∈ row) :
          w ≠ r ∧ owner ≠ w ∧ first.tree.present w = true := by
        rw [domain]
        exact admitted w (List.mem_cons_of_mem v mem)
      have inside := ih first next ((congrFun domain owner).trans ownerPresent)
        ((frame owner different).trans ownerLabel) allowed
      simp only [runArm,taken]
      rw [inside]
      by_cases late : q ∈ (runArm (offer r owner (depth+1)) first row).written
      · simp [late]
      · by_cases head : q = v
        · subst q
          simp [late,assigned]
        · simp [late,head,frame q head]

theorem dispatch_levels (r owner : α) (depth : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ q, inside q ↔ scan.monitor q = true ∨ scan.unreachable q = true)
    (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (ownerPresent : s.tree.present owner = true) (ownerLabel : s.tree.level owner = some depth)
    (noLoop : VirtualTree.parent r s.tree owner ≠ some owner)
    (carriedLabels : ∀ v, VirtualTree.parent r s.tree v = some owner →
      s.tree.level v = some (depth+1) ∨ (inside v ∧ s.excluded v = false))
    (admitted : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (out : Result α) (returned : dispatch r owner (depth+1) scan s = some out) (q : α) :
    out.body.tree.level q = if q ∈ out.written then some (depth+1) else s.tree.level q := by
  obtain ⟨row,external,count⟩ := ready.counts owner
  have read := read_row r s.tree owner s.sizes row external count
  obtain ⟨unique,spec⟩ := row_spec r s.tree ready.model owner row external
  let kept := runArm (child r owner (depth+1) scan.monitor) s row
  let added := runArm (offer r owner (depth+1)) kept.body (scan.candidates owner)
  have carries := child_arm r owner (depth+1) scan inside scope s row pending (fun v mem => (spec v).1 mem)
  obtain ⟨keptReady,live⟩ := arm_ready r (child r owner (depth+1) scan.monitor) s row ready
    (fun before out v _ h _ step => child_ready r owner (depth+1) scan.monitor before out v h step)
  have carriesLevels := child_arm_labels r owner (depth+1) scan inside scope s row pending unique
    (fun v mem => (spec v).1 mem) (fun v mem => carriedLabels v ((spec v).1 mem))
  have ownerKept : kept.body.tree.level owner = some depth := by
    change (runArm (child r owner (depth+1) scan.monitor) s row).body.tree.level owner = _
    rw [carriesLevels owner,ite_eq_right (fun mem => noLoop ((spec owner).1 mem))]
    exact ownerLabel
  have candidateLevels := offer_arm_labels r owner depth kept.body (scan.candidates owner) keptReady
    ((congrFun live owner).trans ownerPresent) ownerKept (fun v mem => by rw [live]; exact admitted v mem) q
  have result : ⟨added.body,kept.written ++ added.written⟩ = out := by
    simpa [dispatch,read,kept,added] using returned
  subst out
  change added.body.tree.level q =
    if q ∈ kept.written ++ added.written then some (depth+1) else s.tree.level q
  rw [candidateLevels,carriesLevels q,carries.written]
  change (if q ∈ added.written then some (depth+1) else
    if q ∈ row then some (depth+1) else s.tree.level q) =
    if q ∈ row ++ added.written then some (depth+1) else s.tree.level q
  by_cases candidate : q ∈ added.written <;> by_cases child : q ∈ row <;> simp [candidate,child]

end DynamicLexBFS.OrdinaryBFSDeletionDispatchLevels
