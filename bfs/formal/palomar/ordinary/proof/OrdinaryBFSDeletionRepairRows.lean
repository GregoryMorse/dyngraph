module
public import OrdinaryBFSDeletionParentFrame
public import OrdinaryBFSDeletionWindowCoverage
public import OrdinaryBFSInsertionOwnerRows

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The repair dispatch's written block is the real linked child
row of that owner. Other rows keep their old order after any removed
occurrences. Neither the child pass nor its numbering writes edit links. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionRepairRows
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionBlocks
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionParentFrame
open OrdinaryBFSDeletionWindowCoverage
open OrdinaryBFSParentLoop OrdinaryBFSRowCounts OrdinaryBFSCountedRowFrame OrdinaryBFSPostTailRows
open OrdinaryBFSInsertionOwnerRows
open VirtualOrderedEdges VirtualOrderedReparent OwnedChildOrder
variable {α : Type} [DecidableEq α]

theorem child_heap_frame (r owner : α) (level : Nat) (mon : α → Bool) (s out : Body α) (v : α)
    (returned : child r owner level mon s v = some out) :
    out.tree.children = s.tree.children ∧ out.tree.roots = s.tree.roots := by
  unfold child at returned
  split at returned
  · split at returned
    · simp only [Option.some.injEq] at returned
      subst out
      exact ⟨rfl,rfl⟩
    · simp at returned
  · simp only [Option.some.injEq] at returned
    subst out
    exact ⟨rfl,rfl⟩

theorem child_arm_frame (r owner : α) (level : Nat) (mon : α → Bool) (s : Body α) (row : List α) :
    let out := runArm (child r owner level mon) s row
    out.body.tree.children = s.tree.children ∧ out.body.tree.roots = s.tree.roots := by
  induction row generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons v row ih =>
    cases head : child r owner level mon s v with
    | none => simpa [runArm,head] using ih s
    | some first =>
      obtain ⟨direct,roots⟩ := child_heap_frame r owner level mon s first v head
      obtain ⟨laterDirect,laterRoots⟩ := ih first
      simp only [runArm,head]
      exact ⟨laterDirect.trans direct,laterRoots.trans roots⟩

theorem offered_rows (r owner : α) (level : Nat) (s out : Body α) (v : α)
    (ready : TreeReady r s) (nonroot : v ≠ r) (parent : VirtualTree.parent r s.tree v ≠ some owner)
    (rows : Rows α) (rep : Represented s.tree rows)
    (returned : offer r owner level s v = some out) :
    ∃ next, Represented out.tree next ∧ next.real r owner = rows.real r owner ++ [v] ∧
      ∀ q, q ≠ owner → (next.real r q).Sublist (rows.real r q) := by
  have fresh := (offer_out r owner level s out v returned).1
  simp only [offer,fresh,Bool.false_eq_true,ite_false,ite_eq_right parent,Option.some.injEq] at returned
  subst out
  obtain ⟨after,afterRep,shape⟩ := reparent_rows r s.tree rows owner v ready.model rep nonroot
  refine ⟨after,afterRep,?_,?_⟩
  · have preserved : removePrevious (rows.real r) (VirtualTree.parent r s.tree v) v owner = rows.real r owner := by
      cases old : VirtualTree.parent r s.tree v with
      | none => rfl
      | some p =>
        have ne : owner ≠ p := fun same => parent (same.symm ▸ old)
        simp [removePrevious,eraseAt,OwnedChildLists.writeRow,ne]
    rw [shape]
    simp [appendAt,OwnedChildLists.writeRow,preserved]
  · intro q other
    rw [shape]
    cases old : VirtualTree.parent r s.tree v with
    | none => simp [appendAt,OwnedChildLists.writeRow,removePrevious,other]
    | some p =>
      by_cases same : q = p
      · subst p
        simp only [removePrevious,appendAt,eraseAt,OwnedChildLists.writeRow,ite_eq_right other,ite_true]
        exact List.erase_sublist
      · simp [appendAt,eraseAt,OwnedChildLists.writeRow,removePrevious,other,same]

theorem offer_arm_rows (r owner : α) (level : Nat) (s : Body α) (candidates : List α)
    (ready : TreeReady r s) (ownerPresent : s.tree.present owner = true)
    (admitted : ∀ v ∈ candidates, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (freshRows : ∀ v ∈ candidates, s.excluded v = false → VirtualTree.parent r s.tree v ≠ some owner)
    (before : Rows α) (rep : Represented s.tree before) :
    let out := runArm (offer r owner level) s candidates
    ∃ after, Represented out.body.tree after ∧ after.real r owner = before.real r owner ++ out.written ∧
      ∀ p, p ≠ owner → (after.real r p).Sublist (before.real r p) := by
  induction candidates generalizing s before with
  | nil => exact ⟨before,rep,by simp [runArm],fun _ _ => List.Sublist.refl _⟩
  | cons v candidates ih =>
    cases run : offer r owner level s v with
    | none =>
      simpa [runArm,run] using ih s ready ownerPresent
        (fun w mem => admitted w (List.mem_cons_of_mem v mem))
        (fun w mem => freshRows w (List.mem_cons_of_mem v mem)) before rep
    | some first =>
      obtain ⟨nonroot,different,present⟩ := admitted v (by simp)
      obtain ⟨firstReady,domain⟩ :=
        offer_ready r owner level s first v ready nonroot different present ownerPresent run
      obtain ⟨fresh,_,flags⟩ := offer_out r owner level s first v run
      obtain ⟨mid,midRep,appends,removed⟩ := offered_rows r owner level s first v ready nonroot
        (freshRows v (by simp) fresh) before rep run
      have openAfter (w : α) (mem : w ∈ candidates) (canWrite : first.excluded w = false) :
          VirtualTree.parent r first.tree w ≠ some owner := by
        have exclusion : first.excluded = mark s.excluded v := congrArg Prod.fst flags
        rw [exclusion] at canWrite
        have ne : w ≠ v := by
          intro same
          subst w
          simp [mark] at canWrite
        have original : s.excluded w = false := by simpa [mark,ne] using canWrite
        rw [offered_parent r owner level s first v ready nonroot different ownerPresent run w,ite_eq_right ne]
        exact freshRows w (List.mem_cons_of_mem v mem) original
      have eligible (w : α) (mem : w ∈ candidates) : w ≠ r ∧ owner ≠ w ∧ first.tree.present w = true := by
        rw [domain]
        exact admitted w (List.mem_cons_of_mem v mem)
      obtain ⟨after,valid,shape,smaller⟩ :=
        ih first firstReady ((congrFun domain owner).trans ownerPresent) eligible openAfter mid midRep
      simp only [runArm,run]
      refine ⟨after,valid,?_,fun q ne => (smaller q ne).trans (removed q ne)⟩
      rw [shape,appends]
      simp

theorem dispatch_rows (r owner : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ v ∈ scan.candidates owner, inside v)
    (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (ownerPresent : s.tree.present owner = true)
    (admitted : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (previous : α → List α) (physical : ∀ p, ChildRow r s.tree p (previous p))
    (out : Result α) (returned : dispatch r owner level scan s = some out) :
    ChildRow r out.body.tree owner out.written ∧
      ∀ p, p ≠ owner → ChildRow r out.body.tree p
        ((previous p).filter (fun v => decide (VirtualTree.parent r out.body.tree v = some p))) := by
  have count := correct_read r s.tree s.sizes owner _ ready.model ready.counts (physical owner)
  have read := read_row r s.tree owner s.sizes _ (physical owner) count
  obtain ⟨before,beforeRep,rowsEq⟩ := read_frame r s.tree ready.model previous physical
  let kept := runArm (child r owner level scan.monitor) s (previous owner)
  let offered := runArm (offer r owner level) kept.body (scan.candidates owner)
  have rowMem := (row_spec r s.tree ready.model owner _ (physical owner)).2
  have seen := child_arm r owner level scan inside scope s (previous owner) pending
    (fun v mem => (rowMem v).1 mem)
  obtain ⟨keptReady,domain⟩ := arm_ready r (child r owner level scan.monitor) s (previous owner) ready
    (fun b a v _ well _ run => child_ready r owner level scan.monitor b a v well run)
  obtain ⟨children,roots⟩ := child_arm_frame r owner level scan.monitor s (previous owner)
  have keptRep : Represented kept.body.tree before := ⟨children.symm ▸ beforeRep.direct,roots.symm ▸ beforeRep.rootIndex⟩
  have claim (v : α) (target : v ∈ scan.candidates owner) (fresh : kept.body.excluded v = false) :
      VirtualTree.parent r kept.body.tree v ≠ some owner := by
    intro parent
    rw [seen.parents] at parent
    have excluded := (seen.excluded v).2 (.inr ⟨(rowMem v).2 parent,targets v target⟩)
    change kept.body.excluded v = true at excluded
    rw [fresh] at excluded
    cases excluded
  obtain ⟨after,finalRep,ordered,smaller⟩ :=
    offer_arm_rows r owner level kept.body (scan.candidates owner) keptReady
      ((congrFun domain owner).trans ownerPresent) (fun v h => by rw [domain]; exact admitted v h)
      claim before keptRep
  have finalModel := (dispatch_ready r owner level scan s ready ownerPresent admitted out returned).1.model
  have shape : ⟨offered.body,kept.written ++ offered.written⟩ = out := by
    simpa [dispatch,read,kept,offered] using returned
  subst out
  constructor
  · have row := write_rows r offered.body.tree finalModel after finalRep owner
    change ChildRow r offered.body.tree owner (kept.written ++ offered.written)
    rw [seen.written,←congrFun rowsEq owner,←ordered]
    exact row
  · intro p ne
    have row := write_rows r offered.body.tree finalModel after finalRep p
    have retained := smaller p ne
    rw [rowsEq] at retained
    rw [←retained_filter r offered.body.tree p _ _ finalModel row
      (row_spec r s.tree ready.model p _ (physical p)).1 retained]
    exact row

theorem protected_row (r owner fixed : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ v ∈ scan.candidates owner, inside v)
    (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (ownerPresent : s.tree.present owner = true)
    (admitted : ∀ v ∈ scan.candidates owner, v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (previous : α → List α) (physical : ∀ p, ChildRow r s.tree p (previous p))
    (out : Result α) (returned : dispatch r owner level scan s = some out)
    (different : fixed ≠ owner)
    (marked : ∀ v ∈ previous fixed, inside v → s.excluded v = true) :
    ChildRow r out.body.tree fixed (previous fixed) := by
  have filtered := (dispatch_rows r owner level scan inside scope targets s ready pending ownerPresent
    admitted previous physical out returned).2 fixed different
  have linked := (row_spec r s.tree ready.model fixed _ (physical fixed)).2
  have stays : (previous fixed).filter (fun v => decide (VirtualTree.parent r out.body.tree v = some fixed)) =
      previous fixed := by
    apply List.filter_eq_self.mpr
    intro v mem
    have old := (linked v).1 mem
    have notWritten : v ∉ out.written := by
      intro written
      rcases (dispatch_members r owner level scan inside scope targets s ready pending out returned v).1 written with
        carried | ⟨candidate,fresh⟩
      · exact different (Option.some.inj (old.symm.trans carried))
      · have seen := marked v mem (targets v candidate)
        rw [seen] at fresh
        cases fresh
    rw [dispatch_parent_frame r owner level scan inside scope s ready pending ownerPresent
      admitted out returned v,ite_eq_right notWritten,old]
    exact decide_eq_true rfl
  simpa only [stays] using filtered

end DynamicLexBFS.OrdinaryBFSDeletionRepairRows
