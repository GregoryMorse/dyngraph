module
public import OrdinaryBFSDeletionRepairRows
public import OrdinaryBFSDeletionFirstHit

@[expose] public section

set_option autoImplicit false

/-! BFS:28. Each processed owner's physical row is its emitted block
as it appears in the final window output. Later owners can remove only
unprocessed occurrences, so previously completed rows keep their order. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionWindowRows
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionBlocks
open OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSDeletionParentFrame OrdinaryBFSDeletionFirstHit OrdinaryBFSDeletionRepairRows
open OrdinaryBFSParentLoop OrdinaryBFSInsertionOwnerRows
variable {α : Type} [DecidableEq α]

def OwnerInWindow (s : Body α) (i fuel : Nat) (p : α) : Prop :=
  ∃ j, i ≤ j ∧ j < i+fuel ∧ s.numbering.read j = some p

theorem run_window_rows (r : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → inside v)
    (fuel i : Nat) (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next)
    (distinct : ∀ a b p, i ≤ a → a < b → b < i+fuel →
      s.numbering.read a = some p → s.numbering.read b ≠ some p)
    (out : Result α) (returned : runWindow r level scan fuel i s = some out) :
    (∀ p, OwnerInWindow s i fuel p → PrefixRow r out.body.tree out.written p) ∧
    (∀ p row, ChildRow r s.tree p row → (∀ v ∈ row, inside v → s.excluded v = true) →
      ¬ OwnerInWindow s i fuel p → ChildRow r out.body.tree p row) ∧
    (∀ v, v ∉ out.written → VirtualTree.parent r out.body.tree v = VirtualTree.parent r s.tree v) := by
  induction fuel generalizing i s out with
  | zero =>
    simp only [runWindow,Option.some.injEq] at returned
    subst out
    refine ⟨?_,fun _ _ row _ _ => row,fun _ _ => rfl⟩
    rintro p ⟨j,lo,hi,_⟩
    omega
  | succ fuel ih =>
    obtain ⟨owner,record,present⟩ := owners i (by omega) (by omega)
    obtain ⟨_,_,block,_,execution,_,_,numbers,blockPending,_,excludes⟩ :=
      dispatch_blocks r owner level scan inside scope (targets owner) s ready.model ready.counts pending
    obtain ⟨blockReady,domain⟩ :=
      dispatch_ready r owner level scan s ready present (offered owner) block execution
    let rowsBefore (p : α) := Classical.choose (ready.counts p)
    have rowsPhysical (p : α) : ChildRow r s.tree p (rowsBefore p) :=
      (Classical.choose_spec (ready.counts p)).1
    have ownerRow := (dispatch_rows r owner level scan inside scope (targets owner) s ready pending present
      (offered owner) rowsBefore rowsPhysical block execution).1
    have parentFrame := dispatch_parent_frame r owner level scan inside scope s ready pending
      present (offered owner) block execution
    have readBack (j : Nat) (hj : j < i+1+fuel) : block.body.numbering.read j = s.numbering.read j := by
      rw [numbers,emit_protects s.numbering block.written j (by omega)]
    have nextOwners (j : Nat) (lower : i+1 ≤ j) (upper : j < i+1+fuel) :
        ∃ p, block.body.numbering.read j = some p ∧ block.body.tree.present p = true := by
      rw [readBack j upper,domain]
      exact owners j (by omega) (by omega)
    have nextOffered (p w : α) (mem : w ∈ scan.candidates p) :
        w ≠ r ∧ p ≠ w ∧ block.body.tree.present w = true := by
      rw [domain]
      exact offered p w mem
    have nextRoom : i+1+fuel ≤ block.body.numbering.next := by
      rw [numbers,emit_cursor]
      omega
    have nextDistinct (a b : Nat) (p : α) (lower : i+1 ≤ a) (lt : a < b) (upper : b < i+1+fuel) :
        block.body.numbering.read a = some p → block.body.numbering.read b ≠ some p := by
      rw [readBack a (by omega),readBack b upper]
      exact distinct a b p (by omega) lt (by omega)
    have ownerDone : ¬ OwnerInWindow block.body (i+1) fuel owner := by
      rintro ⟨j,lo,hi,read⟩
      exact distinct i j owner (by omega) (by omega) (by omega) record ((readBack j hi).symm.trans read)
    have subsetOwners (p : α) : OwnerInWindow block.body (i+1) fuel p → OwnerInWindow s i (fuel+1) p := by
      rintro ⟨j,lo,hi,read⟩
      exact ⟨j,by omega,by omega,(readBack j hi).symm.trans read⟩
    cases finish : runWindow r level scan fuel (i+1) block.body with
    | none => simp [runWindow,record,execution,finish] at returned
    | some rest =>
      have equality : ⟨rest.body,block.written ++ rest.written⟩ = out := by
        simpa [runWindow,record,execution,finish] using returned
      subst out
      obtain ⟨processed,preserved,unwritten⟩ := ih (i+1) block.body blockReady blockPending nextOffered nextOwners nextRoom
        nextDistinct rest finish
      have hitAfter (v : α) := run_window_first_hit r level scan inside scope targets fuel (i+1) block.body
        blockReady blockPending nextOffered nextOwners nextRoom rest finish v
      have locked (v : α) (pass : v ∈ block.written) (within : inside v) : block.body.excluded v = true :=
        (excludes v).2 (.inr ⟨pass,within⟩)
      have assigned (v : α) (pass : v ∈ block.written) :
          VirtualTree.parent r rest.body.tree v = some owner := by
        have stops : block.body.excluded v = true ∨ ¬ inside v := by
          by_cases within : inside v
          · exact .inl (locked v pass within)
          · exact .inr within
        exact ((hitAfter v).1 stops).trans ((parentFrame v).trans (ite_eq_left pass))
      refine ⟨?_,?_,?_⟩
      · intro p occurs
        change ChildRow r rest.body.tree p ((block.written ++ rest.written).filter
          (fun v => decide (VirtualTree.parent r rest.body.tree v = some p)))
        rw [List.filter_append]
        by_cases current : p = owner
        · subst p
          have completed := preserved owner block.written ownerRow locked ownerDone
          have own : block.written.filter (fun v => decide (VirtualTree.parent r rest.body.tree v = some owner)) =
              block.written := List.filter_eq_self.mpr (fun v mem => decide_eq_true (assigned v mem))
          have other : rest.written.filter (fun v => decide (VirtualTree.parent r rest.body.tree v = some owner)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro v mem
            obtain ⟨j,p,lo,hi,read,_,parent,_⟩ := (hitAfter v).2 mem
            have different : p ≠ owner := fun same => ownerDone ⟨j,lo,hi,same ▸ read⟩
            simp [parent,different]
          simpa only [own,other,List.append_nil] using completed
        · obtain ⟨j,lo,hi,read⟩ := occurs
          have later : i < j := by
            apply Classical.byContradiction
            intro notLater
            have same : j = i := by omega
            subst j
            exact current (Option.some.inj (read.symm.trans record))
          have goes := processed p ⟨j,by omega,by omega,(readBack j (by omega)).trans read⟩
          have other : block.written.filter (fun v => decide (VirtualTree.parent r rest.body.tree v = some p)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro v mem
            simp [assigned v mem,Ne.symm current]
          simpa only [PrefixRow,other,List.nil_append] using goes
      · intro p row oldRow marked untouched
        have different : p ≠ owner := fun same => untouched ⟨i,by omega,by omega,same.symm ▸ record⟩
        have exactInput := child_row_unique r s.tree p _ _ oldRow (rowsPhysical p)
        have dispatchKeeps : ChildRow r block.body.tree p row := by
          rw [exactInput] at marked ⊢
          exact protected_row r owner p level scan inside scope (targets owner) s ready pending present
            (offered owner) rowsBefore rowsPhysical block execution different marked
        exact preserved p row dispatchKeeps (fun v mem within => (excludes v).2 (.inl (marked v mem within)))
          (fun here => untouched (subsetOwners p here))
      · intro v absent
        have earlier : v ∉ block.written := fun mem => absent (List.mem_append_left _ mem)
        have later : v ∉ rest.written := fun mem => absent (List.mem_append_right _ mem)
        exact (unwritten v later).trans ((parentFrame v).trans (ite_eq_right earlier))

end DynamicLexBFS.OrdinaryBFSDeletionWindowRows
