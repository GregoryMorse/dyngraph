module
public import OrdinaryBFSDeletionParentFrame
public import OrdinaryBFSDeletionRepairWindow

@[expose] public section

set_option autoImplicit false

/-! BFS:28. Membership of the actual repair output is determined by the
carried child links and eligible candidates at entry to the indexed
window. A mutation to a vertex that has already been emitted cannot
change this criterion for another vertex. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionWindowCoverage
open OrdinaryBFSRowCounts OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionBlocks OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSDeletionParentFrame
variable {α : Type} [DecidableEq α]

def Eligible (r : α) (scan : Scan α) (s : Body α) (owner v : α) : Prop :=
  VirtualTree.parent r s.tree v = some owner ∨
    (v ∈ scan.candidates owner ∧ s.excluded v = false)

def Hit (r : α) (scan : Scan α) (s : Body α) (i fuel : Nat) (v : α) : Prop :=
  ∃ j owner, i ≤ j ∧ j < i+fuel ∧ s.numbering.read j = some owner ∧ Eligible r scan s owner v

theorem dispatch_members (r owner : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ v ∈ scan.candidates owner, inside v)
    (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (out : Result α) (returned : dispatch r owner level scan s = some out) (v : α) :
    v ∈ out.written ↔ Eligible r scan s owner v := by
  obtain ⟨row,extra,actual,physical,exec,writes,_,_,_,offers,_⟩ :=
    dispatch_blocks r owner level scan inside scope targets s ready.model ready.counts pending
  have equality := Option.some.inj (exec.symm.trans returned)
  subst actual
  have carries := (row_spec r s.tree ready.model owner row physical).2 v
  rw [writes,List.mem_append,offers]
  constructor
  · rintro (onRow | offered)
    · exact .inl (carries.1 onRow)
    · exact .inr ⟨offered.1,offered.2.1⟩
  · rintro (onRow | offered)
    · exact .inl (carries.2 onRow)
    · by_cases onRow : v ∈ row
      · exact .inl onRow
      · exact .inr ⟨offered.1,offered.2,onRow⟩

theorem run_window_members (r : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → inside v)
    (fuel i : Nat) (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next)
    (out : Result α) (returned : runWindow r level scan fuel i s = some out) (v : α) :
    v ∈ out.written ↔ Hit r scan s i fuel v := by
  induction fuel generalizing i s out with
  | zero =>
    simp only [runWindow,Option.some.injEq] at returned
    subst out
    constructor
    · simp
    · rintro ⟨j,p,left,right,_,_⟩
      omega
  | succ fuel ih =>
    obtain ⟨owner,record,present⟩ := owners i (by omega) (by omega)
    obtain ⟨_,_,block,_,execution,_,_,numbers,blockPending,_,excludes⟩ :=
      dispatch_blocks r owner level scan inside scope (targets owner) s ready.model ready.counts pending
    obtain ⟨blockReady,domain⟩ :=
      dispatch_ready r owner level scan s ready present (offered owner) block execution
    have first := dispatch_members r owner level scan inside scope (targets owner) s ready pending block execution v
    have parentFrame := dispatch_parent_frame r owner level scan inside scope s ready pending
      present (offered owner) block execution v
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
    cases finish : runWindow r level scan fuel (i+1) block.body with
    | none => simp [runWindow,record,execution,finish] at returned
    | some rest =>
      have outputEq : ⟨rest.body,block.written ++ rest.written⟩ = out := by
        simpa [runWindow,record,execution,finish] using returned
      subst out
      rw [show (⟨rest.body,block.written ++ rest.written⟩ : Result α).written =
        block.written ++ rest.written from rfl,List.mem_append]
      by_cases here : v ∈ block.written
      · refine ⟨fun _ => ⟨i,owner,by omega,by omega,record,first.1 here⟩,fun _ => .inl here⟩
      · have sameParent := parentFrame.trans (ite_eq_right here)
        have sameFlag : block.body.excluded v = s.excluded v := by
          have both : block.body.excluded v = true ↔ s.excluded v = true := by
            simpa [here] using excludes v
          cases a : block.body.excluded v <;> cases b : s.excluded v <;> simp_all
        have sameEligible (p : α) : Eligible r scan block.body p v ↔ Eligible r scan s p v := by
          simp [Eligible,sameParent,sameFlag]
        have later := ih (i+1) block.body blockReady blockPending nextOffered nextOwners nextRoom rest finish
        constructor
        · rintro (bad | hit)
          · exact (here bad).elim
          · obtain ⟨j,p,lo,hi,seen,edge⟩ := later.1 hit
            exact ⟨j,p,by omega,by omega,(readBack j hi).symm.trans seen,(sameEligible p).1 edge⟩
        · rintro ⟨j,p,lo,hi,seen,edge⟩
          have different : i < j := by
            apply Classical.byContradiction
            intro no
            have same : j = i := by omega
            subst j
            have ownersEqual := Option.some.inj (seen.symm.trans record)
            subst p
            exact here (first.2 edge)
          exact .inr (later.2 ⟨j,p,by omega,by omega,(readBack j (by omega)).trans seen,
            (sameEligible p).2 edge⟩)

end DynamicLexBFS.OrdinaryBFSDeletionWindowCoverage
