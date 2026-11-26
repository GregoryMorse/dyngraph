module
public import OrdinaryBFSDeletionWindowCoverage

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The parent installed by the first qualifying indexed owner
remains the parent for the rest of the window. A later candidate cannot
reattach that same vertex once it is excluded. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstHit
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionBlocks
open OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSDeletionParentFrame OrdinaryBFSDeletionWindowCoverage
variable {α : Type} [DecidableEq α]

def FirstHit (r : α) (scan : Scan α) (s : Body α) (i fuel : Nat) (v : α)
    (out : Result α) : Prop :=
  ∃ j p, i ≤ j ∧ j < i+fuel ∧ s.numbering.read j = some p ∧ Eligible r scan s p v ∧
    VirtualTree.parent r out.body.tree v = some p ∧
    ∀ k q, i ≤ k → k < j → s.numbering.read k = some q → ¬ Eligible r scan s q v

theorem run_window_first_hit (r : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → inside v)
    (fuel i : Nat) (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next)
    (out : Result α) (returned : runWindow r level scan fuel i s = some out) (v : α) :
    ((s.excluded v = true ∨ ¬ inside v) →
      VirtualTree.parent r out.body.tree v = VirtualTree.parent r s.tree v) ∧
    (v ∈ out.written → FirstHit r scan s i fuel v out) := by
  induction fuel generalizing i s out with
  | zero =>
    simp only [runWindow,Option.some.injEq] at returned
    subst out
    exact ⟨fun _ => rfl,fun h => by simp at h⟩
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
      obtain ⟨laterFrame,laterHit⟩ :=
        ih (i+1) block.body blockReady blockPending nextOffered nextOwners nextRoom rest finish
      constructor
      · intro locked
        have blockLocked : block.body.excluded v = true ∨ ¬ inside v :=
          locked.imp (fun assigned => (excludes v).2 (.inl assigned)) id
        refine (laterFrame blockLocked).trans ?_
        rw [parentFrame]
        by_cases here : v ∈ block.written
        · rw [ite_eq_left here]
          rcases first.1 here with carried | candidate
          · exact carried.symm
          · rcases locked with blocked | outside
            · have err := candidate.2
              rw [blocked] at err
              cases err
            · exact (outside (targets owner v candidate.1)).elim
        · rw [ite_eq_right here]
      · intro seen
        change v ∈ block.written ++ rest.written at seen
        by_cases here : v ∈ block.written
        · have blockLocked : block.body.excluded v = true ∨ ¬ inside v := by
            by_cases mem : inside v
            · exact .inl ((excludes v).2 (.inr ⟨here,mem⟩))
            · exact .inr mem
          have stays := laterFrame blockLocked
          have newParent := parentFrame.trans (ite_eq_left here)
          exact ⟨i,owner,by omega,by omega,record,first.1 here,stays.trans newParent,
            fun k q lo hi => by omega⟩
        · obtain ⟨j,p,begins,last,read,eligible,chosen,minimum⟩ :=
            laterHit ((List.mem_append.mp seen).resolve_left here)
          have sameParent := parentFrame.trans (ite_eq_right here)
          have sameFlag : block.body.excluded v = s.excluded v := by
            have both : block.body.excluded v = true ↔ s.excluded v = true := by
              simpa [here] using excludes v
            cases a : block.body.excluded v <;> cases b : s.excluded v <;> simp_all
          have sameEligibility (q : α) : Eligible r scan block.body q v ↔ Eligible r scan s q v := by
            simp [Eligible,sameParent,sameFlag]
          refine ⟨j,p,by omega,by omega,(readBack j last).symm.trans read,
            (sameEligibility p).1 eligible,chosen,?_⟩
          intro k q lower earlier atSlot canEmit
          by_cases boundary : k = i
          · subst k
            have eq := Option.some.inj (atSlot.symm.trans record)
            subst q
            exact here (first.2 canEmit)
          · exact minimum k q (by omega) earlier ((readBack k (by omega)).trans atSlot)
              ((sameEligibility q).2 canEmit)

end DynamicLexBFS.OrdinaryBFSDeletionFirstHit
