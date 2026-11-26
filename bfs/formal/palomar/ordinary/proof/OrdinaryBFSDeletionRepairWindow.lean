module
public import OrdinaryBFSDeletionRepairState

@[expose] public section

set_option autoImplicit false

/-! BFS:28. Read a full indexed parent window. Emissions start after the
last parent slot, so the remaining parent reads see the original slots
even while links and numbering in the following layer change. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSNumberingSweep OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionBlocks OrdinaryBFSDeletionRepairState
variable {α : Type} [DecidableEq α]

def runWindow (r : α) (level : Nat) (scan : Scan α) : Nat → Nat → Body α → Option (Result α)
  | 0, _, s => some ⟨s,[]⟩
  | fuel+1, i, s => do
    let owner ← s.numbering.read i
    let block ← dispatch r owner level scan s
    let rest ← runWindow r level scan fuel (i+1) block.body
    return ⟨rest.body,block.written ++ rest.written⟩

theorem emit_cursor (s : Numbering α) (xs : List α) :
    (emit s xs).next = s.next + xs.length := by
  induction xs generalizing s with
  | nil => simp [emit]
  | cons v rest ih =>
    simp only [emit,ih,place,List.length_cons]
    omega

theorem emit_protects (s : Numbering α) (xs : List α) (i : Nat) (before : i < s.next) :
    (emit s xs).read i = s.read i := by
  induction xs generalizing s with
  | nil => rfl
  | cons v rest ih =>
    rw [emit,ih (place s v) (by change i < s.next + 1; omega)]
    simp [place,Nat.ne_of_lt before]

theorem run_window (r : α) (level : Nat) (scan : Scan α) (inside : α → Prop)
    (scope : ∀ v, inside v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ owner v, v ∈ scan.candidates owner → inside v)
    (fuel i : Nat) (s : Body α) (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ owner v, v ∈ scan.candidates owner → v ≠ r ∧ owner ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ owner, s.numbering.read j = some owner ∧ s.tree.present owner = true)
    (beforeWrite : i+fuel ≤ s.numbering.next) :
    ∃ out, runWindow r level scan fuel i s = some out ∧
      TreeReady r out.body ∧ out.body.tree.present = s.tree.present ∧
      out.body.numbering = emit s.numbering out.written ∧ Pending scan out.body ∧
      (∀ v, out.body.excluded v = true ↔ s.excluded v = true ∨ (v ∈ out.written ∧ inside v)) := by
  induction fuel generalizing i s with
  | zero =>
    exact ⟨⟨s,[]⟩,rfl,ready,rfl,rfl,pending,fun _ => by simp⟩
  | succ fuel ih =>
    obtain ⟨owner,readOwner,presentOwner⟩ := owners i (Nat.le_refl i) (by omega)
    obtain ⟨_,_,block,_,runs,_,_,numbers,checked,_,flag⟩ :=
      dispatch_blocks r owner level scan inside scope (targets owner) s ready.model ready.counts pending
    obtain ⟨nextReady,domain⟩ := dispatch_ready r owner level scan s ready presentOwner (offered owner) block runs
    have room : i+1+fuel ≤ block.body.numbering.next := by
      rw [numbers,emit_cursor]
      omega
    have own (j : Nat) (left : i+1 ≤ j) (right : j < i+1+fuel) :
        ∃ owner, block.body.numbering.read j = some owner ∧ block.body.tree.present owner = true := by
      obtain ⟨p,record,present⟩ := owners j (by omega) (by omega)
      rw [numbers,emit_protects s.numbering block.written j (by omega),domain]
      exact ⟨p,record,present⟩
    have admissible (p v : α) (member : v ∈ scan.candidates p) :
        v ≠ r ∧ p ≠ v ∧ block.body.tree.present v = true := by
      rw [domain]
      exact offered p v member
    obtain ⟨rest,finish,resultReady,present,numbersEnd,flags,exclusion⟩ :=
      ih (i+1) block.body nextReady checked admissible own room
    refine ⟨⟨rest.body,block.written ++ rest.written⟩,?_,resultReady,present.trans domain,?_,flags,?_⟩
    · simp [runWindow,readOwner,runs,finish]
    · change rest.body.numbering = emit s.numbering (block.written ++ rest.written)
      rw [emit_append,←numbers]
      exact numbersEnd
    · intro v
      change rest.body.excluded v = true ↔ s.excluded v = true ∨
        (v ∈ block.written ++ rest.written ∧ inside v)
      rw [exclusion,flag,List.mem_append]
      constructor
      · rintro ((earlier | ⟨now,within⟩) | ⟨later,within⟩)
        · exact .inl earlier
        · exact .inr ⟨.inl now,within⟩
        · exact .inr ⟨.inr later,within⟩
      · rintro (earlier | ⟨now | later,within⟩)
        · exact .inl (.inl earlier)
        · exact .inl (.inr ⟨now,within⟩)
        · exact .inr ⟨later,within⟩

end DynamicLexBFS.OrdinaryBFSDeletionRepairWindow
