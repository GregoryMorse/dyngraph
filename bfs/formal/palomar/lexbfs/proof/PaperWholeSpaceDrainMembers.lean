module
public import PaperWholeSpaceOuterDrainProof
public import PaperWholeSpacePopMember

@[expose] public section

/-! LEX:lem:correction / S04.space. Every erased member of the actual
release-aware drain belongs to the registered universe. Canonical link
fields survive the drain, including its early-exit branch. -/
namespace DynamicLexBFS.PaperWholeSpaceOuterDrain
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceOuterCallers PaperWholeSpaceMemberInventory

theorem drain_members {width : Nat} (bits : Nat) (V budget order : List Nat) (cells : Nat → List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (owned : Owns bits records state order) (valid : IndexedRefinement.Valid state cells order)
    (registered : ∀ k,cells k ⊆ V) (hw : 2*bits+3≤width) (row : 1<2^bits)
    (canonical : Canonical bits V records) :
    Canonical bits V (meaning (program width bits budget) c records).records := by
  induction budget generalizing order cells records state c with
  | nil => exact canonical
  | cons entry rest ih =>
    let first := meaning (pop width bits) c records
    have inFront : ∀ cell v,(PaperRecordingFront.peek state).value=some (cell,v) → v∈V := by
      intro cell v found
      rw [(PaperRecordingFront.peek_refines state).1] at found
      obtain ⟨_,_,_,values⟩ := IndexedFront.peek_some state cells order cell v valid found
      apply registered cell
      rw [values]
      exact List.mem_cons_self
    have after := PaperWholeSpacePopMember.partition_canonical (width:=width) bits V records state c
      owned.represented owned.closed owned.cells hw row inFront canonical
    cases order with
    | nil =>
      have peek : (PaperRecordingFront.peek state).value=none :=
        (PaperRecordingFront.peek_refines state).1.trans
          (congrArg Prod.fst (IndexedFront.peek_empty state cells valid))
      have raw : (PaperRecordingFront.pop state).value=(none,state) := by simp only [PaperRecordingFront.pop,peek]
      have checked := pop_correct bits records state [] c owned hw row
      have answer : first.answer=none := checked.1.trans (congrArg Prod.fst raw)
      simp only [program,meaning_charge,meaning_bind]
      change Canonical bits V (meaning (match first.answer with
        | none => .halt () 0
        | some _ => program width bits rest) first.cursor first.records).records
      rw [answer]
      exact after
    | cons cell tail =>
      have live := (valid.live cell).mpr List.mem_cons_self
      cases values : cells cell with
      | nil => exact (live values).elim
      | cons v vs =>
        let next := releasedState (PaperRecordingFront.pop state).value.2 (dropped state)
        let nextCells := IndexedOwners.eraseMembers cells cell v
        let nextOrder := IndexedFront.afterOrder cell tail vs
        have checked := pop_front_valid bits cell v tail vs cells records state c owned valid values hw row
        have still : ∀ k,nextCells k ⊆ V := by
          intro k w present
          by_cases selected : k=cell
          · subst k
            have member : w ∈ (cells cell).erase v := by
              simpa [nextCells,IndexedOwners.eraseMembers] using present
            exact registered cell (List.mem_of_mem_erase member)
          · have member : w∈cells k := by
              simpa only [nextCells,IndexedOwners.eraseMembers,ite_eq_right selected] using present
            exact registered k member
        have out := ih nextOrder nextCells first.records next first.cursor checked.2.1 checked.2.2 still after
        have answer : first.answer=some v := checked.1
        simp only [program,meaning_charge,meaning_bind]
        change Canonical bits V (meaning (match first.answer with
          | none => .halt () 0
          | some _ => program width bits rest) first.cursor first.records).records
        rw [answer]
        exact out

end DynamicLexBFS.PaperWholeSpaceOuterDrain
