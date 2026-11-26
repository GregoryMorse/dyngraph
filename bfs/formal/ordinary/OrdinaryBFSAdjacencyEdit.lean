module
public import OrdinaryBFSCandidateStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Insert or remove one pair in the
linked adjacency rows. The executing deletion unlinks by pair address
and clears both pointers. List erase describes its logical result. -/
namespace DynamicLexBFS.OrdinaryBFSAdjacencyEdit
open OwnedChildLists OrdinaryBFSIndexedCandidateRows OrdinaryBFSDeletionCandidateTable
open OrdinaryBFSCandidateStorage OrdinaryBFSOwnedLinkFrame
variable {α : Type} [DecidableEq α]

def eraseIndexed (s : Index α) (p v : α) : Index α × Nat :=
  if s.seen (p,v) then
    let cut := OwnedChildRelease.remove s.links p v
    (⟨cut.1,fun key => if key = (p,v) then false else s.seen key,
      fun owner => if owner = p then s.sizes p-1 else s.sizes owner⟩,cut.2+4)
  else (s,1)

def editIndexed (insert : Bool) (s : Index α) (p v : α) : Index α × Nat :=
  if insert then add s p v else eraseIndexed s p v

def editRows (insert : Bool) (rows : α → List α) (p v : α) : α → List α :=
  if insert then addCandidate rows p v else writeRow rows p ((rows p).erase v)

theorem row_membership (insert : Bool) (rows : α → List α) (p v q w : α) (distinct : ∀ x, (rows x).Nodup) :
    w ∈ editRows insert rows p v q ↔ if q = p ∧ w = v then insert = true else w ∈ rows q := by
  by_cases sameOwner : q = p
  · subst q
    cases insert
    · simp only [editRows,Bool.false_eq_true,ite_false,writeRow,ite_true,true_and]
      by_cases sameItem : w = v
      · subst w
        simp [List.Nodup.not_mem_erase (distinct p)]
      · simp [sameItem]
    · by_cases existing : v ∈ rows p
      · by_cases sameItem : w = v
        · subst w
          simp [editRows,addCandidate,existing]
        · simp [editRows,addCandidate,existing,sameItem]
      · by_cases sameItem : w = v
        · subst w
          simp [editRows,addCandidate,existing]
        · simp [editRows,addCandidate,existing,sameItem]
  · cases insert <;> simp [editRows,addCandidate,writeRow,sameOwner]

theorem erase_refines (s : Index α) (rows : α → List α) (p v : α)
    (model : Represents s rows) (before : MemberSupport s.links rows) :
    Represents (eraseIndexed s p v).1 (editRows false rows p v) ∧
      MemberSupport (eraseIndexed s p v).1.links (editRows false rows p v) ∧
      (eraseIndexed s p v).2 ≤ 10 := by
  have distinct := OwnedChildMove.row_nodup s.links rows model.rows_linked
  cases marked : s.seen (p,v) with
  | false =>
    have missing : v ∉ rows p := fun hit => by
      have bit := (model.membership p v).2 hit
      rw [marked] at bit
      cases bit
    have unchanged : writeRow rows p ((rows p).erase v) = rows := by
      rw [List.erase_of_not_mem missing]
      funext owner
      by_cases same : owner = p <;> simp [writeRow,same]
    simpa [editRows,eraseIndexed,marked,unchanged] using And.intro model before
  | true =>
    have present := (model.membership p v).1 marked
    obtain ⟨pre,post,shape⟩ := List.mem_iff_append.mp present
    have early : v ∉ pre := by
      have unique := distinct p
      rw [shape] at unique
      exact fun hit => (List.nodup_append.mp unique).2.2 v hit v (by simp) rfl
    have erased : (rows p).erase v = pre ++ post := by
      rw [shape,List.erase_append_right _ early,List.erase_cons_head]
    obtain ⟨linked,units⟩ := OwnedChildRelease.correct_cost s.links rows p v pre post model.rows_linked shape
    have sparse := release_support s.links rows p v pre post model.rows_linked shape before
    have exactRows : editRows false rows p v = writeRow rows p (pre ++ post) := by simp [editRows,erased]
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · simpa [eraseIndexed,marked,exactRows] using linked
    · intro q w
      have member := row_membership false rows p v q w distinct
      by_cases same : q = p ∧ w = v
      · rcases same with ⟨rfl,rfl⟩
        simpa [eraseIndexed,marked] using member.symm
      · have other : (q,w) ≠ (p,v) := fun eq => same (Prod.mk.inj eq)
        simpa [eraseIndexed,marked,other,member,same] using model.membership q w
    · intro q
      by_cases same : q = p
      · subst q
        simp [eraseIndexed,marked,editRows,writeRow,model.lengths,List.length_erase_of_mem present]
      · simp [eraseIndexed,marked,editRows,writeRow,same,model.lengths]
    · simpa [eraseIndexed,marked,exactRows] using sparse
    · simp [eraseIndexed,marked,units]

theorem edit_refines (insert : Bool) (s : Index α) (rows : α → List α) (p v : α)
    (model : Represents s rows) (before : MemberSupport s.links rows) :
    Represents (editIndexed insert s p v).1 (editRows insert rows p v) ∧
      MemberSupport (editIndexed insert s p v).1.links (editRows insert rows p v) ∧
      (editIndexed insert s p v).2 ≤ 10 := by
  cases insert
  · exact erase_refines s rows p v model before
  · obtain ⟨represented,units⟩ := add_correct_cost s rows p v model
    refine ⟨represented,add_supported s rows p v model before,?_⟩
    change (add s p v).2 ≤ 10
    rw [units]
    split <;> decide

end DynamicLexBFS.OrdinaryBFSAdjacencyEdit
