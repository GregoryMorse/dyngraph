module
public import OrdinaryBFSChildFamilyStorage
public import OrdinaryBFSAdjacencyStorage
public import OrdinaryBFSIndexedIncoming

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The candidate scratch index keeps at
most one record per represented graph arc. Sparse links follow the
actual indexed append and incoming-row scan. -/
namespace DynamicLexBFS.OrdinaryBFSCandidateStorage
open OrdinaryBFSChildFamilyStorage OrdinaryBFSOwnedLinkFrame OrdinaryBFSAdjacencyStorage
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedIncoming OrdinaryBFSDeletionCandidateTable
open OrdinaryBFSDeletionScan OrdinaryBFSState OwnedChildLists
variable {α : Type} [DecidableEq α]

theorem add_supported (s : Index α) (rows : α → List α) (p v : α)
    (rep : Represents s rows) (before : MemberSupport s.links rows) :
    MemberSupport (add s p v).1.links (addCandidate rows p v) := by
  cases present : s.seen (p,v) with
  | true =>
    have inRow := (rep.membership p v).mp present
    have unchanged : addCandidate rows p v = rows := by
      funext owner
      by_cases same : owner = p
      · subst owner
        simp [addCandidate,inRow]
      · simp [addCandidate,same]
    simpa only [add,present,ite_true,unchanged] using before
  | false =>
    have fresh : v ∉ rows p := fun inRow => by
      have found := (rep.membership p v).mpr inRow
      rw [present] at found
      cases found
    have changed : addCandidate rows p v = writeRow rows p (rows p ++ [v]) := by
      funext owner
      by_cases same : owner = p
      · subst owner
        simp [addCandidate,writeRow,fresh]
      · simp [addCandidate,writeRow,same]
    simpa only [add,present,Bool.false_eq_true,ite_false,changed] using
      append_support s.links rows p v rep.rows_linked before

theorem incoming_supported (old : State α) (top q : α) (s : Buffer α) (pred : List α)
    (rows : α → List α) (rep : Represents s.table rows) (before : MemberSupport s.table.links rows) :
    let out := incoming old old.order.length top q s pred
    let logical := visitIncoming old top q (project s rows) pred
    MemberSupport out.1.table.links logical.candidates := by
  induction pred generalizing s rows with
  | nil => exact before
  | cons p rest ih =>
    let first := predecessor old old.order.length top q s p
    let logical := visitPred old top q (project s rows) p
    obtain ⟨same,projected,_⟩ := predecessor_refines old old.order.length top q s p rows rep rfl
    have sparse : MemberSupport first.1.table.links logical.candidates := by
      by_cases skip : p = q ∨ old.parent p = none
      · simpa only [first,logical,predecessor,visitPred,ite_eq_left skip,project] using before
      · simpa only [first,logical,predecessor,visitPred,ite_eq_right skip,project] using
          add_supported s.table rows p q rep before
    have later := ih first.1 logical.candidates same sparse
    simp only [OrdinaryBFSIndexedIncoming.incoming,visitIncoming]
    rw [←projected]
    exact later

omit [DecidableEq α] in
theorem table_bound (s : Index α) (rows : α → List α) (rep : Represents s rows)
    (support : MemberSupport s.links rows) (E : α → α → Bool)
    (edges : ∀ p v, v ∈ rows p → E p v = true) (succ : α → List α)
    (exactGraph : ∀ p v, v ∈ succ p ↔ E p v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let pairs := outgoing vertices rows
    ∃ keys, DefaultOutside s.links keys ∧
      (∀ p v, (p,v) ∉ pairs → s.seen (p,v) = false) ∧
      pairs.length ≤ (outgoing vertices succ).length ∧
      keys.length ≤ vertices.length+(outgoing vertices succ).length := by
  let pairs := outgoing vertices rows
  let keys : List (Address α) := vertices.map sentinel ++ pairs.map Sum.inr
  have memberKey (p v : α) (present : v ∈ rows p) : (p,v) ∈ pairs :=
    (slot_member _ _ _ _).mpr ⟨p,allVertices p,v,present,rfl⟩
  have unique := slots_nodup (fun p v => (p,v)) rows (fun _ _ _ _ eq => Prod.mk.inj eq)
    (OwnedChildMove.row_nodup s.links rows rep.rows_linked) vertices distinct
  have bound : pairs.length ≤ (outgoing vertices succ).length := by
    apply unique.length_le_of_subset
    rintro ⟨p,v⟩ present
    obtain ⟨a,_,b,hit,same⟩ := (slot_member (fun u w => (u,w)) vertices rows (p,v)).mp present
    cases same
    exact (out_member E vertices succ exactGraph p v).mpr ⟨allVertices p,edges p v hit⟩
  refine ⟨keys,?_,?_,bound,?_⟩
  · intro a missing
    cases a with
    | inl p =>
      exact False.elim (missing (List.mem_append_left _ (List.mem_map.mpr ⟨p,allVertices p,rfl⟩)))
    | inr pair =>
      obtain ⟨p,v⟩ := pair
      exact support p v (fun hit => missing
        (List.mem_append_right _ (List.mem_map.mpr ⟨(p,v),memberKey p v hit,rfl⟩)))
  · intro p v absent
    exact Bool.eq_false_iff.mpr (fun found => absent (memberKey p v ((rep.membership p v).mp found)))
  · simpa only [keys,List.length_append,List.length_map] using Nat.add_le_add_left bound vertices.length

end DynamicLexBFS.OrdinaryBFSCandidateStorage
