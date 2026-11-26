module
public import OrdinaryBFSIndexedEmission
public import OrdinaryBFSDeletionCleanupNumbers

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Count the occupied slots of both
numbering directions during a sweep and during reverse cleanup. -/
namespace DynamicLexBFS.OrdinaryBFSNumberingCapacity
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSIndexedEmission
open OrdinaryBFSDeletionCleanupNumbers
variable {α : Type} [DecidableEq α]

theorem prefix_capacity (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (write : Nat) (current : Numbering α) (done vertices : List α)
    (written : Prefix (fromState old write) current done) (allVertices : ∀ v, v ∈ vertices) :
    current.indexSize ≤ vertices.length ∧ current.readSize ≤ vertices.length ∧
      ∀ i, vertices.length < i → current.read i = none := by
  let fresh := done.filter (fun v => decide ((fromState old write).index v = none))
  have oldUnique := valid.view.bfs.2.1
  have newUnique : fresh.Nodup := written.unique.filter _
  have disjoint (v : α) (earlier : v ∈ old.order) (later : v ∈ fresh) : False := by
    have absent := of_decide_eq_true (List.mem_filter.mp later).2
    have present : (fromState old write).index v = some (old.order.idxOf v+1) := by
      simp [fromState,valid.index v,earlier]
    rw [present] at absent
    cases absent
  have together : (old.order ++ fresh).Nodup :=
    List.nodup_append.mpr ⟨oldUnique,newUnique,fun v a w b same => disjoint v a (same.symm ▸ b)⟩
  have combined := together.length_le_of_subset (fun v _ => allVertices v)
  have original := oldUnique.length_le_of_subset (fun v _ => allVertices v)
  have newer := written.unique.length_le_of_subset (fun v _ => allVertices v)
  refine ⟨?_,?_,?_⟩
  · rw [written.indexSize]
    change old.order.length+fresh.length ≤ vertices.length
    simpa only [List.length_append] using combined
  · rw [written.readSize]
    exact Nat.max_le.mpr ⟨original,newer⟩
  · intro i tooLate
    have past : current.next ≤ i := by have rank := written.next; omega
    have none : old.order[i-1]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [written.readRest i past]
    simp [fromState,none]

theorem indexed_prefix_capacity (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (write : Nat) (s : IndexedBody α) (t : OrdinaryBFSParentBody.State α) (matchBody : BodyMatch s t)
    (done vertices : List α) (written : Prefix (fromState old write) t.numbering done)
    (allVertices : ∀ v, v ∈ vertices) :
    s.numbering.indexSize ≤ vertices.length ∧ s.numbering.readSize ≤ vertices.length ∧
      ∀ i, vertices.length < i → s.numbering.read i = none := by
  rw [matchBody.numbering]
  exact prefix_capacity E r old valid write t.numbering done vertices written allVertices

theorem tail_capacity (old : State α) (done dead vertices : List α) (s : Numbering α)
    (tail : TailNumbering old done dead s) (unique : (done ++ dead).Nodup)
    (allVertices : ∀ v, v ∈ vertices) :
    s.indexSize ≤ vertices.length ∧ s.readSize ≤ vertices.length ∧
      ∀ i, vertices.length < i → s.read i = none := by
  have combined := unique.length_le_of_subset (fun v _ => allVertices v)
  rw [List.length_append] at combined
  refine ⟨by simpa only [tail.indexSize] using combined,by simpa only [tail.readSize] using combined,?_⟩
  intro i outside
  cases value : s.read i with
  | none => rfl
  | some v =>
    have occupied := (tail.dense i (by omega)).mp (by simp [value])
    rw [tail.readSize] at occupied
    omega

theorem pop_capacity (s : Numbering α) (v : α) :
    (popNumber s v).indexSize ≤ s.indexSize ∧ (popNumber s v).readSize ≤ s.readSize := by
  change s.indexSize-1 ≤ s.indexSize ∧ s.readSize-1 ≤ s.readSize
  omega

end DynamicLexBFS.OrdinaryBFSNumberingCapacity
