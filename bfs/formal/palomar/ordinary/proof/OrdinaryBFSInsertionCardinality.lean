module
public import OrdinaryBFSNumberingSweep

@[expose] public section

set_option autoImplicit false

/-! BFS:25. The two dictionary sizes measure different key sets during
an insertion sweep. Forward entries for displaced old vertices are
still present; the reverse dictionary has a dense interval of slots. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionCardinality
open OrdinaryBFSState OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

theorem forward_domain (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (write : Nat) (s : Numbering α) (done : List α) (hpref : Prefix (fromState old write) s done) (v : α) :
    s.index v ≠ none ↔ v ∈ done ∨ v ∈ old.order := by
  by_cases written : v ∈ done
  · obtain ⟨j,inside,point⟩ := List.mem_iff_getElem.mp written
    have entry := hpref.indexDone j v (List.getElem?_eq_some_iff.mpr ⟨inside,point⟩)
    simp [entry,written]
  · rw [hpref.indexRest v written,base_index_present E r old h write v]
    simp [written]

theorem forward_keys (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (write : Nat) (s : Numbering α) (done : List α) (hpref : Prefix (fromState old write) s done) :
    let keys := old.order ++ done.filter (fun v => decide (v ∉ old.order))
    keys.Nodup ∧ s.indexSize = keys.length ∧ ∀ v, v ∈ keys ↔ s.index v ≠ none := by
  refine ⟨List.nodup_append.mpr ⟨h.view.bfs.2.1,hpref.unique.filter _,?_⟩,?_,?_⟩
  · intro u oldMem v added same
    subst u
    exact of_decide_eq_true (List.mem_filter.mp added).2 oldMem
  · change s.indexSize = (old.order ++ _).length
    rw [hpref.indexSize,List.length_append]
    congr 1
    apply congrArg List.length
    apply List.filter_congr
    intro v _
    by_cases before : v ∈ old.order
    · have known := (base_index_present E r old h write v).mpr before
      simp [before,known]
    · cases lookup : (fromState old write).index v with
      | none => simp [before]
      | some i => exact False.elim (before ((base_index_present E r old h write v).mp (by simp [lookup])))
  · intro v
    rw [forward_domain E r old h write s done hpref v]
    by_cases before : v ∈ old.order <;> simp [before]

theorem forward_size_complete (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (write : Nat) (s : Numbering α) (done : List α) (hpref : Prefix (fromState old write) s done) :
    done.length ≤ s.indexSize ∧ (done.length = s.indexSize ↔ old.order ⊆ done) := by
  let keys := old.order ++ done.filter (fun v => decide (v ∉ old.order))
  obtain ⟨unique,size,domain⟩ := forward_keys E r old h write s done hpref
  change s.indexSize = keys.length at size
  have current : done ⊆ keys := fun v mem =>
    (domain v).mpr ((forward_domain E r old h write s done hpref v).mpr (Or.inl mem))
  have lower : done.length ≤ keys.length := hpref.unique.length_le_of_subset current
  refine ⟨size.symm ▸ lower,?_⟩
  constructor
  · intro exactSize v oldMem
    by_cases written : v ∈ done
    · exact written
    · have candidate : v ∈ keys := (domain v).mpr ((forward_domain E r old h write s done hpref v).mpr (Or.inr oldMem))
      have subset : v::done ⊆ keys := fun u mem => (List.mem_cons.mp mem).elim
        (fun same => same.symm ▸ candidate) (fun member => current member)
      have extra := (List.nodup_cons.mpr ⟨written,hpref.unique⟩).length_le_of_subset subset
      change (v::done).length ≤ keys.length at extra
      simp only [List.length_cons] at extra
      rw [size] at exactSize
      omega
  · intro oldCovered
    have included : keys ⊆ done := fun v mem => ((forward_domain E r old h write s done hpref v).mp
      ((domain v).mp mem)).elim id (fun member => oldCovered member)
    exact (Nat.le_antisymm lower (unique.length_le_of_subset included)).trans size.symm

omit [DecidableEq α] in
theorem reverse_slots (base s : Numbering α) (done : List α) (hpref : Prefix base s done)
    (i : Nat) (positive : 0 < i) : s.read i ≠ none ↔ i ≤ s.readSize := by
  rw [hpref.readSize]
  by_cases before : i < s.next
  · have bound : i-1 < done.length := by have next := hpref.next; omega
    have hit := hpref.readDone (i-1) bound
    rw [show i-1+1 = i by omega,List.getElem?_eq_getElem bound] at hit
    rw [hit]
    have within := Nat.le_trans (show i ≤ done.length by omega) (Nat.le_max_right base.readSize done.length)
    simp [within]
  · rw [hpref.readRest i (Nat.le_of_not_gt before),hpref.baseDense i positive]
    have next := hpref.next
    omega

end DynamicLexBFS.OrdinaryBFSInsertionCardinality
