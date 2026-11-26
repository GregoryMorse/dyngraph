module
public import SparseLiftFrames

@[expose] public section


set_option autoImplicit false

/-! Replacing one list address is the existing checked unlink/insert
composition. The equality below concerns actual indexed field updates. -/
namespace DynamicLexBFS.SparseIndexedShift
open IndexedLinks

def shifted (heap : Heap Nat) (old fresh : Nat) : Heap Nat :=
  ⟨write (write (write heap.next (heap.prev old) fresh) old 0) fresh (heap.next old),
   write (write (write heap.prev (heap.next old) fresh) old 0) fresh (heap.prev old)⟩

theorem overwrite_clear (table : Nat → Nat) (neighbor key first final : Nat) (hne : neighbor≠key) :
    write (write (write table neighbor first) key 0) neighbor final=
      write (write table neighbor final) key 0 := by
  funext query
  by_cases hn : query=neighbor <;> by_cases hk : query=key <;> simp_all [write,eq_comm]

theorem shift_insert (heap : Heap Nat) (old fresh : Nat)
    (hp : heap.prev old≠old) (hn : heap.next old≠old) :
    shifted heap old fresh=
      insertBeforeState (SparseIndexedFrames.clear (unlinkState heap old) old) (heap.next old) fresh := by
  let cut := SparseIndexedFrames.clear (unlinkState heap old) old
  have hpred : cut.prev (heap.next old)=heap.prev old := by
    simp only [cut,SparseIndexedFrames.clear,unlinkState,write,ite_eq_right hn,ite_true]
  apply SparseLiftFrames.heap_ext
  · change write (write (write heap.next (heap.prev old) fresh) old 0) fresh (heap.next old)=
      write (write cut.next (cut.prev (heap.next old)) fresh) fresh (heap.next old)
    rw [hpred]
    change write (write (write heap.next (heap.prev old) fresh) old 0) fresh (heap.next old)=
      write (write (write (write heap.next (heap.prev old) (heap.next old)) old 0)
        (heap.prev old) fresh) fresh (heap.next old)
    rw [overwrite_clear _ _ _ _ _ hp]
  · change write (write (write heap.prev (heap.next old) fresh) old 0) fresh (heap.prev old)=
      write (write cut.prev (heap.next old) fresh) fresh (cut.prev (heap.next old))
    rw [hpred]
    change write (write (write heap.prev (heap.next old) fresh) old 0) fresh (heap.prev old)=
      write (write (write (write heap.prev (heap.next old) (heap.prev old)) old 0)
        (heap.next old) fresh) fresh (heap.prev old)
    rw [overwrite_clear _ _ _ _ _ hn]

theorem neighbors_survive (heap : Heap Nat) (old : Nat) (pre post : List Nat)
    (hm : Rep heap 0 (pre++old::post)) :
    heap.prev old∈0::(pre++post) ∧ heap.next old∈0::(pre++post) := by
  have hl := links_at heap 0 old pre post hm
  constructor
  · rw [hl.1]
    rcases List.mem_cons.mp (last_member 0 pre) with he | hs
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem 0 (List.mem_append_left post hs)
  · rw [hl.2]
    rcases List.mem_cons.mp (head_member 0 post) with he | hs
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem 0 (List.mem_append_right pre hs)

theorem shift_rep (heap : Heap Nat) (old fresh : Nat) (pre post : List Nat)
    (hm : Rep heap 0 (pre++old::post)) (hf : fresh∉0::(pre++post)) :
    Rep (shifted heap old fresh) 0 (pre++fresh::post) := by
  have hs := neighbors_survive heap old pre post hm
  have hout := SparseIndexedFrames.removed_outside heap old pre post hm
  have hp : heap.prev old≠old := fun he => hout (he ▸ hs.1)
  have hn : heap.next old≠old := fun he => hout (he ▸ hs.2)
  rw [shift_insert heap old fresh hp hn,(links_at heap 0 old pre post hm).2]
  exact insert_rep _ 0 fresh pre post (SparseIndexedFrames.unlink_clear_rep heap old pre post hm) hf

theorem tail_replace (heap : Heap Nat) (old fresh : Nat) (pre post : List Nat)
    (hm : Rep heap 0 (pre++old::post)) :
    last 0 (pre++fresh::post)=if heap.next old=0 then fresh else last 0 (pre++old::post) := by
  have hl := links_at heap 0 old pre post hm
  cases post with
  | nil =>
    have hn : heap.next old=0 := hl.2
    simp only [hn,ite_true,last_append,last]
  | cons value values =>
    have hn : heap.next old=value := hl.2
    have hv : value≠0 := by
      intro he
      have hnot := (List.nodup_cons.mp hm.1).1
      apply hnot
      rw [←he]
      simp
    have hnext : heap.next old≠0 := by rw [hn]; exact hv
    rw [ite_eq_right hnext]
    simp only [last_append,last]

end DynamicLexBFS.SparseIndexedShift
