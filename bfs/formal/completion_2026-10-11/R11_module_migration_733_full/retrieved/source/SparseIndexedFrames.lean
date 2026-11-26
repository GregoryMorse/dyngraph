module
public import IndexedLinks

@[expose] public section


set_option autoImplicit false

/-! Clearing a removed range's record does not change the surviving
intrusive list. The ghost tail after unlinking is derived from its actual
next/previous links, without adding a runtime tail traversal. -/
namespace DynamicLexBFS.SparseIndexedFrames

def clear (heap : IndexedLinks.Heap Nat) (key : Nat) : IndexedLinks.Heap Nat :=
  ⟨IndexedLinks.write heap.next key 0,IndexedLinks.write heap.prev key 0⟩

theorem clear_rep (heap : IndexedLinks.Heap Nat) (row : List Nat) (key : Nat)
    (hl : IndexedLinks.Rep heap 0 row) (hk : key∉0::row) :
    IndexedLinks.Rep (clear heap key) 0 row := by
  refine ⟨hl.1,IndexedLinks.path_frame heap.next 0 0 key 0 row hl.2.1 hk,?_⟩
  exact IndexedLinks.path_frame heap.prev 0 0 key 0 row.reverse hl.2.2
    (by simpa only [List.mem_cons,List.mem_reverse] using hk)

theorem removed_outside (heap : IndexedLinks.Heap Nat) (key : Nat) (pre post : List Nat)
    (hl : IndexedLinks.Rep heap 0 (pre++key::post)) : key∉0::(pre++post) := by
  have hn := hl.1
  simp only [List.nodup_cons,List.nodup_append] at hn
  simp only [List.mem_cons,List.mem_append,not_or]
  refine ⟨?_,?_,hn.2.2.1.1⟩
  · intro he
    exact hn.1 (by simp [←he])
  · intro hk
    exact hn.2.2.2 key hk key List.mem_cons_self rfl

theorem unlink_clear_rep (heap : IndexedLinks.Heap Nat) (key : Nat) (pre post : List Nat)
    (hl : IndexedLinks.Rep heap 0 (pre++key::post)) :
    IndexedLinks.Rep (clear (IndexedLinks.unlinkState heap key) key) 0 (pre++post) :=
  clear_rep _ _ key (IndexedLinks.unlink_rep heap 0 key pre post hl)
    (removed_outside heap key pre post hl)

theorem tail_after_remove (heap : IndexedLinks.Heap Nat) (key : Nat) (pre post : List Nat)
    (hl : IndexedLinks.Rep heap 0 (pre++key::post)) :
    IndexedLinks.last 0 (pre++post)=
      if heap.next key=0 then heap.prev key else IndexedLinks.last 0 (pre++key::post) := by
  have hp := IndexedLinks.links_at heap 0 key pre post hl
  cases post with
  | nil =>
    have hn : heap.next key=0 := hp.2
    simp only [hn,ite_true,hp.1,List.append_nil]
  | cons value values =>
    have hn : heap.next key=value := hp.2
    have hv : value≠0 := by
      intro he
      have hnot := (List.nodup_cons.mp hl.1).1
      apply hnot
      rw [←he]
      simp
    have hnext : heap.next key≠0 := by rw [hn]; exact hv
    rw [ite_eq_right hnext]
    simp only [IndexedLinks.last_append,IndexedLinks.last]

end DynamicLexBFS.SparseIndexedFrames
