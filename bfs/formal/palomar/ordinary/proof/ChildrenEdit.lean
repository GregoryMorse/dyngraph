module
public import ChildrenLists

@[expose] public section

/-! Detach the last active vertex or append a new active vertex using its
actual parent field. All other parents' lists are framed on the shared heap. -/
namespace DynamicLexBFS.ChildrenEdit
open ChildrenLists
variable {α : Type} [DecidableEq α]

def detach (heap : Store α) (parents : α → Option α) (v : α) : Store α × Nat :=
  match parents v with
  | none => (heap,1)
  | some _ =>
    let result := IndexedLinks.run (IndexedLinks.unlink (member v)) heap
    (result.2.1,result.2.2+1)

def attach (heap : Store α) (parents : α → Option α) (v : α) : Store α × Nat :=
  match parents v with
  | none => (heap,1)
  | some p =>
    let result := IndexedLinks.run (IndexedLinks.insertBefore (sentinel p) (member v)) heap
    (result.2.1,result.2.2+1)

theorem detach_correct_cost (heap : Store α) (parents : α → Option α) (pre : List α) (v : α)
    (hm : Model heap parents (pre ++ [v])) :
    Model (detach heap parents v).1 parents pre ∧ (detach heap parents v).2 ≤ 5 := by
  have hn := (List.nodup_append.mp hm.1).1
  cases hp : parents v with
  | none =>
    simp only [detach,hp]
    refine ⟨⟨hn,?_⟩,by omega⟩
    intro q
    simpa [cells_append,hp] using hm.2 q
  | some p =>
    have hs : IndexedLinks.Rep heap (sentinel p)
        ((cells parents pre p).map member ++ member v :: []) := by
      simpa only [cells_append,ite_eq_left hp,List.map_append,List.map_cons,List.map_nil] using hm.2 p
    simp only [detach,hp,IndexedLinks.unlink_run]
    refine ⟨⟨hn,?_⟩,by omega⟩
    intro q
    by_cases hq : q = p
    · subst q
      simpa only [List.append_nil] using IndexedLinks.unlink_rep heap (sentinel p) (member v)
        ((cells parents pre p).map member) [] hs
    · have hqEq : cells parents (pre ++ [v]) q = cells parents pre q := by
        simp [cells_append,hp,Ne.symm hq]
      have hqRep : IndexedLinks.Rep heap (sentinel q) ((cells parents pre q).map member) := by
        rw [← hqEq]
        exact hm.2 q
      have hd := address_disjoint parents (pre ++ [v]) p q (Ne.symm hq)
      have hl := IndexedLinks.link_members heap (sentinel p) (member v)
        ((cells parents pre p).map member) [] hs
      have hprev : heap.prev (member v) ∉ sentinel q :: (cells parents pre q).map member := by
        rw [← hqEq]
        apply hd
        simpa only [cells_append,ite_eq_left hp,List.map_append,List.map_cons,List.map_nil] using hl.1
      have hnext : heap.next (member v) ∉ sentinel q :: (cells parents pre q).map member := by
        rw [← hqEq]
        apply hd
        simpa only [cells_append,ite_eq_left hp,List.map_append,List.map_cons,List.map_nil] using hl.2
      exact IndexedLinks.unlink_frame heap (member v) (sentinel q) ((cells parents pre q).map member)
        hqRep hprev hnext

theorem attach_correct_cost (heap : Store α) (parents : α → Option α) (pre : List α) (v : α)
    (hm : Model heap parents pre) (hn : (pre ++ [v]).Nodup) :
    Model (attach heap parents v).1 parents (pre ++ [v]) ∧ (attach heap parents v).2 ≤ 6 := by
  have hv : v ∉ pre := by
    intro hmem
    exact (List.nodup_append.mp hn).2.2 v hmem v (by simp) rfl
  have hf := fresh_member parents pre v hv
  cases hp : parents v with
  | none =>
    simp only [attach,hp]
    refine ⟨⟨hn,?_⟩,by omega⟩
    intro q
    simpa [cells_append,hp] using hm.2 q
  | some p =>
    simp only [attach,hp,IndexedLinks.insert_run]
    refine ⟨⟨hn,?_⟩,by omega⟩
    intro q
    by_cases hq : q = p
    · subst q
      have hi := IndexedLinks.insert_rep heap (sentinel p) (member v)
        ((cells parents pre p).map member) [] (by simpa using hm.2 p) (by simpa using hf p)
      simpa only [cells_append,ite_eq_left hp,List.map_append,List.map_cons,List.map_nil,List.headD_nil] using hi
    · have hd := address_disjoint parents pre p q (Ne.symm hq)
      have hpivot : heap.prev (sentinel p) = IndexedLinks.last (sentinel p) ((cells parents pre p).map member) := by
        simpa using (IndexedLinks.links_gap heap (sentinel p) ((cells parents pre p).map member) []
          (by simpa using hm.2 p)).1
      have hi := IndexedLinks.insert_frame heap (sentinel p) (member v) (sentinel q)
        ((cells parents pre q).map member) (hm.2 q)
        (by rw [hpivot]; exact hd _ (IndexedLinks.last_member _ _)) (hd _ (by simp)) (hf q)
      simpa [cells_append,hp,Ne.symm hq] using hi

end DynamicLexBFS.ChildrenEdit
