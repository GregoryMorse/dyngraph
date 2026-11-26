module
public import IndexedLinks

@[expose] public section

/-! A child occurrence belongs to its particular indexed child list.
During append-before-remove transfer, the old and new owners can therefore
hold distinct occurrences of the same vertex. Sibling order is arbitrary.
The row function is a specification, never a program input. -/
namespace DynamicLexBFS.OwnedChildLists
variable {α : Type} [DecidableEq α]

abbrev Address (α : Type) := Sum α (α × α)
abbrev Heap (α : Type) := IndexedLinks.Heap (Address α)

def sentinel (p : α) : Address α := .inl p
def member (p v : α) : Address α := .inr (p,v)
def owner : Address α → α
  | .inl p => p
  | .inr pair => pair.1

def Model (heap : Heap α) (rows : α → List α) : Prop :=
  ∀ p, IndexedLinks.Rep heap (sentinel p) ((rows p).map (member p))

def writeRow (rows : α → List α) (p : α) (values : List α) : α → List α :=
  fun q => if q = p then values else rows q

def empty : Heap α := ⟨id,id⟩

omit [DecidableEq α] in
theorem empty_model : Model (empty : Heap α) (fun _ => []) := by
  intro p
  simp [empty,IndexedLinks.Rep,IndexedLinks.Path]

omit [DecidableEq α] in
theorem address_owner (p : α) (xs : List α) (a : Address α)
    (ha : a ∈ sentinel p :: xs.map (member p)) : owner a = p := by
  rcases List.mem_cons.mp ha with hs | hm
  · rw [hs]
    rfl
  · obtain ⟨v,_,he⟩ := List.mem_map.mp hm
    rw [← he]
    rfl

omit [DecidableEq α] in
theorem disjoint (p q : α) (xs ys : List α) (hpq : p ≠ q) :
    ∀ a ∈ sentinel p :: xs.map (member p), a ∉ sentinel q :: ys.map (member q) := by
  intro a ha hb
  exact hpq ((address_owner p xs a ha).symm.trans (address_owner q ys a hb))

def remove (heap : Heap α) (p v : α) : Heap α × Nat :=
  let result := IndexedLinks.run (IndexedLinks.unlink (member p v)) heap
  (result.2.1,result.2.2)

def append (heap : Heap α) (p v : α) : Heap α × Nat :=
  let result := IndexedLinks.run (IndexedLinks.insertBefore (sentinel p) (member p v)) heap
  (result.2.1,result.2.2)

theorem remove_correct_cost (heap : Heap α) (rows : α → List α) (p v : α) (pre post : List α)
    (hm : Model heap rows) (hr : rows p = pre ++ v :: post) :
    Model (remove heap p v).1 (writeRow rows p (pre ++ post)) ∧ (remove heap p v).2 = 4 := by
  have hrep : IndexedLinks.Rep heap (sentinel p)
      (pre.map (member p) ++ member p v :: post.map (member p)) := by
    simpa only [hr,List.map_append,List.map_cons] using hm p
  simp only [remove,IndexedLinks.unlink_run]
  refine ⟨?_,trivial⟩
  intro q
  by_cases hq : q = p
  · subst q
    simpa only [writeRow,ite_true,List.map_append] using
      IndexedLinks.unlink_rep heap (sentinel p) (member p v) (pre.map (member p)) (post.map (member p)) hrep
  · have hl := IndexedLinks.link_members heap (sentinel p) (member p v)
      (pre.map (member p)) (post.map (member p)) hrep
    have hd := disjoint p q (rows p) (rows q) (Ne.symm hq)
    have hf := IndexedLinks.unlink_frame heap (member p v) (sentinel q) ((rows q).map (member q)) (hm q)
      (hd _ (by simpa only [hr,List.map_append,List.map_cons] using hl.1))
      (hd _ (by simpa only [hr,List.map_append,List.map_cons] using hl.2))
    simpa only [writeRow,ite_eq_right hq] using hf

theorem append_correct_cost (heap : Heap α) (rows : α → List α) (p v : α)
    (hm : Model heap rows) (hv : v ∉ rows p) :
    Model (append heap p v).1 (writeRow rows p (rows p ++ [v])) ∧ (append heap p v).2 = 5 := by
  have hfresh : member p v ∉ sentinel p :: (rows p).map (member p) := by
    simpa [sentinel,member] using hv
  simp only [append,IndexedLinks.insert_run]
  refine ⟨?_,trivial⟩
  intro q
  by_cases hq : q = p
  · subst q
    have hi := IndexedLinks.insert_rep heap (sentinel p) (member p v) ((rows p).map (member p)) []
      (by simpa only [List.append_nil] using hm p) (by simpa only [List.append_nil] using hfresh)
    simpa only [writeRow,ite_true,List.map_append,List.map_cons,List.map_nil,List.headD_nil] using hi
  · have hd := disjoint p q (rows p) (rows q) (Ne.symm hq)
    have hprev : heap.prev (sentinel p) = IndexedLinks.last (sentinel p) ((rows p).map (member p)) := by
      simpa only [List.append_nil,List.headD_nil] using
        (IndexedLinks.links_gap heap (sentinel p) ((rows p).map (member p)) []
          (by simpa only [List.append_nil] using hm p)).1
    have hmember : member p v ∉ sentinel q :: (rows q).map (member q) := by
      intro hmem
      have ho := address_owner q (rows q) (member p v) hmem
      exact hq ho.symm
    have hi := IndexedLinks.insert_frame heap (sentinel p) (member p v) (sentinel q)
      ((rows q).map (member q)) (hm q)
      (by rw [hprev]; exact hd _ (IndexedLinks.last_member _ _)) (hd _ (by simp)) hmember
    simpa only [writeRow,ite_eq_right hq] using hi

end DynamicLexBFS.OwnedChildLists
