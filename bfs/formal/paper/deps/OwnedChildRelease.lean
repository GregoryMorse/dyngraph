module
public import OwnedChildLists

@[expose] public section

/-! Unlink and clear the removed occurrence's two link fields. A cleared
address has self links in this total-map machine. Relating that neutral
encoding to physical null fields and handle reclamation is separate. -/
namespace DynamicLexBFS.OwnedChildRelease
open OwnedChildLists
variable {α : Type} [DecidableEq α]

def remove (heap : Heap α) (p v : α) : Heap α × Nat :=
  let cut := OwnedChildLists.remove heap p v
  let cleared := IndexedLinks.run (IndexedLinks.initList (member p v)) cut.1
  (cleared.2.1,cut.2+cleared.2.2)

theorem correct_cost (heap : Heap α) (rows : α → List α) (p v : α) (pre post : List α)
    (hm : Model heap rows) (hr : rows p = pre ++ v :: post) :
    Model (remove heap p v).1 (writeRow rows p (pre ++ post)) ∧
      (remove heap p v).2 = 6 := by
  have hc := OwnedChildLists.remove_correct_cost heap rows p v pre post hm hr
  have hn : (rows p).Nodup :=
    List.Pairwise.of_map (member p) (fun _ _ hne he => hne (congrArg (member p) he))
      (List.nodup_cons.mp (hm p).1).2
  rw [hr] at hn
  have hnov : v ∉ pre ++ post := by
    intro hv
    rcases List.mem_append.mp hv with hp | hq
    · exact (List.nodup_append.mp hn).2.2 v hp v (by simp) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 hq
  refine ⟨?_,?_⟩
  · intro q
    apply IndexedLinks.initialize_frame _ _ _ _ (hc.1 q)
    by_cases hq : q = p
    · subst q
      simpa [writeRow,sentinel,member] using hnov
    · intro hmem
      have ho := address_owner q (writeRow rows p (pre ++ post) q) (member p v) hmem
      exact hq ho.symm
  · change (OwnedChildLists.remove heap p v).2 +
      (IndexedLinks.run (IndexedLinks.initList (member p v)) (OwnedChildLists.remove heap p v).1).2.2 = 6
    rw [hc.2,(IndexedLinks.initialize_correct_cost _ _).2]

theorem cleared (heap : Heap α) (p v : α) :
    (remove heap p v).1.next (member p v) = member p v ∧
      (remove heap p v).1.prev (member p v) = member p v := by
  simp [remove,IndexedLinks.initList,IndexedLinks.run,IndexedLinks.setField,IndexedLinks.write]

end DynamicLexBFS.OwnedChildRelease
