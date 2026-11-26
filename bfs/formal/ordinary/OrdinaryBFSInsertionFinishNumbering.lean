module
public import OrdinaryBFSInsertionEntry

@[expose] public section

set_option autoImplicit false

/-! BFS:25. After the real stop test, every old key belongs to the
returned order. The forward map and the positive reverse positions are
both closed over that order. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFinishNumbering
open OrdinaryBFSState OrdinaryBFSInsertionEntry OrdinaryBFSInsertionCardinality OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionLabels
variable {α : Type} [DecidableEq α]

theorem returned_numbering (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (write : Nat) (out : ActiveReturn α) (done : List α)
    (returned : Returned (Dynamic.update true E x y) r old write out done) :
    let n := out.body.numbering
    PrefixVisited.Positions n.index done ∧ (∀ i, 0 < i → n.read i = done[i-1]?) ∧
      n.indexSize = done.length ∧ n.readSize = done.length ∧ n.next = done.length+1 := by
  let n := out.body.numbering
  have written := returned.ready.written
  have oldCovered : old.order ⊆ done := by
    intro v known
    exact (returned.coverage v).mp (ArxivBFSMonotonic.insertion_reach E r x y v ((valid.view.bfs.2.2.1 v).mpr known))
  have count := (forward_size_complete E r old valid write n done written).2.mpr oldCovered
  have upper := valid.view.bfs.2.1.length_le_of_subset oldCovered
  have reverse : n.readSize = done.length := by
    simpa only [fromState,Nat.max_eq_right upper] using written.readSize
  refine ⟨?_,?_,count.symm,reverse,written.next⟩
  · intro v
    by_cases member : v ∈ done
    · rw [ite_eq_left member]
      have slot : done[done.idxOf v]? = some v :=
        List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem member,List.getElem_idxOf _⟩
      exact written.indexDone _ _ slot
    · rw [ite_eq_right member]
      by_cases missing : n.index v = none
      · exact missing
      · have known := (forward_domain E r old valid write n done written v).mp missing
        exact False.elim (member (known.elim id (fun oldMem => oldCovered oldMem)))
  · intro i positive
    by_cases inside : i-1 < done.length
    · simpa only [show i-1+1 = i by omega] using written.readDone (i-1) inside
    · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt inside)]
      by_cases missing : n.read i = none
      · exact missing
      · have upper := (reverse_slots (fromState old write) n done written i positive).mp missing
        rw [reverse] at upper
        omega

theorem returned_tree_domain (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (write : Nat) (out : ActiveReturn α) (done : List α)
    (returned : Returned (Dynamic.update true E x y) r old write out done) :
    (∀ v, out.body.tree.present v = true ↔ Completion.Reachable (Dynamic.update true E x y) r v) ∧
    (∀ v, ¬Completion.Reachable (Dynamic.update true E x y) r v →
      VirtualTree.parent r out.body.tree v = none ∧ out.body.tree.level v = none) := by
  have positions := (returned_numbering E r old valid x y write out done returned).1
  have present (v : α) : out.body.tree.present v = true ↔ v ∈ done := by
    refine ⟨?_,returned.ready.donePresent v⟩
    intro live
    by_cases member : v ∈ done
    · exact member
    · obtain ⟨i,_,entry⟩ := returned.ready.ranks v live
      have missing := positions v
      rw [ite_eq_right member,entry] at missing
      cases missing
  refine ⟨fun v => (present v).trans (returned.coverage v).symm,?_⟩
  intro v unreachable
  have absent : out.body.tree.present v = false := Bool.eq_false_iff.mpr
    (fun live => unreachable ((returned.coverage v).mpr ((present v).mp live)))
  have noParent := VirtualTree.absent_parent r out.body.tree returned.ready.tree v absent
  exact ⟨by simp [VirtualTree.parent,noParent],VirtualTree.absent_level r out.body.tree returned.ready.tree v absent⟩

theorem returned_level_ends (G : α → α → Bool) (r : α) (old : State α) (write : Nat)
    (out : ActiveReturn α) (done : List α) (returned : Returned G r old write out done) :
    (∀ k, out.exit.ends[k]? = LevelEnds.endpoint (done.map (storedLevel out.body.tree)) k) ∧
      out.exit.ends.size = out.exit.depth+1 ∧ out.exit.ends[out.exit.depth]? = some done.length := by
  refine ⟨returned.endpoints.terminal returned.stops,returned.endpoints.terminalSize returned.stops,?_⟩
  rw [←returned.last]
  exact returned.endpoints.last

end DynamicLexBFS.OrdinaryBFSInsertionFinishNumbering
