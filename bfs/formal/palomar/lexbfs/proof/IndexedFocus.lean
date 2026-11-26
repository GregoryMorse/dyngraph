module
public import IndexedPrepend

@[expose] public section

namespace DynamicLexBFS.IndexedFocus
open IndexedRefinement
variable {α : Type} [DecidableEq α]

def afterCells (cells : Nat → List α) (c : Nat) (v : α) : Nat → List α :=
  IndexedPrepend.prependMembers (IndexedOwners.eraseMembers cells c v) c v

theorem after_cells_perm (cells : Nat → List α) (c : Nat) (v : α) (hv : v ∈ cells c) :
    ∀ d, (afterCells cells c v d).Perm (cells d) := by
  intro d
  by_cases hd : d=c
  · subst d
    simpa [afterCells,IndexedPrepend.prependMembers,IndexedOwners.eraseMembers]
      using (List.perm_cons_erase hv).symm
  · simp [afterCells,IndexedPrepend.prependMembers,IndexedOwners.eraseMembers,hd]

def focus (state : State α) (v : α) : Option Nat × State α × Nat :=
  match state.members.owner v with
  | none => (none,state,1)
  | some c =>
      if c=state.outer.next 0 ∧ c≠0 then
        let erased := IndexedCells.erase state.members v
        let filled := IndexedPrepend.prepend erased.1 v c
        (some c,⟨filled.1,state.outer⟩,erased.2+filled.2+4)
      else (none,state,4)

theorem focus_run (state : State α) (v : α) (c : Nat)
    (ho : state.members.owner v = some c) (hh : state.outer.next 0 = c) (hc : c≠0) :
    focus state v =
      let erased := IndexedCells.erase state.members v
      let filled := IndexedPrepend.prepend erased.1 v c
      (some c,⟨filled.1,state.outer⟩,erased.2+filled.2+4) := by
  simp [focus,ho,hh,hc]

theorem focus_correct_cost (state : State α) (cells : Nat → List α) (c : Nat)
    (cs : List Nat) (v : α) (hr : Valid state cells (c :: cs)) (hv : v ∈ cells c) :
    (focus state v).1 = some c ∧
      Valid (focus state v).2.1 (afterCells cells c v) (c :: cs) ∧
      IndexedFront.peek (focus state v).2.1 = (some (c,v),4) ∧
      (focus state v).2.2 = 18 := by
  have ho : state.members.owner v = some c := (hr.members.1 v c).mpr hv
  have hh : state.outer.next 0 = c := hr.outer.2.1.1
  have hc : c≠0 := by
    intro he
    exact (List.nodup_cons.mp hr.outer.1).1 (by simp [he])
  have he := IndexedCells.erase_correct_cost state.members cells v c hr.members ho
  have hg : (IndexedCells.erase state.members v).1.owner v = none := by
    simp [IndexedCells.erase,ho,IndexedOwners.put]
  have hp := IndexedPrepend.prepend_correct_cost (IndexedCells.erase state.members v).1
    (IndexedOwners.eraseMembers cells c v) v c he.1 hg
  let filled := IndexedPrepend.prepend (IndexedCells.erase state.members v).1 v c
  have hm : Valid (⟨filled.1,state.outer⟩ : State α) (afterCells cells c v) (c :: cs) := by
    refine ⟨hp.1,hr.outer,?_⟩
    intro d
    exact (not_congr (History.perm_nil_iff (after_cells_perm cells c v hv d))).trans (hr.live d)
  have hcell : afterCells cells c v c = v :: (cells c).erase v := by
    simp [afterCells,IndexedPrepend.prependMembers,IndexedOwners.eraseMembers]
  have hpeek := IndexedFront.peek_front (⟨filled.1,state.outer⟩ : State α)
    (afterCells cells c v) c cs v ((cells c).erase v) hm hcell
  rw [focus_run state v c ho hh hc]
  refine ⟨rfl,hm,hpeek,?_⟩
  change (IndexedCells.erase state.members v).2+
    (IndexedPrepend.prepend (IndexedCells.erase state.members v).1 v c).2+4 = 18
  rw [he.2,hp.2]

end DynamicLexBFS.IndexedFocus
