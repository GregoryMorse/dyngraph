module
public import IndexedFront

@[expose] public section

namespace DynamicLexBFS.IndexedPrepend
open IndexedCells
variable {α : Type} [DecidableEq α]

def prependMembers (cells : Nat → List α) (target : Nat) (v : α) : Nat → List α :=
  fun c => if c=target then v :: cells c else cells c

theorem prepend_owner_rep (owner : α → Option Nat) (cells : Nat → List α)
    (target : Nat) (v : α) (hr : IndexedOwners.Rep owner cells) (ho : owner v = none) :
    IndexedOwners.Rep (IndexedOwners.put owner v (some target)) (prependMembers cells target v) := by
  have hv := (IndexedOwners.absent_iff owner cells hr v).mp ho
  intro w c
  by_cases hw : w=v
  · subst w
    by_cases hc : c=target
    · subst c
      simp [IndexedOwners.put,prependMembers]
    · simp [IndexedOwners.put,prependMembers,hc,Ne.symm hc,hv c]
  · by_cases hc : c=target
    · subst c
      simpa [IndexedOwners.put,prependMembers,hw] using hr w target
    · simpa only [IndexedOwners.put,ite_eq_right hw,prependMembers,ite_eq_right hc] using hr w c

def prepend (state : State α) (v : α) (target : Nat) : State α × Nat :=
  match state.owner v with
  | some _ => (state,1)
  | none =>
      let pivot := state.links.next (sentinel target)
      let edited := IndexedLinks.run (IndexedLinks.insertBefore pivot (member v)) state.links
      (⟨edited.2.1,IndexedOwners.put state.owner v (some target)⟩,edited.2.2+3)

theorem prepend_correct_cost (state : State α) (cells : Nat → List α) (v : α) (target : Nat)
    (hr : Rep state cells) (ho : state.owner v = none) :
    Rep (prepend state v target).1 (prependMembers cells target v) ∧
      (prepend state v target).2 = 8 := by
  have hv := (IndexedOwners.absent_iff state.owner cells hr.1 v).mp ho
  have hf : ∀ c, member v ∉ sentinel c :: (cells c).map member := by
    intro c
    simpa [sentinel,member] using hv c
  have hnext : state.links.next (sentinel target) = ((cells target).map member).headD (sentinel target) :=
    IndexedLinks.path_first state.links.next (sentinel target) (sentinel target)
      ((cells target).map member) (hr.2 target).2.1
  have hprev : state.links.prev (state.links.next (sentinel target)) = sentinel target := by
    rw [hnext]
    simpa [IndexedLinks.last] using (IndexedLinks.links_gap state.links (sentinel target) []
      ((cells target).map member) (by simpa using hr.2 target)).1
  have hmem : state.links.next (sentinel target) ∈ sentinel target :: (cells target).map member := by
    rw [hnext]
    cases (cells target).map member <;> simp
  simp only [prepend,ho]
  refine ⟨⟨prepend_owner_rep state.owner cells target v hr.1 ho,?_⟩,?_⟩
  · intro c
    by_cases hc : c=target
    · subst c
      have hi := IndexedLinks.insert_rep state.links (sentinel target) (member v)
        [] ((cells target).map member) (by simpa using hr.2 target) (by simpa using hf target)
      simpa [IndexedLinks.insert_run,hnext,prependMembers] using hi
    · have hd := address_disjoint state cells hr target c (Ne.symm hc)
      have hi := IndexedLinks.insert_frame state.links (state.links.next (sentinel target)) (member v)
        (sentinel c) ((cells c).map member) (hr.2 c)
        (by rw [hprev]; exact hd _ List.mem_cons_self) (hd _ hmem) (hf c)
      simpa [IndexedLinks.insert_run,prependMembers,hc] using hi
  · rw [IndexedLinks.insert_run]

end DynamicLexBFS.IndexedPrepend
