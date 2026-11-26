module
public import VirtualCleanupStep

@[expose] public section

/-! Reverse cleanup safety: every remaining unreachable node is supported
by the unprocessed list, and every non-root parent of such a node has a
smaller old rank. Descending traversal therefore exposes a leaf. The
computed-state instantiation of these properties is a separate theorem. -/
namespace DynamicLexBFS.VirtualCleanupInvariant
open VirtualTree OwnedChildOwners
variable {α : Type} [DecidableEq α]

structure Invariant (r : α) (rank : α → Nat) (selected remaining : List α) (state : State α) : Prop where
  valid : Model r state
  support : ∀ v, state.present v = true ↔ v ∈ selected ∨ v ∈ remaining
  live_parent : ∀ v p, v ∈ selected → state.parent v = some p → p ∈ selected
  dead_before : ∀ v p, v ∉ selected → p ≠ r → state.parent v = some p → rank p < rank v

omit [DecidableEq α] in
theorem leaf (r v : α) (rank : α → Nat) (selected rest : List α) (state : State α)
    (hm : Invariant r rank selected (v :: rest) state) (hr : r ∈ selected) (hv : v ∉ selected)
    (hs : (v :: rest).Pairwise (fun a b => rank b < rank a)) :
    ∀ w, state.parent w ≠ some v := by
  have hvr : v ≠ r := fun he => hv (he ▸ hr)
  intro w hp
  have hw := (hm.support w).mp (hm.valid.parent_present w v hp).1
  have hdead : w ∉ selected := fun hmem => hv (hm.live_parent w v hmem hp)
  have hbefore := hm.dead_before w v hdead hvr hp
  rcases hw with hlive | hmem
  · exact hdead hlive
  · rcases List.mem_cons.mp hmem with he | htail
    · subst w
      omega
    · have hafter := (List.pairwise_cons.mp hs).1 w htail
      omega

theorem skip (r v : α) (rank : α → Nat) (selected rest : List α) (state : State α)
    (hm : Invariant r rank selected (v :: rest) state) (hv : v ∈ selected) :
    Invariant r rank selected rest state := by
  refine ⟨hm.valid,?_,hm.live_parent,hm.dead_before⟩
  intro w
  rw [hm.support w]
  by_cases hw : w = v
  · subst w
    simp [hv]
  · simp [hw]

theorem erased (r v : α) (rank : α → Nat) (selected rest : List α) (old new : State α)
    (hm : Invariant r rank selected (v :: rest) old) (hv : v ∉ selected)
    (hs : (v :: rest).Pairwise (fun a b => rank b < rank a))
    (hc : VirtualCleanupStep.Correct r old v new) :
    Invariant r rank selected rest new := by
  have hnot : v ∉ rest := by
    intro hmem
    have hh := (List.pairwise_cons.mp hs).1 v hmem
    omega
  refine ⟨hc.valid,?_,?_,?_⟩
  · intro w
    rw [hc.presence]
    by_cases hw : w = v
    · subst w
      simp [writeFlag,hv,hnot]
    · simp only [writeFlag,ite_eq_right hw]
      rw [hm.support w]
      simp only [List.mem_cons,hw,false_or]
  · intro w p hmem hp
    have hw : w ≠ v := by intro he; exact hv (he ▸ hmem)
    rw [hc.parents,writeParent,ite_eq_right hw] at hp
    exact hm.live_parent w p hmem hp
  · intro w p hdead hpr hp
    by_cases hw : w = v
    · subst w
      simp [hc.parents,writeParent] at hp
    · rw [hc.parents,writeParent,ite_eq_right hw] at hp
      exact hm.dead_before w p hdead hpr hp

end DynamicLexBFS.VirtualCleanupInvariant
