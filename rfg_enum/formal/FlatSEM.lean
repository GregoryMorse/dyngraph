module
public import FlatSupport

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def UniqueConeEscapeTargets (E : V → V → Prop) (h : V) : Prop :=
  ∀ x, x ≠ h → ∀ a d p q,
    DominatorCone E h x a → ¬ DominatorCone E h x d →
    DominatorCone E h x p → ¬ DominatorCone E h x q → E a d → E p q → d = q

/-- Full flat SEM equivalence, with literal T1/T2 reducibility. -/
theorem flat_sem_iff {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) :
    (∀ root, T1T2Collapse E root) ↔ UniqueConeEscapeTargets E h := by
  constructor
  · intro everywhere x different a d p q ha hd hp hq first second
    have sem := (sem_characterization vertices complete strong).mp everywhere
    have leftIn := flat_escape_target_scc strong flat different ha hd first
    have rightIn := flat_escape_target_scc strong flat different hp hq second
    have leftOut : ¬ DeletedSCC E x h a := fun member =>
      root_scc_outside_cone different member ha
    have rightOut : ¬ DeletedSCC E x h p := fun member =>
      root_scc_outside_cone different member hp
    exact sem x h (Ne.symm different) a d p q leftOut leftIn rightOut rightIn first second
  · intro escapes
    apply (sem_characterization vertices complete strong).mpr
    intro x t different a d p q ha hd hp hq first second
    by_cases oldRoot : x = h
    · subst x
      exact (acyclic_same_scc_eq flat hd.2).symm.trans (acyclic_same_scc_eq flat hq.2)
    · by_cases rootIn : DeletedSCC E x t h
      · have leftIn : DeletedSCC E x h d :=
          ⟨hd.1, sameSCC_trans (sameSCC_symm rootIn.2) hd.2⟩
        have rightIn : DeletedSCC E x h q :=
          ⟨hq.1, sameSCC_trans (sameSCC_symm rootIn.2) hq.2⟩
        have leftOut : ¬ DeletedSCC E x h a := fun member =>
          ha ⟨member.1, sameSCC_trans rootIn.2 member.2⟩
        have rightOut : ¬ DeletedSCC E x h p := fun member =>
          hp ⟨member.1, sameSCC_trans rootIn.2 member.2⟩
        exact escapes x oldRoot a d p q
          (root_scc_entry_sender_in_cone leftOut leftIn first)
          (root_scc_outside_cone oldRoot leftIn)
          (root_scc_entry_sender_in_cone rightOut rightIn second)
          (root_scc_outside_cone oldRoot rightIn) first second
      · exact flat_scc_away_from_root_singleton flat rootIn hd hq

theorem cone_exit_exists {E : V → V → Prop} {h x : V}
    (strong : Strong E) (different : x ≠ h) :
    ∃ a d, DominatorCone E h x a ∧ ¬ DominatorCone E h x d ∧ E a d := by
  obtain ⟨a, member, d, outside, edge⟩ := strong_region_has_exit strong
    (dominator_cone_self E h x) (dominator_cone_excludes_root different)
  exact ⟨a, d, member, outside, edge⟩

/-- The flat lemma's payload, including existence (not just uniqueness)
of the escape target and its exact old-root SCC membership. -/
theorem flat_cone_escape_target {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (everywhere : ∀ root, T1T2Collapse E root) (different : x ≠ h) :
    ∃ e, DeletedSCC E x h e ∧
      (∃ a, DominatorCone E h x a ∧ E a e) ∧
      ∀ a d, DominatorCone E h x a → ¬ DominatorCone E h x d → E a d → d = e := by
  obtain ⟨a, e, ha, he, edge⟩ := cone_exit_exists strong different
  have escapes := (flat_sem_iff vertices complete strong flat).mp everywhere
  exact ⟨e, flat_escape_target_scc strong flat different ha he edge,
    ⟨a, ha, edge⟩, fun p q hp hq pq => escapes x different p q a e hp hq ha he pq edge⟩

end ReducibleFlow.Formal

