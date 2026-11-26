module

public import LNF.Reducible.Affected

public section

/-! Real reattachment ancestors, with one visited set across all walks.
All order-independent membership and single-processing conclusions below
are proved for the total source walk, rather than required as input fields. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- The Python while-loop: mark a real vertex before moving to its parent. -/
@[expose] def freshAncestors (J : Jungle V) (current : Option V) (seen : List V) : List V :=
  match current with
  | none => []
  | some h => if h ∈ seen then [] else h :: freshAncestors J (J.parent h) (h :: seen)
termination_by J.pre current
decreasing_by exact J.parent_strict h

theorem freshAncestors_none (J : Jungle V) (seen : List V) : freshAncestors J none seen = [] := by
  rw [freshAncestors]

theorem freshAncestors_seen (J : Jungle V) (h : V) (seen : List V) (visited : h ∈ seen) :
    freshAncestors J (some h) seen = [] := by rw [freshAncestors]; simp only [if_pos visited]

theorem freshAncestors_step (J : Jungle V) (h : V) (seen : List V) (fresh : h ∉ seen) :
    freshAncestors J (some h) seen = h :: freshAncestors J (J.parent h) (h :: seen) := by
  rw [freshAncestors]; simp only [if_neg fresh]

/-- Every processed real vertex lies on this path and was not previously visited. -/
theorem freshAncestors_sound (J : Jungle V) (current : Option V) (seen : List V) (h : V)
    (processed : h ∈ freshAncestors J current seen) :
    ∃ v, current = some v ∧ J.Anc h v ∧ h ∉ seen := by
  cases source : current with
  | none => rw [source, freshAncestors_none] at processed; exact False.elim (List.not_mem_nil processed)
  | some v =>
    rw [source] at processed
    by_cases visited : v ∈ seen
    · rw [freshAncestors_seen J v seen visited] at processed
      exact False.elim (List.not_mem_nil processed)
    · rw [freshAncestors_step J v seen visited] at processed
      rcases List.mem_cons.mp processed with same | earlier
      · subst h; exact ⟨v, rfl, ancestor_refl J v, visited⟩
      · obtain ⟨p, link, before, fresh⟩ := freshAncestors_sound J (J.parent v) (v :: seen) h earlier
        exact ⟨v, rfl, ancestor_trans before (reach_edge link),
          fun included => fresh (List.mem_cons_of_mem v included)⟩
termination_by J.pre current
decreasing_by simpa only [source] using J.parent_strict v

theorem freshAncestors_nodup (J : Jungle V) (current : Option V) (seen : List V) :
    (freshAncestors J current seen).Nodup := by
  cases current with
  | none => rw [freshAncestors_none]; exact List.nodup_nil
  | some v =>
    by_cases visited : v ∈ seen
    · rw [freshAncestors_seen J v seen visited]; exact List.nodup_nil
    · rw [freshAncestors_step J v seen visited]
      apply List.nodup_cons.mpr
      refine ⟨?_, freshAncestors_nodup J (J.parent v) (v :: seen)⟩
      intro repeated
      obtain ⟨_, _, _, fresh⟩ := freshAncestors_sound J (J.parent v) (v :: seen) v repeated
      exact fresh List.mem_cons_self
termination_by J.pre current
decreasing_by exact J.parent_strict v

omit [DecidableEq V] in
theorem real_ancestor_step (J : Jungle V) (h v : V) (different : h ≠ v) (ancestor : J.Anc h v) :
    ∃ p, J.parent v = some p ∧ J.Anc h p := by
  cases ancestor with
  | refl => exact False.elim (different rfl)
  | @tail p _ history edge => exact ⟨p, edge, history⟩

/-- If traversal stops early, it stops at a seen ancestor below the requested one. -/
theorem freshAncestors_covers (J : Jungle V) (v h : V) (seen : List V) (ancestor : J.Anc h v) :
    h ∈ freshAncestors J (some v) seen ∨
      ∃ stop, stop ∈ seen ∧ J.Anc h stop ∧ J.Anc stop v := by
  by_cases visited : v ∈ seen
  · exact Or.inr ⟨v, visited, ancestor, ancestor_refl J v⟩
  · by_cases same : h = v
    · subst h
      rw [freshAncestors_step J v seen visited]
      exact Or.inl List.mem_cons_self
    · obtain ⟨p, link, before⟩ := real_ancestor_step J h v same ancestor
      rcases freshAncestors_covers J p h (v :: seen) before with processed | ⟨stop, inSeen, above, below⟩
      · rw [freshAncestors_step J v seen visited, link]
        exact Or.inl (List.mem_cons_of_mem v processed)
      · have oldSeen : stop ∈ seen := by
          rcases List.mem_cons.mp inSeen with equal | old
          · subst stop
            have lower := J.parent_strict v
            rw [link] at lower
            have weak := ((ancestor_iff_interval J v p).mp below).1
            omega
          · exact old
        exact Or.inr ⟨stop, oldSeen, above, ancestor_trans below (reach_edge link)⟩
termination_by J.pre (some v)
decreasing_by
  have smaller := J.parent_strict v
  rw [link] at smaller
  exact smaller

@[expose] def SeenClosed (J : Jungle V) (seen : List V) : Prop :=
  ∀ v, v ∈ seen → ∀ h, J.Anc h v → h ∈ seen

theorem freshAncestors_exact (J : Jungle V) (v h : V) (seen : List V) (closed : SeenClosed J seen) :
    h ∈ freshAncestors J (some v) seen ↔ h ∉ seen ∧ J.Anc h v := by
  constructor
  · intro processed
    obtain ⟨w, same, ancestor, fresh⟩ := freshAncestors_sound J (some v) seen h processed
    have equal := Option.some.inj same
    subst w
    exact ⟨fresh, ancestor⟩
  · rintro ⟨fresh, ancestor⟩
    rcases freshAncestors_covers J v h seen ancestor with processed | ⟨stop, visited, above, _⟩
    · exact processed
    · exact False.elim (fresh (closed stop visited h above))

theorem freshAncestors_closed (J : Jungle V) (v : V) (seen : List V) (closed : SeenClosed J seen) :
    SeenClosed J (freshAncestors J (some v) seen ++ seen) := by
  intro p included h ancestor
  rcases List.mem_append.mp included with processed | old
  · have pAncestor := ((freshAncestors_exact J v p seen closed).mp processed).2
    have hAncestor := ancestor_trans ancestor pAncestor
    by_cases visited : h ∈ seen
    · exact List.mem_append_right _ visited
    · exact List.mem_append_left _ ((freshAncestors_exact J v h seen closed).mpr ⟨visited, hAncestor⟩)
  · exact List.mem_append_right _ (closed p old h ancestor)

/-- One seen set is passed through all starting-parent walks. -/
@[expose] def sharedAncestorWalks (J : Jungle V) (starts : List V) (seen : List V) : List V :=
  match starts with
  | [] => []
  | p :: rest =>
    let visited := freshAncestors J (some p) seen
    visited ++ sharedAncestorWalks J rest (visited ++ seen)

theorem sharedAncestorWalks_exact (J : Jungle V) (starts seen : List V) (closed : SeenClosed J seen) (h : V) :
    h ∈ sharedAncestorWalks J starts seen ↔ h ∉ seen ∧ ∃ p, p ∈ starts ∧ J.Anc h p := by
  induction starts generalizing seen with
  | nil => simp [sharedAncestorWalks]
  | cons p rest ih =>
    let visited := freshAncestors J (some p) seen
    have nextClosed : SeenClosed J (visited ++ seen) := freshAncestors_closed J p seen closed
    rw [sharedAncestorWalks, List.mem_append, ih _ nextClosed]
    constructor
    · rintro (first | ⟨fresh, q, included, ancestor⟩)
      · have exactFirst := (freshAncestors_exact J p h seen closed).mp first
        exact ⟨exactFirst.1, p, List.mem_cons_self, exactFirst.2⟩
      · exact ⟨fun old => fresh (List.mem_append_right _ old), q,
          List.mem_cons_of_mem p included, ancestor⟩
    · rintro ⟨fresh, q, included, ancestor⟩
      by_cases first : h ∈ visited
      · exact Or.inl first
      · have nextFresh : h ∉ visited ++ seen := by simp only [List.mem_append]; exact fun included => included.elim first fresh
        rcases List.mem_cons.mp included with same | later
        · subst q
          exact False.elim (first ((freshAncestors_exact J p h seen closed).mpr ⟨fresh, ancestor⟩))
        · exact Or.inr ⟨nextFresh, q, later, ancestor⟩

theorem sharedAncestorWalks_nodup (J : Jungle V) (starts seen : List V) (closed : SeenClosed J seen) :
    (sharedAncestorWalks J starts seen).Nodup := by
  induction starts generalizing seen with
  | nil => exact List.nodup_nil
  | cons p rest ih =>
    rw [sharedAncestorWalks]
    apply List.nodup_append.mpr
    refine ⟨freshAncestors_nodup J (some p) seen,
      ih _ (freshAncestors_closed J p seen closed), ?_⟩
    intro h first q later equal
    subst q
    have fresh := ((sharedAncestorWalks_exact J rest (freshAncestors J (some p) seen ++ seen)
      (freshAncestors_closed J p seen closed) h).mp later).1
    exact fresh (List.mem_append_left _ first)

/-- Exactly the real parents outside moved; roots contribute no starting vertex. -/
@[expose] def reattachmentParents (J : Jungle V) (vertices moved : List V) : List V :=
  vertices.filter (fun p => decide (p ∉ moved ∧ ∃ v, v ∈ moved ∧ J.parent v = some p))

theorem reattachmentParents_mem (J : Jungle V) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (p : V) :
    p ∈ reattachmentParents J vertices moved ↔ p ∉ moved ∧ ∃ v, v ∈ moved ∧ J.parent v = some p := by
  simp [reattachmentParents, registered p]

@[expose] def reattachmentCandidates (J : Jungle V) (vertices moved : List V) : List V :=
  sharedAncestorWalks J (reattachmentParents J vertices moved) []

theorem reattachmentCandidates_exact (J : Jungle V) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (h : V) :
    h ∈ reattachmentCandidates J vertices moved ↔
      ∃ v p, v ∈ moved ∧ J.parent v = some p ∧ p ∉ moved ∧ J.Anc h p := by
  have emptyClosed : SeenClosed J [] := by intro v absent; exact False.elim (List.not_mem_nil absent)
  rw [reattachmentCandidates, sharedAncestorWalks_exact J _ [] emptyClosed]
  simp only [List.not_mem_nil, not_false_eq_true, true_and, reattachmentParents_mem J vertices moved registered]
  constructor
  · rintro ⟨p, ⟨outside, v, included, link⟩, ancestor⟩
    exact ⟨v, p, included, link, outside, ancestor⟩
  · rintro ⟨v, p, included, link, outside, ancestor⟩
    exact ⟨p, ⟨outside, v, included, link⟩, ancestor⟩

theorem reattachmentCandidates_nodup (J : Jungle V) (vertices moved : List V) :
    (reattachmentCandidates J vertices moved).Nodup := by
  apply sharedAncestorWalks_nodup
  intro v absent
  exact False.elim (List.not_mem_nil absent)

/-- The boundary-crossing lemma places every gained outside header in phase b. -/
theorem moved_ancestor_candidate (J : Jungle V) (vertices moved : List V) (registered : ∀ v, v ∈ vertices)
    (h z : V) (outside : h ∉ moved) (included : z ∈ moved) (ancestor : J.Anc h z) :
    h ∈ reattachmentCandidates J vertices moved := by
  obtain ⟨v, p, movedV, link, outsideP, above⟩ :=
    moved_ancestor_reattachment J (fun v => v ∈ moved) h z outside included ancestor
  exact (reattachmentCandidates_exact J vertices moved registered h).mpr ⟨v, p, movedV, link, outsideP, above⟩

end LNF.Reducible