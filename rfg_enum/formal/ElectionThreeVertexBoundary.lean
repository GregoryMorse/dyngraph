module
public import StrongSourceElections
public import SelectedCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def electionBoundaryGraph (a b : Fin 3) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨ (a = 2 ∧ b = 1)

theorem election_boundary_loopless : ∀ v, ¬ electionBoundaryGraph v v := by
  intro v edge
  unfold electionBoundaryGraph at edge
  rcases edge with ⟨a, b | b⟩ | ⟨a, b | b⟩ | ⟨a, b⟩ <;> omega

theorem election_boundary_strong : Strong electionBoundaryGraph := by
  have into : ∀ a : Fin 3, Reach electionBoundaryGraph a 1 := by
    intro a
    by_cases first : a = 0
    · subst a; exact reach_edge (by unfold electionBoundaryGraph; decide)
    by_cases middle : a = 1
    · subst a; exact Reach.refl
    have last : a = 2 := by apply Fin.ext; omega
    subst a
    exact reach_edge (by unfold electionBoundaryGraph; decide)
  have out : ∀ b : Fin 3, Reach electionBoundaryGraph 1 b := by
    intro b
    by_cases first : b = 0
    · subst b; exact reach_edge (by unfold electionBoundaryGraph; decide)
    by_cases middle : b = 1
    · subst b; exact Reach.refl
    have last : b = 2 := by apply Fin.ext; omega
    subst b
    exact reach_edge (by unfold electionBoundaryGraph; decide)
  exact fun a b => reach_trans (into a) (out b)

def electionBoundaryForward (a b : Fin 3) : Prop :=
  electionBoundaryGraph a b ∧ b ≠ 1

def electionBoundaryRank (v : Fin 3) : Nat := if v = 1 then 0 else if v = 0 then 1 else 2

theorem election_boundary_forward_rank : ∀ a b : Fin 3,
    electionBoundaryForward a b → electionBoundaryRank a < electionBoundaryRank b := by
  unfold electionBoundaryForward electionBoundaryGraph electionBoundaryRank
  decide

theorem election_boundary_forward_acyclic : Acyclic electionBoundaryForward := by
  have ordered : ∀ {a b}, Reach electionBoundaryForward a b → electionBoundaryRank a ≤ electionBoundaryRank b := by
    intro a b path
    induction path with
    | refl => exact Nat.le_refl _
    | @tail p q _ edge ih => exact Nat.le_trans ih (Nat.le_of_lt (election_boundary_forward_rank p q edge))
  intro a b edge back
  have first := election_boundary_forward_rank a b edge
  have second := ordered back
  omega

theorem election_boundary_valid_at_one : T1T2Collapse electionBoundaryGraph 1 := by
  apply (finite_collapse_iff_hu (finListing 3).elements (finListing 3).complete
    (fun v => election_boundary_strong 1 v)).mpr
  refine ⟨electionBoundaryForward, fun _ _ edge => edge.1, election_boundary_forward_acyclic, ?_⟩
  intro a b edge absent
  by_cases same : b = 1
  · exact Or.inl same
  · exact False.elim (absent ⟨edge, same⟩)

theorem election_boundary_invalid_at_zero : ¬ T1T2Collapse electionBoundaryGraph 0 := by
  intro collapsed
  have cycle : SimpleCycle electionBoundaryGraph 1 [1, 2] :=
    ⟨.cons (by unfold electionBoundaryGraph; decide)
      (.cons (by unfold electionBoundaryGraph; decide) .nil), by decide, by decide⟩
  obtain ⟨d, member, dominates⟩ := hu_has_cycle_headers (collapse_hu collapsed) 1 [1, 2] cycle
  have choice : d = 1 ∨ d = 2 := by simpa using member
  rcases choice with same | same
  · subst d
    have impossible := dominates 2 (by simp)
    rcases impossible with same | same | noPath
    · exact (by decide : (1 : Fin 3) ≠ 0) same
    · exact (by decide : (1 : Fin 3) ≠ 2) same
    · exact noPath (reach_edge (by unfold deleteVertex electionBoundaryGraph; decide))
  · subst d
    have impossible := dominates 1 (by simp)
    rcases impossible with same | same | noPath
    · exact (by decide : (2 : Fin 3) ≠ 0) same
    · exact (by decide : (2 : Fin 3) ≠ 1) same
    · exact noPath (reach_edge (by unfold deleteVertex electionBoundaryGraph; decide))

theorem election_first_difference_at_three :
    SomeElectionReducible electionBoundaryGraph ∧ ¬ EveryElectionReducible electionBoundaryGraph := by
  constructor
  · exact (strong_some_election_iff (finListing 3) electionBoundaryGraph election_boundary_strong
      ⟨0⟩).mpr ⟨1, election_boundary_valid_at_one⟩
  · intro all
    exact election_boundary_invalid_at_zero
      ((strong_every_election_iff (finListing 3) electionBoundaryGraph election_boundary_strong).mp all 0)

theorem election_no_difference_below_three (n : Nat) (small : n < 3) (E : Fin n → Fin n → Prop) :
    SomeElectionReducible E ↔ EveryElectionReducible E := by
  apply small_some_every_election_iff (finListing n) _ E
  rw [fin_listing_length]
  omega

end ReducibleFlow.Formal

