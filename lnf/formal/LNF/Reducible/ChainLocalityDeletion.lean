module

public import LNF.Reducible.DeletionNonTreeFrame
import LNF.Reducible.ChainLocality

public section

/-!
L14 second pass (paper claim `red:prop:local`, clause (i), deletion side): the sharper locality of the
fixed-jungle (non-tree) deletion branches.  The existing frame gives an existential touched set; here
it is located by **old header on the endpoint chains**.  Every vertex whose header changes had the
selected header `head` as its old header, and `head` is a header-ancestor (inclusive) of the source or
of the target; the only type that changes is the type of `head` (or of the source for a self-edge).
The sharp form is "old header on the chain", not "new header on the chain": released vertices are
re-pointed to their new, possibly off-chain, headers.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The normal branch only rewrites the headers of the vertices whose old header was `head`. -/
theorem executeSourceDeletionMaintainedFixedNormal_header_head (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head) (v : V)
    (changed : (executeSourceDeletionMaintainedFixedNormal I valid registered head state remaining proper guarded).headers v
      ≠ state.headers v) :
    state.headers v = some head := by
  unfold executeSourceDeletionMaintainedFixedNormal at changed
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  let shape := initializeDeletionAscent_shape I query head state.headers remaining proper guarded
  let ascent := executeDeletionAscent I registered query head head initial shape
  let releaseShape := executeDeletionAscent_release_shape I registered query head head initial shape
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
  by_cases same : ascent.destination = some head
  · have retained : ascent.state = initial := deletionAscentRun_same_head_state shape run same
    have frame : (deletionReleaseStateOfSweep ascent.state).headers = state.headers := by rw [retained]; rfl
    dsimp only at changed
    rw [dif_pos same] at changed
    simp only [executeDeletionReleaseSameHead_headers] at changed
    exact absurd rfl changed
  · obtain ⟨trace, release, _⟩ := executeDeletionRelease_run I registered query head ascent.destination ascent.state.body
      (executeDeletionAscent_release_destination I registered query head head initial shape) same
      (deletionReleaseStateOfSweep ascent.state) releaseShape
    by_cases headed : state.headers v = some head
    · exact headed
    · exfalso
      have result := deletionAscentReleaseRun_nonhead_header_frame shape run release v headed
      dsimp only at changed
      rw [dif_neg same] at changed
      exact changed result

/-- Where the selected header sits: a header-ancestor (inclusive) of the source or of the target. -/
theorem chooseDeletionHeader_on_chain (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (backCross : Bool) (head : V) (remaining : List V)
    (selected : chooseDeletionHeader J headers strict source target backCross = some (head, remaining)) :
    Reach (HeaderEdge headers) head source ∨ Reach (HeaderEdge headers) head target := by
  unfold chooseDeletionHeader at selected
  by_cases cross : backCross = true
  · rw [if_pos cross] at selected
    cases outcome : firstAncestorHeader J headers strict source target with
    | none => simp [outcome] at selected
    | some found =>
      simp only [outcome, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨rfl, _⟩ := selected
      exact Or.inr (transitive_members_reach (firstAncestorHeader_found J headers strict source target _ outcome).1)
  · rw [if_neg cross] at selected
    by_cases sp : headers source = some target
    · rw [if_pos sp] at selected
      simp only [Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨rfl, _⟩ := selected
      exact Or.inl (reach_edge sp)
    · rw [if_neg sp] at selected
      by_cases tp : headers target = some source
      · rw [if_pos tp] at selected
        simp only [Option.some.injEq, Prod.mk.injEq] at selected
        obtain ⟨rfl, _⟩ := selected
        exact Or.inl Reach.refl
      · rw [if_neg tp] at selected
        cases outcome : nearestCommonHeader J headers strict source target with
        | none => simp [outcome] at selected
        | some found =>
          simp only [outcome, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
          obtain ⟨rfl, _⟩ := selected
          exact Or.inl (nearestCommonHeader_found J headers strict source target _ outcome).1

/-- The self-edge deletion branch never rewrites a header. -/
theorem maintainSelfEdge_false_headers (state : MaintainedState V) (x v : V) :
    (maintainSelfEdge state x false).headers v = state.headers v := by
  show (removeSelf state x).headers v = state.headers v
  unfold removeSelf
  split
  · exact congrFun (setLoopType_header_frame state x .nonheader) v
  · rfl

/-- **prop:local (i), non-tree deletions, sharp form.**  Every vertex whose header changes had an old
header `head` that is a header-ancestor of the source or of the target; every vertex whose type changes
is that `head`, or (self-edge) the source. -/
theorem deletion_nontree_chain_locality (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (source target : V) (edge : I.edge source target = true) (notTree : ¬ I.jungle.realTreeEdge source target) (v : V) :
    let final := executeSourceDeletionMaintainedNonTree I valid registered unique state invariant source target edge notTree
    (final.headers v ≠ state.headers v → ∃ head, state.headers v = some head ∧
      (Reach (HeaderEdge state.headers) head source ∨ Reach (HeaderEdge state.headers) head target)) ∧
    (final.types v ≠ state.types v → v = source ∨ ∃ head, v = head ∧
      (Reach (HeaderEdge state.headers) head source ∨ Reach (HeaderEdge state.headers) head target)) := by
  dsimp only
  unfold executeSourceDeletionMaintainedNonTree
  split
  · rename_i same
    refine ⟨fun changed => ?_, fun changed => ?_⟩
    · exact absurd (maintainSelfEdge_false_headers state source v) changed
    · by_cases eq : v = source
      · exact Or.inl eq
      · exact absurd (maintainSelfEdge_false_frame state source v eq).2 changed
  · split
    · exact ⟨fun c => absurd rfl c, fun c => absurd rfl c⟩
    · rename_i same forward
      unfold executeSourceDeletionMaintainedFixed
      split
      · exact ⟨fun c => absurd rfl c, fun c => absurd rfl c⟩
      · rename_i head remaining selected
        have chain := chooseDeletionHeader_on_chain _ _ _ _ _ _ _ _ selected
        refine ⟨fun changed => ⟨head, ?_, chain⟩, fun changed => Or.inr ⟨head, ?_, chain⟩⟩
        · dsimp only at changed
          exact executeSourceDeletionMaintainedFixedNormal_header_head (withBackEdge I source target false)
            (withEdge_remove_non_tree_valid I valid source target notTree) registered head state remaining _ _ v changed
        · dsimp only at changed
          by_cases eq : v = head
          · exact eq
          · exact absurd ((executeSourceDeletionMaintainedFixedNormal_frame
              (withBackEdge I source target false) (withEdge_remove_non_tree_valid I valid source target notTree) registered head
              state remaining _ _).1 v eq) changed

end LNF.Reducible
