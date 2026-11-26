module

import LNF.Reducible.CrossCommit
public import LNF.Reducible.InsertionNonTreeDriver

public section

/-! Locality of change for the fixed-jungle (non-tree-edge) insertion branches
(`prop:local`): every vertex outside the one captured delta set keeps both
its header and its type, for every edge class the dispatch can take. This
is purely definitional for self/forward/back/cross (no oracle correctness
needed): `commitBackDelta`'s commit only writes the delta's headers via
`writeHeaders`, and leaves types untouched except at the promoted header. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- `commitBackDelta`'s commit is definitionally local: outside the delta and
the promoted header, both fields are untouched. Used by both the back and
cross branches (`insertBackMaintained`, `insertCrossMaintained`), which
differ only in which edge and header feed the same commit. -/
theorem commitBackDelta_frame (I : CollapseInputs V) (state : MaintainedState V) (head : V)
    (body : List V) (v : V) (notBody : v ∉ body) (notHead : v ≠ head) :
    (commitBackDelta I state head body).headers v = state.headers v ∧
    (commitBackDelta I state head body).types v = state.types v := by
  rw [commitBackDelta_eq]
  refine ⟨?_, ?_⟩
  · show (if v ∈ body then some head else (promoteHeader state head).headers v) = state.headers v
    rw [if_neg notBody, promoteHeader_header_frame]
  · exact promoteHeader_type_frame state head v notHead

/-- The self-edge branch (`insertSelf`): headers are completely untouched, and
type moves only at the vertex itself. -/
theorem insertSelf_frame (state : MaintainedState V) (h v : V) (notv : v ≠ h) :
    (insertSelf state h).headers v = state.headers v ∧ (insertSelf state h).types v = state.types v := by
  unfold insertSelf
  split
  · exact ⟨congrFun (setLoopType_header_frame state h .self) v, setLoopType_type_frame state h v .self notv⟩
  · exact ⟨rfl, rfl⟩

/-- The back branch (`insertBackMaintained`): either it is a literal no-op
(the early-return guard fires, so every field is untouched), or it commits
one delta, outside of which (and off the header itself) both fields are
untouched. -/
theorem insertBackMaintained_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) {result : MaintainedState V}
    (executed : insertBackMaintained I registered unique state forest source head = some result) :
    result = state ∨
      ∃ body, (collectValidate (maintainedBackSourceCollection I registered unique state forest source head)
          = some body) ∧
        ∀ v, v ∉ body → v ≠ head → result.headers v = state.headers v ∧ result.types v = state.types v := by
  unfold insertBackMaintained at executed
  dsimp only at executed
  split at executed
  · exact Or.inl (Option.some.inj executed).symm
  · rename_i hguard
    rw [Option.map_eq_some_iff] at executed
    obtain ⟨body, collected, eq⟩ := executed
    exact Or.inr ⟨body, collected, fun v notBody notHead => eq ▸ commitBackDelta_frame _ state head body v notBody notHead⟩

/-- The cross branch (`insertCrossMaintained`): either a literal no-op (the
ancestry guard fails, or the early-return guard fires), or it commits one
delta through the same `commitBackDelta`, with the same frame. -/
theorem insertCrossMaintained_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) {result : MaintainedState V}
    (executed : insertCrossMaintained I registered unique state forest source target head = some result) :
    result = state ∨
      ∃ body, (collectValidate (maintainedCrossSourceCollection I registered unique state forest source target head)
          = some body) ∧
        ∀ v, v ∉ body → v ≠ head → result.headers v = state.headers v ∧ result.types v = state.types v := by
  unfold insertCrossMaintained at executed
  dsimp only at executed
  split at executed
  · split at executed
    · exact Or.inl (Option.some.inj executed).symm
    · rw [Option.map_eq_some_iff] at executed
      obtain ⟨body, collected, eq⟩ := executed
      exact Or.inr ⟨body, collected,
        fun v notBody notHead => eq ▸ commitBackDelta_frame _ state head body v notBody notHead⟩
  · contradiction

/-- **prop:local, non-tree-edge insertions.** Every fixed-jungle insertion
branch (self, forward, back, cross) touches at most an explicit finite
set: the inserted self vertex, or a committed delta together with its one
promoted header. Outside that set, both the header and the type are
exactly as before. -/
theorem executeSourceInsertionMaintainedNonTree_frame (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target : V)
    (notTree : ¬ I.jungle.realTreeEdge source target) {result : MaintainedState V}
    (executed : executeSourceInsertionMaintainedNonTree I registered unique state forest source target notTree
      = some result) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v →
      result.headers v = state.headers v ∧ result.types v = state.types v := by
  unfold executeSourceInsertionMaintainedNonTree at executed
  split at executed
  · rename_i selfCase
    refine ⟨fun v => v = source, fun v notv => ?_⟩
    have same : result = insertSelf state source := (Option.some.inj executed).symm
    rw [same]
    exact insertSelf_frame state source v notv
  · rename_i treeCase
    exact absurd ((classify_tree_iff I.jungle source target).mp treeCase) notTree
  · rename_i fwd
    refine ⟨fun _ => False, fun v _ => ?_⟩
    obtain rfl := insertForwardMaintained_unchanged I state result source target executed
    exact ⟨rfl, rfl⟩
  · rename_i back
    rcases insertBackMaintained_frame I registered unique state forest source target executed with
      same | ⟨body, _, frame⟩
    · exact ⟨fun _ => False, fun v _ => by rw [same]; exact ⟨rfl, rfl⟩⟩
    · refine ⟨fun v => v ∈ body ∨ v = target, fun v notv => ?_⟩
      rcases not_or.mp notv with ⟨notBody, notTarget⟩
      exact frame v notBody notTarget
  · rename_i cross
    split at executed
    · rename_i none
      refine ⟨fun _ => False, fun v _ => ?_⟩
      obtain rfl := (Option.some.inj executed).symm
      exact ⟨rfl, rfl⟩
    · rename_i head some_head
      rcases insertCrossMaintained_frame I registered unique state forest source target head executed with
        same | ⟨body, _, frame⟩
      · exact ⟨fun _ => False, fun v _ => by rw [same]; exact ⟨rfl, rfl⟩⟩
      · refine ⟨fun v => v ∈ body ∨ v = head, fun v notv => ?_⟩
        rcases not_or.mp notv with ⟨notBody, notHead⟩
        exact frame v notBody notHead

end LNF.Reducible
