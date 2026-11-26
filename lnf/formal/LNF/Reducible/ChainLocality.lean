module

public import LNF.Reducible.InsertionNonTreeFrame

public section

/-!
L14 (paper claim `red:prop:local`, clause (i), insertion side): the sharper locality of the fixed-jungle
(non-tree) insertion branches.  The existing frames give an existential touched set; here the touched
set is located on the **header chains of the endpoints**: every vertex whose header changes is
written to a header on the (old) header chain of the target or source, and every vertex whose type
changes lies on that chain.  Tree-edge insertions and deletions are separate residuals.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- `h` lies on the header chain of `z` (the vertex itself included). -/
inductive OnChain (headers : V → Option V) (z : V) : V → Prop
  | here : OnChain headers z z
  | step {a b : V} : OnChain headers z a → headers a = some b → OnChain headers z b

theorem commitBackDelta_changes (I : CollapseInputs V) (state : MaintainedState V) (head : V)
    (body : List V) (v : V) :
    ((commitBackDelta I state head body).headers v ≠ state.headers v →
      (commitBackDelta I state head body).headers v = some head) ∧
    ((commitBackDelta I state head body).types v ≠ state.types v → v = head) := by
  constructor
  · intro changed
    by_cases member : v ∈ body
    · rw [commitBackDelta_eq]
      show (if v ∈ body then some head else (promoteHeader state head).headers v) = some head
      rw [if_pos member]
    · exact absurd (commitBackDelta_frame I state head body v member (by
        intro same; subst same
        rw [commitBackDelta_eq] at changed
        exact changed (by
          show (if v ∈ body then some v else (promoteHeader state v).headers v) = state.headers v
          rw [if_neg member, promoteHeader_header_frame]))).1 changed
  · intro changed
    by_cases same : v = head
    · exact same
    · exact absurd (commitBackDelta_frame I state head body v (by
        intro member
        rw [commitBackDelta_eq] at changed
        exact changed (promoteHeader_type_frame state head v same)) same).2 changed

theorem insertSelf_headers (state : MaintainedState V) (h : V) :
    (insertSelf state h).headers = state.headers := by
  unfold insertSelf
  split <;> rfl

theorem insertBackMaintained_commit (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source head : V) {result : MaintainedState V}
    (executed : insertBackMaintained I registered unique state forest source head = some result) :
    result = state ∨ ∃ body, result = commitBackDelta (withBackEdge I source head true) state head body := by
  unfold insertBackMaintained at executed
  dsimp only at executed
  split at executed
  · exact Or.inl (Option.some.inj executed).symm
  · rw [Option.map_eq_some_iff] at executed
    obtain ⟨body, _, eq⟩ := executed
    exact Or.inr ⟨body, eq.symm⟩

theorem insertCrossMaintained_commit (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) {result : MaintainedState V}
    (executed : insertCrossMaintained I registered unique state forest source target head = some result) :
    result = state ∨ ∃ body, result = commitBackDelta (withBackEdge I source target true) state head body := by
  unfold insertCrossMaintained at executed
  dsimp only at executed
  split at executed
  · split at executed
    · exact Or.inl (Option.some.inj executed).symm
    · rw [Option.map_eq_some_iff] at executed
      obtain ⟨body, _, eq⟩ := executed
      exact Or.inr ⟨body, eq.symm⟩
  · contradiction

/-- **`prop:local` (i), non-tree insertion.**  Every changed header is written to a header on the old
header chain of the target or source, and every changed type is at a vertex of that chain. -/
theorem insertion_nontree_chain_locality (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target : V) (notTree : ¬ I.jungle.realTreeEdge source target) {result : MaintainedState V}
    (executed : executeSourceInsertionMaintainedNonTree I registered unique state forest source target notTree
      = some result) :
    ∀ v, (result.headers v ≠ state.headers v →
        ∃ h, result.headers v = some h ∧
          (OnChain state.headers target h ∨ OnChain state.headers source h)) ∧
      (result.types v ≠ state.types v →
        OnChain state.headers target v ∨ OnChain state.headers source v) := by
  intro v
  unfold executeSourceInsertionMaintainedNonTree at executed
  split at executed
  · have same : result = insertSelf state source := (Option.some.inj executed).symm
    subst same
    refine ⟨fun changed => absurd (congrFun (insertSelf_headers state source) v) changed, fun changed => ?_⟩
    by_cases is : v = source
    · subst is
      exact Or.inr OnChain.here
    · exact absurd (insertSelf_frame state source v is).2 changed
  · rename_i treeCase
    exact absurd ((classify_tree_iff I.jungle source target).mp treeCase) notTree
  · obtain rfl := insertForwardMaintained_unchanged I state result source target executed
    exact ⟨fun changed => absurd rfl changed, fun changed => absurd rfl changed⟩
  · rcases insertBackMaintained_commit I registered unique state forest source target executed with same | ⟨body, eq⟩
    · subst same
      exact ⟨fun changed => absurd rfl changed, fun changed => absurd rfl changed⟩
    · subst eq
      have ch := commitBackDelta_changes (withBackEdge I source target true) state target body v
      exact ⟨fun changed => ⟨target, ch.1 changed, Or.inl OnChain.here⟩,
        fun changed => by rw [ch.2 changed]; exact Or.inl OnChain.here⟩
  · split at executed
    · obtain rfl := (Option.some.inj executed).symm
      exact ⟨fun changed => absurd rfl changed, fun changed => absurd rfl changed⟩
    · rename_i head link
      rcases insertCrossMaintained_commit I registered unique state forest source target head executed with
        same | ⟨body, eq⟩
      · subst same
        exact ⟨fun changed => absurd rfl changed, fun changed => absurd rfl changed⟩
      · subst eq
        have ch := commitBackDelta_changes (withBackEdge I source target true) state head body v
        have onChain : OnChain state.headers target head := OnChain.step OnChain.here link
        exact ⟨fun changed => ⟨head, ch.1 changed, Or.inl onChain⟩,
          fun changed => by rw [ch.2 changed]; exact Or.inl onChain⟩

end LNF.Reducible
