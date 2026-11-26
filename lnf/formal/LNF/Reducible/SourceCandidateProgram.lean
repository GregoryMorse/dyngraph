module

public import LNF.Reducible.SourceRootProgram

public section

/-! Literal set(moved) union affected and the sort-key API boundary.
Every legal reverse-preorder sort of the constructed set has the SAME
canonical sequence. No alternate sorting implementation/runtime is used:
the Python sort API's semantic representation is explicit, and its internal
comparison/table/allocation costs remain separate obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceCandidateSet (moved affected : List V) : List V :=
  sourcePreparationSetAdds affected (sourcePreparationSetAdds moved [])

theorem sourceCandidateSet_mem (moved affected : List V) (node : V) :
    node ∈ sourceCandidateSet moved affected ↔ node ∈ moved ∨ node ∈ affected := by
  simp only [sourceCandidateSet, sourcePreparationSetAdds_mem, List.not_mem_nil, false_or]

theorem sourceCandidateSet_nodup (moved affected : List V) : (sourceCandidateSet moved affected).Nodup :=
  sourcePreparationSetAdds_nodup _ affected (sourcePreparationSetAdds_nodup [] moved List.nodup_nil)

theorem sourceCandidateSet_length (vertices moved affected : List V) (registered : ∀ node, node ∈ vertices) :
    (sourceCandidateSet moved affected).length ≤ vertices.length :=
  (sourceCandidateSet_nodup moved affected).length_le_of_subset (fun node _ => registered node)

/-- Semantic representation of Python sorted(..., key=pre, reverse=True).
This contract concerns the builtin API result, not the full repair output
or an assumed sort-time bound. -/
@[expose] def SourceReverseSortRepresentation (J : Jungle V) (input output : List V) : Prop :=
  output.Perm input ∧ output.Pairwise (fun a b => J.pre (some b) ≤ J.pre (some a))

theorem sourceCandidateSorted_value (J : Jungle V) (vertices moved affected input output : List V)
    (registered : ∀ node, node ∈ vertices) (unique : vertices.Nodup)
    (enumeration : input.Perm (sourceCandidateSet moved affected))
    (sorting : SourceReverseSortRepresentation J input output) :
    output = recomputeCandidates J vertices moved affected := by
  have outputUnique : output.Nodup := (sorting.1.trans enumeration).nodup_iff.mpr (sourceCandidateSet_nodup moved affected)
  have same : output.Perm (recomputeCandidates J vertices moved affected) := by
    apply (List.perm_ext_iff_of_nodup outputUnique (recomputeCandidates_nodup J vertices moved affected unique)).mpr
    intro node
    rw [(sorting.1.trans enumeration).mem_iff, sourceCandidateSet_mem, recomputeCandidates_mem J vertices moved affected registered]
  apply List.Perm.eq_of_pairwise (le := fun a b => J.pre (some b) ≤ J.pre (some a))
    (fun a b _ _ forward backward => Option.some.inj (J.pre_injective (some a) (some b) (by omega)))
    sorting.2 ((recomputeCandidates_order J vertices moved affected unique).imp (fun smaller => Nat.le_of_lt smaller)) same

inductive SourceCandidateEvent (V : Type u) where
  | copyMoved : SourceCandidateEvent V
  | movedItem : V → SourceCandidateEvent V
  | unionAffected : SourceCandidateEvent V
  | affectedItem : V → SourceCandidateEvent V
  | declareKey : SourceCandidateEvent V
  | sortCall : SourceCandidateEvent V
  | keyCall : V → SourceCandidateEvent V
  | intervalRead : V → SourceCandidateEvent V
  | preorderIndex : SourceCandidateEvent V
  | keyReturn : SourceCandidateEvent V
  | sortReturn : SourceCandidateEvent V

@[expose] def sourceCandidateKeyEvents (node : V) : List (SourceCandidateEvent V) :=
  [.keyCall node, .intervalRead node, .preorderIndex, .keyReturn]

@[expose] def sourceCandidateProgram (moved affected input output : List V) : List V × List (SourceCandidateEvent V) :=
  (output, [.copyMoved] ++ moved.map .movedItem ++ [.unionAffected] ++ affected.map .affectedItem ++
    [.declareKey, .sortCall] ++ input.flatMap sourceCandidateKeyEvents ++ [.sortReturn])

theorem sourceCandidateKeyEvents_length (input : List V) :
    (input.flatMap sourceCandidateKeyEvents).length = 4 * input.length := by
  induction input with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.flatMap_cons, sourceCandidateKeyEvents, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem sourceCandidateProgram_work (moved affected input output : List V) :
    (sourceCandidateProgram moved affected input output).2.length = 5 + moved.length + affected.length + 4 * input.length := by
  simp only [sourceCandidateProgram, List.length_append, List.length_map, List.length_cons, List.length_nil,
    sourceCandidateKeyEvents_length]
  omega

theorem sourcePreparedCandidateProgram_value (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (input output : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected))
    (sorting : SourceReverseSortRepresentation current.jungle input output) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    (sourceCandidateProgram moved prepared.affected input output).1 =
      recomputeCandidates current.jungle old.vertices moved
        (affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved) := by
  dsimp only
  simp only [sourceCandidateProgram]
  rw [sourceCandidateSorted_value current.jungle old.vertices moved _ input output oldRegistered oldUnique enumeration sorting]
  have affected := (sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).1
  unfold recomputeCandidates
  simp only [affected.mem_iff]

theorem sourcePreparedCandidateProgram_work (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (input output : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected)) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    (sourceCandidateProgram moved prepared.affected input output).2.length ≤ 5 + moved.length + 5 * old.vertices.length := by
  dsimp only
  have affected := (sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).1
  have affectedLength := affected.length_eq
  have count := (affectedSet_nodup old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldUnique).length_le_of_subset
    (fun node _ => oldRegistered node)
  have keysBound := sourceCandidateSet_length old.vertices moved
    (sourcePreparationProgram old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected oldRegistered
  have inputLength := enumeration.length_eq
  rw [sourceCandidateProgram_work]
  omega

end LNF.Reducible
