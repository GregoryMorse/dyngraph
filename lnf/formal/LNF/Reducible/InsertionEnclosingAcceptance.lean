module

public import LNF.Reducible.NaturalSeedCollection
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
All literal post-repair enclosing branches accept under primitive current
HU. The actual TREE target read derives every required seed condition.
This proves acceptance/properness/current returns, not earlier-family R1.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- A proper current climb of an inside-loop returning source gives a
natural singleton seed whenever the literal guard excludes the header. -/
theorem findLoopHeadOverlay_natural_seed (I : CollapseInputs V) (valid : ValidInput I)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (source head : V) (natural : NaturalMembers I head source)
    (different : findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) source head ≠ head) :
    NaturalMembers I head (findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) source head) := by
  have above := repair_lift_ancestor I headers overlay proper head source
  have below := findLoopHeadOverlay_of_subtree I headers overlay proper source head natural.2.1
  have tree := tree_path_inside (configurationOfInput I valid) below above
  exact ⟨different, below, reach_trans tree natural.2.2⟩

/-- Every literal enclosing phase accepts, remains proper and retains all
current-return links under HU, given the real source/header entry fact.
The actual whole-repair wrapper below DERIVES that fact for every read. -/
theorem insertionEnclosingStages_hu_accepts (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (hu : HUreducible (collapseGraph I) none)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (source target : V) (returned : OldReturnLinks I I headers overlay)
    (targetEntry : ∀ head, effectiveHeaders headers overlay.heads target = some head →
      head = source ∨ NaturalMembers I head source) :
    ∃ after, insertionEnclosingStages I headers overlay proper source target = some after ∧
      ProperEffective I.jungle headers after ∧ OldReturnLinks I I headers after := by
  cases read : effectiveHeaders headers overlay.heads target with
  | none =>
    exact ⟨overlay, insertionEnclosingStages_none I headers overlay proper source target read, proper, returned⟩
  | some head =>
    let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
    by_cases guarded : key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head
    · rcases targetEntry head read with same | sourceNatural
      · subst head
        have sameKey : key = source := findLoopHead_at_own_header I.jungle _ _
          (fun v p edge => (proper v p edge).1) source
        exact False.elim (guarded.1 sameKey)
      · have keyNatural := findLoopHeadOverlay_natural_seed I valid headers overlay proper source head sourceNatural guarded.1
        have seedNatural : ∀ v, decide (v = key) = true → NaturalMembers I head v := by
          intro v selected
          have same : v = key := of_decide_eq_true selected
          subst v
          exact keyNatural
        obtain ⟨body, collected⟩ := dynamic_collect_hu_accepts I valid registered hu headers overlay proper head
          (fun v => decide (v = key)) seedNatural
        have bodyNatural : ∀ v, v ∈ body → NaturalMembers I head v := by
          intro v included
          exact dynamic_collected_natural_under_hu I valid registered hu headers overlay proper head
            (fun v => decide (v = key)) seedNatural collected included
        exact ⟨writeBody overlay head body,
          insertionEnclosingStages_collected I headers overlay proper source target head read guarded collected,
          natural_body_write_proper I headers overlay proper head body bodyNatural,
          natural_body_write_current_return_links I headers overlay returned head body bodyNatural⟩
    · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
        rw [insertionEnclosingStages, read]
        dsimp only
        exact if_neg guarded
      exact ⟨overlay, unchanged, proper, returned⟩

/-- The ACTUAL whole adopting repair supplies every condition for all
post-repair enclosing branches: no wanted header, accepted enclosing run,
seed certificate or current static oracle is supplied by the caller. -/
theorem insertion_rehangRepair_enclosing_hu_accepts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let proper := rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents success
    ∃ after, insertionEnclosingStages current state.headers result.overlay proper source target = some after ∧
      ProperEffective current.jungle state.headers after ∧ OldReturnLinks current current state.headers after := by
  dsimp only
  have returned := insertion_rehangRepair_current_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents (single_insertion_edge_superset old current source target single) success
  apply insertionEnclosingStages_hu_accepts current valid registered hu state.headers result.overlay _ source target returned
  intro head read
  by_cases same : head = source
  · exact Or.inl same
  · exact Or.inr (insertion_rehangRepair_target_earlier_natural old current oldValid valid oldRegistered oldUnique registered
      state forest moved source target adopted subtree parents single hu success head read same).2.2.1

/-- Primitive current HU DERIVES actual successful whole repair and literal
enclosing executions, in every target-read/guard branch. Properness and
current returns hold for the produced final forest-phase overlay. -/
theorem insertion_rehangRepair_enclosing_hu_total (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) :
    ∃ result, rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result ∧
      ∃ proper : ProperEffective current.jungle state.headers result.overlay,
        ∃ after, insertionEnclosingStages current state.headers result.overlay proper source target = some after ∧
          ProperEffective current.jungle state.headers after ∧ OldReturnLinks current current state.headers after := by
  obtain ⟨result, success⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents hu
  exact ⟨result, success, rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents success,
    insertion_rehangRepair_enclosing_hu_accepts old current oldValid valid oldRegistered oldUnique registered state forest moved
      source target adopted subtree parents single hu success⟩

/-- Any actual post-repair enclosing rejection certifies non-HU current
input. Only graph primitives, old R1 and actual repair execution are inputs. -/
theorem insertion_rehangRepair_enclosing_rejection_not_hu (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result)
    (rejected : insertionEnclosingStages current state.headers result.overlay
      (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents success)
      source target = none) : ¬ HUreducible (collapseGraph current) none := by
  intro hu
  obtain ⟨after, executed, _, _⟩ := insertion_rehangRepair_enclosing_hu_accepts old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu success
  rw [rejected] at executed
  contradiction

/-- Every inherited member after an actual accepting enclosing phase has
a current inside-subtree return under primitive HU. This is an upper bound,
not completeness of earlier families or full caller R1. -/
theorem insertion_rehangRepair_enclosing_member_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result)
    {after : Overlay V}
    (completed : insertionEnclosingStages current state.headers result.overlay
      (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents success)
      source target = some after) {head v : V}
    (member : TransitiveMembers (effectiveHeaders state.headers after.heads) head v) : NaturalMembers current head v := by
  obtain ⟨actual, executed, _, returned⟩ := insertion_rehangRepair_enclosing_hu_accepts old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu success
  have same : actual = after := Option.some.inj (executed.symm.trans completed)
  subst actual
  exact transitive_members_natural_of_links current _ returned member

end LNF.Reducible
