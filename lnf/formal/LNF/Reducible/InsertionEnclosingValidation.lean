module

public import LNF.Reducible.InsertionEnclosingPairEntries
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Actual accepted validation supplies current natural returns without HU.
The real target read, adopted TREE link and ordinary inserted pair derive
the enclosing source's seed return. Both accepting enclosing branches remain
proper/current-returning from literal program success, not a current oracle.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- An ACTUAL accepted dynamic collection with current-natural seeds has
only current-natural body keys. Validation supplies each actual raw read's
allowed lifted key; HU is not needed once that real validation has passed. -/
theorem dynamic_collected_natural_of_validation (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (seeds : V → Bool)
    (seedNatural : ∀ key, seeds key = true → NaturalMembers I head key) {body : List V}
    (collected : collectValidate (dynamicCollection I headers overlay proper head seeds) = some body)
    {key : V} (included : key ∈ body) : NaturalMembers I head key := by
  let C := dynamicCollection I headers overlay proper head seeds
  have validation := (collect_success C registered body).mp collected
  have closureNatural : ∀ v, PredClosure (fun k w => expand C k w = true) (fun k => seeds k = true) v →
      NaturalMembers I head v := by
    intro v closure
    induction closure with
    | seed selected => exact seedNatural _ selected
    | @pred k v expansion previous ih =>
      obtain ⟨read, _, _⟩ := (expand_iff C k v).mp expansion
      obtain ⟨rawSource, _, raw, lifted⟩ := (liftedRead_iff C k v).mp read
      have member : v ∈ body := (collected_body_exact C registered collected v).mpr previous
      have allowed := validation.2.2 v member rawSource raw
      rw [lifted] at allowed
      exact dynamic_expand_natural I valid headers overlay proper head seeds k v expansion allowed ih
  exact closureNatural key ((collected_body_exact C registered collected key).mp included)

/-- The ACTUAL repair target read derives a current natural return for
source at its read header (or the header IS source), without current HU.
Proper TREE ancestry puts source below this header; its actual ordinary
edge to the returning target supplies the inside return. -/
theorem insertion_rehangRepair_target_entry_of_success (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    ∀ head, effectiveHeaders state.headers result.overlay.heads target = some head →
      head = source ∨ NaturalMembers current head source := by
  have proper := rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents success
  have returned := insertion_rehangRepair_current_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents (single_insertion_edge_superset old current source target single) success
  intro head read
  by_cases same : head = source
  · exact Or.inl same
  · have good := proper target head read
    have above := real_tree_proper_ancestor_parent current.jungle adopted good.1 good.2
    have targetNatural := returned target head read
    have edge : current.edge source target = true := by
      rw [single source target, if_pos ⟨rfl, rfl⟩]
    exact Or.inr ⟨Ne.symm same, above,
      reach_trans (reach_edge ⟨above, targetNatural.2.1, edge⟩) targetNatural.2.2⟩

/-- Every ACTUAL accepting enclosing phase preserves proper current
links and current inside returns from its natural source/header entry.
The positive branch uses its PASSED raw validation; HU, a wanted body,
accepted current oracle and correctly reconstructed output are not inputs. -/
theorem insertionEnclosingStages_validated_links (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target : V)
    (returned : OldReturnLinks I I headers overlay)
    (targetEntry : ∀ head, effectiveHeaders headers overlay.heads target = some head →
      head = source ∨ NaturalMembers I head source) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    ProperEffective I.jungle headers after ∧ OldReturnLinks I I headers after := by
  cases read : effectiveHeaders headers overlay.heads target with
  | none =>
    have unchanged := insertionEnclosingStages_none I headers overlay proper source target read
    have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
    subst after
    exact ⟨proper, returned⟩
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
        cases collected : collectValidate (dynamicCollection I headers overlay proper head (fun v => decide (v = key))) with
        | none =>
          have rejected := insertionEnclosingStages_rejected I headers overlay proper source target head read guarded collected
          rw [rejected] at completed
          contradiction
        | some body =>
          have executed := insertionEnclosingStages_collected I headers overlay proper source target head read guarded collected
          have same : writeBody overlay head body = after := Option.some.inj (executed.symm.trans completed)
          subst after
          have bodyNatural : ∀ v, v ∈ body → NaturalMembers I head v := by
            intro v included
            exact dynamic_collected_natural_of_validation I valid registered headers overlay proper head
              (fun v => decide (v = key)) seedNatural collected included
          exact ⟨natural_body_write_proper I headers overlay proper head body bodyNatural,
            natural_body_write_current_return_links I headers overlay returned head body bodyNatural⟩
    · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
        rw [insertionEnclosingStages, read]
        dsimp only
        exact if_neg guarded
      have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
      subst after
      exact ⟨proper, returned⟩

/-- The ACTUAL repair and accepting enclosing extension supply every
seed-entry/validation condition for proper current links and return paths.
No current HU or accepted current collapse is supplied; the literal target
read, adopted TREE edge and exact insertion derive the source entry. -/
theorem insertion_rehangRepair_enclosing_validated_links (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result)
    {after : Overlay V}
    (completed : insertionEnclosingStages current state.headers result.overlay
      (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents success)
      source target = some after) :
    ProperEffective current.jungle state.headers after ∧ OldReturnLinks current current state.headers after := by
  have returned := insertion_rehangRepair_current_return_links old current oldValid valid oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents (single_insertion_edge_superset old current source target single) success
  have targetEntry := insertion_rehangRepair_target_entry_of_success old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success
  exact insertionEnclosingStages_validated_links current valid registered state.headers result.overlay _ source target returned targetEntry completed

end LNF.Reducible
