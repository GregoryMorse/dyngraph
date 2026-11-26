module

public import LNF.Reducible.DeletionCompleteness

public section

/-! First and last deleted-edge occurrences expose the current prefix/suffix
of every extra repair member. In particular its header is the deleted target
or already lies on that target's actual current and repaired header chains.
The full source dispatcher/reseed/release proof is still a separate job. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- Choose the first deleted-edge occurrence: the prefix uses current edges. -/
theorem deletion_inside_return_first_cases (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (region : V → Prop) {a b : V}
    (walk : Reach (inside (fun x y => old.edge x y = true) region) a b) :
    Reach (inside (fun x y => current.edge x y = true) region) a b ∨
      (Reach (inside (fun x y => current.edge x y = true) region) a source ∧
        inside (fun x y => old.edge x y = true) region source target ∧
        Reach (inside (fun x y => old.edge x y = true) region) target b) := by
  induction walk with
  | refl => exact Or.inl Reach.refl
  | @tail left right history edge ih =>
    rcases ih with survives | ⟨before, deleted, after⟩
    · by_cases removed : left = source ∧ right = target
      · rcases removed with ⟨rfl, rfl⟩
        exact Or.inr ⟨survives, edge, Reach.refl⟩
      · have currentEdge : current.edge left right = true := by
          rw [single, if_neg removed]
          exact edge.2.2
        exact Or.inl (Reach.tail survives ⟨edge.1, edge.2.1, currentEdge⟩)
    · exact Or.inr ⟨before, deleted, Reach.tail after edge⟩

/-- Choose the last deleted-edge occurrence: the suffix uses current edges. -/
theorem deletion_inside_return_last_cases (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (region : V → Prop) {a b : V}
    (walk : Reach (inside (fun x y => old.edge x y = true) region) a b) :
    Reach (inside (fun x y => current.edge x y = true) region) a b ∨
      (Reach (inside (fun x y => old.edge x y = true) region) a source ∧
        inside (fun x y => old.edge x y = true) region source target ∧
        Reach (inside (fun x y => current.edge x y = true) region) target b) := by
  induction walk with
  | refl => exact Or.inl Reach.refl
  | @tail left right history edge ih =>
    by_cases removed : left = source ∧ right = target
    · rcases removed with ⟨rfl, rfl⟩
      exact Or.inr ⟨history, edge, Reach.refl⟩
    · have currentEdge : current.edge left right = true := by
        rw [single, if_neg removed]
        exact edge.2.2
      rcases ih with survives | ⟨before, deleted, after⟩
      · exact Or.inl (Reach.tail survives ⟨edge.1, edge.2.1, currentEdge⟩)
      · exact Or.inr ⟨before, deleted, Reach.tail after ⟨edge.1, edge.2.1, currentEdge⟩⟩

/-- Each actual extra has both a current prefix to x and a current suffix
from y, certified by first/last occurrences within the CURRENT h-subtree. -/
theorem deletion_rehangRepair_extra_current_boundaries (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (unique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {oracle : CollapseState V} (oracleRun : collapse current = some oracle)
    {head v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v)
    (extra : ¬ TransitiveMembers oracle.headers head v) :
    (Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc head)) v source ∧
      inside (fun x y => old.edge x y = true) (current.jungle.Anc head) source target ∧
      Reach (inside (fun x y => old.edge x y = true) (current.jungle.Anc head)) target head) ∧
    (Reach (inside (fun x y => old.edge x y = true) (current.jungle.Anc head)) v source ∧
      inside (fun x y => old.edge x y = true) (current.jungle.Anc head) source target ∧
      Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc head)) target head) := by
  have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents (single_deletion_edge_subset old current source target single) success selfEdge member
  have notCurrent : ¬ Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc head)) v head := by
    intro returned
    exact extra (natural_members_captured current registered unique oracleRun ⟨natural.1, natural.2.1, returned⟩)
  constructor
  · rcases deletion_inside_return_first_cases old current source target single (current.jungle.Anc head) natural.2.2 with survives | used
    · exact False.elim (notCurrent survives)
    · exact used
  · rcases deletion_inside_return_last_cases old current source target single (current.jungle.Anc head) natural.2.2 with survives | used
    · exact False.elim (notCurrent survives)
    · exact used

/-- Every header with an extra is y itself or belongs to both actual header
chains of y. This localizes the caller's necessary enclosing-header repair
without assuming the repair or its final driver already equals the oracle. -/
theorem deletion_rehangRepair_extra_target_chain (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (unique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {oracle : CollapseState V} (oracleRun : collapse current = some oracle)
    {head v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v)
    (extra : ¬ TransitiveMembers oracle.headers head v) :
    head = target ∨ (TransitiveMembers oracle.headers head target ∧
      TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head target) := by
  by_cases same : head = target
  · exact Or.inl same
  · have boundary := (deletion_rehangRepair_extra_current_boundaries old current oldValid valid oldRegistered oldUnique registered unique
      state forest moved region parents source target single success selfEdge oracleRun member extra).2
    have natural : NaturalMembers current head target := ⟨Ne.symm same, boundary.2.1.2.1, boundary.2.2⟩
    exact Or.inr ⟨natural_members_captured current registered unique oracleRun natural,
      deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered state forest moved region parents
        (single_deletion_edge_subset old current source target single) success selfEdge natural⟩


/-- Truncate at the first arrival at x: its own family cannot inherit a
return contribution that requires first traversing the deleted x-y edge. -/
theorem deletion_rehangRepair_source_member_natural (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers source v) :
    NaturalMembers current source v := by
  have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents (single_deletion_edge_subset old current source target single) success selfEdge member
  rcases deletion_inside_return_first_cases old current source target single (current.jungle.Anc source) natural.2.2 with survives | used
  · exact ⟨natural.1, natural.2.1, survives⟩
  · exact ⟨natural.1, natural.2.1, used.1⟩

/-- The deleted source's actual repair family is exactly its current natural
family, with no current HU, accepted oracle or desired repaired forest premise. -/
theorem deletion_rehangRepair_source_members_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (v : V) :
    TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers source v ↔
      NaturalMembers current source v :=
  ⟨deletion_rehangRepair_source_member_natural old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents source target single success selfEdge,
    deletion_rehangRepair_natural_lower old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents (single_deletion_edge_subset old current source target single) success selfEdge⟩

/-- In particular an actual extra's header is strictly different from x. -/
theorem deletion_rehangRepair_extra_header_ne_source (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (unique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {oracle : CollapseState V} (oracleRun : collapse current = some oracle)
    {head v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v)
    (extra : ¬ TransitiveMembers oracle.headers head v) : head ≠ source := by
  intro same
  subst head
  exact extra (natural_members_captured current registered unique oracleRun
    (deletion_rehangRepair_source_member_natural old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents source target single success selfEdge member))

end LNF.Reducible
