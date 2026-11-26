module

public import LNF.Reducible.DeletionFamilies
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.ClearFamilies
import LNF.Reducible.CommitHeaders

public section

/-! Return semantics of inherited deletion-repair groups. Every member of
an actual successful repair returns to its header through OLD real edges
inside the CURRENT subtree. The comparison input below is only a return
relation; no valid DFS or accepted oracle is assumed for that mixed pair.
Current return semantics and full caller reconstruction remain distinct. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Keep the current subtree predicate and use the pre-deletion real edges. -/
@[expose] def rehungOldInputs (old current : CollapseInputs V) : CollapseInputs V :=
  { current with edge := old.edge }

/-- Primitive direct-link returns suffice for every inherited header group. -/
@[expose] def OldReturnLinks (old current : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V) : Prop :=
  ∀ v head, effectiveHeaders headers overlay.heads v = some head →
    NaturalMembers (rehungOldInputs old current) head v

/-- An unaffected old family retains its entire old return walk in the
current subtree, since every suffix vertex is an old natural member. -/
theorem unaffected_member_old_return (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (head v : V)
    (outside : head ∉ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old registered unique state forest) state.types old.vertices moved)
    (member : TransitiveMembers state.headers head v) :
    NaturalMembers (rehungOldInputs old current) head v := by
  have evidence := forest
  obtain ⟨oracle, executed, headers, _⟩ := evidence
  have oracleMember : TransitiveMembers oracle.headers head v := by rwa [← headers]
  have natural := collapse_members_return old oldValid registered unique executed oracleMember
  have good : ∀ target, old.jungle.Anc head target →
      Reach (inside (fun a b => old.edge a b = true) (old.jungle.Anc head)) target head →
      current.jungle.Anc head target := by
    intro target below returns
    by_cases same : target = head
    · subst target
      exact ancestor_refl current.jungle head
    · have oracleTarget := natural_members_captured old registered unique executed ⟨same, below, returns⟩
      have oldTarget : TransitiveMembers state.headers head target := by rwa [headers]
      exact unaffected_old_member_new_ancestor old.jungle current.jungle state.headers
        (maintained_strict_headers old registered unique state forest)
        (forest_exact_dominance_nested old registered unique state forest).ancestry
        state.types old.vertices moved registered region parents head target outside oldTarget
  change v ≠ head ∧ LocalBody (fun a b => old.edge a b = true) (current.jungle.Anc head) head v
  exact ⟨natural.1, good v natural.2.1 natural.2.2,
    reach_inside_of_returns (fun a b => old.edge a b = true) (old.jungle.Anc head)
      (current.jungle.Anc head) head good natural.2.2 Reach.refl⟩

/-- Actual clearing supplies old-real/current-subtree returns for all links. -/
theorem clearing_old_return_links (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) :
    let strict := maintained_strict_headers old registered unique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    OldReturnLinks old current state.headers
      (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected) := by
  dsimp only
  intro v head link
  have member := TransitiveMembers.direct link
  have initial := (maintained_clearing_members_exact old registered unique state forest current.jungle
    moved region parents head v).mp member
  exact unaffected_member_old_return old current oldValid registered unique state forest moved region parents
    head v initial.1 initial.2

omit [DecidableEq V] in
/-- A surviving current return is also an old-real return in the same subtree. -/
theorem current_natural_old_return (old current : CollapseInputs V)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    {head v : V} (natural : NaturalMembers current head v) :
    NaturalMembers (rehungOldInputs old current) head v := by
  exact ⟨natural.1, localBody_mono inclusion natural.2⟩

/-- Capturing current keys preserves the old-return invariant for every
link, including all inherited members and other enclosing headers. -/
theorem deletion_collect_old_return_links (old current : CollapseInputs V) (valid : ValidInput current)
    (registered : ∀ v, v ∈ current.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective current.jungle headers overlay)
    (returned : OldReturnLinks old current headers overlay)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    (head : V) {body : List V}
    (collected : collectValidate (repairCollection current headers overlay proper head) = some body) :
    OldReturnLinks old current headers (writeBody overlay head body) := by
  intro v parent link
  rw [writeBody_effective_headers] at link
  by_cases included : v ∈ body
  · rw [if_pos included] at link
    have same : head = parent := Option.some.inj link
    subst parent
    exact current_natural_old_return old current inclusion
      (repair_collected_natural current valid registered headers overlay proper head collected included)
  · rw [if_neg included] at link
    exact returned v parent link

/-- Arbitrary successful candidate orders preserve all old-return links.
The actual initial invariant is proved above, not assumed to be a new forest. -/
theorem deletion_repairStages_old_return_links (old current : CollapseInputs V) (valid : ValidInput current)
    (registered : ∀ v, v ∈ current.vertices) (headers : V → Option V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective current.jungle headers overlay)
    (returned : OldReturnLinks old current headers overlay)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    {result : Overlay V}
    (success : repairStages current registered headers candidates overlay proper = some result) :
    OldReturnLinks old current headers result := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact returned
  | cons head rest ih =>
    by_cases seeded : current.vertices.any (repairSeeds current headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection current headers overlay proper head) with
      | none =>
        rw [repairStages_rejected current registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper current registered headers overlay proper head collected
        have nextReturned := deletion_collect_old_return_links old current valid registered headers overlay proper
          returned inclusion head collected
        have continued : repairStages current registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected current registered headers head rest overlay proper seeded body collected] at success
        exact ih _ nextProper nextReturned continued
    · have continued : repairStages current registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper returned continued

/-- Bind old-return semantics to the actual computed clearing and K stages. -/
theorem deletion_rehangStages_old_return_links (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    OldReturnLinks old current state.headers result := by
  unfold rehangStages at success
  dsimp only at success
  exact deletion_repairStages_old_return_links old current valid registered state.headers _ _ _
    (clearing_old_return_links old current oldValid oldRegistered oldUnique state forest moved region parents)
    inclusion success

/-- The actual returned repair result includes old-real return witnesses for
all effective links, without an HU or accepted new-oracle premise. -/
theorem deletion_rehangRepair_old_return_links (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    OldReturnLinks old current state.headers result.overlay := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  rw [same]
  exact deletion_rehangStages_old_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion executed

/-- Every actual committed inherited member has an old-real return walk
inside its CURRENT header subtree. This includes the review's extra member. -/
theorem deletion_rehangRepair_member_old_return (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) {head v : V}
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v) :
    NaturalMembers (rehungOldInputs old current) head v := by
  have returned := deletion_rehangRepair_old_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion success
  have same := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved region parents success selfEdge
  rw [same] at member
  exact transitive_members_natural_of_links (rehungOldInputs old current)
    (effectiveHeaders state.headers result.overlay.heads) returned member

/-- Exact single-edge deletion supplies the general edge-subset premise. -/
theorem single_deletion_edge_subset (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b) :
    ∀ a b, current.edge a b = true → old.edge a b = true := by
  intro a b edge
  by_cases removed : a = source ∧ b = target
  · rw [single, if_pos removed] at edge
    contradiction
  · rwa [single, if_neg removed] at edge

/-- Each old local return either survives or factors through an actual use
of the one deleted edge, with both endpoints inside the same current region. -/
theorem deletion_inside_return_cases (old current : CollapseInputs V) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    (region : V → Prop) {a b : V}
    (walk : Reach (inside (fun x y => old.edge x y = true) region) a b) :
    Reach (inside (fun x y => current.edge x y = true) region) a b ∨
      (Reach (inside (fun x y => old.edge x y = true) region) a source ∧
        inside (fun x y => old.edge x y = true) region source target ∧
        Reach (inside (fun x y => old.edge x y = true) region) target b) := by
  induction walk with
  | refl => exact Or.inl Reach.refl
  | @tail left right history edge ih =>
    rcases ih with survives | ⟨before, deleted, after⟩
    · by_cases removed : left = source ∧ right = target
      · rcases removed with ⟨rfl, rfl⟩
        exact Or.inr ⟨history, edge, Reach.refl⟩
      · have currentEdge : current.edge left right = true := by
          rw [single, if_neg removed]
          exact edge.2.2
        exact Or.inl (Reach.tail survives ⟨edge.1, edge.2.1, currentEdge⟩)
    · exact Or.inr ⟨before, deleted, Reach.tail after edge⟩

/-- Precise one-edge contribution boundary for every extra actual committed
repair member. The comparison oracle is an actual current collapse result;
the repair is not assumed equal to it. Every extra's old-real local return
factors through the deleted edge inside that CURRENT header subtree. -/
theorem deletion_rehangRepair_extra_uses_deleted_edge (old current : CollapseInputs V)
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
    Reach (inside (fun x y => old.edge x y = true) (current.jungle.Anc head)) v source ∧
      inside (fun x y => old.edge x y = true) (current.jungle.Anc head) source target ∧
      Reach (inside (fun x y => old.edge x y = true) (current.jungle.Anc head)) target head := by
  have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents (single_deletion_edge_subset old current source target single) success selfEdge member
  rcases deletion_inside_return_cases old current source target single (current.jungle.Anc head) natural.2.2 with survives | used
  · exact False.elim (extra (natural_members_captured current registered unique oracleRun
      ⟨natural.1, natural.2.1, survives⟩))
  · exact used

end LNF.Reducible
