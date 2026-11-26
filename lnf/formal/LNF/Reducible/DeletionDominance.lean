module

public import LNF.Reducible.DeletionReturns
import Dominator
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.ClearFamilies
import LNF.Reducible.CommitHeaders

public section

/-! Current domination for every inherited deletion-repair member. Real-edge
removal preserves the old loop's real-entry boundary. The actual affected
set prevents any retained member from becoming a separate virtual entry.
Clearing therefore derives current dominant links without assuming HU;
actual captures extend them under current HU, and commit preserves whole R2.
This does not assert current return paths or full oracle forest equality. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- A real predecessor of an old loop member is another old member unless
it is the loop header. Old domination derives the required old ancestry. -/
theorem old_member_real_predecessor (old : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (head source target : V)
    (different : source ≠ head) (edge : old.edge source target = true)
    (member : TransitiveMembers state.headers head target) :
    TransitiveMembers state.headers head source := by
  have evidence := forest
  obtain ⟨oracle, executed, headers, _⟩ := evidence
  have oracleMember : TransitiveMembers oracle.headers head target := by rwa [← headers]
  have natural := collapse_members_return old oldValid registered unique executed oracleMember
  have dominated := collapse_header_dominance old registered unique executed oracleMember
  have sourceDominated := dominated_real_predecessor old head target source natural.1 dominated edge
  have below := augmented_dominator_ancestor old oldValid head source sourceDominated
  have returned : Reach (inside (fun a b => old.edge a b = true) (old.jungle.Anc head)) source head :=
    reach_trans (reach_edge ⟨below, natural.2.1, edge⟩) natural.2.2
  rw [headers]
  exact natural_members_captured old registered unique executed ⟨different, below, returned⟩

/-- Under real-edge removal, an unaffected old family cannot acquire a
new real or virtual entry. No accepted current oracle or current HU is used. -/
theorem unaffected_member_current_dominated (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    (head v : V)
    (outside : head ∉ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old registered unique state forest) state.types old.vertices moved)
    (member : TransitiveMembers state.headers head v) :
    Dominates (collapseGraph current) none (some head) (some v) := by
  refine Or.inr (Or.inr ?_)
  intro avoiding
  have staysOutside : ∀ {node}, Reach (deleteVertex (collapseGraph current) (some head)) none node →
      ¬ ∃ vertex, node = some vertex ∧ TransitiveMembers state.headers head vertex := by
    intro node walk
    induction walk with
    | refl =>
      rintro ⟨vertex, impossible, _⟩
      contradiction
    | @tail a b _ edge ih =>
      rintro ⟨vertex, rfl, oldMember⟩
      rcases edge.2.2 with ⟨source, target, sourceNode, targetNode, real⟩ | ⟨_, target, targetNode, root⟩
      · have same : target = vertex := Option.some.inj targetNode.symm
        subst target
        have different : source ≠ head := by
          intro same
          exact edge.1 (sourceNode.trans (congrArg some same))
        have predecessor := old_member_real_predecessor old oldValid registered unique state forest head source vertex
          different (inclusion source vertex real) oldMember
        exact ih ⟨source, sourceNode, predecessor⟩
      · have same : target = vertex := Option.some.inj targetNode.symm
        subst target
        have below := unaffected_old_member_new_ancestor old.jungle current.jungle state.headers
          (maintained_strict_headers old registered unique state forest)
          (forest_exact_dominance_nested old registered unique state forest).ancestry
          state.types old.vertices moved registered region parents head vertex outside oldMember
        have same := real_root_ancestor current.jungle root below
        exact edge.2.1 (congrArg some same.symm)
  exact staysOutside avoiding ⟨v, rfl, member⟩

/-- Direct current domination, without a presumed complete current forest. -/
def OverlayDominantLinks (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V) : Prop :=
  ∀ v head, effectiveHeaders headers overlay.heads v = some head →
    Dominates (collapseGraph I) none (some head) (some v)

/-- Actual clearing derives every deletion link's current domination. -/
theorem deletion_clearing_dominant_links (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true) :
    let strict := maintained_strict_headers old registered unique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    OverlayDominantLinks current state.headers
      (clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected) := by
  dsimp only
  intro v head link
  have initial := (maintained_clearing_members_exact old registered unique state forest current.jungle
    moved region parents head v).mp (TransitiveMembers.direct link)
  exact unaffected_member_current_dominated old current oldValid registered unique state forest moved region parents
    inclusion head v initial.1 initial.2

/-- Each actual capture adds current-natural keys, preserving all other
dominant links. This step needs HU only for the new captured keys. -/
theorem repair_collect_dominant_links (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (reducible : HUreducible (collapseGraph I) none)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (dominant : OverlayDominantLinks I headers overlay) (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) :
    OverlayDominantLinks I headers (writeBody overlay head body) := by
  intro v parent link
  rw [writeBody_effective_headers] at link
  by_cases included : v ∈ body
  · rw [if_pos included] at link
    have same : head = parent := Option.some.inj link
    subst parent
    exact hu_natural_member_dominated I valid reducible
      (repair_collected_natural I valid registered headers overlay proper head collected included)
  · rw [if_neg included] at link
    exact dominant v parent link

/-- All successful candidate orders preserve direct domination, including
late captures and repeated candidates. No exact new families are a premise. -/
theorem repairStages_dominant_links (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (reducible : HUreducible (collapseGraph I) none)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (dominant : OverlayDominantLinks I headers overlay)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    OverlayDominantLinks I headers result := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact dominant
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have nextDominant := repair_collect_dominant_links I valid registered reducible headers overlay proper dominant head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        exact ih _ nextProper nextDominant continued
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper dominant continued

/-- Bind current domination to the computed deletion clear and K sequence. -/
theorem deletion_rehangStages_dominant_links (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    (reducible : HUreducible (collapseGraph current) none) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    OverlayDominantLinks current state.headers result := by
  unfold rehangStages at success
  dsimp only at success
  exact repairStages_dominant_links current valid registered reducible state.headers _ _ _
    (deletion_clearing_dominant_links old current oldValid oldRegistered oldUnique state forest moved region parents inclusion) success

/-- The actual deletion-repair result has current dominant effective links. -/
theorem deletion_rehangRepair_dominant_links (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    (reducible : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    OverlayDominantLinks current state.headers result.overlay := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  rw [same]
  exact deletion_rehangStages_dominant_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion reducible executed

omit [DecidableEq V] in
/-- Path domination composes along any transitive header-member derivation. -/
theorem transitive_members_dominated_of_links (I : CollapseInputs V) (headers : V → Option V)
    (dominant : ∀ v head, headers v = some head → Dominates (collapseGraph I) none (some head) (some v))
    {head v : V} (member : TransitiveMembers headers head v) :
    Dominates (collapseGraph I) none (some head) (some v) := by
  induction member with
  | direct edge => exact dominant _ _ edge
  | inner _ edge ih => exact dominates_trans ih (dominant _ _ edge)

/-- Whole current R2 holds after actual successful deletion repair on an
HU graph. Ghost return members may still violate R1; they remain dominated. -/
theorem deletion_rehangRepair_dominance_nested (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    (reducible : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) :
    DominanceNested current (commitOverlay result.overlay result.demotions selfEdge state) := by
  have geometry := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered
    state forest moved region parents success selfEdge).1
  have dominant := deletion_rehangRepair_dominant_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved region parents inclusion reducible success
  have same := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved region parents success selfEdge
  refine ⟨?_, fun v parent link => (geometry v parent link).1, ?_⟩
  · intro head v member
    rw [same] at member
    exact transitive_members_dominated_of_links current (effectiveHeaders state.headers result.overlay.heads) dominant member
  · intro head v member
    have natural := deletion_rehangRepair_member_old_return old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents inclusion success selfEdge member
    exact (proper_ancestor_interval current.jungle (Ne.symm natural.1)).mp natural.2.1

/-- Current HU derives an actual successful deletion repair with whole R2
and exact counters. Complete current body/type meaning is a separate job. -/
theorem deletion_rehangRepair_r2_counts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ result, rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result ∧
      DominanceNested current (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) ∧
      CountsExact current.vertices (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  obtain ⟨result, executed⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered
    state oldInvariant.1 moved region parents reducible
  exact ⟨result, executed, deletion_rehangRepair_dominance_nested old current oldValid valid oldRegistered oldUnique registered
    state oldInvariant.1 moved region parents inclusion reducible executed _,
    rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry state oldInvariant.1
      oldInvariant.2 moved region parents executed⟩

end LNF.Reducible
