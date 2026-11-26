module

public import LNF.Reducible.InsertionSourceCompleteness
import LNF.Reducible.CaptureFamilies

public section

/-!
Immediate TREE-parent geometry for the adopting-insertion target read.
Prefix frames use the real successful collector, not a wanted output map.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- Every proper real ancestor of a TREE child is an ancestor of its parent. -/
theorem real_tree_proper_ancestor_parent (J : Jungle V) {source target head : V}
    (adopted : J.realTreeEdge source target) (below : J.Anc head target) (different : head ≠ target) :
    J.Anc head source := by
  cases below with
  | refl => exact False.elim (different rfl)
  | @tail previous finish history tree =>
    have same : previous = source := Option.some.inj (tree.symm.trans adopted)
    exact same ▸ history

omit [DecidableEq V] in
/-- In any proper current header map, membership of an immediate TREE
child in its parent's family is exactly its direct header read. -/
theorem real_tree_family_direct_iff (J : Jungle V) (headers : V → Option V)
    (proper : ∀ v p, headers v = some p → J.Anc p v ∧ p ≠ v)
    {source target : V} (adopted : J.realTreeEdge source target) :
    TransitiveMembers headers source target ↔ headers target = some source := by
  constructor
  · intro member
    cases member with
    | direct link => exact link
    | @inner parent finish prior link =>
      have parentAbove := real_tree_proper_ancestor_parent J adopted (proper target parent link).1 (proper target parent link).2
      have sourceAbove := transitive_members_ancestor_of_links J headers (fun v p edge => (proper v p edge).1) prior
      have same : parent = source := ancestor_antisymm parentAbove sourceAbove
      change headers target = some parent at link
      simpa only [same] using link
  · exact TransitiveMembers.direct

omit [DecidableEq V] in
/-- The literal climb queried at its own vertex stops immediately in every
ancestry-respecting header map, including maps with an absent parent. -/
theorem findLoopHead_at_own_header (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (links : ∀ v p, headers v = some p → J.Anc p v) (source : V) :
    findLoopHead J headers strict source source = source := by
  have above := findLoopHead_result_ancestor J headers strict links source source
  have below := findLoopHead_of_subtree J headers strict links source source (ancestor_refl J source)
  exact ancestor_antisymm above below

/-- No successful capture ranked after a TREE parent can write its child.
The actual collected natural-member certificate excludes that write. -/
theorem repairStages_target_frame_after_parent (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (source target : V)
    (adopted : I.jungle.realTreeEdge source target) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (later : ∀ head, head ∈ candidates → I.jungle.pre (some source) < I.jungle.pre (some head))
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    effectiveHeaders headers result.heads target = effectiveHeaders headers overlay.heads target := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    rfl
  | cons head rest ih =>
    have afterSource := later head (List.mem_cons_self ..)
    have tailLater : ∀ h, h ∈ rest → I.jungle.pre (some source) < I.jungle.pre (some h) :=
      fun h member => later h (List.mem_cons_of_mem _ member)
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        have outside : target ∉ body := by
          intro included
          have natural := repair_collected_natural I valid registered headers overlay proper head collected included
          have above := real_tree_proper_ancestor_parent I.jungle adopted natural.2.1 (Ne.symm natural.1)
          have before := ((ancestor_iff_interval I.jungle head source).mp above).1
          omega
        rw [ih _ nextProper tailLater continued, writeBody_effective_headers, if_neg outside]
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper tailLater continued

/-- The bound needed by the frame is derived for the exact computed prefix,
with no supplied candidate geometry or alternative normalized list. -/
theorem insertion_prefix_target_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (old : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (vertices moved : List V)
    (listed : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source target : V)
    (adopted : I.jungle.realTreeEdge source target) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) {result : Overlay V}
    (success : repairStages I registered headers
      (insertionRepairPrefix old I.jungle headers strict types vertices moved source) overlay proper = some result) :
    effectiveHeaders headers result.heads target = effectiveHeaders headers overlay.heads target := by
  exact repairStages_target_frame_after_parent I valid registered headers source target adopted _ overlay proper
    (fun head member => ((insertionRepairPrefix_mem old I.jungle headers strict types vertices moved listed unique source head).mp member).2)
    success

end LNF.Reducible
