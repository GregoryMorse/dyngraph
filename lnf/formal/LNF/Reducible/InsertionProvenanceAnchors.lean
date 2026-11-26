module

public import LNF.Reducible.InsertionSourceRestartEntries
import LNF.Reducible.ClearFamilies

public section

/-!
Local capture anchors from inherited initial members or previously processed
outside-M queries. These are actual capture-step rules without current HU.
The arriving entry, return, moved lower-bound, initial retention and provenance
invariants are explicit. Binding and maintaining them across the complete
decreasing recomputation and strict-ancestor continuation remains required.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- A later processed outside-target query carrying an inherited member
anchors the next query, using its arriving unchanged-edge entries. Current
tree ancestry comparability and actual preorder derive the required path
from the next query to the processed one. No current HU or origin oracle
is needed; the earlier/later comparisons are explicit. -/
theorem nonback_tree_anchor_except_processed_origin (I : CollapseInputs V) (valid : ValidInput I)
    (source target : V) (headers : V → Option V)
    (entries : NonbackEntriesExcept I headers source target) (outer head previous key : V)
    (earlier : I.jungle.pre (some outer) < I.jungle.pre (some head))
    (processedLater : I.jungle.pre (some head) < I.jungle.pre (some previous))
    (outside : ¬ I.jungle.Anc target previous)
    (belowHead : I.jungle.Anc head key) (belowPrevious : I.jungle.Anc previous key)
    (origin : outer = previous ∨ TransitiveMembers headers outer previous) :
    TransitiveMembers headers outer head := by
  have previousBelow : I.jungle.Anc head previous := by
    rcases ancestor_comparable I.jungle belowHead belowPrevious with below | reverse
    · exact below
    · have bound := ((ancestor_iff_interval I.jungle previous head).mp reverse).1
      omega
  rcases origin with same | member
  · subst outer
    omega
  · exact nonback_tree_anchor_except_key_outside I valid source target headers entries outer head previous
      earlier previousBelow outside member

/-- A real source-chain capture derives ALL enclosing anchors, hence ALL
unchanged-edge entries and ALL arriving-member retention, from the explicit
induction invariants: arriving entries/returns, complete moved lower families,
retained computed-clearing members, and old-initial or processed-outside-query
origins. Initial origins use the actual local OLD anchor then exact clearing;
processed origins use the preceding current-tree anchor. No current HU,
current oracle, desired output map or supplied capture anchor is assumed.
The WHOLE-run provenance/retention induction is NOT asserted here. -/
theorem repair_collect_entries_members_of_initial_or_processed_origin (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (inclusion : ∀ a b, old.edge a b = true → current.edge a b = true)
    (overlay : Overlay V) (proper : ProperEffective current.jungle state.headers overlay)
    (returned : OldReturnLinks current current state.headers overlay) (head : V)
    (headSource : current.jungle.Anc head source)
    (entries : NonbackEntriesExcept current (effectiveHeaders state.headers overlay.heads) source target)
    (movedLower : ∀ h, h ∈ moved → ∀ v, NaturalMembers current h v →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) h v)
    (retainedInitial :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v)
    (origins :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∀ outer key, current.jungle.pre (some outer) < current.jungle.pre (some head) →
        TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer key →
          TransitiveMembers (effectiveHeaders state.headers initial.heads) outer key ∨
          ∃ previous, previous ∉ moved ∧ current.jungle.pre (some head) < current.jungle.pre (some previous) ∧
            current.jungle.Anc previous key ∧
            (outer = previous ∨ TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer previous))
    {body : List V} (collected : collectValidate (repairCollection current state.headers overlay proper head) = some body) :
    NonbackEntriesExcept current (effectiveHeaders state.headers (writeBody overlay head body).heads) source target ∧
      ∀ outer v, TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer v →
        TransitiveMembers (effectiveHeaders state.headers (writeBody overlay head body).heads) outer v := by
  dsimp only at retainedInitial origins
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  have anchors : ∀ outer key, current.jungle.pre (some outer) < current.jungle.pre (some head) →
      key ∈ body → TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer key →
      TransitiveMembers (effectiveHeaders state.headers overlay.heads) outer head := by
    intro outer key earlier included member
    rcases origins outer key earlier member with initialMember | ⟨previous, outside, later, below, carried⟩
    · have initialOrigin := (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved
        region parents outer key).mp initialMember
      have oldAnchor := repair_collect_local_old_anchor old current oldValid valid oldRegistered oldUnique registered
        state forest moved source target adopted subtree parents inclusion state.headers overlay proper returned head headSource
        outer earlier (entries head) (fun inner _ => entries inner) movedLower collected included initialOrigin.2
      have initialAnchor := (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved
        region parents outer head).mpr ⟨initialOrigin.1, oldAnchor⟩
      exact retainedInitial outer head initialAnchor
    · have natural := repair_collected_natural current valid registered state.headers overlay proper head collected included
      have previousOutside : ¬ current.jungle.Anc target previous := fun above => outside ((subtree previous).mpr above)
      exact nonback_tree_anchor_except_processed_origin current valid source target _ entries outer head previous key earlier
        later previousOutside natural.2.1 below carried
  exact ⟨repair_collect_nonback_entries_except_of_anchor current source target registered state.headers overlay proper
      entries head collected anchors,
    fun outer v member => repair_collect_members_mono_of_anchor current registered state.headers overlay proper head collected
      anchors outer v member⟩

end LNF.Reducible
