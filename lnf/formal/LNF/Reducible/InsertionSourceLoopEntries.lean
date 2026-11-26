module

public import LNF.Reducible.InsertionFirstSuffixEntries

public section

/-!
Full current entry boundaries when the adopted target returns naturally
inside the updated source subtree. Current HU and the ACTUAL prefix anchors
derive the inserted pair's boundary; no desired current forest is supplied.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Restoring one ordinary pair restores full nonback entry closure when
the pair's family boundary holds. This is independent of erased-input D1. -/
theorem nonback_entries_restore_pair (I : CollapseInputs V) (headers : V → Option V) (source target : V)
    (entries : NonbackEntriesExcept I headers source target)
    (updated : ∀ outer, source ≠ outer → TransitiveMembers headers outer target →
      TransitiveMembers headers outer source) : NonbackEntries I headers := by
  intro outer a b edge nonback different member
  by_cases same : a = source ∧ b = target
  · obtain ⟨rfl, rfl⟩ := same
    exact updated outer different member
  · apply entries outer a b _ nonback different member
    change (if a = source ∧ b = target then false else I.edge a b) = true
    rw [if_neg same]
    exact edge

/-- When target returns naturally to source, current HU derives source's
membership in every ACTUAL prefix family containing target. Its full ordinary
nonback boundary, retained initial members, natural upper bound and complete
later-ranked back sources are derived outputs, not supplied callee results. -/
theorem insertion_source_loop_prefix_entries (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) (sourceLoop : NaturalMembers current source target) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
      repairStages current registered state.headers first initial proper = some middle ∧
      repairStages current registered state.headers remaining middle middleProper = some result ∧
      NonbackEntries current (effectiveHeaders state.headers middle.heads) ∧
      (∀ head v, TransitiveMembers (effectiveHeaders state.headers initial.heads) head v →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) head v) ∧
      (∀ head v, TransitiveMembers (effectiveHeaders state.headers middle.heads) head v → NaturalMembers current head v) ∧
      (∀ a head, current.edge a head = true → staticBack current a head = true →
        current.jungle.pre (some source) < current.jungle.pre (some head) →
        TransitiveMembers (effectiveHeaders state.headers middle.heads) head a) := by
  dsimp only
  have anchored := insertion_rehangStages_prefix_capture_anchor old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single reducible success
  dsimp only at anchored
  obtain ⟨middle, middleProper, executed, continued, anchors⟩ := anchored
  have certificate := insertion_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at certificate
  obtain ⟨entryMiddle, _, entryExecuted, _, entries, kept, backMembers, _, upper, _⟩ := certificate
  have same : entryMiddle = middle := Option.some.inj (entryExecuted.symm.trans executed)
  subst entryMiddle
  refine ⟨middle, middleProper, executed, continued, ?_, kept, upper, backMembers⟩
  apply nonback_entries_restore_pair current _ source target entries
  intro outer different member
  have natural := upper outer target member
  have dominated := hu_natural_member_dominated current valid reducible natural
  have sourceDominated := dominated_real_predecessor current outer target source natural.1 dominated
    (valid.realTree source target adopted)
  have ancestry := augmented_dominator_ancestor current valid outer source sourceDominated
  have before := ((ancestor_iff_interval current.jungle outer source).mp ancestry).1
  have unequal : current.jungle.pre (some outer) ≠ current.jungle.pre (some source) := by
    intro equal
    exact different (Option.some.inj (current.jungle.pre_injective _ _ equal)).symm
  have earlier : current.jungle.pre (some outer) < current.jungle.pre (some source) := by omega
  exact anchors source outer target (Nat.le_refl _) earlier member sourceLoop

end LNF.Reducible
