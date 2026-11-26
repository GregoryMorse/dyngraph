module

public import LNF.Reducible.InsertionSourceCapture
import LNF.Reducible.CommitHeaders

public section

/-!
Source-family completeness for the literal whole adopting-insertion repair.
The actual prefix certificate supplies later families and return links.
The source occurs in the actual suffix; subsequent earlier stages frame it.
Containing-header links and earlier enclosing families remain separate.
-/

namespace LNF.Reducible
open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

/-- The actual reattachment walk contains the adopted edge's source.
No singleton-parent-list or additional candidate-order premise is needed. -/
theorem insertionRepairSuffix_mem_source (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (source target : V)
    (adopted : new.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ new.Anc target v) :
    source ∈ insertionRepairSuffix old new headers strict types vertices moved source := by
  have targetMoved := (subtree target).mpr (ancestor_refl new target)
  have sourceOutside : source ∉ moved := by
    intro included
    have reverse := ((ancestor_iff_interval new target source).mp ((subtree source).mp included)).1
    have forward := new.parent_strict target
    rw [adopted] at forward
    omega
  apply List.mem_append.mpr
  right
  exact (reattachmentCandidates_exact new vertices moved registered source).mpr
    ⟨target, source, targetMoved, adopted, sourceOutside, ancestor_refl new source⟩

/-- For an actual successful remaining repair sequence, processing the
source completes its family and subsequent earlier-ranked stages frame it.
The complete-family alternative is internal induction state; the actual
insertion wrapper supplies source membership, never a desired source map. -/
theorem repairStages_source_family_complete (I : CollapseInputs V) (valid : ValidInput I)
    (hu : HUreducible (collapseGraph I) none) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (source : V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (returned : OldReturnLinks I I headers overlay)
    (entries : NonbackEntriesAt I (effectiveHeaders headers overlay.heads) source)
    (later : LaterFamiliesExact I (effectiveHeaders headers overlay.heads) source)
    (bounded : ∀ head, head ∈ candidates → I.jungle.pre (some head) ≤ I.jungle.pre (some source))
    (requested : source ∈ candidates ∨
      ∀ v, TransitiveMembers (effectiveHeaders headers overlay.heads) source v ↔ NaturalMembers I source v)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ v, TransitiveMembers (effectiveHeaders headers result.heads) source v ↔ NaturalMembers I source v := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact requested.elim (fun absent => False.elim (List.not_mem_nil absent)) id
  | cons head rest ih =>
    have headBound := bounded head (List.mem_cons_self ..)
    have tailBound : ∀ h, h ∈ rest → I.jungle.pre (some h) ≤ I.jungle.pre (some source) :=
      fun h member => bounded h (List.mem_cons_of_mem _ member)
    obtain ⟨middle, middleProper, executed, continued⟩ := repairStages_split_success I registered headers
      [head] rest overlay proper success
    have middleReturned := deletion_repairStages_old_return_links I I valid registered headers [head] overlay proper
      returned (fun _ _ edge => edge) executed
    have middleLater : LaterFamiliesExact I (effectiveHeaders headers middle.heads) source := by
      intro inner v afterSource
      have frame := repairStages_later_family_frame I registered headers inner [head] overlay proper
        (by
          intro h member
          have same : h = head := List.mem_singleton.mp member
          subst h
          exact Nat.lt_of_le_of_lt headBound afterSource) executed v
      exact frame.symm.trans (later inner v afterSource)
    by_cases atSource : head = source
    · subst head
      obtain ⟨middleEntries, middleComplete⟩ := repair_source_step_complete I valid hu registered headers overlay proper
        source returned entries later executed
      exact ih middle middleProper middleReturned middleEntries middleLater tailBound (Or.inr middleComplete) continued
    · have earlier : I.jungle.pre (some head) < I.jungle.pre (some source) := by
        apply Nat.lt_of_le_of_ne headBound
        intro same
        exact atSource (Option.some.inj (I.jungle.pre_injective _ _ same))
      have frame := repairStages_later_family_frame I registered headers source [head] overlay proper
        (by
          intro h member
          have same : h = head := List.mem_singleton.mp member
          subst h
          exact earlier) executed
      have middleEntries := nonbackEntriesAt_family_frame I _ _ source entries frame
      have middleRequested : source ∈ rest ∨
          ∀ v, TransitiveMembers (effectiveHeaders headers middle.heads) source v ↔ NaturalMembers I source v := by
        rcases requested with selected | complete
        · left
          exact (List.mem_cons.mp selected).elim (fun same => False.elim (atSource same.symm)) id
        · right
          exact fun v => (frame v).symm.trans (complete v)
      exact ih middle middleProper middleReturned middleEntries middleLater tailBound middleRequested continued

/-- Every source-family member in the actual whole adopting repair is
exactly a current natural member under primitive current HU. The wanted
source forest, an accepted oracle and prefix/suffix outcomes are not inputs. -/
theorem insertion_rehangStages_source_members_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    ∀ v, TransitiveMembers (effectiveHeaders state.headers result.heads) source v ↔ NaturalMembers current source v := by
  have certificate := insertion_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at certificate
  obtain ⟨middle, middleProper, _, continued, entries, _, _, exactMembers, upper, suffixPre⟩ := certificate
  have returned : OldReturnLinks current current state.headers middle :=
    fun v head link => upper head v (TransitiveMembers.direct link)
  have selected := insertionRepairSuffix_mem_source old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldRegistered
    source target adopted subtree
  exact repairStages_source_family_complete current valid hu registered state.headers source _ middle middleProper returned
    (nonbackEntriesExcept_source_at current _ source target entries) exactMembers suffixPre (Or.inl selected) continued

/-- Source-family equality survives the actual repair result and commit,
including all inherited inner members. This does not assert source's own
containing-header link or the exactness of earlier enclosing families. -/
theorem insertion_rehangRepair_source_members_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    ∀ v, TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers source v ↔
      NaturalMembers current source v := by
  have certificate := insertion_rehangRepair_prefix_complete old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at certificate
  obtain ⟨middle, middleProper, _, continued, entries, _, _, exactMembers, upper, suffixPre⟩ := certificate
  have returned : OldReturnLinks current current state.headers middle :=
    fun v head link => upper head v (TransitiveMembers.direct link)
  have selected := insertionRepairSuffix_mem_source old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldRegistered
    source target adopted subtree
  have sourceComplete := repairStages_source_family_complete current valid hu registered state.headers source _ middle middleProper returned
    (nonbackEntriesExcept_source_at current _ source target entries) exactMembers suffixPre (Or.inl selected) continued
  rw [rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents success (fun h => current.edge h h)]
  exact sourceComplete

/-- Primitive current HU yields an actual accepting whole repair whose
committed families are exact at the source AND every later-ranked header.
No repair success or correct current map is supplied by the caller. -/
theorem insertion_rehangRepair_hu_source_complete (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (hu : HUreducible (collapseGraph current) none) :
    ∃ result, rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result ∧
      ∀ head v, current.jungle.pre (some source) ≤ current.jungle.pre (some head) →
        (TransitiveMembers (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers head v ↔
          NaturalMembers current head v) := by
  obtain ⟨result, success⟩ := rehangRepair_hu_accepts old current valid oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents hu
  refine ⟨result, success, ?_⟩
  intro head v afterSource
  rcases Nat.eq_or_lt_of_le afterSource with same | later
  · have sameHead : source = head := Option.some.inj (current.jungle.pre_injective _ _ same)
    subst head
    exact insertion_rehangRepair_source_members_exact old current oldValid valid oldRegistered oldUnique registered
      state forest moved source target adopted subtree parents single hu success v
  · exact insertion_rehangRepair_later_members_exact old current oldValid valid oldRegistered oldUnique registered
      state forest moved source target adopted subtree parents single success head v later

end LNF.Reducible
