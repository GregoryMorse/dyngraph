module

public import LNF.Reducible.ClearOverlay

public section

/-! Instantiation of frozen queries for the actual dynamic collector, and
ancestry preservation through completed collect/validate writes. Candidate
completeness and oracle body identity are separate repair obligations. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def ProperEffective (J : Jungle V) (headers : V → Option V) (overlay : Overlay V) : Prop :=
  ∀ v p, effectiveHeaders headers overlay.heads v = some p → J.Anc p v ∧ p ≠ v

omit [DecidableEq V] in
theorem properEffective_strict (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective J headers overlay) : StrictHeaders J (effectiveHeaders headers overlay.heads) := by
  intro v p link
  have good := proper v p link
  exact proper_ancestor_pre_lt good.1 good.2

theorem clearing_proper (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (oldAncestors : ∀ v p, headers v = some p → old.Anc p v)
    (vertices moved affected : List V) (registered : ∀ v, v ∈ vertices)
    (region : SubtreeRegion old new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.parent v = new.parent v) :
    ProperEffective new headers (clearingOverlay old new headers strict vertices moved affected) := by
  intro v p link
  exact (clearing_effective_good old new headers strict oldAncestors vertices moved affected registered region parents v p link).2

/-- A repaired header in A can occur only through an actual own-header record. -/
@[expose] def AffectedTargetsCertified (headers : V → Option V) (affected : List V) (overlay : Overlay V) : Prop :=
  ∀ v h, effectiveHeaders headers overlay.heads v = some h → h ∈ affected →
    ∃ body, (some h, body) ∈ overlay.records ∧ v ∈ body

theorem clearing_targets_certified (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (oldAncestors : ∀ v p, headers v = some p → old.Anc p v)
    (vertices moved affected : List V) (registered : ∀ v, v ∈ vertices)
    (region : SubtreeRegion old new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.parent v = new.parent v) :
    AffectedTargetsCertified headers affected (clearingOverlay old new headers strict vertices moved affected) := by
  intro v h link included
  have outside := (clearing_effective_good old new headers strict oldAncestors vertices moved affected registered region parents v h link).1
  exact False.elim (outside included)

omit [DecidableEq V] in
theorem properEffective_chain_finite (J : Jungle V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective J headers overlay) (v : V) :
    ∃ terminal, effectiveHeaders headers overlay.heads terminal = none ∧
      Reach (HeaderEdge (effectiveHeaders headers overlay.heads)) terminal v := by
  cases current : effectiveHeaders headers overlay.heads v with
  | none => exact ⟨v, current, Reach.refl⟩
  | some p =>
    obtain ⟨terminal, stopped, history⟩ := properEffective_chain_finite J headers overlay proper p
    exact ⟨terminal, stopped, Reach.tail history current⟩
termination_by J.pre (some v)
decreasing_by exact properEffective_strict J headers overlay proper v p current

/-- Every graph/classification read is current; every effective/lift read uses the frozen overlay. -/
@[expose] def dynamicCollection (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) (seeds : V → Bool) : CollectInputs V where
  vertices := I.vertices
  head := head
  edge := I.edge
  back := staticBack I
  lift := fun v => findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) v head
  eff := effectiveHeaders headers overlay.heads
  allowed := fun v => decide (intervalAncestor I.jungle head v)
  seeds := seeds

/-- The source repair's lifted back seeds, including its raw-source and lifted-key guards. -/
@[expose] def repairSeeds (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head k : V) : Bool :=
  let lift := fun z => findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) z head
  let eff := effectiveHeaders headers overlay.heads
  I.vertices.any (fun z => I.edge z head && staticBack I z head &&
    decide ((eff z = none ∨ intervalAncestor I.jungle head (lift z)) ∧
      eff (lift z) ≠ some head ∧ lift z ≠ head ∧ lift z = k))

theorem repairSeeds_excludes_head (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V) : repairSeeds I headers overlay proper head head = false := by
  simp [repairSeeds]

theorem collected_body_excludes_head (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    (noSelfSeed : I.seeds I.head = false) {body : List V} (success : collectValidate I = some body) : I.head ∉ body := by
  have excludes : ∀ v, PredClosure (fun k u => expand I k u = true) (fun k => I.seeds k = true) v → v ≠ I.head := by
    intro v closure
    induction closure with
    | seed selected =>
      intro same
      rw [same, noSelfSeed] at selected
      contradiction
    | pred edge _ _ => exact ((expand_iff I _ _).mp edge).2.1
  intro included
  exact excludes I.head ((collected_body_exact I registered success I.head).mp included) rfl

/-- Successful validation establishes proper links for the next queries. -/
theorem dynamic_collect_preserves_proper (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) {body : List V}
    (success : collectValidate (dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head)) = some body) :
    ProperEffective I.jungle headers (writeBody overlay head body) := by
  have except := collected_body_excludes_head _ registered (repairSeeds_excludes_head I headers overlay proper head) success
  intro v p link
  by_cases included : v ∈ body
  · rw [effectiveHeaders, body_write_member overlay head body v included] at link
    change some head = some p at link
    have same := Option.some.inj link
    subst p
    have allowed := collected_body_allowed _ registered success included
    have interval : intervalAncestor I.jungle head v := by simpa only [dynamicCollection, decide_eq_true_eq] using allowed
    have different : head ≠ v := by intro same; subst v; exact except included
    exact ⟨(ancestor_iff_interval I.jungle head v).mpr interval, different⟩
  · rw [effectiveHeaders, body_write_frame overlay head body v included] at link
    exact proper v p link

theorem writeBody_targets_certified (headers : V → Option V) (affected : List V) (overlay : Overlay V)
    (certified : AffectedTargetsCertified headers affected overlay) (head : V) (body : List V) :
    AffectedTargetsCertified headers affected (writeBody overlay head body) := by
  intro v h link includedAffected
  by_cases included : v ∈ body
  · rw [effectiveHeaders, body_write_member overlay head body v included] at link
    change some head = some h at link
    have same := Option.some.inj link
    subst h
    exact ⟨body, by simp [writeBody], included⟩
  · rw [effectiveHeaders, body_write_frame overlay head body v included] at link
    obtain ⟨previous, recorded, member⟩ := certified v h link includedAffected
    exact ⟨previous, List.mem_append_left _ recorded, member⟩

theorem writeBody_prepared (overlay : Overlay V) (prepared : PreparedOverlay overlay) (head : V) (body : List V) :
    PreparedOverlay (writeBody overlay head body) := by
  intro record recorded lift v included
  have records : (writeBody overlay head body).records = overlay.records ++ [(some head, body)] := rfl
  rw [records] at recorded
  rcases List.mem_append.mp recorded with old | latest
  · by_cases overwritten : v ∈ body
    · exact ⟨some head, body_write_member overlay head body v overwritten⟩
    · obtain ⟨value, present⟩ := prepared record old lift v included
      exact ⟨value, (body_write_frame overlay head body v overwritten).trans present⟩
  · have same : record = (some head, body) := List.mem_singleton.mp latest
    subst record
    contradiction

/-- A completed collector write preserves ancestry, affected-target provenance and defined lift reads. -/
theorem repair_collect_overlay_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (affected : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (certified : AffectedTargetsCertified headers affected overlay)
    (prepared : PreparedOverlay overlay) (head : V) {body : List V}
    (success : collectValidate (dynamicCollection I headers overlay proper head (repairSeeds I headers overlay proper head)) = some body) :
    ProperEffective I.jungle headers (writeBody overlay head body) ∧
    AffectedTargetsCertified headers affected (writeBody overlay head body) ∧ PreparedOverlay (writeBody overlay head body) :=
  ⟨dynamic_collect_preserves_proper I registered headers overlay proper head success,
    writeBody_targets_certified headers affected overlay certified head body, writeBody_prepared overlay prepared head body⟩

end LNF.Reducible