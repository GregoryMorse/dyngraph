module

public import LNF.Reducible.InsertionFullEntriesWithoutHU

public section

/-!
Complete abstract reported-TREE insertion action. Primitive current parent
geometry excludes every preceding self/forward/cross/back branch; the
literal repair/read/climb/extension action is followed by its ordered commit.
No current HU or successful intermediate phase is input.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The actual current adopted parent derives TREE classification and
excludes ALL earlier class guards, for arbitrary recorded target headers.
No passed driver guard or selected branch certificate is supplied. -/
theorem insertion_adopted_driver_guards (J : Jungle V) (source target : V)
    (adopted : J.realTreeEdge source target) :
    source ≠ target ∧ classify J source target = .tree ∧
      classify J source target ≠ .forward ∧ classify J source target ≠ .cross ∧
      classify J source target ≠ .back ∧ J.parent target = some source := by
  have tree := (classify_tree_iff J source target).mpr adopted
  have different : source ≠ target := by
    intro same
    subst target
    exact real_tree_irreflexive J source adopted
  exact ⟨different, tree, by rw [tree]; decide, by rw [tree]; decide, by rw [tree]; decide, adopted⟩

/-- The whole literal post-dispatch TREE action commits exactly the final
two-phase overlay and retained original repair demotions, in source order.
Every rejection occurs before this pure commit is returned. -/
@[expose] def executeSourceInsertionAdoptingTree (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) :
    Option (MaintainedState V) :=
  (adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target).map
    (fun final => commitOverlay final.overlay final.demotions (fun h => current.edge h h) state)

/-- Full TREE-action rejection equivalence. An accepted final forest
derives HU internally by the general composition invariant; HU derives
actual acceptance of both forest phases. All target/header/source-loop
cases, real validation failures and guards are covered. -/
theorem executeSourceInsertionAdoptingTree_none_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    executeSourceInsertionAdoptingTree old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = none ↔ ¬ HUreducible (collapseGraph current) none := by
  unfold executeSourceInsertionAdoptingTree
  cases executed : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target with
  | none =>
    have rejected := adoptingInsertionForestStages_rejection_not_hu old current oldValid valid oldRegistered oldUnique registered
      state oldInvariant.1 moved source target adopted subtree parents single executed
    simp only [Option.map_none]
    exact ⟨fun _ => rejected, fun _ => True.intro⟩
  | some final =>
    have reducible := (adoptingInsertionForestStages_invariant_without_hu old current oldValid valid oldRegistered oldUnique
      registered sameRegistry state oldInvariant moved source target adopted subtree parents single executed).1
    simp only [Option.map_some]
    exact ⟨fun impossible => by contradiction, fun irreducible => False.elim (irreducible reducible)⟩

/-- ANY accepted actual TREE action derives the complete ordered committed
maintained invariant. Whole phase outputs, current HU and capture/entry/back
certificates are not premises; only primitive old invariant and D1/D2/
single-edge/backend geometry are supplied. -/
theorem executeSourceInsertionAdoptingTree_some_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : MaintainedState V}
    (returned : executeSourceInsertionAdoptingTree old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some result) :
    MaintainedInvariant current result := by
  unfold executeSourceInsertionAdoptingTree at returned
  cases executed : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target with
  | none => simp only [executed, Option.map_none] at returned; contradiction
  | some final =>
    simp only [executed, Option.map_some] at returned
    have same := Option.some.inj returned
    rw [← same]
    exact (adoptingInsertionForestStages_invariant_without_hu old current oldValid valid oldRegistered oldUnique registered
      sameRegistry state oldInvariant moved source target adopted subtree parents single executed).2

/-- The actual timestamp/parent flags in the source are ALL false on
an adopted TREE edge. This excludes every preceding second-entry, trivial
forward/cross, back and cross-extension branch independently of target
header contents; no enum-only guard or passed precheck is assumed. -/
theorem insertion_adopted_raw_prechecks (J : Jungle V) (source target : V)
    (adopted : J.realTreeEdge source target) :
    let forward := decide (J.parent target ≠ some source ∧ intervalAncestor J source target)
    let cross := decide (J.post (some source) < J.pre (some target) ∨ J.post (some target) < J.pre (some source))
    let back := decide (J.parent target ≠ some source ∧ intervalAncestor J target source)
    let crossExtension := decide (J.parent target ≠ some source)
    source ≠ target ∧ forward = false ∧ cross = false ∧ back = false ∧ crossExtension = false := by
  dsimp only
  have parent : J.parent target = some source := adopted
  have below := (ancestor_iff_interval J source target).mp (reach_edge adopted)
  have sourceValid := J.interval_valid (some source)
  have targetValid := J.interval_valid (some target)
  have noGap : ¬ (J.post (some source) < J.pre (some target) ∨ J.post (some target) < J.pre (some source)) := by
    omega
  have different := (insertion_adopted_driver_guards J source target adopted).1
  exact ⟨different, by simp [parent], by simp [noGap], by simp [parent], by simp [parent]⟩

/-- For non-self source pairs, the formal classifier is EXACTLY the
source's forward/back parent-and-timestamp tests and cross interval-gap
test. Thus the disjoint non-TREE dispatcher has the same guard cases as
the ordered source checks, rather than a supplied class/outcome premise. -/
theorem insertion_nonself_raw_class_guards (J : Jungle V) (source target : V) (different : source ≠ target) :
    (classify J source target = .forward ↔ ¬ J.realTreeEdge source target ∧ intervalAncestor J source target) ∧
    (classify J source target = .back ↔ ¬ J.realTreeEdge source target ∧ intervalAncestor J target source) ∧
    (classify J source target = .cross ↔
      J.post (some source) < J.pre (some target) ∨ J.post (some target) < J.pre (some source)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [classifier_guards]
    constructor
    · intro guards
      exact ⟨guards.2.1, (ancestor_iff_interval J source target).mp guards.2.2.2⟩
    · rintro ⟨notTree, interval⟩
      have below := (ancestor_iff_interval J source target).mpr interval
      exact ⟨different, notTree, fun above => different (ancestor_antisymm below above), below⟩
  · rw [classifier_guards]
    constructor
    · intro guards
      exact ⟨guards.2.1, (ancestor_iff_interval J target source).mp guards.2.2⟩
    · rintro ⟨notTree, interval⟩
      exact ⟨different, notTree, (ancestor_iff_interval J target source).mpr interval⟩
  · rw [classifier_guards]
    constructor
    · intro guards
      exact (nonancestral_iff_disjoint J source target).mp ⟨guards.2.2.2, guards.2.2.1⟩
    · intro gap
      have outside := (nonancestral_iff_disjoint J source target).mpr gap
      exact ⟨different, fun tree => outside.1 (reach_edge tree), outside.2, outside.1⟩

end LNF.Reducible
