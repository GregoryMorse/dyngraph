module

public import LNF.Reducible.Back
import Dominator
import LNF.Dominance

public section

/-! Static collapse completeness and exact rejection on every valid jungle.
Hecht--Ullman reducibility forces every lifted closure read to remain in the
header subtree; the actual total collector therefore cannot reject. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem tree_descendant_avoids_header (I : CollapseInputs V) {h k v : V}
    (proper : I.jungle.Anc h k) (different : h ≠ k) (descendant : I.jungle.Anc k v) :
    (some v : Option V) ≠ some h := by
  intro equal
  have same := Option.some.inj equal
  subst v
  exact different (ancestor_antisymm proper descendant)

omit [DecidableEq V] in
theorem tree_suffix_avoids_header (I : CollapseInputs V) (valid : ValidInput I) {h k w : V}
    (proper : I.jungle.Anc h k) (different : h ≠ k) (descendant : I.jungle.Anc k w) :
    Reach (deleteVertex (collapseGraph I) (some h)) (some k) (some w) := by
  induction descendant with
  | refl => exact Reach.refl
  | @tail a b history edge ih =>
    have insideB := Reach.tail history edge
    exact Reach.tail ih
      ⟨tree_descendant_avoids_header I proper different history,
       tree_descendant_avoids_header I proper different insideB,
       Or.inl ⟨a, b, rfl, rfl, valid.realTree a b edge⟩⟩

theorem dominated_lift (I : CollapseInputs V) (valid : ValidInput I)
    (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (w : V) (dominates : Dominates (collapseGraph I) none (some h) (some w)) :
    Dominates (collapseGraph I) none (some h) (some (state.owner w)) ∧ I.jungle.Anc h (state.owner w) := by
  by_cases atHead : state.owner w = h
  · rw [atHead]
    exact ⟨dominates_self _ _ _, ancestor_refl I.jungle h⟩
  · have hw := augmented_dominator_ancestor I valid h w dominates
    have kw := structureInv.subtree w
    have hk : I.jungle.Anc h (state.owner w) := by
      rcases ancestor_comparable I.jungle hw kw with direct | reverse
      · exact direct
      · rcases structureInv.origins w with identity | old
        · have hw' : I.jungle.Anc h (state.owner w) := identity.symm ▸ hw
          exact False.elim (atHead (ancestor_antisymm reverse hw'))
        · have earlier := previous _ old
          have bound := ((ancestor_iff_interval I.jungle _ _).mp reverse).1
          omega
    have avoids := tree_suffix_avoids_header I valid hk (Ne.symm atHead) kw
    have endDifferent := tree_descendant_avoids_header I hk (Ne.symm atHead) kw
    exact ⟨dominates_of_avoiding_suffix dominates endDifferent avoids, hk⟩

omit [DecidableEq V] in
theorem dominated_real_predecessor (I : CollapseInputs V) (h u w : V) (different : u ≠ h)
    (dominates : Dominates (collapseGraph I) none (some h) (some u)) (edge : I.edge w u = true) :
    Dominates (collapseGraph I) none (some h) (some w) := by
  have notRoot : (some u : Option V) ≠ none := by simp
  rcases (dominates_nonroot_recurrence notRoot).mp dominates with same | predecessors
  · exact False.elim (different (Option.some.inj same).symm)
  · exact predecessors (some w) (Or.inl ⟨w, u, rfl, rfl, edge⟩)

theorem static_closure_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (backDom : BackDominated I) {k : V}
    (member : PredClosure (fun a b => expand (staticCollection I state h) a b = true)
      (fun a => staticSeeds I state h a = true) k) :
    Dominates (collapseGraph I) none (some h) (some k) ∧ I.jungle.Anc h k ∧ k ≠ h := by
  have fresh := stage_header_unprocessed I.jungle processed h previous
  have freshOwner := stage_fresh_owner I.jungle processed state structureInv h fresh
  induction member with
  | @seed k seed =>
    obtain ⟨w, _, edge, different, ancestor, owner⟩ := (staticSeeds_iff I state h k).mp seed
    have back := (staticBack_iff I w h).mpr ⟨different, ancestor⟩
    have lifted := dominated_lift I valid processed state h structureInv previous w (backDom w h edge back)
    rw [owner] at lifted
    refine ⟨lifted.1, lifted.2, ?_⟩
    intro same
    exact different (freshOwner w (owner.trans same))
  | @pred k u edge _ ih =>
    obtain ⟨excluded, w, _, real, _, _, owner⟩ := (static_expansion_iff I state h k u).mp edge
    have rawDom := dominated_real_predecessor I h u w ih.2.2 ih.1 real
    have lifted := dominated_lift I valid processed state h structureInv previous w rawDom
    rw [owner] at lifted
    exact ⟨lifted.1, lifted.2, excluded⟩

theorem static_collector_accepts_back_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (backDom : BackDominated I) :
    collectValidate (staticCollection I state h) =
      some (worklist (expand (staticCollection I state h)) I.vertices (staticSeeds I state h)) := by
  apply (collect_success (staticCollection I state h) registered _).mpr
  refine ⟨?_, rfl, ?_⟩
  · intro k seed
    have dominated := static_closure_dominated I valid processed state h structureInv previous backDom
      (PredClosure.seed seed)
    exact decide_eq_true ((ancestor_iff_interval I.jungle h k).mp dominated.2.1)
  · intro u included w candidate
    have closure := (worklist_exact_registered _ _ registered _ u).mp included
    have dominated := static_closure_dominated I valid processed state h structureInv previous backDom closure
    have raw := (rawCandidate_iff (staticCollection I state h) w u).mp candidate
    have predecessor := dominated_real_predecessor I h u w dominated.2.2 dominated.1 raw.1
    have lifted := dominated_lift I valid processed state h structureInv previous w predecessor
    exact decide_eq_true ((ancestor_iff_interval I.jungle h (state.owner w)).mp lifted.2)

theorem collapseStep_accepts_back_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (processed : List V) (state : CollapseState V) (h : V)
    (structureInv : StageInvariant I.jungle processed state)
    (previous : ∀ p, p ∈ processed → I.jungle.pre (some h) < I.jungle.pre (some p))
    (backDom : BackDominated I) : ∃ next, collapseStep I state h = some next := by
  by_cases seeded : I.vertices.any (staticSeeds I state h) = true
  · have collected := static_collector_accepts_back_dominated I valid registered processed state h
      structureInv previous backDom
    refine ⟨captureBody state h (worklist (expand (staticCollection I state h)) I.vertices (staticSeeds I state h)), ?_⟩
    simp only [collapseStep, if_pos seeded, collected, Option.map_some]
  · exact ⟨markSeedless I state h, by simp [collapseStep, seeded]⟩

theorem collapseStages_accepts_back_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (order processed : List V) (state : CollapseState V)
    (ordered : order.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    (separated : ∀ h, h ∈ order → ∀ p, p ∈ processed →
      I.jungle.pre (some h) < I.jungle.pre (some p))
    (structureInv : StageInvariant I.jungle processed state) (backDom : BackDominated I) :
    ∃ finalState, collapseStages I order state = some finalState := by
  induction order generalizing processed state with
  | nil => exact ⟨state, rfl⟩
  | cons h rest ih =>
    have sorted := List.pairwise_cons.mp ordered
    have previous := separated h List.mem_cons_self
    obtain ⟨next, executed⟩ := collapseStep_accepts_back_dominated I valid registered processed state h
      structureInv previous backDom
    have nextStructure := collapseStep_invariant I registered processed state next h structureInv previous executed
    have nextSeparated : ∀ v, v ∈ rest → ∀ p, p ∈ h :: processed →
        I.jungle.pre (some v) < I.jungle.pre (some p) := by
      intro v inRest p inPast
      rcases List.mem_cons.mp inPast with atHead | old
      · subst p; exact sorted.1 v inRest
      · exact separated v (List.mem_cons_of_mem h inRest) p old
    obtain ⟨finalState, accepted⟩ := ih (h :: processed) next sorted.2 nextSeparated nextStructure
    refine ⟨finalState, ?_⟩
    simpa only [collapseStages, executed] using accepted

theorem collapse_accepts_back_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup) (backDom : BackDominated I) :
    ∃ state, collapse I = some state := by
  have separated : ∀ h, h ∈ reversePreorder I → ∀ p, p ∈ ([] : List V) →
      I.jungle.pre (some h) < I.jungle.pre (some p) := by
    intro h _ p absent
    exact False.elim (List.not_mem_nil absent)
  exact collapseStages_accepts_back_dominated I valid registered (reversePreorder I) [] initialState
    (reversePreorder_strict I unique) separated (initial_stage_invariant I.jungle) backDom

@[expose] def JReducible (I : CollapseInputs V) : Prop := ∃ state, collapse I = some state

theorem j_reducible_iff_complete (I : CollapseInputs V) :
    JReducible I ↔ ∃ state, collapse I = some state := Iff.rfl

theorem j_reducible_iff_augmented_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup) :
    JReducible I ↔ HUreducible (collapseGraph I) none := by
  constructor
  · rintro ⟨state, success⟩
    exact collapse_success_augmented_hu I valid registered unique success
  · intro reducible
    exact collapse_accepts_back_dominated I valid registered unique (augmented_hu_back_dominated I valid reducible)

theorem collapse_rejection_iff_not_hu (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup) :
    collapse I = none ↔ ¬ HUreducible (collapseGraph I) none := by
  constructor
  · intro rejected reducible
    obtain ⟨state, accepted⟩ := (j_reducible_iff_augmented_hu I valid registered unique).mpr reducible
    rw [rejected] at accepted
    contradiction
  · intro irreducible
    cases executed : collapse I with
    | none => rfl
    | some state =>
      exact False.elim (irreducible (collapse_success_augmented_hu I valid registered unique executed))

theorem j_reducible_iff_not_rejected (I : CollapseInputs V) : JReducible I ↔ collapse I ≠ none := by
  constructor
  · rintro ⟨state, accepted⟩ rejected
    rw [accepted] at rejected
    contradiction
  · intro accepted
    cases executed : collapse I with
    | none => exact False.elim (accepted executed)
    | some state => exact ⟨state, executed⟩

end LNF.Reducible