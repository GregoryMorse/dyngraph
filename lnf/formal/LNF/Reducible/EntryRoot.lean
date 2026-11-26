module

public import LNF.Reducible.Completeness

public section

/-! Transfer from a single virtual entry arc to the classical real entry.
The one-root hypothesis is explicit. Instantiating it for the shipped
entry-first DFS backend is a separate obligation. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Add only the virtual arc from `none` to the real entry. -/
@[expose] def entryAugment (E : V → V → Prop) (r : V) (a b : Option V) : Prop :=
  match a, b with
  | none, some v => v = r
  | some w, some v => E w v
  | _, _ => False

theorem entry_edge_project (E : V → V → Prop) (r : V) {a b : Option V}
    (edge : entryAugment E r a b) : Reach E (a.getD r) (b.getD r) := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim edge
    | some v =>
      have same : v = r := edge
      subst v
      exact Reach.refl
  | some w =>
    cases b with
    | none => exact False.elim edge
    | some v => exact reach_edge edge

theorem entry_reach_project (E : V → V → Prop) (r : V) {a b : Option V}
    (walk : Reach (entryAugment E r) a b) : Reach E (a.getD r) (b.getD r) := by
  induction walk with
  | refl => exact Reach.refl
  | tail _ edge ih => exact reach_trans ih (entry_edge_project E r edge)

theorem entry_reach_lift (E : V → V → Prop) (r : V) {a b : V}
    (walk : Reach E a b) : Reach (entryAugment E r) (some a) (some b) := by
  induction walk with
  | refl => exact Reach.refl
  | tail _ edge ih => exact Reach.tail ih edge

theorem entry_real_reach_iff (E : V → V → Prop) (r a b : V) :
    Reach (entryAugment E r) (some a) (some b) ↔ Reach E a b :=
  ⟨entry_reach_project E r, entry_reach_lift E r⟩

theorem entry_root_reach_iff (E : V → V → Prop) (r v : V) :
    Reach (entryAugment E r) none (some v) ↔ Reach E r v := by
  constructor
  · exact entry_reach_project E r
  · intro walk
    exact reach_trans (reach_edge (E := entryAugment E r) (a := none) (b := some r) rfl)
      (entry_reach_lift E r walk)

theorem entry_no_real_to_virtual (E : V → V → Prop) (r : V) {a : V} {b : Option V}
    (walk : Reach (entryAugment E r) (some a) b) : b ≠ none := by
  induction walk with
  | refl => exact Option.some_ne_none _
  | @tail p q _ edge _ =>
    intro same
    subst q
    cases p <;> exact False.elim edge

theorem entry_delete_nonroot (E : V → V → Prop) (r h : V) (different : h ≠ r) :
    deleteVertex (entryAugment E r) (some h) = entryAugment (deleteVertex E h) r := by
  funext a b
  apply propext
  cases a <;> cases b <;> simp [deleteVertex, entryAugment]
  intro same hit
  exact different (hit.symm.trans same)

theorem entry_avoiding_reach_iff (E : V → V → Prop) (r h v : V) (different : h ≠ r) :
    Reach (deleteVertex (entryAugment E r) (some h)) none (some v) ↔
      Reach (deleteVertex E h) r v := by
  rw [entry_delete_nonroot E r h different]
  exact entry_root_reach_iff (deleteVertex E h) r v

theorem entry_delete_root_only_virtual (E : V → V → Prop) (r : V) {b : Option V}
    (walk : Reach (deleteVertex (entryAugment E r) (some r)) none b) : b = none := by
  induction walk with
  | refl => rfl
  | @tail p q _ edge ih =>
    subst p
    cases q with
    | none => rfl
    | some v =>
      have same : v = r := edge.2.2
      exact False.elim (edge.2.1 (congrArg some same))

/-- Augmentation adds gamma to dominator sets and preserves every real dominator. -/
theorem entry_dominance_iff (E : V → V → Prop) (r h v : V) :
    Dominates (entryAugment E r) none (some h) (some v) ↔ Dominates E r h v := by
  by_cases atRoot : h = r
  · subst h
    constructor
    · intro _; exact Or.inl rfl
    · intro _
      exact Or.inr (Or.inr (fun walk => Option.some_ne_none _ (entry_delete_root_only_virtual E r walk)))
  · simp only [Dominates, Option.some_ne_none, Option.some.injEq, false_or, atRoot]
    rw [entry_avoiding_reach_iff E r h v atRoot]

/-- The added virtual vertex dominates every real vertex. -/
theorem entry_virtual_dominates (E : V → V → Prop) (r v : V) :
    Dominates (entryAugment E r) none none (some v) := Or.inl rfl

theorem entry_acyclic_iff (F : V → V → Prop) (r : V) :
    Acyclic (entryAugment F r) ↔ Acyclic F := by
  constructor
  · intro acyclic a b edge walk
    exact acyclic (some a) (some b) edge (entry_reach_lift F r walk)
  · intro acyclic a b edge walk
    cases a with
    | none =>
      cases b with
      | none => exact False.elim edge
      | some v => exact entry_no_real_to_virtual F r walk rfl
    | some w =>
      cases b with
      | none => exact False.elim edge
      | some v => exact acyclic w v edge (entry_reach_project F r walk)

/-- The HU partition criterion is unchanged by the single entry augmentation. -/
theorem entry_hu_iff (E : V → V → Prop) (r : V) :
    HUreducible (entryAugment E r) none ↔ HUreducible E r := by
  constructor
  · rintro ⟨F, subset, acyclic, omitted⟩
    refine ⟨fun a b => F (some a) (some b), ?_, ?_, ?_⟩
    · intro a b edge; exact subset (some a) (some b) edge
    · intro a b edge walk
      have lifted : Reach F (some b) (some a) := by
        clear edge
        induction walk with
        | refl => exact Reach.refl
        | tail _ next ih => exact Reach.tail ih next
      exact acyclic (some a) (some b) edge lifted
    · intro a b edge excluded
      exact (entry_dominance_iff E r b a).mp (omitted (some a) (some b) edge excluded)
  · rintro ⟨F, subset, acyclic, omitted⟩
    refine ⟨entryAugment F r, ?_, (entry_acyclic_iff F r).mpr acyclic, ?_⟩
    · intro a b edge
      cases a <;> cases b
      · exact False.elim edge
      · exact edge
      · exact False.elim edge
      · exact subset _ _ edge
    · intro a b edge excluded
      cases a with
      | none =>
        cases b with
        | none => exact False.elim edge
        | some v => exact False.elim (excluded edge)
      | some w =>
        cases b with
        | none => exact False.elim edge
        | some v => exact (entry_dominance_iff E r v w).mpr (omitted w v edge excluded)

/-- An explicit one-entry jungle condition, not a consequence of generic validity. -/
@[expose] def SingleEntry (I : CollapseInputs V) (r : V) : Prop :=
  ∀ v, I.jungle.parent v = none ↔ v = r

theorem collapseGraph_single_entry (I : CollapseInputs V) (r : V) (single : SingleEntry I r) :
    collapseGraph I = entryAugment (fun a b => I.edge a b = true) r := by
  funext a b
  apply propext
  cases a with
  | none =>
    cases b with
    | none => exact ⟨fun edge => augmented_no_root_target _ _ _ edge, False.elim⟩
    | some v => exact (augmented_virtual_iff _ _ v).trans (single v)
  | some w =>
    cases b with
    | none => exact ⟨fun edge => augmented_no_root_target _ _ _ edge, False.elim⟩
    | some v => exact augmented_real_iff _ _ w v

theorem single_entry_dominance_iff (I : CollapseInputs V) (r h v : V) (single : SingleEntry I r) :
    Dominates (collapseGraph I) none (some h) (some v) ↔
      Dominates (fun a b => I.edge a b = true) r h v := by
  rw [collapseGraph_single_entry I r single]
  exact entry_dominance_iff _ r h v

/-- A DFS tree of the real graph rooted at its distinguished entry. -/
@[expose] def EntryTree (I : CollapseInputs V) (r : V) : Prop :=
  I.jungle.parent r = none ∧ ∀ v, I.jungle.Anc r v

theorem single_entry_iff_entry_tree (I : CollapseInputs V) (r : V) :
    SingleEntry I r ↔ EntryTree I r := by
  constructor
  · intro single
    refine ⟨(single r).mpr rfl, ?_⟩
    intro v
    apply (entry_root_reach_iff I.jungle.realTreeEdge r v).mp
    apply reach_mono (fun a b edge => ?_) (I.jungle.spans v)
    rcases edge with ⟨w, rfl, parent⟩
    cases a with
    | none => exact (single w).mp parent
    | some p => exact parent
  · intro rooted v
    constructor
    · intro parent
      exact (real_root_ancestor I.jungle parent (rooted.2 v)).symm
    · intro same
      rw [same]
      exact rooted.1

theorem entry_tree_graph_reachable (I : CollapseInputs V) (valid : ValidInput I)
    (r : V) (rooted : EntryTree I r) (v : V) :
    Reach (fun a b => I.edge a b = true) r v :=
  reach_mono (fun a b edge => valid.realTree a b edge) (rooted.2 v)

variable [DecidableEq V]

/-- Real-root classical reducibility for every valid single-entry DFS jungle. -/
theorem single_entry_reachable_equivalence (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup) (r : V)
    (single : SingleEntry I r) :
    JReducible I ↔ HUreducible (fun a b => I.edge a b = true) r := by
  rw [j_reducible_iff_augmented_hu I valid registered unique, collapseGraph_single_entry I r single]
  exact entry_hu_iff _ r

/-- Collapse success does not depend on which valid single-entry DFS is chosen. -/
theorem single_entry_dfs_independence (I K : CollapseInputs V) (validI : ValidInput I)
    (validK : ValidInput K) (registeredI : ∀ v, v ∈ I.vertices)
    (uniqueI : I.vertices.Nodup) (registeredK : ∀ v, v ∈ K.vertices)
    (uniqueK : K.vertices.Nodup) (r : V) (singleI : SingleEntry I r)
    (singleK : SingleEntry K r) (sameEdges : I.edge = K.edge) :
    JReducible I ↔ JReducible K := by
  rw [single_entry_reachable_equivalence I validI registeredI uniqueI r singleI,
    single_entry_reachable_equivalence K validK registeredK uniqueK r singleK, sameEdges]

/-- The source's classical equivalence for a valid DFS tree rooted at r. -/
theorem reachable_equivalence (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup) (r : V)
    (rooted : EntryTree I r) :
    JReducible I ↔ HUreducible (fun a b => I.edge a b = true) r :=
  single_entry_reachable_equivalence I valid registered unique r
    ((single_entry_iff_entry_tree I r).mpr rooted)

theorem reachable_dfs_independence (I K : CollapseInputs V) (validI : ValidInput I)
    (validK : ValidInput K) (registeredI : ∀ v, v ∈ I.vertices)
    (uniqueI : I.vertices.Nodup) (registeredK : ∀ v, v ∈ K.vertices)
    (uniqueK : K.vertices.Nodup) (r : V) (rootedI : EntryTree I r)
    (rootedK : EntryTree K r) (sameEdges : I.edge = K.edge) :
    JReducible I ↔ JReducible K :=
  single_entry_dfs_independence I K validI validK registeredI uniqueI registeredK uniqueK r
    ((single_entry_iff_entry_tree I r).mpr rootedI)
    ((single_entry_iff_entry_tree K r).mpr rootedK) sameEdges

theorem collapse_header_dominance_at_entry (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (r : V) (rooted : EntryTree I r)
    {state : CollapseState V} (success : collapse I = some state)
    {h v : V} (member : TransitiveMembers state.headers h v) :
    Dominates (fun a b => I.edge a b = true) r h v :=
  (single_entry_dominance_iff I r h v ((single_entry_iff_entry_tree I r).mpr rooted)).mp
    (collapse_header_dominance I registered unique success member)

end LNF.Reducible