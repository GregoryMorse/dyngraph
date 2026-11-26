module
public import Eligible

@[expose] public section

/-! Literal T1/T2 collapse semantics and its equivalence to HU.
T1 deletes exactly one existing self-loop. T2 is allowed only with an
actual unique predecessor, including no loop at the contracted vertex.
The terminal graph is the edgeless singleton. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def dropLoop (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

theorem root_path_dropLoop {E : V → V → Prop} {root x target : V} {xs : List V}
    (path : Path E root xs target) : Path (dropLoop E x) root xs target := by
  apply rooted_path_retained (fun _ _ edge => edge.1) (path := path)
  intro a b edge missing
  by_cases removed : a = x ∧ b = x
  · rcases removed with ⟨ax, bx⟩
    subst a
    subst b
    exact dominates_self E root x
  · exact False.elim (missing ⟨edge, removed⟩)

theorem dropLoop_dominates_iff {E : V → V → Prop} {root x a b : V} :
    Dominates (dropLoop E x) root a b ↔ Dominates E root a b := by
  constructor
  · intro dom
    apply dominates_iff_paths.mpr
    intro xs path
    exact dominates_iff_paths.mp dom xs (root_path_dropLoop path)
  · exact dominates_under_deletion (fun _ _ edge => edge.1)

theorem dropLoop_reach_root_iff {E : V → V → Prop} {root x target : V} :
    Reach (dropLoop E x) root target ↔ Reach E root target := by
  constructor
  · exact reach_mono (fun _ _ edge => edge.1)
  · intro reachable
    obtain ⟨xs, path⟩ := reach_has_path reachable
    exact walk_to_reach (path_to_walk (root_path_dropLoop path))

theorem dropLoop_hu_iff {E : V → V → Prop} {root x : V} :
    HUreducible (dropLoop E x) root ↔ HUreducible E root := by
  constructor
  · intro ⟨F, subset, acyclic, back⟩
    refine ⟨F, fun _ _ edge => (subset _ _ edge).1, acyclic, ?_⟩
    intro a b edge missing
    by_cases removed : a = x ∧ b = x
    · rcases removed with ⟨ax, bx⟩
      subst a
      subst b
      exact dominates_self E root x
    · exact dropLoop_dominates_iff.mp (back a b ⟨edge, removed⟩ missing)
  · exact hu_under_deletion (fun _ _ edge => edge.1)

inductive T1T2Collapse : {V : Type u} → (V → V → Prop) → V → Prop where
  | terminal {V : Type u} {E : V → V → Prop} {root : V}
      (single : ∀ v, v = root) (empty : ∀ a b, ¬ E a b) : T1T2Collapse E root
  | loop {V : Type u} {E : V → V → Prop} {root x : V}
      (edge : E x x) (rest : T1T2Collapse (dropLoop E x) root) : T1T2Collapse E root
  | merge {V : Type u} {E : V → V → Prop} {root u v : V}
      (edge : E u v) (different : u ≠ v) (notRoot : root ≠ v)
      (unique : ∀ x, E x v → x = u)
      (rest : T1T2Collapse (contractRelation E u v different) ⟨root, notRoot⟩) :
      T1T2Collapse E root

theorem collapse_hu {E : V → V → Prop} {root : V}
    (collapse : T1T2Collapse E root) : HUreducible E root := by
  induction collapse with
  | terminal single _ =>
      refine ⟨fun _ _ => False, fun _ _ h => False.elim h, ?_, ?_⟩
      · intro _ _ edge
        exact False.elim edge
      · intro a b _ _
        exact Or.inl (single b)
  | loop _ _ ih => exact dropLoop_hu_iff.mp ih
  | @merge V E root u v edge different notRoot unique _ ih =>
      have predecessor : UniquePredecessor E u v :=
        ⟨edge, different, fun x h => Or.inl (unique x h)⟩
      exact hu_contract_backward predecessor ⟨root, notRoot⟩ ih

theorem singleton_collapse {E : V → V → Prop} {root : V}
    (single : ∀ v, v = root) : T1T2Collapse E root := by
  classical
  by_cases loop : E root root
  · apply T1T2Collapse.loop loop
    apply T1T2Collapse.terminal single
    intro a b edge
    have ar := single a
    have br := single b
    exact edge.2 ⟨ar, br⟩
  · apply T1T2Collapse.terminal single
    intro a b edge
    exact loop (by simpa [single a, single b] using edge)

/-- A finite flow graph with a HU partition collapses by actual T1/T2
steps. Vertex coverage strictly shrinks at T2; only the necessary loop
deletions are inserted into the explicit reduction certificate. -/
theorem hu_collapse_bounded (m : Nat) (V : Type u) (E : V → V → Prop)
    (root : V) (vertices : List V) (bound : vertices.length ≤ m)
    (complete : ∀ v, v ∈ vertices) (flow : Flow E root) (hu : HUreducible E root) :
    T1T2Collapse E root := by
  classical
  induction m using Nat.strongRecOn generalizing V with
  | ind m ih =>
      by_cases single : ∀ v, v = root
      · exact singleton_collapse single
      · have nontrivial : ∃ v, v ≠ root := by
          by_cases existsDifferent : ∃ v, v ≠ root
          · exact existsDifferent
          · have all : ∀ v, v = root := fun v =>
              Classical.byContradiction (fun ne => existsDifferent ⟨v, ne⟩)
            exact False.elim (single all)
        obtain ⟨u, v, vr, predecessor⟩ := finite_hu_eligible vertices complete flow hu nontrivial
        let F := dropLoop E v
        have edgeF : F u v := ⟨predecessor.1, fun h => predecessor.2.1 h.1⟩
        have strict : ∀ x, F x v → x = u := by
          intro x edge
          rcases predecessor.2.2 x edge.1 with xu | xv
          · exact xu
          · exact False.elim (edge.2 ⟨xv, rfl⟩)
        have predF : UniquePredecessor F u v :=
          ⟨edgeF, predecessor.2.1, fun x edge => Or.inl (strict x edge)⟩
        have flowF : Flow F root := fun target => dropLoop_reach_root_iff.mpr (flow target)
        have huF : HUreducible F root := dropLoop_hu_iff.mpr hu
        let nextRoot : Survivors v := ⟨root, Ne.symm vr⟩
        let Q := contractRelation F u v predF.2.1
        have huQ : HUreducible Q nextRoot := hu_contract_forward predF nextRoot (flowF v) huF
        have flowQ : Flow Q nextRoot := fun target =>
          (contract_reach_iff predF nextRoot target).mpr (flowF target.val)
        let keep : V → Option (Survivors v) := fun x =>
          if h : x ≠ v then some ⟨x, h⟩ else none
        let smaller := vertices.filterMap keep
        have completeQ : ∀ w : Survivors v, w ∈ smaller := by
          intro w
          apply List.mem_filterMap.mpr
          exact ⟨w.val, complete w.val, by simp [keep, w.property]⟩
        have le : smaller.length ≤ vertices.length := List.length_filterMap_le _ _
        have notEq : smaller.length ≠ vertices.length := by
          intro same
          have every := List.filterMap_length_eq_length.mp same
          have impossible := every v (complete v)
          simp [keep] at impossible
        have decreases : smaller.length < m := by omega
        have rest := ih smaller.length decreases (Survivors v) Q nextRoot smaller
          (Nat.le_refl _) completeQ flowQ huQ
        have reductionF : T1T2Collapse F root :=
          T1T2Collapse.merge edgeF predecessor.2.1 (Ne.symm vr) strict rest
        by_cases loop : E v v
        · exact T1T2Collapse.loop loop reductionF
        · have unchanged : F = E := by
            funext a b
            apply propext
            constructor
            · exact fun edge => edge.1
            · intro edge
              refine ⟨edge, ?_⟩
              intro ⟨av, bv⟩
              subst a
              subst b
              exact loop edge
          rw [unchanged] at reductionF
          exact reductionF

/-- The classical T1/T2-to-HU bridge is proved, not imported as an
unverified manuscript premise. -/
theorem finite_collapse_iff_hu {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) :
    T1T2Collapse E root ↔ HUreducible E root :=
  ⟨collapse_hu, hu_collapse_bounded vertices.length V E root vertices
    (Nat.le_refl _) complete flow⟩

theorem finite_graph_collapse_iff_hu {n : Nat} (G : Adjacency n) (root : Fin n)
    (flow : Flow (Arc G) root) : T1T2Collapse (Arc G) root ↔ HUreducible (Arc G) root :=
  finite_collapse_iff_hu (List.finRange n) (fun _ => by simp) flow

end ReducibleFlow.Formal

