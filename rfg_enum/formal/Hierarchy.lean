module
public import RegionRestriction

@[expose] public section

/-! Recursive unique-entry hierarchy, represented by an inductive finite
tree certificate.  Every child is an entire SCC after deletion of its
parent header.  Children carry ambient, not merely local, unique-entry
conditions. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def ChildRegion (E : V → V → Prop) (S : V → Prop) (root t v : V) : Prop :=
  S v ∧ DeletedSCC (inside E S) root t v

def FlowOn (E : V → V → Prop) (S : V → Prop) (root : V) : Prop :=
  ∀ v, S v → Reach (inside E S) root v

inductive EntryHierarchy (E : V → V → Prop) : (V → Prop) → V → Prop where
  | node {S root}
      (rootIn : S root)
      (entry : ∀ u v, ¬ S u → S v → E u v → v = root)
      (header : V → V)
      (headerIn : ∀ t, S t → t ≠ root → ChildRegion E S root t (header t))
      (children : ∀ t, S t → t ≠ root →
        EntryHierarchy E (ChildRegion E S root t) (header t)) :
      EntryHierarchy E S root

theorem reach_inside_target {E : V → V → Prop} {S : V → Prop} {a b : V}
    (path : Reach (inside E S) a b) (ha : S a) : S b := by
  induction path with
  | refl => exact ha
  | tail _ edge _ => exact edge.2.1

theorem deleted_scc_inside {E : V → V → Prop} {S : V → Prop}
    {root t v : V} (ht : S t) (hv : DeletedSCC (inside E S) root t v) : S v :=
  reach_inside_target (reach_mono (fun _ _ e => e.2.2) hv.2.1) ht

theorem child_region_strong {E : V → V → Prop} {S : V → Prop}
    {root t a b : V} (ha : ChildRegion E S root t a)
    (hb : ChildRegion E S root t b) :
    Reach (inside E (ChildRegion E S root t)) a b := by
  have strong := deleted_scc_strong ha.2 hb.2
  apply reach_mono (h := strong)
  intro u v edge
  rcases edge with ⟨hu, hv, su, sv, uv⟩
  exact ⟨⟨su, hu⟩, ⟨sv, hv⟩, uv⟩

theorem inside_child_eq {E : V → V → Prop} {S : V → Prop} {root t : V} :
    inside (inside E S) (ChildRegion E S root t) =
      inside E (ChildRegion E S root t) := by
  funext u v
  apply propext
  constructor
  · intro ⟨hu, hv, _, _, uv⟩
    exact ⟨hu, hv, uv⟩
  · intro ⟨hu, hv, uv⟩
    exact ⟨hu, hv, hu.1, hv.1, uv⟩

theorem entry_from_child {E : V → V → Prop} {S : V → Prop} {root : V}
    (hierarchy : EntryHierarchy E S root) :
    ∀ u v, ¬ S u → S v → E u v → v = root := by
  cases hierarchy with
  | node _ entry _ _ _ => exact entry

/-- The hierarchy implies HU reducibility locally.  Recursive child
proofs supply cycle headers which transfer through the unique entry. -/
theorem hierarchy_hu {E : V → V → Prop} {S : V → Prop} {root : V}
    (hierarchy : EntryHierarchy E S root) : HUreducible (inside E S) root := by
  induction hierarchy with
  | @node S root _ _entry header _headerIn children ih =>
      apply cycle_headers_hu
      intro a xs cycle
      by_cases contains : root ∈ xs
      · exact ⟨root, contains, fun w _ => dominates_root _ root w⟩
      · have inS := walk_sources_inside cycle.walk
        have aMem := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
        have ar : a ≠ root := by
          intro eq
          subst a
          exact contains aMem
        let C := ChildRegion E S root a
        have absent : root ∉ xs ++ [a] := by
          simpa only [List.mem_append, List.mem_singleton, not_or] using
            And.intro contains (Ne.symm ar)
        have deletedWalk := walk_avoiding_vertex cycle.walk absent
        have inC : ∀ v, v ∈ xs → C v := by
          intro v hv
          have ne : v ≠ root := by
            intro eq
            subst v
            exact contains hv
          exact ⟨inS v hv, ne, closed_walk_same_scc deletedWalk hv⟩
        have localWalk : Walk (inside E C) a xs a := by
          have original : Walk E a xs a := walk_mono (fun _ _ e => e.2.2) cycle.walk
          have allVertices : ∀ v, v ∈ xs ++ [a] → C v := by
            intro v hv
            have mem : v ∈ xs ∨ v = a := by simpa using hv
            rcases mem with mem | eq
            · exact inC v mem
            · subst v
              exact inC a aMem
          have lift : ∀ {p q : V} {ys : List V}, Walk E p ys q →
              (∀ v, v ∈ ys ++ [q] → C v) → Walk (inside E C) p ys q := by
            intro p q ys walk
            induction walk with
            | nil => intro _; exact .nil
            | @cons p d q ys edge tail ih =>
                intro cover
                have tailCover : ∀ v, v ∈ ys ++ [q] → C v :=
                  fun v hv => cover v (List.mem_cons.mpr (Or.inr hv))
                exact .cons ⟨cover p (by simp), tailCover d (walk_start_mem tail), edge⟩
                  (ih tailCover)
          exact lift original allVertices
        have localCycle : SimpleCycle (inside E C) a xs :=
          ⟨localWalk, cycle.nonempty, cycle.nodup⟩
        have localHU := ih a (inS a aMem) ar
        obtain ⟨d, hd, dom⟩ := hu_has_cycle_headers localHU a xs localCycle
        have childEntry : ∀ u v, ¬ C u → C v → inside E S u v → v = header a := by
          intro u v hu hv edge
          exact entry_from_child (children a (inS a aMem) ar) u v hu hv edge.2.2
        refine ⟨d, hd, ?_⟩
        intro w hw
        have eq := inside_child_eq (E := E) (S := S) (root := root) (t := a)
        have localDom : Dominates (inside (inside E S) C) (header a) d w := by
          rw [eq]
          exact dom w hw
        exact local_dominates_ambient childEntry (fun h => h.2.1 rfl)
          (inC w hw) localDom

/-- Necessity, with an explicit finite descent bound.  The full carrier
list supplies finiteness for HU header existence; the active coverage
list loses a header at every recursive level. -/
theorem hu_has_hierarchy_bounded {E : V → V → Prop}
    (allVertices : List V) (complete : ∀ v, v ∈ allVertices)
    (m : Nat) (vertices : List V) (S : V → Prop) (root : V)
    (bound : vertices.length ≤ m) (cover : ∀ v, S v → v ∈ vertices)
    (rootIn : S root) (entry : ∀ u v, ¬ S u → S v → E u v → v = root)
    (flow : FlowOn E S root) (hu : HUreducible (inside E S) root) :
    EntryHierarchy E S root := by
  classical
  induction m using Nat.strongRecOn generalizing vertices S root with
  | ind m ih =>
      have choices : ∀ t, ∃ k, S t → t ≠ root →
          ChildRegion E S root t k ∧ EntryHierarchy E (ChildRegion E S root t) k := by
        intro t
        by_cases valid : S t ∧ t ≠ root
        · obtain ⟨k, hk, _, localEdges⟩ := hu_deleted_scc_unique_entry_edges
            allVertices complete (fun u _ edge => flow u edge.1) hu valid.2
          let C := ChildRegion E S root t
          have kIn : C k := ⟨deleted_scc_inside valid.1 hk, hk⟩
          have localEntry : ∀ u v, ¬ C u → C v → inside E S u v → v = k := by
            intro u v outside hv edge
            have notClass : ¬ DeletedSCC (inside E S) root t u :=
              fun h => outside ⟨edge.1, h⟩
            exact localEdges u v notClass hv.2 edge
          have childEntry : ∀ u v, ¬ C u → C v → E u v → v = k := by
            intro u v outside hv edge
            by_cases su : S u
            · exact localEntry u v outside hv ⟨su, hv.1, edge⟩
            · exact False.elim (hv.2.1 (entry u v su hv.1 edge))
          have localHU := hu_region_restriction hu localEntry
            (fun h => h.2.1 rfl) (flow k kIn.1)
          have childHU : HUreducible (inside E C) k := by
            rw [inside_child_eq] at localHU
            exact localHU
          have childFlow : FlowOn E C k :=
            fun v hv => child_region_strong kIn hv
          let smaller := vertices.filter (fun v => decide (v ≠ root))
          have childCover : ∀ v, C v → v ∈ smaller := by
            intro v hv
            simp only [smaller, List.mem_filter, decide_eq_true_eq]
            exact ⟨cover v hv.1, hv.2.1⟩
          have le : smaller.length ≤ vertices.length := List.length_filter_le _ _
          have notEq : smaller.length ≠ vertices.length := by
            intro same
            have every := List.length_filter_eq_length_iff.mp same
            have impossible := every root (cover root rootIn)
            simp at impossible
          have decreases : smaller.length < m := by omega
          have child := ih smaller.length decreases smaller C k (Nat.le_refl _)
            childCover kIn childEntry childFlow childHU
          exact ⟨k, fun _ _ => ⟨kIn, child⟩⟩
        · exact ⟨root, fun ht hne => False.elim (valid ⟨ht, hne⟩)⟩
      let header : V → V := fun t => Classical.choose (choices t)
      exact EntryHierarchy.node rootIn entry header
        (fun t ht hne => (Classical.choose_spec (choices t) ht hne).1)
        (fun t ht hne => (Classical.choose_spec (choices t) ht hne).2)

theorem inside_true_eq (E : V → V → Prop) : inside E (fun _ => True) = E := by
  funext u v
  apply propext
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨True.intro, True.intro, h⟩

/-- The core equivalence of manuscript Theorem `hier`, with ambient
entry targets carried by every level of the inductive certificate. -/
theorem flow_hu_iff_hierarchy {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) :
    HUreducible E root ↔ EntryHierarchy E (fun _ => True) root := by
  constructor
  · intro hu
    have localHU : HUreducible (inside E (fun _ => True)) root := by
      rw [inside_true_eq]
      exact hu
    have localFlow : FlowOn E (fun _ => True) root := by
      intro v _
      rw [inside_true_eq]
      exact flow v
    exact hu_has_hierarchy_bounded vertices complete vertices.length vertices
      (fun _ => True) root (Nat.le_refl _) (fun v _ => complete v) True.intro
      (fun _ _ outside _ _ => False.elim (outside True.intro)) localFlow localHU
  · intro hierarchy
    have hu := hierarchy_hu hierarchy
    rw [inside_true_eq] at hu
    exact hu

theorem finite_flow_hu_iff_hierarchy {n : Nat} (G : Adjacency n) (root : Fin n)
    (flow : Flow (Arc G) root) :
    HUreducible (Arc G) root ↔ EntryHierarchy (Arc G) (fun _ => True) root := by
  exact flow_hu_iff_hierarchy (List.finRange n) (fun _ => by simp) flow

end ReducibleFlow.Formal

