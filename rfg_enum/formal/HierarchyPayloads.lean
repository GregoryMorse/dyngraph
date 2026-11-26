module
public import InducedGraph

@[expose] public section

/-! The recursive payloads of manuscript Theorem `hier`.  A descent is
an actual sequence of SCC deletions with a valid ambient-entry certificate
at each child, not an arbitrary nested collection of vertex sets. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem hierarchy_root_in {E : V → V → Prop} {S : V → Prop} {root : V}
    (hierarchy : EntryHierarchy E S root) : S root := by
  cases hierarchy with
  | node member _ _ _ _ => exact member

inductive HierarchyDescent (E : V → V → Prop) (S : V → Prop) (root : V) :
    (V → Prop) → V → Prop where
  | self : HierarchyDescent E S root S root
  | child {P : V → Prop} {p t e : V}
      (parent : HierarchyDescent E S root P p)
      (member : P t) (different : t ≠ p)
      (headerIn : ChildRegion E P p t e)
      (certificate : EntryHierarchy E (ChildRegion E P p t) e) :
      HierarchyDescent E S root (ChildRegion E P p t) e

theorem descent_trans {E : V → V → Prop} {S P T : V → Prop} {root p e : V}
    (first : HierarchyDescent E S root P p) (second : HierarchyDescent E P p T e) :
    HierarchyDescent E S root T e := by
  induction second with
  | self => exact first
  | child _ member different headerIn certificate ih =>
      exact .child ih member different headerIn certificate

theorem descent_uncons {E : V → V → Prop} {S T : V → Prop} {root e : V}
    (descent : HierarchyDescent E S root T e) :
    (T = S ∧ e = root) ∨ ∃ t d, S t ∧ t ≠ root ∧
      ChildRegion E S root t d ∧ EntryHierarchy E (ChildRegion E S root t) d ∧
      HierarchyDescent E (ChildRegion E S root t) d T e := by
  induction descent with
  | self => exact Or.inl ⟨rfl, rfl⟩
  | @child P p t e _ member different headerIn certificate ih =>
      right
      rcases ih with ⟨same, header⟩ | ⟨a, d, ha, ne, hd, cert, tail⟩
      · subst P
        subst p
        exact ⟨t, e, member, different, headerIn, certificate, .self⟩
      · exact ⟨a, d, ha, ne, hd, cert,
          .child tail member different headerIn certificate⟩

theorem descent_subset {E : V → V → Prop} {S T : V → Prop} {root e : V}
    (descent : HierarchyDescent E S root T e) : ∀ v, T v → S v := by
  induction descent with
  | self => exact fun _ h => h
  | child _ _ _ _ _ ih => exact fun v h => ih v h.1

theorem descent_hierarchy {E : V → V → Prop} {S T : V → Prop} {root e : V}
    (initial : EntryHierarchy E S root) (descent : HierarchyDescent E S root T e) :
    EntryHierarchy E T e := by
  cases descent with
  | self => exact initial
  | child _ _ _ _ certificate => exact certificate

theorem descent_header_in {E : V → V → Prop} {S T : V → Prop} {root e : V}
    (initial : EntryHierarchy E S root) (descent : HierarchyDescent E S root T e) : T e :=
  hierarchy_root_in (descent_hierarchy initial descent)

/-- A proper descendant excludes the initial root. -/
theorem descent_top_or_outside {E : V → V → Prop} {S T : V → Prop} {root e : V}
    (descent : HierarchyDescent E S root T e) :
    (T = S ∧ e = root) ∨ ¬ T root := by
  induction descent with
  | self => exact Or.inl ⟨rfl, rfl⟩
  | @child P p t e _ _ _ _ _ ih =>
      right
      intro member
      rcases ih with ⟨_, eq⟩ | outside
      · exact member.2.1 eq.symm
      · exact outside member.1

theorem descent_flow {E : V → V → Prop} {S T : V → Prop} {root e : V}
    (initial : FlowOn E S root) (descent : HierarchyDescent E S root T e) :
    FlowOn E T e := by
  cases descent with
  | self => exact initial
  | child _ _ _ headerIn _ =>
      exact fun v hv => child_region_strong headerIn hv

theorem overlapping_children_eq {E : V → V → Prop} {S : V → Prop} {root t q v : V}
    (left : ChildRegion E S root t v) (right : ChildRegion E S root q v) :
    ChildRegion E S root t = ChildRegion E S root q := by
  have tq := sameSCC_trans left.2.2 (sameSCC_symm right.2.2)
  funext w
  apply propext
  constructor
  · intro hw
    exact ⟨hw.1, hw.2.1, sameSCC_trans (sameSCC_symm tq) hw.2.2⟩
  · intro hw
    exact ⟨hw.1, hw.2.1, sameSCC_trans tq hw.2.2⟩

theorem common_entry_unique {E : V → V → Prop} {S : V → Prop} {root d e : V}
    (outside : ¬ S root) (member : S d) (reachable : Reach E root d)
    (first : ∀ u v, ¬ S u → S v → E u v → v = d)
    (second : ∀ u v, ¬ S u → S v → E u v → v = e) : d = e := by
  obtain ⟨u, v, hu, hv, edge, _⟩ := first_entry reachable outside member
  exact (first u v hu hv edge).symm.trans (second u v hu hv edge)

/-- Payload (a): every hierarchy header dominates its entire descendant
block with respect to the original entry. -/
theorem descendant_header_dominates {E : V → V → Prop} {S T : V → Prop}
    {root e : V} (initial : EntryHierarchy E S root)
    (descent : HierarchyDescent E S root T e) :
    ∀ v, T v → Dominates E root e v := by
  intro v hv
  rcases descent_top_or_outside descent with ⟨_, eq⟩ | outside
  · subst e
    exact dominates_root E root v
  · exact common_entry_dominates (entry_from_child (descent_hierarchy initial descent)) outside hv

/-- Payload (b): standalone reducibility uses the actual finite subtype
of block vertices, so the statement has no isolated ambient vertices. -/
theorem descendant_standalone {E : V → V → Prop} {S T : V → Prop} {root e : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (initial : EntryHierarchy E S root) (flow : FlowOn E S root)
    (descent : HierarchyDescent E S root T e) :
    T1T2Collapse (inducedRelation E T) ⟨e, descent_header_in initial descent⟩ :=
  region_standalone_collapse vertices (fun v _ => complete v)
    ⟨e, descent_header_in initial descent⟩ (descent_flow flow descent)
    (hierarchy_hu (descent_hierarchy initial descent))

theorem descendant_dominates_iff {E : V → V → Prop} {T : V → Prop} {root e : V}
    (initial : EntryHierarchy E (fun _ => True) root) (flow : Flow E root)
    (descent : HierarchyDescent E (fun _ => True) root T e)
    (u v : {w : V // T w}) :
    Dominates E root u.val v.val ↔
      Dominates (inducedRelation E T) ⟨e, descent_header_in initial descent⟩ u v := by
  have subtypeIff := dominates_induced_iff
    (E := E) ⟨e, descent_header_in initial descent⟩ u v
  apply Iff.trans (b := Dominates (inside E T) e u.val v.val) ?_ subtypeIff.symm
  rcases descent_top_or_outside descent with ⟨same, header⟩ | outside
  · have relation : inside E T = E := by rw [same, inside_true_eq]
    rw [relation, header]
  · exact region_dominates_iff
      (entry_from_child (descent_hierarchy initial descent)) outside
      u.property v.property (flow e)

/-- The recursive SCCs of a single-entry region are exactly the ambient
SCCs after deleting that entry, including their full vertex classes. -/
theorem child_region_global_scc {E : V → V → Prop} {S : V → Prop} {root t : V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = root) (ht : S t) :
    ChildRegion E S root t = DeletedSCC E root t := by
  funext v
  apply propext
  constructor
  · intro ⟨_, ne, connectivity⟩
    exact ⟨ne, reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.2.2.2.2⟩) connectivity.1,
      reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.2.2.2.2⟩) connectivity.2⟩
  · intro ⟨ne, connectivity⟩
    obtain ⟨hv, confined⟩ := (scc_class_exact entry ht).mp connectivity
    have lift : ∀ u w, inside (deleteVertex E root) S u w →
        deleteVertex (inside E S) root u w := by
      intro u w edge
      exact ⟨edge.2.2.1, edge.2.2.2.1, edge.1, edge.2.1, edge.2.2.2.2⟩
    exact ⟨hv, ne, reach_mono lift confined.1, reach_mono lift confined.2⟩

theorem walk_inside_of_vertices {E : V → V → Prop} {S : V → Prop}
    {a b : V} {xs : List V} (walk : Walk E a xs b)
    (cover : ∀ v, v ∈ xs ++ [b] → S v) : Walk (inside E S) a xs b := by
  induction walk with
  | nil => exact .nil
  | @cons a d b xs edge tail ih =>
      have tailCover : ∀ v, v ∈ xs ++ [b] → S v :=
        fun v hv => cover v (List.mem_cons.mpr (Or.inr hv))
      exact .cons ⟨cover a (by simp), tailCover d (walk_start_mem tail), edge⟩
        (ih tailCover)

/-- Payload (c): recurse to a containing block whose header is on the
cycle. No child of this block contains the whole cycle, so this is a
minimal cycle-containing block of the SCC-deletion hierarchy. -/
theorem hierarchy_minimal_cycle_block {E : V → V → Prop} {S : V → Prop} {root : V}
    (hierarchy : EntryHierarchy E S root) (a : V) (xs : List V)
    (cycle : SimpleCycle (inside E S) a xs) :
    ∃ T e, HierarchyDescent E S root T e ∧
      (∀ v, v ∈ xs → T v) ∧ e ∈ xs ∧
      (∀ t, T t → t ≠ e → ¬ ∀ v, v ∈ xs → ChildRegion E T e t v) := by
  classical
  induction hierarchy generalizing a xs with
  | @node S root rootIn entry header headerIn children ih =>
      by_cases contains : root ∈ xs
      · refine ⟨S, root, .self, walk_sources_inside cycle.walk, contains, ?_⟩
        intro t _ _ covers
        exact (covers root contains).2.1 rfl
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
        have cover : ∀ v, v ∈ xs ++ [a] → C v := by
          intro v hv
          have mem : v ∈ xs ∨ v = a := by simpa using hv
          rcases mem with mem | eq
          · exact inC v mem
          · subst v
            exact inC a aMem
        have localCycle : SimpleCycle (inside E C) a xs :=
          ⟨walk_inside_of_vertices (walk_mono (fun _ _ edge => edge.2.2) cycle.walk) cover,
            cycle.nonempty, cycle.nodup⟩
        obtain ⟨T, e, descent, verticesIn, headerOn, minimal⟩ :=
          ih a (inS a aMem) ar a xs localCycle
        have first : HierarchyDescent E S root C (header a) :=
          .child .self (inS a aMem) ar (headerIn a (inS a aMem) ar)
            (children a (inS a aMem) ar)
        exact ⟨T, e, descent_trans first descent, verticesIn, headerOn, minimal⟩

/-- The least block is measured against every containing block, even one
reached using a different representative for an SCC or a different valid
choice of hierarchy certificate. This proves the full "smallest" claim. -/
theorem hierarchy_least_cycle_block {E : V → V → Prop} {S : V → Prop} {root : V}
    (hierarchy : EntryHierarchy E S root) (flow : FlowOn E S root)
    (a : V) (xs : List V) (cycle : SimpleCycle (inside E S) a xs) :
    ∃ T e, HierarchyDescent E S root T e ∧
      (∀ v, v ∈ xs → T v) ∧ e ∈ xs ∧
      (∀ U f, HierarchyDescent E S root U f → (∀ v, v ∈ xs → U v) →
        ∀ v, T v → U v) := by
  classical
  induction hierarchy generalizing a xs with
  | @node S root _ _ header headerIn children ih =>
      by_cases contains : root ∈ xs
      · refine ⟨S, root, .self, walk_sources_inside cycle.walk, contains, ?_⟩
        intro U f descent cover v hv
        rcases descent_top_or_outside descent with ⟨eq, _⟩ | outside
        · simpa only [eq] using hv
        · exact False.elim (outside (cover root contains))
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
        have cover : ∀ v, v ∈ xs ++ [a] → C v := by
          intro v hv
          rcases (show v ∈ xs ∨ v = a by simpa using hv) with mem | eq
          · exact inC v mem
          · subst v
            exact inC a aMem
        have localCycle : SimpleCycle (inside E C) a xs :=
          ⟨walk_inside_of_vertices (walk_mono (fun _ _ edge => edge.2.2) cycle.walk) cover,
            cycle.nonempty, cycle.nodup⟩
        have localFlow : FlowOn E C (header a) :=
          fun v hv => child_region_strong (headerIn a (inS a aMem) ar) hv
        obtain ⟨T, e, descent, verticesIn, headerOn, least⟩ :=
          ih a (inS a aMem) ar localFlow a xs localCycle
        have first : HierarchyDescent E S root C (header a) :=
          .child .self (inS a aMem) ar (headerIn a (inS a aMem) ar)
            (children a (inS a aMem) ar)
        refine ⟨T, e, descent_trans first descent, verticesIn, headerOn, ?_⟩
        intro U f other otherCover v hv
        rcases descent_uncons other with ⟨eq, _⟩ |
          ⟨t, d, ht, tr, hd, cert, tail⟩
        · rw [eq]
          exact (descent_subset descent v hv).1
        · have childEq : C = ChildRegion E S root t :=
            overlapping_children_eq (inC a aMem)
              (descent_subset tail a (otherCover a aMem))
          have secondEntry : ∀ u v, ¬ C u → C v → E u v → v = d := by
            rw [childEq]
            exact entry_from_child cert
          have headerEq : header a = d := common_entry_unique
            (fun h : C root => h.2.1 rfl) (headerIn a (inS a aMem) ar)
            (reach_mono (fun _ _ edge => edge.2.2)
              (flow (header a) (headerIn a (inS a aMem) ar).1))
            (entry_from_child (children a (inS a aMem) ar)) secondEntry
          rw [← childEq, ← headerEq] at tail
          exact least U f tail otherCover v hv

end ReducibleFlow.Formal

