module
public import HierarchyMaximalCleanRegions

@[expose] public section

/-! The actual simultaneous quotient by ALL canonical maximal mark-free
hierarchy regions.  Its fibers come from the original graph, not an
arbitrary contraction trace or a source evaluator's proposed grammar. -/
namespace ReducibleFlow.Formal

universe u

def canonicalCleanSameFiber (state : MarkedStrongState.{u}) (a b : state.carrier) : Prop :=
  a = b ∨ ∃ S e, MaximalMarkedCleanHierarchyRegion state S e ∧ S a ∧ S b

def canonicalCleanSetoid (state : MarkedStrongState.{u}) : Setoid state.carrier where
  r := canonicalCleanSameFiber state
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · intro a b same
      rcases same with eq | ⟨S, e, maximal, ha, hb⟩
      · exact Or.inl eq.symm
      · exact Or.inr ⟨S, e, maximal, hb, ha⟩
    · intro a b c first second
      rcases first with eq | ⟨S, e, maximal, ha, hb⟩
      · exact eq ▸ second
      · rcases second with eq | ⟨T, f, other, htb, hc⟩
        · exact eq ▸ Or.inr ⟨S, e, maximal, ha, hb⟩
        · have same : S = T := by
            rcases marked_maximal_clean_regions_eq_or_disjoint state S T e f maximal other
              with eq | disjoint
            · exact eq
            · exact False.elim (disjoint b hb htb)
          exact Or.inr ⟨S, e, maximal, ha, same ▸ hc⟩

def CanonicalMarkedCoreVertex (state : MarkedStrongState.{u}) :=
  Quotient (canonicalCleanSetoid state)

def canonicalMarkedCoreVertex (state : MarkedStrongState.{u}) (v : state.carrier) :
    CanonicalMarkedCoreVertex state := Quotient.mk (canonicalCleanSetoid state) v

def canonicalMarkedCoreRelation (state : MarkedStrongState.{u}) :=
  quotientRelation state.relation (canonicalMarkedCoreVertex state)

theorem canonical_marked_core_vertex_eq_iff (state : MarkedStrongState.{u})
    (a b : state.carrier) :
    canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b ↔
      canonicalCleanSameFiber state a b :=
  ⟨Quotient.exact, fun same => @Quotient.sound state.carrier
    (canonicalCleanSetoid state) a b same⟩

theorem canonical_marked_core_vertex_onto (state : MarkedStrongState.{u}) :
    ∀ q : CanonicalMarkedCoreVertex state, ∃ v, canonicalMarkedCoreVertex state v = q := by
  intro q
  induction q using Quotient.inductionOn with
  | h v => exact ⟨v, rfl⟩

/-- The fixed header and every original physical mark have singleton
fibers.  No label or mark is merged with a clean region. -/
theorem canonical_marked_core_header_singleton (state : MarkedStrongState.{u})
    (v : state.carrier)
    (same : canonicalMarkedCoreVertex state state.header = canonicalMarkedCoreVertex state v) :
    state.header = v := by
  rcases (canonical_marked_core_vertex_eq_iff state state.header v).mp same
    with eq | ⟨S, e, maximal, headerIn, _⟩
  · exact eq
  · exact False.elim (maximal.1.2.1 headerIn)

theorem canonical_marked_core_mark_singleton (state : MarkedStrongState.{u})
    (a b : state.carrier) (marked : state.marks a)
    (same : canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b) : a = b := by
  rcases (canonical_marked_core_vertex_eq_iff state a b).mp same
    with eq | ⟨S, e, maximal, member, _⟩
  · exact eq
  · exact False.elim (maximal.1.2.2 a member marked)

theorem canonical_marked_core_collapses_to_entry (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (e v : state.carrier)
    (maximal : MaximalMarkedCleanHierarchyRegion state S e) (member : S v) :
    canonicalMarkedCoreVertex state v = canonicalMarkedCoreVertex state e := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  exact (canonical_marked_core_vertex_eq_iff state v e).mpr
    (Or.inr ⟨S, e, maximal, member, descent_header_in hierarchy maximal.1.1⟩)

/-- The full fiber over a maximal region's physical entry is exactly
that ORIGINAL region, with no extra vertices or competing block merged. -/
theorem canonical_marked_core_entry_fiber (state : MarkedStrongState.{u})
    (S : state.carrier → Prop) (e v : state.carrier)
    (maximal : MaximalMarkedCleanHierarchyRegion state S e) :
    canonicalMarkedCoreVertex state v = canonicalMarkedCoreVertex state e ↔ S v := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have entryIn := descent_header_in hierarchy maximal.1.1
  constructor
  · intro same
    rcases (canonical_marked_core_vertex_eq_iff state v e).mp same
      with eq | ⟨T, f, other, member, he⟩
    · exact eq ▸ entryIn
    · rcases marked_maximal_clean_regions_eq_or_disjoint state S T e f maximal other
        with eq | disjoint
      · exact eq ▸ member
      · exact False.elim (disjoint e entryIn he)
  · exact canonical_marked_core_collapses_to_entry state S e v maximal

/-- Every vertex outside all selected maximal regions retains its own
singleton fiber.  This includes every header and mark, without requiring
that ordinary retained vertices be marked. -/
theorem canonical_marked_core_retained_fiber (state : MarkedStrongState.{u})
    (a b : state.carrier)
    (outside : ∀ S e, MaximalMarkedCleanHierarchyRegion state S e → ¬ S a) :
    canonicalMarkedCoreVertex state a = canonicalMarkedCoreVertex state b ↔ a = b := by
  constructor
  · intro same
    rcases (canonical_marked_core_vertex_eq_iff state a b).mp same
      with eq | ⟨S, e, maximal, member, _⟩
    · exact eq
    · exact False.elim (outside S e maximal member)
  · exact congrArg (canonicalMarkedCoreVertex state)

/-- Every simultaneous fiber is strong in its ACTUAL induced original
relation, derived from the real hierarchy and pairwise-disjoint maxima. -/
theorem canonical_marked_core_strong_fibers (state : MarkedStrongState.{u}) :
    StrongFibers state.relation (canonicalMarkedCoreVertex state) := by
  intro a b same
  rcases (canonical_marked_core_vertex_eq_iff state a b).mp same
    with eq | ⟨S, e, maximal, ha, hb⟩
  · subst b
    exact .refl
  · have strong := (maximalMarkedCleanBlock state S e maximal).strong
    apply reach_mono (h := strong a b ha hb)
    intro x y edge
    have first : canonicalMarkedCoreVertex state x = canonicalMarkedCoreVertex state a :=
      (canonical_marked_core_vertex_eq_iff state x a).mpr
        (Or.inr ⟨S, e, maximal, edge.1, ha⟩)
    have second : canonicalMarkedCoreVertex state y = canonicalMarkedCoreVertex state a :=
      (canonical_marked_core_vertex_eq_iff state y a).mpr
        (Or.inr ⟨S, e, maximal, edge.2.1, ha⟩)
    exact ⟨first, second, edge.2.2⟩

theorem canonical_marked_core_strong (state : MarkedStrongState.{u}) :
    Strong (canonicalMarkedCoreRelation state) := by
  intro q r
  obtain ⟨a, aq⟩ := canonical_marked_core_vertex_onto state q
  obtain ⟨b, br⟩ := canonical_marked_core_vertex_onto state r
  rw [← aq, ← br]
  exact quotient_reach_projection (state.strong a b)

theorem canonical_marked_core_header_valid (state : MarkedStrongState.{u}) :
    T1T2Collapse (canonicalMarkedCoreRelation state)
      (canonicalMarkedCoreVertex state state.header) :=
  quotient_reducible state.vertices.elements state.vertices.complete
    (canonical_marked_core_vertex_onto state) (canonical_marked_core_strong_fibers state)
    (state.strong state.header) state.headerValid

/-- A concrete finite graph/root/physical-mark state for the simultaneous
canonical quotient; no marked validity or reverse implication is a field. -/
noncomputable def canonicalMarkedCleanCore (state : MarkedStrongState.{u}) :
    MarkedStrongState.{u} where
  carrier := CanonicalMarkedCoreVertex state
  vertices := quotientListing state.vertices (canonicalCleanSetoid state)
  relation := canonicalMarkedCoreRelation state
  header := canonicalMarkedCoreVertex state state.header
  marks := fun q => ∃ v, state.marks v ∧ canonicalMarkedCoreVertex state v = q
  strong := canonical_marked_core_strong state
  headerValid := canonical_marked_core_header_valid state

theorem canonical_marked_core_physical_mark_iff (state : MarkedStrongState.{u})
    (v : state.carrier) :
    (canonicalMarkedCleanCore state).marks (canonicalMarkedCoreVertex state v) ↔ state.marks v := by
  constructor
  · rintro ⟨a, marked, same⟩
    exact (canonical_marked_core_mark_singleton state a v marked same) ▸ marked
  · intro marked
    exact ⟨v, marked, rfl⟩

/-- The forward joint-validity direction uses the actual canonical
quotient.  Its reverse/remaining-hierarchy recovery are separate gates. -/
theorem canonical_marked_core_joint_validity_forward (state : MarkedStrongState.{u})
    (valid : state.AllMarksValid) : (canonicalMarkedCleanCore state).AllMarksValid := by
  intro q ⟨v, marked, image⟩
  have result := quotient_reducible state.vertices.elements state.vertices.complete
    (canonical_marked_core_vertex_onto state) (canonical_marked_core_strong_fibers state)
    (state.strong v) (valid v marked)
  exact image ▸ result

end ReducibleFlow.Formal

