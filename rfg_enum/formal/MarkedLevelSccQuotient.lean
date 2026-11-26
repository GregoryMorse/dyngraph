module
public import StrongEntryPartitionValidity
public import MarkedLevelReturnDescent
public import SingleExit

@[expose] public section

/-! The actual simultaneous level quotient: ALL SCCs after deletion of
the physical header, with their derived physical entries. The root cell
is the singleton header. Its deleted-root quotient is acyclic. -/
namespace ReducibleFlow.Formal
universe u

def MarkedLevelVertex (state : MarkedStrongState.{u}) := Component (deleteVertex state.relation state.header)
def markedLevelLabel (state : MarkedStrongState.{u}) : state.carrier → MarkedLevelVertex state :=
  componentOf (deleteVertex state.relation state.header)
def markedLevelRelation (state : MarkedStrongState.{u}) := quotientRelation state.relation (markedLevelLabel state)

noncomputable def markedLevelVertices (state : MarkedStrongState.{u}) : FiniteListing (MarkedLevelVertex state) :=
  quotientListing state.vertices (sccSetoid (deleteVertex state.relation state.header))

theorem marked_level_root_fiber (state : MarkedStrongState.{u}) (a : state.carrier) :
    markedLevelLabel state a = markedLevelLabel state state.header ↔ a = state.header := by
  constructor
  · intro same
    exact deleted_root_component_singleton (sameSCC_symm (component_eq_iff.mp same))
  · intro same; exact congrArg (markedLevelLabel state) same

theorem marked_level_child_fiber (state : MarkedStrongState.{u}) (t : state.carrier)
    (different : t ≠ state.header) :
    (fun a => markedLevelLabel state a = markedLevelLabel state t) =
      DeletedSCC state.relation state.header t := by
  funext a
  apply propext
  exact eq_comm.trans (deleted_class_iff_component different).symm

theorem marked_level_entry_exists (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    ∃ b, markedLevelLabel state b = q ∧
      (∀ a d, ¬ (markedLevelLabel state a = q) → markedLevelLabel state d = q →
        state.relation a d → d = b) ∧
      HUreducible (inside state.relation (fun a => markedLevelLabel state a = q)) b := by
  obtain ⟨t, rep⟩ := component_representative (deleteVertex state.relation state.header) q
  change markedLevelLabel state t = q at rep
  rw [← rep]
  by_cases isRoot : t = state.header
  · subst t
    refine ⟨state.header, rfl, ?_, ?_⟩
    · intro a d _ member _
      exact (marked_level_root_fiber state d).mp member
    · refine ⟨fun _ _ => False, (by intro a d impossible; exact False.elim impossible),
        (by intro a d impossible; exact False.elim impossible), ?_⟩
      intro a d edge _
      have same := (marked_level_root_fiber state d).mp edge.2.1
      rw [same]
      exact dominates_root _ _ _
  · obtain ⟨b, member, _, entry, _⟩ := reducible_scc_header state.vertices.elements state.vertices.complete
      (state.strong state.header) state.headerValid isRoot
    have fiberEq := marked_level_child_fiber state t isRoot
    refine ⟨b, (Iff.of_eq (congrFun fiberEq b)).mpr member, ?_, ?_⟩
    · intro a d outside inside edge
      apply entry a d ?_ ?_ edge
      · exact fun ha => outside ((Iff.of_eq (congrFun fiberEq a)).mpr ha)
      · exact (Iff.of_eq (congrFun fiberEq d)).mp inside
    · rw [fiberEq]
      exact hu_region_restriction (collapse_hu state.headerValid) entry
        (fun inside => inside.1 rfl) (state.strong state.header b)

noncomputable def markedLevelEntry (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : state.carrier :=
  Classical.choose (marked_level_entry_exists state q)

theorem marked_level_entry_spec (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    markedLevelLabel state (markedLevelEntry state q) = q ∧
      (∀ a d, ¬ (markedLevelLabel state a = q) → markedLevelLabel state d = q →
        state.relation a d → d = markedLevelEntry state q) ∧
      HUreducible (inside state.relation (fun a => markedLevelLabel state a = q)) (markedLevelEntry state q) :=
  Classical.choose_spec (marked_level_entry_exists state q)

theorem marked_level_partition (state : MarkedStrongState.{u}) :
    StrongEntryPartition state.relation (markedLevelLabel state) (markedLevelEntry state) := by
  refine ⟨fun q => (marked_level_entry_spec state q).1, ?_,
    fun q => (marked_level_entry_spec state q).2.2, ?_⟩
  · intro a b same
    by_cases root : a = state.header
    · have other : b = state.header := (marked_level_root_fiber state b).mp (same.symm.trans (congrArg (markedLevelLabel state) root))
      rw [other, root]
      exact .refl
    · have fiberEq := marked_level_child_fiber state a root
      rw [fiberEq]
      exact deleted_scc_strong ⟨root, sameSCC_refl _ a⟩
        ((Iff.of_eq (congrFun fiberEq b)).mp same.symm)
  · intro a b edge different
    exact (marked_level_entry_spec state (markedLevelLabel state b)).2.1 a b different rfl edge

theorem marked_level_entry_root (state : MarkedStrongState.{u}) :
    markedLevelEntry state (markedLevelLabel state state.header) = state.header :=
  (marked_level_root_fiber state _).mp (marked_level_entry_spec state _).1

theorem marked_level_strong (state : MarkedStrongState.{u}) : Strong (markedLevelRelation state) := by
  intro q r
  have path := quotient_reach_projection (f := markedLevelLabel state)
    (state.strong (markedLevelEntry state q) (markedLevelEntry state r))
  change Reach (quotientRelation state.relation (markedLevelLabel state)) q r
  simpa only [(marked_level_entry_spec state q).1, (marked_level_entry_spec state r).1] using path

theorem marked_level_entry_validity_iff (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    T1T2Collapse state.relation (markedLevelEntry state q) ↔ T1T2Collapse (markedLevelRelation state) q :=
  strong_entry_partition_entry_validity_iff state.vertices (marked_level_partition state) state.strong q

theorem marked_level_deleted_header_projection (state : MarkedStrongState.{u})
    (q r : MarkedLevelVertex state)
    (edge : deleteVertex (markedLevelRelation state) (markedLevelLabel state state.header) q r) :
    Condensation (deleteVertex state.relation state.header) q r := by
  obtain ⟨awayQ, awayR, different, a, b, aq, br, original⟩ := edge
  refine ⟨different, a, b, aq, br, ?_, ?_, original⟩
  · intro same; exact awayQ (aq.symm.trans (congrArg (markedLevelLabel state) same))
  · intro same; exact awayR (br.symm.trans (congrArg (markedLevelLabel state) same))

theorem marked_level_flat (state : MarkedStrongState.{u}) :
    Acyclic (deleteVertex (markedLevelRelation state) (markedLevelLabel state state.header)) := by
  intro q r edge back
  exact condensation_acyclic _ q r (marked_level_deleted_header_projection state q r edge)
    (reach_mono (marked_level_deleted_header_projection state) back)

end ReducibleFlow.Formal

