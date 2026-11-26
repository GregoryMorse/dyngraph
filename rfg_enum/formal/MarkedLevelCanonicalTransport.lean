module
public import TowerNestedReturnPhysicalState
public import MarkedCoreHierarchyRelabeling

@[expose] public section

/-! Canonical child extraction is natural for actual rooted marked-state
isos: complete physical SCC fibers, their unique entries and fat marks. -/
namespace ReducibleFlow.Formal
universe u v

noncomputable def markedLevelTransportChild (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (q : MarkedLevelVertex first) : MarkedLevelVertex second :=
  markedLevelLabel second (iso.forward (markedLevelEntry first q))

theorem marked_level_transport_child_fiber (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header = second.header)
    (q : MarkedLevelVertex first) (different : q ≠ markedLevelLabel first first.header) (a : first.carrier) :
    markedLevelLabel first a = q ↔ markedLevelLabel second (iso.forward a) = markedLevelTransportChild first second iso q := by
  have oldNe := marked_level_child_entry_different first q different
  have newNe : iso.forward (markedLevelEntry first q) ≠ second.header := by
    intro same
    exact oldNe (iso_injective iso (same.trans roots.symm))
  have old := Iff.of_eq (congrFun (marked_level_child_region first q different) a)
  have new := Iff.of_eq (congrFun (marked_level_child_fiber second (iso.forward (markedLevelEntry first q)) newNe) (iso.forward a))
  have transported := graph_iso_deleted_scc iso first.header (markedLevelEntry first q) a
  rw [roots] at transported
  exact old.trans (transported.trans new.symm)

theorem marked_level_transport_child_nonroot (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header = second.header)
    (q : MarkedLevelVertex first) (different : q ≠ markedLevelLabel first first.header) :
    markedLevelTransportChild first second iso q ≠ markedLevelLabel second second.header := by
  intro same
  have entryRoot := (marked_level_root_fiber second (iso.forward (markedLevelEntry first q))).mp same
  exact (marked_level_child_entry_different first q different) (iso_injective iso (entryRoot.trans roots.symm))

theorem marked_level_transport_child_entry (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header = second.header)
    (q : MarkedLevelVertex first) (different : q ≠ markedLevelLabel first first.header) :
    iso.forward (markedLevelEntry first q) = markedLevelEntry second (markedLevelTransportChild first second iso q) := by
  let r := markedLevelTransportChild first second iso q
  have fiber := marked_level_transport_child_fiber first second iso roots q different
  have member : markedLevelLabel second (iso.forward (markedLevelEntry first q)) = r := rfl
  have ambient : ∀ a b, ¬ (markedLevelLabel second a = r) → markedLevelLabel second b = r →
      second.relation a b → b = iso.forward (markedLevelEntry first q) := by
    intro a b outside inside edge
    have oldOutside : ¬ markedLevelLabel first (iso.backward a) = q := by
      intro selected
      have moved := (fiber (iso.backward a)).mp selected
      rw [iso.right_inverse] at moved
      exact outside moved
    have oldInside : markedLevelLabel first (iso.backward b) = q := by
      apply (fiber (iso.backward b)).mpr
      simpa only [iso.right_inverse] using inside
    have target := (marked_level_entry_spec first q).2.1 (iso.backward a) (iso.backward b)
      oldOutside oldInside ((iso.symm.edge_iff a b).mp edge)
    exact (iso.right_inverse b).symm.trans (congrArg iso.forward target)
  exact common_entry_unique
    (fun root => marked_level_transport_child_nonroot first second iso roots q different root.symm)
    member (second.strong second.header _) ambient (marked_level_entry_spec second r).2.1

theorem marked_level_transport_child_fat (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header = second.header)
    (marks : ∀ a, first.marks a ↔ second.marks (iso.forward a))
    (q : MarkedLevelVertex first) (different : q ≠ markedLevelLabel first first.header) :
    MarkedLevelFatChild first q ↔ MarkedLevelFatChild second (markedLevelTransportChild first second iso q) := by
  have fiber := marked_level_transport_child_fiber first second iso roots q different
  constructor
  · rintro ⟨⟨a, b, firstIn, secondIn, ne⟩, m, marked, member⟩
    exact ⟨⟨iso.forward a, iso.forward b, (fiber a).mp firstIn, (fiber b).mp secondIn,
      fun same => ne (iso_injective iso same)⟩, iso.forward m, (marks m).mp marked, (fiber m).mp member⟩
  · rintro ⟨⟨a, b, firstIn, secondIn, ne⟩, m, marked, member⟩
    have oldIn : ∀ a, markedLevelLabel second a = markedLevelTransportChild first second iso q →
        markedLevelLabel first (iso.backward a) = q := by
      intro a selected
      apply (fiber (iso.backward a)).mpr
      simpa only [iso.right_inverse] using selected
    have oldMarked : first.marks (iso.backward m) := by
      apply (marks (iso.backward m)).mpr
      simpa only [iso.right_inverse] using marked
    refine ⟨⟨iso.backward a, iso.backward b, oldIn a firstIn, oldIn b secondIn, ?_⟩,
      iso.backward m, oldMarked, oldIn m member⟩
    intro same
    have moved := congrArg iso.forward same
    rw [iso.right_inverse, iso.right_inverse] at moved
    exact ne moved

end ReducibleFlow.Formal

