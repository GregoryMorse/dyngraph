module
public import MarkedLevelCanonicalTransport

@[expose] public section

/-! Exact canonical return-child state transport, for recursive path
induction. Full graph/root/mark correspondence is proved at each step. -/
namespace ReducibleFlow.Formal
universe u v

noncomputable def markedLevelChildPhysicalLabels (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header = second.header)
    (q : MarkedLevelVertex first) (different : q ≠ markedLevelLabel first first.header) :
    LabelIso {a // markedLevelLabel first a = q}
      {a // markedLevelLabel second a = markedLevelTransportChild first second iso q} where
  forward := fun a => ⟨iso.forward a.val, (marked_level_transport_child_fiber first second iso roots q different a.val).mp a.property⟩
  backward := fun a => ⟨iso.backward a.val, by
    apply (marked_level_transport_child_fiber first second iso roots q different (iso.backward a.val)).mpr
    simpa only [iso.right_inverse] using a.property⟩
  left_inverse := fun a => Subtype.ext (iso.left_inverse a.val)
  right_inverse := fun a => Subtype.ext (iso.right_inverse a.val)

noncomputable def markedLevelChildStateIso (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header = second.header)
    (q : MarkedLevelVertex first) (different : q ≠ markedLevelLabel first first.header) :
    GraphIso ((markedLevelChildBlock first q different).returnState first).relation
      ((markedLevelChildBlock second (markedLevelTransportChild first second iso q)
        (marked_level_transport_child_nonroot first second iso roots q different)).returnState second).relation := by
  let labels := markedLevelChildPhysicalLabels first second iso roots q different
  let old := markedLevelChildBlock first q different
  let new := markedLevelChildBlock second (markedLevelTransportChild first second iso q)
    (marked_level_transport_child_nonroot first second iso roots q different)
  have entry : labels.forward old.entry = new.entry :=
    Subtype.ext (marked_level_transport_child_entry first second iso roots q different)
  exact {
    forward := Option.map labels.forward
    backward := Option.map labels.backward
    left_inverse := label_iso_option_roundtrip labels
    right_inverse := label_iso_option_roundtrip labels.symm
    edge_iff := by
      intro a b
      cases a with
      | none =>
        cases b with
        | none => exact Iff.rfl
        | some b =>
          change b = old.entry ↔ labels.forward b = new.entry
          rw [← entry]
          exact ⟨congrArg labels.forward, fun same => label_iso_injective labels same⟩
      | some a =>
        cases b with
        | some b => exact iso.edge_iff a.val b.val
        | none =>
          change (∃ b, ¬ (markedLevelLabel first b = q) ∧ first.relation a.val b) ↔
            ∃ b, ¬ (markedLevelLabel second b = markedLevelTransportChild first second iso q) ∧ second.relation (iso.forward a.val) b
          constructor
          · rintro ⟨b, outside, edge⟩
            exact ⟨iso.forward b, fun member => outside ((marked_level_transport_child_fiber first second iso roots q different b).mpr member),
              (iso.edge_iff a.val b).mp edge⟩
          · rintro ⟨b, outside, edge⟩
            refine ⟨iso.backward b, ?_, ?_⟩
            · intro member
              have moved := (marked_level_transport_child_fiber first second iso roots q different (iso.backward b)).mp member
              rw [iso.right_inverse] at moved
              exact outside moved
            · have moved := (iso.symm.edge_iff (iso.forward a.val) b).mp edge
              change first.relation (iso.backward (iso.forward a.val)) (iso.backward b) at moved
              simpa only [iso.left_inverse] using moved }

theorem marked_level_child_state_root_marks (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header = second.header)
    (marks : ∀ a, first.marks a ↔ second.marks (iso.forward a))
    (q : MarkedLevelVertex first) (different : q ≠ markedLevelLabel first first.header) :
    let old := (markedLevelChildBlock first q different).returnState first
    let new := (markedLevelChildBlock second (markedLevelTransportChild first second iso q)
      (marked_level_transport_child_nonroot first second iso roots q different)).returnState second
    let moved := markedLevelChildStateIso first second iso roots q different
    moved.forward old.header = new.header ∧ ∀ a, old.marks a ↔ new.marks (moved.forward a) := by
  let labels := markedLevelChildPhysicalLabels first second iso roots q different
  let oldBlock := markedLevelChildBlock first q different
  let newBlock := markedLevelChildBlock second (markedLevelTransportChild first second iso q)
    (marked_level_transport_child_nonroot first second iso roots q different)
  have entry : labels.forward oldBlock.entry = newBlock.entry :=
    Subtype.ext (marked_level_transport_child_entry first second iso roots q different)
  constructor
  · exact congrArg some entry
  · intro a
    cases a with
    | none => exact Iff.rfl
    | some a =>
      change (first.marks a.val ∧ a ≠ oldBlock.entry) ↔
        second.marks (iso.forward a.val) ∧ labels.forward a ≠ newBlock.entry
      rw [← entry]
      constructor
      · rintro ⟨marked, ne⟩
        exact ⟨(marks a.val).mp marked, fun same => ne (label_iso_injective labels same)⟩
      · rintro ⟨marked, ne⟩
        exact ⟨(marks a.val).mpr marked, fun same => ne (congrArg labels.forward same)⟩

end ReducibleFlow.Formal

