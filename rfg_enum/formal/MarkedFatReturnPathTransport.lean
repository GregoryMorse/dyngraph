module
public import MarkedLevelChildStateTransport

@[expose] public section

/-! Every finite ACTUAL marked-fat return path transports through full
rooted marked-state isos. Each recursive child is canonically extracted. -/
namespace ReducibleFlow.Formal
universe u v

inductive MarkedFatReturnPath (origin : MarkedStrongState.{u}) : MarkedStrongState.{u} → Prop where
  | root : MarkedFatReturnPath origin origin
  | step {state : MarkedStrongState.{u}} (parent : MarkedFatReturnPath origin state)
      (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header)
      (fat : MarkedLevelFatChild state q) :
      MarkedFatReturnPath origin ((markedLevelChildBlock state q different).returnState state)

theorem marked_fat_return_path_transport (first : MarkedStrongState.{u}) {target : MarkedStrongState.{u}}
    (path : MarkedFatReturnPath first target) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (roots : iso.forward first.header = second.header)
    (marks : ∀ a, first.marks a ↔ second.marks (iso.forward a)) :
    ∃ other : MarkedStrongState.{v}, MarkedFatReturnPath second other ∧
      ∃ moved : GraphIso target.relation other.relation,
        moved.forward target.header = other.header ∧ ∀ a, target.marks a ↔ other.marks (moved.forward a) := by
  induction path with
  | root => exact ⟨second, .root, iso, roots, marks⟩
  | @step state previous q different fat ih =>
    obtain ⟨other, otherPath, moved, movedRoots, movedMarks⟩ := ih
    let r := markedLevelTransportChild state other moved q
    have ne := marked_level_transport_child_nonroot state other moved movedRoots q different
    have fatOther := (marked_level_transport_child_fat state other moved movedRoots movedMarks q different).mp fat
    let next := (markedLevelChildBlock other r ne).returnState other
    let nextIso := markedLevelChildStateIso state other moved movedRoots q different
    have binding := marked_level_child_state_root_marks state other moved movedRoots movedMarks q different
    exact ⟨next, .step otherPath r ne fatOther, nextIso, binding.1, binding.2⟩

end ReducibleFlow.Formal

