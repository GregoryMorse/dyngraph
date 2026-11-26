module
public import OriginalTowerChildLabels

@[expose] public section

/-! Every ACTUAL canonical marked-fat child of an original physical node
binds to the next genuine ORIGINAL node as a complete rooted marked state. -/
namespace ReducibleFlow.Formal
universe u

theorem original_tower_node_step_binding (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q) :
    ∃ next : OriginalTowerReturnNode state,
      next.region = originalTowerChildRegion state node q ∧
      ∃ iso : GraphIso ((markedLevelChildBlock (node.returnState state) q different).returnState (node.returnState state)).relation
        (next.returnState state).relation,
        iso.forward ((markedLevelChildBlock (node.returnState state) q different).returnState (node.returnState state)).header =
          (next.returnState state).header ∧
        ∀ v, ((markedLevelChildBlock (node.returnState state) q different).returnState (node.returnState state)).marks v ↔
          (next.returnState state).marks (iso.forward v) := by
  obtain ⟨witness, d, entry, region, value⟩ := original_tower_child_node_exists state node q different fat
  let child := node.returnState state
  have member : markedLevelLabel child (some d) = q := by
    rw [← entry]
    exact (marked_level_entry_spec child q).1
  have noFresh : markedLevelLabel child none ≠ q := by
    intro fresh
    obtain ⟨_, _, _, fibers⟩ := original_tower_child_physical_scc state node q different fat
    obtain ⟨a, impossible, _⟩ := (fibers none).mp fresh
    cases impossible
  have path : HierarchyDescent state.relation (fun _ => True) state.header
      (originalTowerChildRegion state node q) d.val := by
    simpa only [region, value] using witness.descent
  let next : OriginalTowerReturnNode state := {
    region := originalTowerChildRegion state node q
    entry := ⟨d.val, d, rfl, member⟩
    descent := path
    outsideHeader := by
      rintro ⟨a, same, _⟩
      exact node.outsideHeader (same ▸ a.property) }
  let nativeBlock := markedLevelChildBlock child q different
  let native := nativeBlock.returnState child
  let labels := originalTowerChildLabels state node q noFresh
  let graph := originalTowerChildReturnIso state node q noFresh d member
  have nativeEntry : nativeBlock.entry = ⟨some d, member⟩ := Subtype.ext entry
  let iso : GraphIso native.relation (next.returnState state).relation := {
    forward := graph.forward
    backward := graph.backward
    left_inverse := graph.left_inverse
    right_inverse := graph.right_inverse
    edge_iff := by
      intro a b
      change returnRelation child.relation (fun v => markedLevelLabel child v = q) nativeBlock.entry a b ↔ _
      rw [nativeEntry]
      exact graph.edge_iff a b }
  refine ⟨next, rfl, iso, ?_, ?_⟩
  · change Option.map labels.forward (some nativeBlock.entry) = some ⟨d.val, d, rfl, member⟩
    rw [nativeEntry]
    rfl
  · intro v
    cases v with
    | none => exact Iff.rfl
    | some a =>
      rcases a with ⟨a, selected⟩
      cases a with
      | none => exact False.elim (noFresh selected)
      | some a =>
        have parentEntry : a ≠ node.entry := by
          intro same
          have root : markedLevelLabel child child.header = q := by
            rw [same] at selected
            exact selected
          exact different root.symm
        change ((state.marks a.val ∧ a ≠ node.entry) ∧
          (⟨some a, selected⟩ : {v : child.carrier // markedLevelLabel child v = q}) ≠ nativeBlock.entry) ↔
          state.marks a.val ∧ (⟨a.val, a, rfl, selected⟩ : {v // originalTowerChildRegion state node q v}) ≠ next.entry
        rw [nativeEntry]
        constructor
        · rintro ⟨⟨marked, _⟩, notEntry⟩
          refine ⟨marked, ?_⟩
          intro same
          have values := congrArg (fun v : {v // originalTowerChildRegion state node q v} => v.val) same
          change a.val = d.val at values
          exact notEntry (Subtype.ext (congrArg some (Subtype.ext values)))
        · rintro ⟨marked, notEntry⟩
          refine ⟨⟨marked, parentEntry⟩, ?_⟩
          intro same
          have values : a.val = d.val := congrArg Subtype.val (Option.some.inj (congrArg Subtype.val same))
          exact notEntry (Subtype.ext values)

end ReducibleFlow.Formal

