module
public import LevelMarkedDecorationBijection
public import TerminalReturnExits
public import ElectionComponentFibers

@[expose] public section

/-! The general physical-return representation retains every actual
surviving label and the full, possibly multiple-source return in-set. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelReturnSurvivor (V : Type u) (r : V) := {v : V // v ≠ r}

def levelReturnDecode (r : V) : Option (LevelReturnSurvivor V r) → V
  | none => r
  | some v => v.val

noncomputable def levelReturnEncode (r v : V) : Option (LevelReturnSurvivor V r) := by
  classical
  exact if different : v ≠ r then some ⟨v, different⟩ else none

theorem level_return_encode_return (r : V) : levelReturnEncode r r = none := by
  classical
  rw [levelReturnEncode, dite_eq_right (fun different => different rfl)]

theorem level_return_encode_survivor (r : V) (v : LevelReturnSurvivor V r) :
    levelReturnEncode r v.val = some v := by
  classical
  rw [levelReturnEncode, dite_eq_left v.property]

theorem level_return_decode_encode (r v : V) : levelReturnDecode r (levelReturnEncode r v) = v := by
  classical
  by_cases different : v ≠ r
  · rw [levelReturnEncode, dite_eq_left different]
    rfl
  · have same : v = r := Classical.not_not.mp different
    subst v
    rw [level_return_encode_return]
    rfl

theorem level_return_encode_decode (r : V) (v : Option (LevelReturnSurvivor V r)) :
    levelReturnEncode r (levelReturnDecode r v) = v := by
  cases v with
  | none => exact level_return_encode_return r
  | some v => exact level_return_encode_survivor r v

noncomputable def levelReturnLabels (r : V) : LabelIso V (Option (LevelReturnSurvivor V r)) where
  forward := levelReturnEncode r
  backward := levelReturnDecode r
  left_inverse := level_return_decode_encode r
  right_inverse := level_return_encode_decode r

variable {h r : V} {seeds : V → Prop}

def levelMarkedOldEntry (graph : LevelMarkedFlatGraph V h seeds (some r)) : LevelReturnSurvivor V r :=
  ⟨h, (graph.property.properReturn r rfl).1⟩

def levelMarkedOldRelation (graph : LevelMarkedFlatGraph V h seeds (some r)) :
    LevelReturnSurvivor V r → LevelReturnSurvivor V r → Prop :=
  inducedRelation graph.val (fun v => v ≠ r)

def levelMarkedReturnExits (graph : LevelMarkedFlatGraph V h seeds (some r))
    (v : LevelReturnSurvivor V r) : Prop := graph.val v.val r

def levelMarkedReturnRelation (graph : LevelMarkedFlatGraph V h seeds (some r)) :=
  entryReturnRelation (levelMarkedOldRelation graph) (levelMarkedOldEntry graph) (levelMarkedReturnExits graph)

noncomputable def levelMarkedReturnGraphIso (graph : LevelMarkedFlatGraph V h seeds (some r)) :
    GraphIso graph.val (levelMarkedReturnRelation graph) :=
  GraphIso.symm {
    forward := levelReturnDecode r
    backward := levelReturnEncode r
    left_inverse := level_return_encode_decode r
    right_inverse := level_return_decode_encode r
    edge_iff := by
      intro a b
      cases a with
      | none =>
          cases b with
          | none => exact ⟨False.elim, fun edge => graph.property.loopless r edge⟩
          | some b =>
              change b = levelMarkedOldEntry graph ↔ graph.val r b.val
              exact ⟨fun same => ((graph.property.physical r rfl).2 b.val).mpr
                  (congrArg Subtype.val same),
                fun edge => Subtype.ext (((graph.property.physical r rfl).2 b.val).mp edge)⟩
      | some a =>
          cases b with
          | none => exact Iff.rfl
          | some b => exact Iff.rfl }

theorem level_marked_return_iso_entry (graph : LevelMarkedFlatGraph V h seeds (some r)) :
    (levelMarkedReturnGraphIso graph).forward h = some (levelMarkedOldEntry graph) :=
  level_return_encode_survivor r (levelMarkedOldEntry graph)

theorem level_marked_return_iso_return (graph : LevelMarkedFlatGraph V h seeds (some r)) :
    (levelMarkedReturnGraphIso graph).forward r = none := level_return_encode_return r

theorem level_marked_return_old_strong (graph : LevelMarkedFlatGraph V h seeds (some r)) :
    Strong (levelMarkedOldRelation graph) := (graph.property.physical r rfl).1

theorem level_marked_return_old_loopless (graph : LevelMarkedFlatGraph V h seeds (some r)) :
    Loopless (levelMarkedOldRelation graph) := fun v => graph.property.loopless v.val

theorem level_marked_return_old_flat (graph : LevelMarkedFlatGraph V h seeds (some r)) :
    Acyclic (deleteVertex (levelMarkedOldRelation graph) (levelMarkedOldEntry graph)) := by
  have edges : ∀ a b, deleteVertex (levelMarkedOldRelation graph) (levelMarkedOldEntry graph) a b →
      deleteVertex graph.val h a.val b.val := by
    intro a b edge
    exact ⟨fun same => edge.1 (Subtype.ext same), fun same => edge.2.1 (Subtype.ext same), edge.2.2⟩
  intro a b edge path
  exact graph.property.flat a.val b.val (edges a b edge) (reach_map Subtype.val edges path)

theorem level_marked_return_exits_nonempty (graph : LevelMarkedFlatGraph V h seeds (some r)) :
    ∃ v, levelMarkedReturnExits graph v := by
  obtain ⟨xs, walk⟩ := reach_has_walk (graph.property.strong h r)
  have nonempty : xs ≠ [] := by
    intro empty
    subst xs
    have proper := (graph.property.properReturn r rfl).1
    cases walk
    exact proper rfl
  obtain ⟨v, _, edge⟩ := walk_last_edge walk nonempty
  exact ⟨⟨v, fun same => graph.property.loopless r (same ▸ edge)⟩, edge⟩

theorem level_marked_return_seed_valid (listing : FiniteListing V)
    (graph : LevelMarkedFlatGraph V h seeds (some r)) (s : LevelReturnSurvivor V r) (seed : seeds s.val) :
    T1T2Collapse (levelMarkedReturnRelation graph) (some s) := by
  have valid := (finite_graph_iso_collapse_iff listing
    (optionListing (subtypeListing listing (fun v => v ≠ r)))
    (levelMarkedReturnGraphIso graph) s.val (graph.property.strong s.val)).mp (graph.property.marked s.val seed)
  simpa only [levelMarkedReturnGraphIso, GraphIso.symm, level_return_encode_survivor] using valid

end ReducibleFlow.Formal

