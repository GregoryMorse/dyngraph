module
public import PaperProjection

@[expose] public section

/-! LEX:context:def:slicetree. Convert the projected inclusion tree to the
conventional presentation with each slice label as its first leaf child.
The procedure visits each source node once and allocates exactly two output
nodes for it; the counted work includes empty-forest calls. -/
namespace DynamicLexBFS.PaperConventionalSlice
open GenericForest History Completion
variable {α : Type}

structure Result (α : Type) where
  forest : Forest (Option α)
  visits : Nat
  emitted : Nat

def run : Forest α → Result α
  | .empty => ⟨.empty, 1, 0⟩
  | .node mark lo hi children siblings =>
      let c := run children
      let s := run siblings
      ⟨.node none lo hi (.node (some mark) lo (lo+1) .empty c.forest) s.forest,
        1+c.visits+s.visits, 2+c.emitted+s.emitted⟩

def leafLabels : Forest (Option α) → List α
  | .empty => []
  | .node mark _ _ children siblings =>
      mark.toList ++ leafLabels children ++ leafLabels siblings

inductive FirstLeafForm : Forest (Option α) → Prop where
  | empty : FirstLeafForm .empty
  | node (mark : α) (lo hi : Nat) (children siblings : Forest (Option α)) :
      FirstLeafForm children → FirstLeafForm siblings →
      FirstLeafForm (.node none lo hi
        (.node (some mark) lo (lo+1) .empty children) siblings)

theorem run_correct (f : Forest α) :
    FirstLeafForm (run f).forest ∧
      leafLabels (run f).forest = entries f ∧
      (run f).visits = 2*nodes f+1 ∧
      (run f).emitted = 2*nodes f := by
  induction f with
  | empty => exact ⟨.empty, rfl, rfl, rfl⟩
  | node mark lo hi children siblings ihc ihs =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact FirstLeafForm.node mark lo hi _ _ ihc.1 ihs.1
      · simp only [run, leafLabels, ihc.2.1, ihs.2.1, entries,
          Option.toList_none, Option.toList_some, List.nil_append,
          List.cons_append, List.append_nil]
      · simp only [run, nodes]
        have hcv := ihc.2.2.1
        have hsv := ihs.2.2.1
        omega
      · simp only [run, nodes]
        have hce := ihc.2.2.2
        have hse := ihs.2.2.2
        omega

/-- One charge per recursive call, including empty calls, and one per
    fixed-size output node. Each charge covers a constant number of word-RAM
    field operations. -/
def charge (f : Forest α) : Nat := (run f).visits + (run f).emitted

theorem run_charge (f : Forest α) : charge f = 4*nodes f+1 := by
  have h := run_correct f
  simp only [charge]
  omega

theorem recorded_conversion [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V)
    (ho : RootedOrder E r V order)
    (he : Equiv h (History.run E 1 order (Size.initial r V))) :
    FirstLeafForm (run (PaperProjectionMachine.project r h).forest).forest ∧
      leafLabels (run (PaperProjectionMachine.project r h).forest).forest = order ∧
      charge (PaperProjectionMachine.project r h).forest ≤ 4*Size.nodes h+1 := by
  have hp := PaperProjection.projection_correct_words E r V order h hr hn hc ho he
  have hcvt := run_correct (PaperProjectionMachine.project r h).forest
  have hnodes : nodes (PaperProjectionMachine.project r h).forest = order.length := by
    have hmarks := hp.1.1
    rw [ForestFamily.family_marks] at hmarks
    have hlen := congrArg List.length hmarks
    simpa only [List.length_map, entries_length] using hlen
  have hsize : order.length ≤ Size.nodes h := by
    rw [PaperProjectionMachine.project_same] at hnodes
    have hh := RootProgram.correct r (SpanAnnotation.annotate_correct h 0)
      (RootForm.stored E r V order h ho he)
      (PopValidity.stored_valid E r V order h he)
    have hemit : nodes (ProjectionProgram.project r h) =
        (RootProgram.run r (SpanAnnotation.annotate h 0).tree).emitted := by
      rw [ProjectionProgram.forest_exact, GenericForest.map_nodes]
      exact hh.2.2.2.2.2
    have hvisit := hh.2.2.2.1
    have hemitted := hh.2.2.2.2.1
    omega
  refine ⟨hcvt.1, ?_, ?_⟩
  · have hmarks := hp.1.1
    rw [ForestFamily.family_marks] at hmarks
    exact hcvt.2.1.trans hmarks
  · rw [run_charge, hnodes]
    omega

end DynamicLexBFS.PaperConventionalSlice
