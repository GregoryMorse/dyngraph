module
public import PaperProjectionMachine
public import StarEnumeration
public import CandidateCertificate
public import CandidateBounds
public import ComponentOrders
public import PaperComponentPath

@[expose] public section

/-! S01.model/S02.interfaces: exact projection and component-concatenation
claims. The verifier keeps the manuscript's supplied-valid-order domain;
its old selected-cost receipt is not promoted to a complete RAM theorem. -/
namespace DynamicLexBFS.PaperProjection
open History Completion
variable {α : Type} [DecidableEq α]

theorem projection_correct_words (E : α → α → Bool) (r : α) (V order : List α) (h : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    ProjectionCost.Represents E r order (PaperProjectionMachine.project r h).forest ∧
      (PaperProjectionMachine.project r h).words ≤ 384*Size.nodes h := by
  have hmeaning := (ProjectionCost.recorded_projection E r V order h hr hn hc ho he).1
  have hcost := PaperProjectionMachine.project_words r h
    (RootForm.stored E r V order h ho he) (PopValidity.stored_valid E r V order h he)
  have hpositive : 0 < Size.nodes h := by cases h <;> simp only [Size.nodes] <;> omega
  refine ⟨?_,by omega⟩
  rw [PaperProjectionMachine.project_same]
  exact hmeaning

theorem component_concatenation (E : α → α → Bool) (V order : List α)
    (hs : ComponentCut.Symmetric E) (hc : Closed E V) (hn : V.Nodup) :
    ClassicalLabels.ClassicalOrder E V order ↔ order.Perm V ∧
      ∃ blocks, blocks.flatten = order ∧ ComponentOrders.ComponentOrders E blocks :=
  ComponentOrders.component_concatenation E V order hs hc hn

theorem arbitrary_component_order (E : α → α → Bool) (blocks reordered : List (List α))
    (hp : blocks.Perm reordered) (hn : blocks.flatten.Nodup) (hb : ComponentOrders.ComponentOrders E blocks) :
    ClassicalLabels.ClassicalOrder E blocks.flatten reordered.flatten :=
  ComponentOrders.reorder_components E blocks reordered hp hn hb

theorem supplied_valid_order_verifier (E : α → α → Bool) (succ : α → List α) (r : α)
    (V order : List α) (C : CandidateCertificate.Input α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup) :
    (CandidateCertificate.check succ r V order C).1 = true ↔
      Equiv (CandidateTree.forget C.tree) (run E 1 order (Size.initial r V)) ∧
        CandidateCaches.Valid V order C.tree C.leaf C.rest C.residue :=
  (CandidateCertificate.check_correct_cost E succ r V order C hr hn hc ho ha hs).1

end DynamicLexBFS.PaperProjection
