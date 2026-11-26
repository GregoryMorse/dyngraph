module
public import OrdinaryBFSDeletionWindowSemantics
public import OrdinaryBFSDeletionFirstRows

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The actual initial cut and retained prefix supply the
invariants needed to start the ordered repair. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstOrder
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionFirstHit
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionScan OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow OrdinaryBFSDeletionFirstState
open OrdinaryBFSDeletionFirstRows OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionLayerParents
open OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionRepairState
open OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerParents OrdinaryBFSDeletionWindowSemantics
open OrdinaryBFSParentLoop OrdinaryBFSPostTailRows OrdinaryBFSCountedRowFrame
open VirtualOrderedEdges OwnedChildOrder ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem first_layer_facts (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (pred : α → List α) (start : Active α) (facts : FirstFacts r x y old pred start)
    (edge : old.parent y = some x) :
    LayerFacts (Dynamic.update false E x y) r y old (initialBody start) (old.order.take start.window.last)
      start.window.first (start.window.last+1-start.window.first) (old.level x) := by
  refine ⟨?_,?_,?_,fun v _ => facts.parents v,?_⟩
  · intro v
    rw [prefix_window E r x y old valid pred start facts v]
    constructor
    · rintro ⟨mem,bound⟩
      exact ⟨old.level v,bound,(early_distances E r x y v old valid edge _ bound).2 ⟨mem,rfl⟩⟩
    · rintro ⟨d,bound,metric⟩
      obtain ⟨mem,level⟩ := (early_distances E r x y v old valid edge _ bound).1 metric
      exact ⟨mem,level ▸ bound⟩
  · intro p
    exact (owner_window E r x y old valid pred start facts p).trans
      (early_distances E r x y p old valid edge _ (Nat.le_refl _)).symm
  · intro v mem p owner
    obtain ⟨j,lo,hi,read⟩ := owner
    exact (first_frozen E r x y old valid pred start facts edge v mem).2 j p lo hi read
  · intro v
    change false = true ↔ _
    refine ⟨fun impossible => Bool.noConfusion impossible,?_⟩
    rintro ⟨mem,inside⟩
    exact (first_frozen E r x y old valid pred start facts edge v mem).1 inside

theorem cut_row_sublist (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree) (edge : old.parent y = some x) :
    ∃ row : α → List α, (∀ p, ChildRow r (VirtualEdges.removeEdge r tree x y).1 p (row p)) ∧
      ∀ p, (row p).Sublist (old.children p) := by
  have oldParent : VirtualTree.parent r tree y = some x :=
    (congrArg (fun f : AuxFields.State α => f.parent y) (linked_fields E r old tree valid linked)).trans edge
  obtain ⟨before,physical,rows⟩ := read_frame r tree linked.model old.children linked.rows
  have cut := VirtualOrderedEdges.remove_edge r tree before x y linked.model physical oldParent
  have model := (VirtualEdges.remove_correct_cost r tree x y linked.model oldParent).1
  refine ⟨(before.detach r x y).real r,
    write_rows r (VirtualEdges.removeEdge r tree x y).1 model (before.detach r x y) cut,?_⟩
  intro p
  rw [show (before.detach r x y).real r p = eraseAt (before.real r) x y p from
    congrFun (detach_real r before x y) p,rows]
  by_cases same : p = x
  · simp only [eraseAt,OwnedChildLists.writeRow,same,ite_true]
    exact List.erase_sublist
  · simp only [eraseAt,OwnedChildLists.writeRow,same,ite_false]
    exact List.Sublist.refl _

theorem first_order (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) (start : Active α) (out : Result α)
    (ran : firstRepair old r tree sizes x y pred = some (.running start out)) :
    let done := old.order.take start.window.last
    let fuel := start.window.last+1-start.window.first
    (done ++ out.written).Pairwise (OutsideOrder old y) ∧
    (∀ v ∈ out.written, ∃ p, VirtualTree.parent r out.body.tree v = some p ∧
      Earliest (Dynamic.update false E x y) (done ++ out.written) p v) ∧
    (∀ p, ¬ OwnerInWindow (initialBody start) start.window.first fuel p → ∃ row,
      ChildRow r out.body.tree p row ∧ row.Sublist (old.children p)) := by
  obtain ⟨entered,returned⟩ := first_components old r x y tree sizes pred start out ran
  obtain ⟨canonical,computed,scanned,facts⟩ := first_guard_facts E r x y old valid tree linked sizes counts pred edges edge
  have same := Entry.repair.inj (Option.some.inj (entered.symm.trans computed))
  subst canonical
  obtain ⟨pending,offered,owners,beforeWrite,_⟩ := first_parameters E r x y old valid pred start facts edge
  have inputs := first_layer_facts E r x y old valid pred start facts edge
  have numbered : Prefix start.numbering (initialBody start).numbering (old.order.take start.window.last) := by
    change Prefix start.numbering start.numbering _
    rw [facts.numbering,facts.write]
    exact begin_prefix E r old valid _ facts.bounded
  have prior : (old.order.take start.window.last).Pairwise (OutsideOrder old y) := by
    apply List.Pairwise.sublist (List.take_sublist _ _)
    apply List.pairwise_iff_getElem.mpr
    intro a b aLt bLt early _
    simpa only [valid.view.bfs.2.1.idxOf_getElem a aLt,valid.view.bfs.2.1.idxOf_getElem b bLt] using early
  obtain ⟨row,physical,sub⟩ := cut_row_sublist E r x y old valid tree linked edge
  have prepared := prepared_tree old r x y tree sizes pred start entered
  have current (p : α) : ChildRow r (initialBody start).tree p (row p) := by
    change ChildRow r start.tree p (row p)
    rw [prepared]
    exact physical p
  have targets (p v : α) (mem : v ∈ start.scan.candidates p) : Below old.parent y v :=
    ((facts.listed p v).1 mem).1
  have run := window_parent_order E r x y old valid tree linked sizes counts pred edges edge start.scan scanned
    (initialBody start) start.numbering (old.order.take start.window.last) start.window.first
    (start.window.last+1-start.window.first) (old.level x) inputs numbered prior facts.positive beforeWrite
    facts.partition targets facts.ready pending offered owners row current (fun p _ => sub p) out
    (by simpa only [facts.depth] using returned)
  refine ⟨run.1,run.2.1,?_⟩
  intro p outside
  obtain ⟨remainder,frame,within⟩ := run.2.2 p outside
  exact ⟨remainder,frame,within.trans (sub p)⟩

end DynamicLexBFS.OrdinaryBFSDeletionFirstOrder
