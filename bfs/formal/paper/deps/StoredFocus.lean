module
public import CertificateFocus

@[expose] public section

namespace DynamicLexBFS.StoredFocus
open History CertificateHeap
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem map_cellwise (old new : Nat → List α) (order : List Nat)
    (hp : ∀ c, (new c).Perm (old c)) :
    IndexedSplit.Cellwise (order.map new) (order.map old) := by
  induction order with
  | nil => exact .nil
  | cons c cs ih => exact .cons (hp c) ih

def focus (state : StoredMachine.State α) (v : α) :
    Option Nat × StoredMachine.State α × Nat :=
  let prepared := CertificateFocus.focus state.base v
  (prepared.1,⟨prepared.2.1,state.visited⟩,prepared.2.2+1)

theorem focus_correct_cost (state : StoredMachine.State α) (seen : List α) (h : Tree α)
    (v : α) (hm : StoredMachine.Model state seen h) (hf : Partition.Front v (fringe h)) :
    ∃ c, (focus state v).1 = some c ∧
      StoredMachine.Model (focus state v).2.1 seen h ∧
      IndexedFront.peek (focus state v).2.1.base.partition = (some (c,v),4) ∧
      (focus state v).2.2 = 20 := by
  obtain ⟨cells,order,hr,hcells,hseen,hpositive,hbound⟩ := hm.1
  have hfront := (IndexedSplit.cellwise_front _ _ v hcells).mpr hf
  cases order with
  | nil =>
    obtain ⟨C,Q,hq,_⟩ := hfront
    simp at hq
  | cons c cs =>
    obtain ⟨C,Q,hq,hvC⟩ := hfront
    have hC : cells c = C := (List.cons.inj hq).1
    have hv : v ∈ cells c := hC.symm ▸ hvC
    have ho : state.base.partition.members.owner v = some c := (hr.members.1 v c).mpr hv
    have hp := IndexedFocus.focus_correct_cost state.base.partition cells c cs v hr hv
    have hi : IndexedMachine.Model (StoredMachine.project (focus state v).2.1) seen h := by
      refine ⟨IndexedFocus.afterCells cells c v,c :: cs,hp.2.1,?_,hseen,hpositive,hbound⟩
      exact CellwiseReplay.trans
        (map_cellwise cells (IndexedFocus.afterCells cells c v) (c :: cs)
          (IndexedFocus.after_cells_perm cells c v hv)) hcells
    obtain ⟨oldCells,oldOrder,shape,hbase,he⟩ := hm.2
    cases oldOrder with
    | nil =>
      have hz : state.base.partition.outer.next 0 = 0 := hbase.partition.outer.2.1
      have hh : state.base.partition.outer.next 0 = c := hr.outer.2.1.1
      have hc : c≠0 := by
        intro he
        exact (List.nodup_cons.mp hr.outer.1).1 (by simp [he])
      exact False.elim (hc (hh.symm.trans hz))
    | cons d ds =>
      have hd : d=c := hbase.partition.outer.2.1.1.symm.trans hr.outer.2.1.1
      subst d
      have hv' : v ∈ oldCells c := (hbase.partition.members.1 v c).mp ho
      have hb := CertificateFocus.focus_correct_cost state.base oldCells c ds shape v hbase hv'
      refine ⟨c,hb.1,⟨hi,⟨IndexedFocus.afterCells oldCells c v,c :: ds,shape,
        hb.2.1,hb.2.2.1.trans he⟩⟩,hb.2.2.2.1,?_⟩
      change (CertificateFocus.focus state.base v).2.2+1 = 20
      rw [hb.2.2.2.2]

end DynamicLexBFS.StoredFocus
