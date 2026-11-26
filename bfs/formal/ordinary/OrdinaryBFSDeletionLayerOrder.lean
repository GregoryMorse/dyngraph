module
public import OrdinaryBFSDeletionLayerParents
public import OrdinaryBFSDeletionWindowOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The unaffected-order invariant extends through an executing
deletion window, including comparisons with vertices whose depth changes. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLayerOrder
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionFirstLayer OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionLayerParents
open OrdinaryBFSDeletionWindowOrder OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionWindowRows
open OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerParents
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem rank_of_depth (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (u v : α) (hu : u ∈ old.order) (hv : v ∈ old.order) (depth : old.level u < old.level v) :
    old.order.idxOf u < old.order.idxOf v := by
  apply Nat.lt_of_not_ge
  intro reverse
  have sorted := valid.view.sorted _ _ reverse (List.idxOf_lt_length_of_mem hu)
  rw [at_index old.order r v hv,at_index old.order r u hu] at sorted
  omega

theorem rank_of_parent_rank (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (u v p q : α) (hu : u ∈ old.order) (hv : v ∈ old.order) (ur : u ≠ r) (vr : v ≠ r)
    (up : old.parent u = some p) (vq : old.parent v = some q)
    (parents : old.order.idxOf p < old.order.idxOf q) : old.order.idxOf u < old.order.idxOf v := by
  apply Nat.lt_of_not_ge
  intro reverse
  rcases Nat.lt_or_eq_of_le reverse with opposite | equal
  · have oppositeParents := parent_order E r old valid v u q p hv hu vr ur vq up opposite
    omega
  · have same : v = u := by
      rw [← at_index old.order r v hv,← at_index old.order r u hu,equal]
    rw [same,up] at vq
    rw [Option.some.inj vq] at parents
    omega

theorem extend_outside_order (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (s : Body α) (base : Numbering α) (done : List α)
    (i fuel depth : Nat) (out : Result α)
    (facts : LayerFacts (Dynamic.update false E x y) r y old s done i fuel depth)
    (numbered : Prefix base s.numbering done) (prior : done.Pairwise (OutsideOrder old y))
    (positive : 0 < i) (beforeWrite : i+fuel ≤ s.numbering.next)
    (emitted : ∀ v, v ∈ out.written → AtDistance (Dynamic.update false E x y) r v (depth+1))
    (physicalOrder : out.written.Pairwise (OwnerOrder r s i fuel out old.order.idxOf (Below old.parent y)))
    (chosen : ∀ v ∈ out.written, ∃ j p, i ≤ j ∧ j < i+fuel ∧ s.numbering.read j = some p ∧
      VirtualTree.parent r out.body.tree v = some p ∧ Earliest (Dynamic.update false E x y) done p v ∧
      (¬ Below old.parent y v → old.parent v = some p ∧ ¬ Below old.parent y p)) :
    (done ++ out.written).Pairwise (OutsideOrder old y) := by
  have oldMem (v : α) (mem : v ∈ out.written) : v ∈ old.order :=
    old_member_from_walk E r x y v old valid _ (emitted v mem).1
  have oldLevel (v : α) (mem : v ∈ out.written) (outside : ¬ Below old.parent y v) :
      old.level v = depth+1 := by
    have stays := outside_shortest E r x y v old valid (oldMem v mem) outside
    exact Nat.le_antisymm (stays.2 _ (emitted v mem).1) ((emitted v mem).2 _ stays.1)
  refine List.pairwise_append.mpr ⟨prior,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ physicalOrder
    intro u v mu mv h outside
    have uOld := oldMem u mu
    have vOld := oldMem v mv
    have upper := old_distance_bound E r x y u old valid _ (emitted u mu).1
    have vLevel := oldLevel v mv outside
    change old.order.idxOf u < old.order.idxOf v
    by_cases less : old.level u < depth+1
    · exact rank_of_depth E r old valid u v uOld vOld (by omega)
    have uLevel : old.level u = depth+1 := by omega
    have notRoot (w : α) (d : old.level w = depth+1) : w ≠ r := by
      intro eq
      rw [eq,valid.view.root_level] at d
      omega
    obtain ⟨j,p,jlo,jhi,jread,pStored,pFirst,_⟩ := chosen u mu
    obtain ⟨k,q,klo,khi,kread,qStored,_,qOutside⟩ := chosen v mv
    obtain ⟨slots,tie⟩ := h p q j k pStored qStored jlo jhi klo khi jread kread
    rcases Nat.lt_or_eq_of_le slots with forward | same
    · obtain ⟨qParent,qOut⟩ := qOutside outside
      obtain ⟨pMem,pRank⟩ := prefix_read_rank base s.numbering done numbered j p (by omega) (by omega) jread
      obtain ⟨qMem,qRank⟩ := prefix_read_rank base s.numbering done numbered k q (by omega) (by omega) kread
      have order := outside_prefix_rank old y done prior p q pMem qMem (by omega) qOut
      obtain ⟨a,_,_,oldParent,_⟩ := valid.view.parents u uOld (notRoot u uLevel)
      obtain ⟨pd,_,pWalk⟩ := (facts.covered p).1 pMem
      have pOld := old_member_from_walk E r x y p old valid pd pWalk.1
      have first := earliest_le E r old.order u a p valid.view.bfs.2.1 (notRoot u uLevel)
        (valid.earliest ▸ oldParent) pOld (ArxivBFSMonotonic.delete_included E x y _ _ pFirst.2.1)
      exact rank_of_parent_rank E r old valid u v a q uOld vOld (notRoot u uLevel)
        (notRoot v vLevel) oldParent qParent (by omega)
    · exact tie same outside
  · intro u mu v mv outside
    obtain ⟨k,early,metric⟩ := (facts.covered u).1 mu
    have uOld := old_member_from_walk E r x y u old valid k metric.1
    have upper := old_distance_bound E r x y u old valid k metric.1
    have vLevel := oldLevel v mv outside
    exact rank_of_depth E r old valid u v uOld (oldMem v mv) (by omega)

end DynamicLexBFS.OrdinaryBFSDeletionLayerOrder
