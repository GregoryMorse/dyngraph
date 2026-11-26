module
public import OrdinaryBFSDeletionLayerCoverage
public import OrdinaryBFSDeletionFirstHit
public import OrdinaryBFSFirstLayerParents

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The stored first hit is the earliest updated predecessor.
The old parent of a retained vertex remains earliest because its rank
relative to every competing predecessor is preserved. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLayerParents
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionFirstHit
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionWindowCoverage
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionPrescan
open OrdinaryBFSDeletionFirstLayer OrdinaryBFSFirstLayerParents OrdinaryBFSNumberingSweep
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

def OutsideOrder (old : State α) (y u v : α) : Prop :=
  ¬ Below old.parent y v → old.order.idxOf u < old.order.idxOf v

theorem prefix_read_rank (base s : Numbering α) (done : List α) (numbered : Prefix base s done)
    (j : Nat) (p : α) (positive : 0 < j) (before : j < s.next) (read : s.read j = some p) :
    p ∈ done ∧ j = done.idxOf p + 1 := by
  have size := numbered.next
  have found := numbered.readDone (j-1) (by omega)
  rw [show j-1+1 = j by omega,read] at found
  obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.1 found.symm
  have rank := numbered.unique.idxOf_getElem (j-1) bound
  rw [value] at rank
  exact ⟨value ▸ List.getElem_mem bound,by omega⟩

theorem outside_prefix_rank (old : State α) (y : α) (done : List α)
    (ordered : done.Pairwise (OutsideOrder old y)) (u v : α)
    (hu : u ∈ done) (hv : v ∈ done) (earlier : done.idxOf u < done.idxOf v)
    (outside : ¬ Below old.parent y v) : old.order.idxOf u < old.order.idxOf v := by
  have bound := List.idxOf_lt_length_of_mem hv
  have ordering := List.pairwise_iff_getElem.1 ordered (i := done.idxOf u) (j := done.idxOf v)
    (by omega) bound earlier
  rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hu),List.getElem_idxOf bound] at ordering
  exact ordering outside

theorem layer_first_parent (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (scan : Scan α) (s : Body α) (base : Numbering α)
    (done : List α) (i fuel depth : Nat) (out : Result α) (v : α)
    (facts : LayerFacts (Dynamic.update false E x y) r y old s done i fuel depth)
    (numbered : Prefix base s.numbering done) (ordered : done.Pairwise (OutsideOrder old y))
    (positive : 0 < i) (beforeWrite : i+fuel ≤ s.numbering.next)
    (candidates : ∀ p, AtDistance (Dynamic.update false E x y) r p depth →
       (v ∈ scan.candidates p ↔ Below old.parent y v ∧ p ≠ v ∧ Dynamic.update false E x y p v = true))
    (metric : AtDistance (Dynamic.update false E x y) r v (depth+1))
    (hit : FirstHit r scan s i fuel v out) :
    ∃ j p, i ≤ j ∧ j < i+fuel ∧ s.numbering.read j = some p ∧
      VirtualTree.parent r out.body.tree v = some p ∧ Earliest (Dynamic.update false E x y) done p v ∧
      (¬ Below old.parent y v → old.parent v = some p ∧ ¬ Below old.parent y p) := by
  obtain ⟨j,p,lo,hi,read,eligible,parent,first⟩ := hit
  have pDist := (facts.owners p).1 ⟨j,lo,hi,read⟩
  obtain ⟨pMem,pRank⟩ := prefix_read_rank base s.numbering done numbered j p (by omega) (by omega) read
  have fresh : v ∉ done := by
    intro prior
    obtain ⟨k,bound,shortest⟩ := (facts.covered v).1 prior
    have least := metric.2 _ shortest.1
    omega
  have carried (kept : VirtualTree.parent r s.tree v = some p) : v ≠ y ∧ old.parent v = some p := by
    have account := (facts.unwritten v fresh).symm.trans kept
    by_cases atHead : v = y
    · simp [atHead] at account
    · exact ⟨atHead,(ite_eq_right atHead).symm.trans account⟩
  have keepOutside (avoids : ¬ Below old.parent y v) : old.parent v = some p ∧ ¬ Below old.parent y p := by
    rcases eligible with kept | ⟨offered,_⟩
    · exact ⟨(carried kept).2,fun inside => avoids (.child inside (carried kept).2)⟩
    · exact (avoids ((candidates p pDist).1 offered).1).elim
  have arc : Dynamic.update false E x y p v = true := by
    rcases eligible with kept | ⟨offered,_⟩
    · obtain ⟨notHead,oldParent⟩ := carried kept
      exact (ArxivBFSNonTreeDeletion.delete_edge_preserved E x y p v (fun removed => notHead removed.2)).trans
        (edge_of_parent E r old valid v p oldParent)
    · exact ((candidates p pDist).1 offered).2.2
  refine ⟨j,p,lo,hi,read,parent,⟨pMem,arc,?_⟩,keepOutside⟩
  intro q qMem qArc
  apply Nat.le_of_not_gt
  intro earlier
  obtain ⟨d,bound,qMetric⟩ := (facts.covered q).1 qMem
  have lower := metric.2 _ (.step qMetric.1 qArc)
  have eqDepth : d = depth := by omega
  rw [eqDepth] at qMetric
  by_cases inside : Below old.parent y v
  · obtain ⟨k,klo,khi,kread⟩ := (facts.owners q).2 qMetric
    obtain ⟨_,qRank⟩ := prefix_read_rank base s.numbering done numbered k q (by omega) (by omega) kread
    have separate : q ≠ v := by
      intro eq
      have least := metric.2 _ (eq ▸ qMetric.1)
      omega
    have free : s.excluded v = false := by
      cases flag : s.excluded v with
      | false => rfl
      | true => exact (fresh ((facts.excluded v).1 flag).1).elim
    exact first k q klo (by omega) kread (.inr ⟨(candidates q qMetric).2 ⟨inside,separate,qArc⟩,free⟩)
  · obtain ⟨oldParent,pOutside⟩ := keepOutside inside
    have order := outside_prefix_rank old y done ordered q p qMem pMem earlier pOutside
    have qOld := old_member_from_walk E r x y q old valid _ qMetric.1
    have notRoot : v ≠ r := by
      intro eq
      rw [eq,valid.view.root_parent] at oldParent
      cases oldParent
    have oldArc := ArxivBFSMonotonic.delete_included E x y _ _ qArc
    have bound := earliest_le E r old.order v p q valid.view.bfs.2.1 notRoot
      (valid.earliest ▸ oldParent) qOld oldArc
    omega

end DynamicLexBFS.OrdinaryBFSDeletionLayerParents
