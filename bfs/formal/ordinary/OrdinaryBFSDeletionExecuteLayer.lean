module
public import OrdinaryBFSDeletionRepeatEntry
public import OrdinaryBFSDeletionFlagPartition
public import OrdinaryBFSDeletionVisitOrder
public import OrdinaryBFSDeletionStoredLevels
public import OrdinaryBFSDeletionParentRanks

@[expose] public section

set_option autoImplicit false

/-! BFS:28. Any later layer can execute from the loop invariant. The
guard checks, candidate list and indexed reads come from the stored
certificate and the actual linked prescan. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionExecuteLayer
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionFirstHit
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionCandidateEdges OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionVisitOrder OrdinaryBFSDeletionFlagPartition OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionLayerParents OrdinaryBFSDeletionWindowSemantics
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionWindowUnique
open OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionFirstLayer OrdinaryBFSNumberingSweep
open OrdinaryBFSFirstLayerParents OrdinaryBFSParentLoop OrdinaryBFSInsertionOwnerRows
open OrdinaryBFSDeletionStoredLevels OrdinaryBFSDeletionWindowLevels
open OrdinaryBFSDeletionWindowOrder OrdinaryBFSInsertionLabels
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem execute_layer (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (s : Body α) (base : Numbering α) (done : List α) (i fuel depth : Nat)
    (facts : LayerFacts (Dynamic.update false E x y) r y old s done i fuel depth)
    (numbered : Prefix base s.numbering done) (prior : done.Pairwise (OutsideOrder old y))
    (positive : 0 < i) (beforeWrite : i+fuel ≤ s.numbering.next)
    (ready : TreeReady r s) (pending : Pending scan s) (domain : s.tree.present = tree.present)
    (levels : StoredLevels (Dynamic.update false E x y) r old s done)
    (row : α → List α) (physical : ∀ p, ChildRow r s.tree p (row p))
    (rowSub : ∀ p, OwnerInWindow s i fuel p → (row p).Sublist (old.children p)) :
    ∃ out, runWindow r (depth+1) scan fuel i s = some out ∧
      TreeReady r out.body ∧ Pending scan out.body ∧ out.body.tree.present = tree.present ∧
      Prefix base out.body.numbering (done ++ out.written) ∧
      StoredLevels (Dynamic.update false E x y) r old out.body (done ++ out.written) ∧
      (∀ v, v ∈ out.written ↔ AtDistance (Dynamic.update false E x y) r v (depth+1)) ∧
      (∀ v, v ∈ done ++ out.written ↔ ∃ k, k ≤ depth+1 ∧ AtDistance (Dynamic.update false E x y) r v k) ∧
      (done ++ out.written).Pairwise (OutsideOrder old y) ∧
      out.written.Pairwise (ParentOrder r out.body.tree done) ∧
      (∀ v ∈ out.written, ∃ p, p ∈ done ∧ AtDistance (Dynamic.update false E x y) r p depth ∧
        VirtualTree.parent r out.body.tree v = some p ∧
        Earliest (Dynamic.update false E x y) (done ++ out.written) p v) ∧
      (∀ v, v ∉ out.written → VirtualTree.parent r out.body.tree v = VirtualTree.parent r s.tree v) ∧
      (∀ v, out.body.excluded v = true ↔ s.excluded v = true ∨ (v ∈ out.written ∧ Below old.parent y v)) ∧
      (∀ p, OwnerInWindow s i fuel p → PrefixRow r out.body.tree out.written p) ∧
      (∀ p row, ChildRow r s.tree p row → (∀ v ∈ row, Below old.parent y v → s.excluded v = true) →
        ¬ OwnerInWindow s i fuel p → ChildRow r out.body.tree p row) ∧
      (∀ p, ¬ OwnerInWindow s i fuel p → ∃ sub, ChildRow r out.body.tree p sub ∧ sub.Sublist (row p)) := by
  have scope := (linked_scan_partition E r x y old valid tree linked sizes counts cut pred edges scan scanned).1
  obtain ⟨actual,computed,listed,_,_,_⟩ := linked_scan_correct E r x y old valid tree linked sizes counts cut pred edges
  have same := Option.some.inj (scanned.symm.trans computed)
  subst actual
  have targets (p v : α) (mem : v ∈ scan.candidates p) : Below old.parent y v := ((listed p v).1 mem).1
  have offered (p v : α) (mem : v ∈ scan.candidates p) : v ≠ r ∧ p ≠ v ∧ s.tree.present v = true := by
    obtain ⟨inside,_,separate,_⟩ := (listed p v).1 mem
    have notY : y ≠ r := by
      intro eq
      rw [eq,valid.view.root_parent] at cut
      cases cut
    refine ⟨fun root => root_outside E r y old valid notY (root ▸ inside),separate,?_⟩
    rw [domain]
    exact (linked_presence r old tree linked v).2 (subtree_present E r x y v old valid cut inside)
  have owners (j : Nat) (lo : i ≤ j) (hi : j < i+fuel) :
      ∃ p, s.numbering.read j = some p ∧ s.tree.present p = true := by
    have cursor := numbered.next
    have bound : j-1 < done.length := by omega
    have record := numbered.readDone (j-1) bound
    rw [show j-1+1 = j by omega,List.getElem?_eq_getElem bound] at record
    obtain ⟨k,_,metric⟩ := (facts.covered done[j-1]).1 (List.getElem_mem bound)
    refine ⟨done[j-1],record,?_⟩
    rw [domain]
    exact (linked_presence r old tree linked _).2 (old_member_from_walk E r x y _ old valid k metric.1)
  have distinct (a b : Nat) (p : α) (lo : i ≤ a) (diff : a < b) (hi : b < i+fuel)
      (readA : s.numbering.read a = some p) (readB : s.numbering.read b = some p) : False := by
    have rankA := (prefix_read_rank base s.numbering done numbered a p (by omega) (by omega) readA).2
    have rankB := (prefix_read_rank base s.numbering done numbered b p (by omega) (by omega) readB).2
    omega
  obtain ⟨out,returned,afterReady,presence,numbers,afterPending,marks⟩ :=
    run_window r (depth+1) scan (Below old.parent y) scope targets fuel i s ready pending offered owners beforeWrite
  obtain ⟨layer,covered⟩ := later_window_complete E r x y old valid tree linked sizes counts pred edges cut scan
    scanned s done i fuel depth facts scope targets ready pending offered owners beforeWrite out returned
  have unique := run_window_unique r (depth+1) scan (Below old.parent y) scope targets fuel i s ready pending offered
    owners beforeWrite distinct done numbered.unique
    (fun v mem => ⟨fun inside => (facts.excluded v).2 ⟨mem,inside⟩,
      fun j p lo hi read => facts.frozen v mem p ⟨j,lo,hi,read⟩⟩) out returned
  have numberedAfter : Prefix base out.body.numbering (done ++ out.written) := by
    rw [numbers]
    exact emit_prefix base s.numbering done out.written numbered unique
  obtain ⟨ordered,parents,untouched⟩ := window_parent_order E r x y old valid tree linked sizes counts pred edges
    cut scan scanned s base done i fuel depth facts numbered prior positive beforeWrite scope targets ready pending
    offered owners row physical rowSub out returned
  have byRank (p : α) (owner : OwnerInWindow s i fuel p) :
      (row p).Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
    have sorted : old.order.Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb before
      simpa only [valid.view.bfs.2.1.idxOf_getElem a ha,valid.view.bfs.2.1.idxOf_getElem b hb] using before
    have within := rowSub p owner
    rw [valid.childLists p] at within
    exact sorted.sublist (within.trans List.filter_sublist)
  have indexed := (indexed_owner_order r (depth+1) scan (Below old.parent y) scope targets fuel i s ready pending
    offered owners beforeWrite distinct row physical old.order.idxOf byRank out returned).1
  have firstHit (v : α) (mem : v ∈ out.written) :=
    (run_window_first_hit r (depth+1) scan (Below old.parent y) scope targets fuel i s ready pending
      offered owners beforeWrite out returned v).2 mem
  have emittedOrder : out.written.Pairwise (ParentOrder r out.body.tree done) := by
    apply List.Pairwise.imp_of_mem _ indexed
    intro u v hu hv pair p q parentU parentV
    obtain ⟨j,p',jlo,jhi,jread,_,chosenU,_⟩ := firstHit u hu
    obtain ⟨k,q',klo,khi,kread,_,chosenV,_⟩ := firstHit v hv
    have eqP := Option.some.inj (chosenU.symm.trans parentU)
    have eqQ := Option.some.inj (chosenV.symm.trans parentV)
    subst p'
    subst q'
    have ranks := (pair p q j k parentU parentV jlo jhi klo khi jread kread).1
    have positionU := (prefix_read_rank base s.numbering done numbered j p (by omega) (by omega) jread).2
    have positionV := (prefix_read_rank base s.numbering done numbered k q (by omega) (by omega) kread).2
    change done.idxOf p ≤ done.idxOf q
    omega
  obtain ⟨completed,preserved,frame⟩ := run_window_rows r (depth+1) scan (Below old.parent y) scope targets fuel i s ready
    pending offered owners beforeWrite distinct out returned
  have labelOwner (j : Nat) (p : α) (lo : i ≤ j) (hi : j < i+fuel) (read : s.numbering.read j = some p) :
      s.tree.level p = some depth ∧ p ∉ out.written := by
    have mem := (prefix_read_rank base s.numbering done numbered j p (by omega) (by omega) read).1
    have metric := (facts.owners p).1 ⟨j,lo,hi,read⟩
    refine ⟨levels.seen p mem _ metric,?_⟩
    intro new
    have least := ((layer p).1 new).2 _ metric.1
    omega
  have labelChild (v : α) (mem : v ∈ out.written) :
      s.tree.level v = some (depth+1) ∨ (Below old.parent y v ∧ s.excluded v = false) := by
    have metric := (layer v).1 mem
    have fresh : v ∉ done := by
      intro priorV
      obtain ⟨k,bound,shortest⟩ := (facts.covered v).1 priorV
      have least := metric.2 _ shortest.1
      omega
    by_cases inside : Below old.parent y v
    · refine .inr ⟨inside,?_⟩
      cases flag : s.excluded v with
      | false => rfl
      | true => exact (fresh ((facts.excluded v).1 flag).1).elim
    · have inOld := old_member_from_walk E r x y v old valid _ metric.1
      have stays := outside_shortest E r x y v old valid inOld inside
      have equal := Nat.le_antisymm (stays.2 _ metric.1) (metric.2 _ stays.1)
      exact .inl (by rw [levels.fresh v fresh]; simp [guardState,inOld,equal])
  have labels := run_window_levels r depth scan (Below old.parent y) scope targets fuel i s ready pending
    offered owners beforeWrite out returned labelOwner labelChild
  refine ⟨out,returned,afterReady,afterPending,presence.trans domain,numberedAfter,
    written_levels _ r old s out.body done out.written depth levels labels (fun v => (layer v).1),
    layer,covered,ordered,emittedOrder,?_,frame,marks,completed,preserved,untouched⟩
  intro v mem
  obtain ⟨p,selected,first⟩ := parents v mem
  obtain ⟨j,q,lo,hi,atJ,_,chosen,_⟩ := firstHit v mem
  have equal := Option.some.inj (chosen.symm.trans selected)
  have inPrior := (prefix_read_rank base s.numbering done numbered j q (by omega) (by omega) atJ).1
  have distance := (facts.owners q).1 ⟨j,lo,hi,atJ⟩
  exact ⟨p,equal ▸ inPrior,equal ▸ distance,selected,first⟩

end DynamicLexBFS.OrdinaryBFSDeletionExecuteLayer
