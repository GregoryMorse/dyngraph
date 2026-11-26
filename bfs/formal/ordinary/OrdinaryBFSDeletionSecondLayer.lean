module
public import OrdinaryBFSDeletionSecondInputs
public import OrdinaryBFSDeletionWindowLevels
public import OrdinaryBFSDeletionWindowUnique

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The actual second window runs whenever the first control
step continues. Its distance membership, both numbering directions,
actual stored levels and completed owner rows follow from the first
sweep's verified invariant. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionSecondLayer
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionFirstState OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionFirstControl OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionLayerCoverage
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionScan OrdinaryBFSDeletionFlagPartition
open OrdinaryBFSDeletionRepairState OrdinaryBFSNumberingSweep OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSDeletionSecondInputs OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSDeletionWindowLevels OrdinaryBFSDeletionWindowUnique OrdinaryBFSInsertionOwnerRows
open ArxivBFSBridge
variable {α : Type} [DecidableEq α]

theorem second_window_exact (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) (ends : Array Nat) (start : Active α) (out : Result α) (next : Sweep α)
    (first : firstRepair old r tree sizes x y pred = some (.running start out))
    (continued : step r start.scan (initialSweep start ends) = some (.again next)) :
    let done := old.order.take start.window.last ++ out.written
    let fuel := next.window.last+1-next.window.first
    ∃ later, runWindow r next.depth start.scan fuel next.window.first next.body = some later ∧
      TreeReady r later.body ∧ Pending start.scan later.body ∧ later.body.tree.present = tree.present ∧
      Prefix start.numbering later.body.numbering (done ++ later.written) ∧
      (∀ v, v ∈ later.written ↔ AtDistance (Dynamic.update false E x y) r v next.depth) ∧
      (∀ v, v ∈ done ++ later.written ↔ ∃ d, d ≤ next.depth ∧ AtDistance (Dynamic.update false E x y) r v d) ∧
      (∀ v, later.body.tree.level v =
        if v ∈ later.written then some next.depth else next.body.tree.level v) ∧
      (∀ p, OwnerInWindow next.body next.window.first fuel p → PrefixRow r later.body.tree later.written p) := by
  obtain ⟨depth,positive,within,cursor,scanned,ready,pending,domain,numbered,previousLevels,facts⟩ :=
    first_continuation_invariant E r x y old valid tree linked sizes counts pred rows edge ends start out next first continued
  obtain ⟨base,firstOut,matching,_,_,_,_,firstLayer,_⟩ :=
    first_layer_exact E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨sameBase,sameOut⟩ := FirstResult.running.inj (Option.some.inj (first.symm.trans matching))
  subst base
  subst firstOut
  let done := old.order.take start.window.last ++ out.written
  let i := next.window.first
  let fuel := next.window.last+1-i
  have scope := (linked_scan_partition E r x y old valid tree linked sizes counts edge pred rows start.scan scanned).1
  obtain ⟨observed,whenPrescanned,candidateSpec,_,_,_⟩ :=
    linked_scan_correct E r x y old valid tree linked sizes counts edge pred rows
  have sameScan := Option.some.inj (scanned.symm.trans whenPrescanned)
  subst observed
  have targets (p v : α) (onRow : v ∈ start.scan.candidates p) : Below old.parent y v :=
    ((candidateSpec p v).1 onRow).1
  have offered (p v : α) (onRow : v ∈ start.scan.candidates p) :
      v ≠ r ∧ p ≠ v ∧ next.body.tree.present v = true := by
    obtain ⟨inside,_,separate,_⟩ := (candidateSpec p v).1 onRow
    have notY : y ≠ r := by
      intro same
      rw [same,valid.view.root_parent] at edge
      cases edge
    refine ⟨fun root => root_outside E r y old valid notY (root ▸ inside),separate,?_⟩
    rw [domain]
    exact (linked_presence r old tree linked v).2 (subtree_present E r x y v old valid edge inside)
  have beforeWrite : i+fuel ≤ next.body.numbering.next := by
    dsimp [i,fuel]
    omega
  have oneRead (j : Nat) (begins : i ≤ j) (stops : j < i+fuel) :
      next.body.numbering.read j = done[j-1]? ∧ j-1 < done.length := by
    have cursorExact := numbered.next
    have jPos : 0 < j := by omega
    have present : j-1 < done.length := by
      change next.body.numbering.next = done.length+1 at cursorExact
      omega
    refine ⟨?_,present⟩
    have found := numbered.readDone (j-1) present
    simpa only [show j-1+1 = j by omega] using found
  have owners (j : Nat) (lo : i ≤ j) (hi : j < i+fuel) :
      ∃ p, next.body.numbering.read j = some p ∧ next.body.tree.present p = true := by
    obtain ⟨read,bound⟩ := oneRead j lo hi
    have point : done[j-1]? = some done[j-1] := List.getElem?_eq_getElem bound
    have inside : done[j-1] ∈ done := List.getElem_mem bound
    obtain ⟨d,_,distance⟩ := (facts.covered _).1 inside
    refine ⟨done[j-1],read.trans point,?_⟩
    rw [domain]
    exact (linked_presence r old tree linked _).2 (old_member_from_walk E r x y _ old valid d distance.1)
  have discrete (a b : Nat) (p : α) (lo : i ≤ a) (apart : a < b) (hi : b < i+fuel)
      (atA : next.body.numbering.read a = some p) (atB : next.body.numbering.read b = some p) : False := by
    obtain ⟨readA,_⟩ := oneRead a lo (by omega)
    obtain ⟨readB,_⟩ := oneRead b (by omega) hi
    obtain ⟨boundA,pointA⟩ := List.getElem?_eq_some_iff.1 (readA.symm.trans atA)
    obtain ⟨boundB,pointB⟩ := List.getElem?_eq_some_iff.1 (readB.symm.trans atB)
    have rankA := numbered.unique.idxOf_getElem (a-1) boundA
    have rankB := numbered.unique.idxOf_getElem (b-1) boundB
    change done.idxOf done[a-1] = a-1 at rankA
    change done.idxOf done[b-1] = b-1 at rankB
    rw [pointA] at rankA
    rw [pointB] at rankB
    omega
  obtain ⟨later,executed,afterReady,afterDomain,numbers,afterPending,_⟩ :=
    run_window r next.depth start.scan (Below old.parent y) scope targets fuel i next.body
      ready pending offered owners beforeWrite
  have atDepth : runWindow r (start.depth+1) start.scan fuel i next.body = some later := by
    simpa [depth] using executed
  obtain ⟨layer,coverage⟩ := later_window_complete E r x y old valid tree linked sizes counts
    pred rows edge start.scan scanned next.body done i fuel start.depth facts scope targets ready pending
    offered owners beforeWrite later atDepth
  have distinct := run_window_unique r next.depth start.scan (Below old.parent y) scope targets fuel i next.body
    ready pending offered owners beforeWrite discrete done numbered.unique
    (fun v mem => ⟨fun inSubtree => (facts.excluded v).2 ⟨mem,inSubtree⟩,
      fun j p lo hi found => facts.frozen v mem p ⟨j,lo,hi,found⟩⟩) later executed
  have finalNumbering : Prefix start.numbering later.body.numbering (done ++ later.written) := by
    rw [numbers]
    exact emit_prefix start.numbering next.body.numbering done later.written numbered distinct
  have ownerLabels (j : Nat) (p : α) (lo : i ≤ j) (hi : j < i+fuel)
      (read : next.body.numbering.read j = some p) :
      next.body.tree.level p = some start.depth ∧ p ∉ later.written := by
    have beforeMetric := (facts.owners p).1 ⟨j,lo,hi,read⟩
    have previous := (firstLayer p).2 beforeMetric
    refine ⟨(previousLevels p).trans (ite_eq_left previous),?_⟩
    intro emitted
    have min := ((layer p).1 emitted).2 _ beforeMetric.1
    omega
  have childLabels (v : α) (mem : v ∈ later.written) :
      next.body.tree.level v = some (start.depth+1) ∨ (Below old.parent y v ∧ next.body.excluded v = false) := by
    have metric := (layer v).1 mem
    have fresh : v ∉ done := by
      intro prior
      obtain ⟨d,le,reach⟩ := (facts.covered v).1 prior
      have min := metric.2 _ reach.1
      omega
    by_cases inside : Below old.parent y v
    · refine .inr ⟨inside,?_⟩
      cases marked : next.body.excluded v with
      | false => rfl
      | true => exact (fresh ((facts.excluded v).1 marked).1).elim
    · have oldMem := old_member_from_walk E r x y v old valid _ metric.1
      have original := outside_shortest E r x y v old valid oldMem inside
      have equal := Nat.le_antisymm (original.2 _ metric.1) (metric.2 _ original.1)
      have anticipated : v ∉ out.written := fun h => fresh (List.mem_append_right _ h)
      exact .inl (by simp [previousLevels v,anticipated,guardState,oldMem,equal])
  have exactLevels := run_window_levels r start.depth start.scan (Below old.parent y) scope targets fuel i
    next.body ready pending offered owners beforeWrite later atDepth ownerLabels childLabels
  have childRows := (run_window_rows r next.depth start.scan (Below old.parent y) scope targets fuel i
    next.body ready pending offered owners beforeWrite discrete later executed).1
  exact ⟨later,executed,afterReady,afterPending,afterDomain.trans domain,finalNumbering,
    by simpa [depth] using layer,by simpa only [depth] using coverage,
    by simpa [depth] using exactLevels,childRows⟩

end DynamicLexBFS.OrdinaryBFSDeletionSecondLayer
