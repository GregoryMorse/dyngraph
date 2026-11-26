module
public import OrdinaryBFSSecondOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The second sweep reads each owner before the head from
the emitted numbering. These owners emit their retained child rows,
with no adjacency scans or tree edits. -/
namespace DynamicLexBFS.OrdinaryBFSSecondBeforeHead
open OrdinaryBFSState OrdinaryBFSInitialParent OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSRemainingLayer OrdinaryBFSFirstLayerMetric
open OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow OrdinaryBFSSecondFrontier
open OrdinaryBFSSecondOrder OrdinaryBFSPostTailRows OrdinaryBFSAfterTailCut OrdinaryBFSFastAlignment
open OrdinaryBFSParentEntry OrdinaryBFSParentLoop OrdinaryBFSLiveParent OrdinaryBFSLiveChildChain
open OrdinaryBFSPostTailScan OrdinaryBFSPreTailLoop OrdinaryBFSRemainingParent
variable {α : Type} [DecidableEq α]

def seenRows (r : α) (old : State α) (x y : α) (parents : List α) (first : Nat) : Nat → List α
  | 0 => []
  | n+1 => seenRows r old x y parents first n ++ afterRows old x y (Relabel.position parents r (first+n))

theorem seen_rows (r : α) (old : State α) (x y v : α) (parents : List α) (first n : Nat) :
    v ∈ seenRows r old x y parents first n ↔
    ∃ j, first ≤ j ∧ j < first+n ∧ v ∈ afterRows old x y (Relabel.position parents r j) := by
  induction n with
  | zero => simp [seenRows]; omega
  | succ n ih =>
    rw [seenRows,List.mem_append,ih]
    constructor
    · rintro (⟨j,lo,hi,row⟩ | final)
      · exact ⟨j,lo,by omega,row⟩
      · exact ⟨first+n,by omega,by omega,final⟩
    · rintro ⟨j,lo,hi,row⟩
      by_cases before : j < first+n
      · exact Or.inl ⟨j,lo,before,row⟩
      · have equal : j = first+n := by omega
        exact Or.inr (equal ▸ row)

theorem quiet_dispatch (succ : α → List α) (r : α) (base : Numbering α)
    (done row : List α) (s : OrdinaryBFSParentBody.State α) (owner : α) (lvl count : Nat)
    (ready : OrdinaryBFSParentBody.Ready r base done s) (active : owner ∈ done)
    (physical : ChildRow r s.tree owner row) (stored : count = row.length)
    (empty : s.queues.here owner = none) (quiet : ∀ v ∈ row, s.queues.monitor v = false)
    (unique : (done ++ row).Nodup) (aligned : fast s owner row → Aligned s.numbering row) :
    ∃ out, runLiveParent succ r owner lvl s count = some out ∧
      out.body.state = {s with numbering := emit s.numbering row} ∧
      OrdinaryBFSParentBody.Ready r base (done ++ row) out.body.state ∧
      out.body.childVisits ≤ row.length ∧ out.body.adjacencyVisits = 0 ∧ out.body.treeUnits = 0 ∧
      out.linkReads ≤ out.body.childVisits+2 := by
  have pending : bucket s.queues.here owner = [] := by simp [bucket,empty]
  have distinct : (done ++ (row ++ bucket s.queues.here owner)).Nodup := by simpa [pending] using unique
  let next := {s with numbering := emit s.numbering row}
  let visits := if fast s owner row then 0 else row.length
  have silent : runChildren succ r owner lvl s row = some ⟨next,row.length,0,0⟩ :=
    quiet_children succ r owner lvl s row (fun v mem => ⟨by simp [pending],quiet v mem⟩)
  have computed : runParent succ r owner lvl s row = some ⟨next,visits,0,0⟩ := by
    by_cases quick : fast s owner row
    · simp [runParent,quick,next,visits,emit_aligned s.numbering row (aligned quick)]
    · simpa [runParent,quick,pending,visits] using silent
  obtain ⟨out,reference,ran⟩ := live_refines succ r base done s owner lvl row count ready active
    physical stored distinct
  rw [computed] at reference
  cases reference
  obtain ⟨w,live,nextReady,_,_,_,_⟩ := live_correct succ r base done s owner lvl row count ready
    active physical stored distinct aligned
  rw [ran] at live
  cases live
  have guard : guardReads s owner count ≤ 1 := by unfold guardReads; split <;> omega
  refine ⟨_,ran,rfl,by simpa [pending] using nextReady,?_,rfl,rfl,?_⟩
  · change visits ≤ row.length
    unfold visits
    split <;> omega
  · change guardReads s owner count + (if fast s owner row then 0 else row.length+1) ≤ visits+2
    unfold visits
    split <;> simp_all <;> omega

theorem step (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done prior : List α)
    (first s : OrdinaryBFSParentBody.State α) (i : Nat) (sizes : α → Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done first)
    (frontier : InitialRows (Dynamic.update true E x y) r old x y target done (rotateState first))
    (order : ∀ p q, p ∈ done → q ∈ done → p ≠ y → q ≠ y →
      old.order.idxOf p < old.order.idxOf q → done.idxOf p < done.idxOf q)
    (earliestHead : ∀ p ∈ prior, y ∈ old.order → old.level y = target → old.order.idxOf p < old.order.idxOf y)
    (headIndex : done.idxOf y = prior.length) (priorShape : prior = done.take prior.length)
    (beforeHead : w.last+i < done.idxOf y) (tree : s.tree = first.tree)
    (queues : s.queues = (rotateState first).queues)
    (stored : ∀ p, sizes p = (afterRows old x y p).length)
    (ready : OrdinaryBFSParentBody.Ready r (fromState old w.write)
      (done ++ seenRows r old x y done w.last i) s) :
    let p := Relabel.position done r (w.last+i)
    ∃ out, s.numbering.read (w.last+i+1) = some p ∧
      runLiveParent succ r p (target+1) s (sizes p) = some out ∧
      out.body.state.tree = first.tree ∧ out.body.state.queues = (rotateState first).queues ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write)
        (done ++ seenRows r old x y done w.last (i+1)) out.body.state ∧
      out.body.childVisits ≤ (afterRows old x y p).length ∧
      out.body.adjacencyVisits = 0 ∧ out.body.treeUnits = 0 ∧ out.linkReads ≤ out.body.childVisits+2 := by
  let G := Dynamic.update true E x y
  let p := Relabel.position done r (w.last+i)
  let written := done ++ seenRows r old x y done w.last i
  have bound : w.last+i < done.length := by have upper := List.idxOf_le_length (a := y) (l := done); omega
  have pMem : p ∈ done := Relabel.position_mem done r _ bound
  have pRank : done.idxOf p = w.last+i :=
    ActualDistances.position_index done r cut.ready.written.unique _ bound
  have pOther : p ≠ y := by intro eq; rw [eq] at pRank; omega
  have point : done[w.last+i]? = some p := by
    rw [List.getElem?_eq_getElem bound]
    exact congrArg some (Relabel.position_eq done r _ bound).symm
  obtain ⟨_,depth,indices⟩ := second_window E r old h x y target w done first begins read cut
  obtain ⟨q,placed,_,atDepth⟩ := indices (w.last+i) (by omega) bound
  have same : p = q := Option.some.inj ((cut.ready.written.readDone _ bound).trans point |>.symm |>.trans placed)
  have pDepth : AtDistance G r p target := same.symm ▸ atDepth
  obtain ⟨_,pOld,pLevel⟩ := ((first_distances E r old h x y target begins p target (Nat.le_refl _)).mp
    pDepth).resolve_left (fun eq => pOther eq.1)
  have notTail := owner_not_tail E r old h x y p target begins pDepth
  have rows := cut.rows p
  have physical : ChildRow r s.tree p (afterRows old x y p) := tree.symm ▸ rows
  have watch : ∀ v ∈ afterRows old x y p, s.queues.monitor v = false := by
    rw [queues]
    exact frontier.quietOthers p pDepth pOther
  have empty : s.queues.here p = none := by rw [queues]; exact frontier.emptyOthers p pOther
  have prefixDistinct : (done ++ afterRows old x y p).Nodup := by
    have distinct := frontier.rowDistinct p pDepth
    simpa [bucket,frontier.emptyOthers p pOther] using distinct
  have rowFresh (v : α) (child : v ∈ afterRows old x y p) : v ∉ written := by
    intro already
    rcases List.mem_append.mp already with early | priorRow
    · exact (List.nodup_append.mp prefixDistinct).2.2 v early v child rfl
    · obtain ⟨j,_,hi,seen⟩ := (seen_rows r old x y v done w.last i).mp priorRow
      let q := Relabel.position done r j
      have qRank : done.idxOf q = j :=
        ActualDistances.position_index done r cut.ready.written.unique j (by omega)
      obtain ⟨_,kept,_,depthAt⟩ := indices j (by omega : w.last ≤ j) (by omega)
      have qDepth : AtDistance G r q target := by
        change AtDistance G r (Relabel.position done r j) target
        rw [Relabel.position_eq done r j (by omega : j < done.length)]
        have actual := cut.ready.written.readDone j (by omega)
        rw [List.getElem?_eq_getElem (by omega : j < done.length),kept] at actual
        exact Option.some.inj actual ▸ depthAt
      have qNotTail := owner_not_tail E r old h x y q target begins qDepth
      have pOwn := (child_depth E r old h p v ((later_mem E r old h x y p v notTail).mp child).1).2.1
      have qOwn := (child_depth E r old h q v ((later_mem E r old h x y q v qNotTail).mp seen).1).2.1
      have equal := Option.some.inj (pOwn.symm.trans qOwn)
      rw [equal,qRank] at pRank
      omega
  have unique : (written ++ afterRows old x y p).Nodup :=
    List.nodup_append.mpr ⟨ready.written.unique,(List.nodup_append.mp prefixDistinct).2.1,
      fun v earlier z child equal => rowFresh z child (equal ▸ earlier)⟩
  have headMem : y ∈ done := (List.drop_sublist w.last done).subset
    ((depth y).mpr ((first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr
      (Or.inl ⟨rfl,rfl⟩)))
  have headWritten : y ∈ written := List.mem_append_left _ headMem
  have origin (v : α) (seen : v ∈ old.order) (level : old.level v ≤ target) : v ∈ done := by
    by_cases eq : v = y
    · exact eq.symm ▸ headMem
    · exact ((layer_semantics E r old h x y target w done first begins read cut).1 v).mpr
        ⟨old.level v,level,(first_distances E r old h x y target begins v (old.level v) level).mpr
          (Or.inr ⟨eq,seen,rfl⟩)⟩
  have retainedRow : retained old p written = afterRows old x y p := by
    rw [retained,later_row E r old h x y p notTail]
    apply List.filter_congr
    intro v child
    by_cases eq : v = y
    · subst v
      simp [headWritten]
    · have live := rowFresh v ((later_mem E r old h x y p v notTail).mpr ⟨child,eq⟩)
      simp [eq,live]
  have aligned : fast s p (afterRows old x y p) → Aligned s.numbering (afterRows old x y p) := by
    cases shape : afterRows old x y p with
    | nil => intro _ j v hit; simp at hit
    | cons a tail =>
      intro fastTest
      have oldChild := ((later_mem E r old h x y p a notTail).mp (by simp [shape])).1
      have oldRow (v : α) (mem : v ∈ old.order.take (old.order.idxOf a)) : v ∈ written := by
        have seen := (List.take_sublist _ _).subset mem
        have lower := rank_of_take E r old h _ v mem
        by_cases isHead : v = y
        · exact isHead.symm ▸ headWritten
        by_cases shallower : old.level v ≤ target
        · exact List.mem_append_left _ (origin v seen shallower)
        have oneStep : old.level v = target+1 := by
          have aMem := (child_depth E r old h p a oldChild).1
          have aLevel := (child_depth E r old h p a oldChild).2.2
          have relative := h.view.sorted (old.order.idxOf v) (old.order.idxOf a) (by omega)
            (List.idxOf_lt_length_of_mem aMem)
          rw [at_index old.order r v seen,at_index old.order r a aMem] at relative
          omega
        have notRoot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at oneStep; omega
        obtain ⟨q,known,_,qOwn,levels⟩ := h.view.parents v seen notRoot
        have qLevel : old.level q = target := by omega
        have qEarlier : old.order.idxOf q < old.order.idxOf p := by
          have ap := (child_depth E r old h p a oldChild).2.1
          have aRoot : a ≠ r := by intro eq; rw [eq,h.view.root_parent] at ap; cases ap
          have compare := parent_order E r old h v a q p seen (child_depth E r old h p a oldChild).1
            notRoot aRoot qOwn ap lower
          by_cases tied : old.order.idxOf q = old.order.idxOf p
          · have equal := congrArg (Relabel.position old.order r) tied
            rw [at_index old.order r q known,at_index old.order r p pOld] at equal
            subst q
            have original : v ∈ old.children p := by rw [h.childLists]; simp [seen,qOwn]
            have keeps := ((later_mem E r old h x y p v notTail).mpr ⟨original,isHead⟩)
            rw [shape] at keeps
            rcases List.mem_cons.mp keeps with same | later
            · rw [same] at lower
              omega
            · have ranks : (a::tail).Pairwise (fun u z => old.order.idxOf u < old.order.idxOf z) := by
                rw [←shape,later_row E r old h x y p notTail,h.childLists]
                exact ((old_ranks_ordered E r old h).sublist List.filter_sublist).sublist List.filter_sublist
              have incompatible := (List.pairwise_cons.mp ranks).1 v later
              omega
          · omega
        have qOther : q ≠ y := by
          intro eq
          subst q
          have pInPrior : p ∈ prior := priorShape.symm ▸ List.mem_take_iff_getElem.mpr
            ⟨w.last+i,by rw [←headIndex]; omega,(Relabel.position_eq done r _ bound).symm⟩
          have before := earliestHead p pInPrior known qLevel
          omega
        have qDepth : AtDistance G r q target := (first_distances E r old h x y target begins q target
          (Nat.le_refl _)).mpr (Or.inr ⟨qOther,known,qLevel⟩)
        have qAt := (depth q).mpr qDepth
        have qNew := (List.drop_sublist w.last done).subset qAt
        have afterCut : w.last ≤ done.idxOf q := by
          obtain ⟨k,kBound,kAt⟩ := List.mem_iff_getElem.mp qAt
          rw [List.getElem_drop] at kAt
          rw [←kAt,cut.ready.written.unique.idxOf_getElem]
          omega
        have earlierNew := order q p qNew pMem qOther pOther qEarlier
        have row : v ∈ old.children q := by rw [h.childLists]; simp [seen,qOwn]
        have kept := (later_mem E r old h x y q v (owner_not_tail E r old h x y q target begins qDepth)).mpr ⟨row,isHead⟩
        have atRank := at_index done r q qNew
        exact List.mem_append_right _ ((seen_rows r old x y v done w.last i).mpr
          ⟨done.idxOf q,afterCut,by omega,atRank.symm ▸ kept⟩)
      exact retained_aligned E r old h w.write s.numbering written p a tail ready.written
        (retainedRow.trans shape) fastTest.2 oldRow
  obtain ⟨out,run,form,newReady,visits,scans,edits,reads⟩ := quiet_dispatch succ r (fromState old w.write)
    written (afterRows old x y p) s p (target+1) (sizes p) ready (List.mem_append_left _ pMem)
    physical (stored p) empty watch unique aligned
  have placed' : s.numbering.read (w.last+i+1) = some p := by
    rw [ready.written.readDone _ (by rw [List.length_append]; omega),List.getElem?_append_left bound]
    exact point
  exact ⟨out,placed',run,by rw [form]; exact tree,by rw [form]; exact queues,
    by simpa only [written,seenRows,List.append_assoc,p] using newReady,visits,scans,edits,reads⟩

theorem run_prefix (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done prior : List α)
    (first s : OrdinaryBFSParentBody.State α) (i fuel : Nat) (sizes : α → Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done first)
    (frontier : InitialRows (Dynamic.update true E x y) r old x y target done (rotateState first))
    (order : ∀ p q, p ∈ done → q ∈ done → p ≠ y → q ≠ y →
      old.order.idxOf p < old.order.idxOf q → done.idxOf p < done.idxOf q)
    (earliestHead : ∀ p ∈ prior, y ∈ old.order → old.level y = target → old.order.idxOf p < old.order.idxOf y)
    (headIndex : done.idxOf y = prior.length) (priorShape : prior = done.take prior.length)
    (beforeHead : w.last+i+fuel ≤ done.idxOf y) (tree : s.tree = first.tree)
    (queues : s.queues = (rotateState first).queues)
    (stored : ∀ p, sizes p = (afterRows old x y p).length)
    (ready : OrdinaryBFSParentBody.Ready r (fromState old w.write)
      (done ++ seenRows r old x y done w.last i) s) :
    ∃ out, runRange succ r target sizes fuel (w.last+i) s = some out ∧
      out.body.state.tree = first.tree ∧ out.body.state.queues = (rotateState first).queues ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write)
        (done ++ seenRows r old x y done w.last (i+fuel)) out.body.state ∧
      out.body.childVisits + (seenRows r old x y done w.last i).length ≤
        (seenRows r old x y done w.last (i+fuel)).length ∧
      out.body.adjacencyVisits = 0 ∧ out.body.treeUnits = 0 ∧ out.linkReads ≤ out.body.childVisits+2*fuel := by
  induction fuel generalizing i s with
  | zero =>
    exact ⟨⟨⟨s,0,0,0⟩,0⟩,rfl,tree,queues,by simpa using ready,by simp,rfl,rfl,by simp⟩
  | succ fuel ih =>
    obtain ⟨a,owner,runA,treeA,queuesA,readyA,countA,scansA,unitsA,readsA⟩ :=
      step E succ r old h x y target w done prior first s i sizes begins read cut frontier order
        earliestHead headIndex priorShape (by omega) tree queues stored ready
    obtain ⟨b,runB,treeB,queuesB,readyB,countB,scansB,unitsB,readsB⟩ :=
      ih (s := a.body.state) (i := i+1) (by omega) treeA queuesA readyA
    have index : w.last+i+1 = w.last+(i+1) := by omega
    have next : i+(fuel+1) = i+1+fuel := by omega
    refine ⟨⟨combine a.body b.body,a.linkReads+b.linkReads⟩,?_,treeB,queuesB,?_,?_,?_,?_,?_⟩
    · rw [←index] at runB
      simp [runRange,owner,runA,runB]
    · simpa only [combine,next] using readyB
    · change a.body.childVisits + b.body.childVisits + (seenRows r old x y done w.last i).length ≤
        (seenRows r old x y done w.last (i+(fuel+1))).length
      simp only [seenRows,List.length_append] at countB
      rw [next]
      omega
    · simp [combine,scansA,scansB]
    · simp [combine,unitsA,unitsB]
    · change a.linkReads+b.linkReads ≤ a.body.childVisits+b.body.childVisits+2*(fuel+1)
      omega

end DynamicLexBFS.OrdinaryBFSSecondBeforeHead
