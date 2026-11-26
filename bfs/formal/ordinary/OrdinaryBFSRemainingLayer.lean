module
public import OrdinaryBFSRemainingParent

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. Continue the indexed parent loop to the first layer's
endpoint with the rows and counts produced by the tail's relocation. -/
namespace DynamicLexBFS.OrdinaryBFSRemainingLayer
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSParentBody OrdinaryBFSParentLoop
open OrdinaryBFSInsertionWindow OrdinaryBFSInsertionQueues OrdinaryBFSParentEntry OrdinaryBFSPreTailLoop
open OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree
open OrdinaryBFSPostTail OrdinaryBFSPostTailRows OrdinaryBFSAfterTailCut OrdinaryBFSRemainingParent
variable {α : Type} [DecidableEq α]

structure AtCut (r : α) (old : OrdinaryBFSState.State α) (x y : α) (target : Nat) (w : Window)
    (i : Nat) (done : List α) (s : OrdinaryBFSParentBody.State α) : Prop where
  ready : Ready r (fromState old w.write) done s
  covered : CoveredPlus old x y i done
  fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target)
  quiet : ∀ v, s.tree.level v = some target → s.queues.monitor v = false
  here : s.queues.here = (OrdinaryBFSInsertionQueues.start x y).here
  rows : ∀ p, ChildRow r s.tree p (afterRows old x y p)
  inverse : ∀ j, j ≤ w.last → s.numbering.read j = (fromState old w.write).read j
  cursor : w.last < s.numbering.next

theorem emit_next (s : Numbering α) (row : List α) : (emit s row).next = s.next+row.length := by
  induction row generalizing s with
  | nil => simp [emit]
  | cons v vs ih => rw [emit,ih]; simp [place]; omega

theorem initial_cut (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (tree : VirtualTree.State α) (x y : α) (target : Nat) (w : Window) (done : List α)
    (lead moved : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w)
    (post : AfterTail E r old x y target w.write done moved)
    (frame : TailFrame r old tree x y target w.write lead moved)
    (rows : ∀ p, ChildRow r moved.tree p (afterRows old x y p)) :
    AtCut r old x y target w (old.order.idxOf x+1) (done ++ (old.children x ++ [y])) moved := by
  obtain ⟨u,found,_,_,_,_,_,write,_⟩ := active_window E r old h x y target begins
  have same : u = w := Option.some.inj (found.symm.trans read)
  subst u
  have oldest : w.last < lead.numbering.next := by have a := frame.cursor; omega
  have advanced : w.last < (emit lead.numbering (old.children x)).next := by rw [emit_next]; omega
  refine ⟨post.ready,start_cut E r old h x y target done begins post.before,post.fields,frame.quiet,post.here,rows,?_,?_⟩
  · intro j inParents
    have headWrite : j ≠ (emit lead.numbering (old.children x)).next := by omega
    rw [frame.numbering]
    simp only [place,ite_eq_right headWrite]
    rw [emit_keeps_early lead.numbering _ j (by omega),frame.prefixRead]
  · rw [frame.numbering]
    change w.last < (emit lead.numbering (old.children x)).next + 1
    omega

def suffixRows (r : α) (old : OrdinaryBFSState.State α) (x y : α) : Nat → Nat → List α
  | 0, _ => []
  | fuel+1, i => afterRows old x y (Relabel.position old.order r i) ++ suffixRows r old x y fuel (i+1)

theorem run_remaining (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (h : Valid E r old) (sizes : α → Nat)
    (x y : α) (target : Nat) (w : Window) (i fuel : Nat) (done : List α)
    (s : OrdinaryBFSParentBody.State α) (counts : ∀ p, sizes p = (afterRows old x y p).length)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (start : AtCut r old x y target w i done s)
    (past : old.order.idxOf x < i)
    (parents : ∀ j, i ≤ j → j < i+fuel → j < old.order.length ∧ j < w.last ∧
      old.level (Relabel.position old.order r j) = old.level x) :
    ∃ result output, runRange succ r (old.level x) sizes fuel i s = some result ∧
      AtCut r old x y target w (i+fuel) output result.body.state ∧
      output = done ++ suffixRows r old x y fuel i ∧
      result.body.state.tree = s.tree ∧ result.body.state.queues = s.queues ∧
      result.body.childVisits+done.length ≤ output.length ∧
      result.body.adjacencyVisits = 0 ∧ result.body.treeUnits = 0 ∧
      result.linkReads ≤ result.body.childVisits+2*fuel := by
  induction fuel generalizing i s done with
  | zero =>
    exact ⟨⟨⟨s,0,0,0⟩,0⟩,done,rfl,by simpa only [Nat.add_zero] using start,
      by simp [suffixRows],rfl,rfl,by simp,rfl,rfl,by simp⟩
  | succ fuel ih =>
    obtain ⟨inside,inParents,depth⟩ := parents i (Nat.le_refl _) (by omega)
    let owner := Relabel.position old.order r i
    let row := afterRows old x y owner
    have known : owner ∈ old.order := Relabel.position_mem old.order r i inside
    have rank : old.order.idxOf owner = i := ActualDistances.position_index old.order r h.view.bfs.2.1 i inside
    have different : owner ≠ x := fun eq => by rw [eq] at rank; omega
    have original : (fromState old w.write).index owner = some (i+1) := by
      simp [fromState,h.index owner,known,rank]
    have firstRead : s.numbering.read (i+1) = some owner := by
      rw [start.inverse _ (by omega)]
      exact ((base_inverse E r old h w.write).1 owner _ original).2
    have empty : s.queues.here owner = none := by simp [start.here,OrdinaryBFSInsertionQueues.start,setRow,different]
    have quiet : ∀ v ∈ row, s.queues.monitor v = false := fun v child =>
      start.quiet v (retained_level E r old h x y owner v target s begins depth
        ((later_mem E r old h x y owner v different).mp child).1 start.fields)
    have cut : CoveredPlus old x y (old.order.idxOf owner) done := by rw [rank]; exact start.covered
    obtain ⟨first,runFirst,shape,ready,covered,noArcs,noUnits,childCount,reads⟩ :=
      dispatch E succ r old h x y owner target w.write done s depth known different start.ready
        cut (start.rows owner) (sizes owner) (counts owner) empty quiet
    let mid := {s with numbering := emit s.numbering row}
    have advanced : AtCut r old x y target w (i+1) (done ++ row) mid := by
      rw [shape] at ready
      refine ⟨ready,by simpa only [rank] using covered,start.fields,start.quiet,start.here,start.rows,?_,?_⟩
      · intro j limited
        change (emit s.numbering row).read j = _
        rw [emit_keeps_early s.numbering row j (by have cursor := start.cursor; omega)]
        exact start.inverse j limited
      · change w.last < (emit s.numbering row).next
        rw [emit_next]
        have cursor := start.cursor
        omega
    have tailParents (j : Nat) (lower : i+1 ≤ j) (upper : j < i+1+fuel) :
        j < old.order.length ∧ j < w.last ∧ old.level (Relabel.position old.order r j) = old.level x :=
      parents j (by omega) (by omega)
    obtain ⟨last,output,ran,final,sequence,tree,queues,written,arcs,units,credits⟩ :=
      ih (i+1) (done ++ row) mid advanced (by omega) tailParents
    have childBound : first.body.childVisits ≤ row.length := by
      change first.body.childVisits ≤ (afterRows old x y owner).length
      rw [childCount]
      split <;> omega
    refine ⟨⟨combine first.body last.body,first.linkReads+last.linkReads⟩,output,?_,?_,?_,tree,queues,?_,?_,?_,?_⟩
    · have state : first.body.state = mid := shape
      simp [runRange,firstRead,←(active_bounds old x y target begins).2.1,runFirst,state,ran]
    · simpa only [combine,show i+(fuel+1) = i+1+fuel by omega] using final
    · simpa only [suffixRows,row,owner,List.append_assoc] using sequence
    · change first.body.childVisits + last.body.childVisits + done.length ≤ output.length
      simp only [List.length_append] at written
      omega
    · simp [combine,noArcs,arcs]
    · simp [combine,noUnits,units]
    · change first.linkReads+last.linkReads ≤ first.body.childVisits+last.body.childVisits+2*(fuel+1)
      omega

end DynamicLexBFS.OrdinaryBFSRemainingLayer
