module
public import OrdinaryBFSFirstLayerExit
public import OrdinaryBFSHeadQueue
public import OrdinaryBFSNextFrontier

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Connect the queue description to the exact scan in the
executable first layer. Interpret the selected successors in the edited
graph, and carry their queue and monitor status through rotation. -/
namespace DynamicLexBFS.OrdinaryBFSHeadQueueExit
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionWindow
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree OrdinaryBFSPostTail OrdinaryBFSAfterTailCut
open OrdinaryBFSFirstLayerExit OrdinaryBFSRemainingLayer OrdinaryBFSHeadOffer OrdinaryBFSHeadQueue
open OrdinaryBFSNextFrontier OrdinaryBFSInitialParent
variable {α : Type} [DecidableEq α]

theorem positive_prefix (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (write : Nat) (done : List α) (n : Numbering α) (ready : Prefix (fromState old write) n done)
    (p : α) (i : Nat) (found : n.index p = some i) : 0 < i := by
  by_cases present : p ∈ done
  · obtain ⟨j,inRange,atPosition⟩ := List.mem_iff_getElem.mp present
    have atOptional := List.getElem?_eq_some_iff.mpr ⟨inRange,atPosition⟩
    have rank := Option.some.inj (found.symm.trans (ready.indexDone j p atOptional))
    omega
  · rw [ready.indexRest p present] at found
    exact ((base_inverse E r old h write).1 p i found).1

theorem describe_head_trace (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (x y : α) (target write : Nat) (prior : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target))
    (trace : HeadScanTrace succ old x y target write prior s) :
    Described x y (selected s.tree.level s.tree.parent y target ((prior ++ old.children x) ++ [y]))
      s.tree.parent (succ y) s.queues := by
  obtain ⟨before,out,written,fresh,run,queues⟩ := trace
  have pos := positive_prefix E r old h write _ (place before y)
    (place_prefix (fromState old write) before (prior ++ old.children x) written y fresh)
  have apart := no_child_of_head_at_target E r old h tree rel x y target begins s.tree fields
  have described := scan_described (fromState old write) before (prior ++ old.children x) []
    (start x y) s.tree.level s.tree.parent x y target (succ y) out written fresh pos (fun v _ => apart v)
    (described_start x y _ _) run
  simpa only [queues,List.append_nil] using described

theorem selected_next_distance (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (tree : VirtualTree.State α) (rel : Linked r old tree) (x y v : α) (target : Nat)
    (written : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target))
    (chosen : selected s.tree.level s.tree.parent y target written v = true)
    (edge : Dynamic.update true E x y y v = true) :
    AtDistance (Dynamic.update true E x y) r v (target+1) := by
  have yLower := (active_bounds old x y target begins).2.2
  have away := selected_not_head s.tree.level s.tree.parent y target written v chosen
  have oldTooEarly : ¬(v ∈ old.order ∧ old.level v ≤ target) := by
    rintro ⟨mem,low⟩
    have oldLevel := congrArg (fun f : AuxFields.State α => f.level v) fields
    have stored : s.tree.level v = some (old.level v) := by
      simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,away,mem] using oldLevel
    have otherParent : s.tree.parent v ≠ some y := by
      intro raw
      have logical := (VirtualTree.raw_nonroot r s.tree v y (head_nonroot E r old tree h rel x y target begins)).mpr raw
      have parent := congrArg (fun f : AuxFields.State α => f.parent v) fields
      have former : old.parent v = some y := by
        simpa [VirtualTree.fields,AuxFields.put,oldFields,away,logical] using parent.symm
      have nonroot : v ≠ r := by intro eq; rw [eq,h.view.root_parent] at former; cases former
      obtain ⟨p,pMem,_,recorded,levels⟩ := h.view.parents v mem nonroot
      have same : p = y := Option.some.inj (recorded.symm.trans former)
      subst p
      have deeper := yLower pMem
      omega
    have noJump : ¬target+1 < old.level v := by omega
    have noTie : old.level v ≠ target+1 := by omega
    simp [selected,away,stored,otherParent,noJump,noTie] at chosen
  exact (next_distance E r old h x y v target begins).mpr
    ⟨away,fun mem => Nat.lt_of_not_ge (fun early => oldTooEarly ⟨mem,early⟩),Or.inr edge⟩

theorem new_at_next_distance (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y v : α) (target : Nat) (written : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target))
    (successor : v ∈ succ y ↔ Dynamic.update true E x y y v = true)
    (reaches : AtDistance (Dynamic.update true E x y) r v (target+1))
    (new : ∀ _ : v ∈ old.order, target+1 < old.level v) :
    Picked (selected s.tree.level s.tree.parent y target written) (succ y) v := by
  obtain ⟨away,_,either⟩ := (next_distance E r old h x y v target begins).mp reaches
  have edge := either.resolve_left (fun ⟨mem,exactLevel⟩ => (Nat.ne_of_gt (new mem)) exactLevel)
  have depth := congrArg (fun f : AuxFields.State α => f.level v) fields
  have hit : selected s.tree.level s.tree.parent y target written v = true := by
    by_cases seen : v ∈ old.order
    · have level : s.tree.level v = some (old.level v) := by
        simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,away,seen] using depth
      simp [selected,away,level,new seen]
    · have level : s.tree.level v = none := by
        simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,away,seen] using depth
      simp [selected,away,level]
  exact ⟨successor.mpr edge,hit⟩

theorem head_child_is_selected (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (x y v : α) (target : Nat) (written : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (fields : VirtualTree.fields r s.tree = AuxFields.put (oldFields old) y (some x) (some target))
    (successor : v ∈ succ y ↔ Dynamic.update true E x y y v = true) (child : v ∈ old.children y) :
    Picked (selected s.tree.level s.tree.parent y target written) (succ y) v ∧ s.tree.parent v = some y := by
  obtain ⟨mem,owner,level⟩ := child_depth E r old h y v child
  have away : v ≠ y := by intro eq; rw [eq] at level; omega
  have nonroot : v ≠ r := by intro eq; rw [eq,h.view.root_parent] at owner; cases owner
  obtain ⟨p,_,arc,recorded,_⟩ := h.view.parents v mem nonroot
  have same : p = y := Option.some.inj (recorded.symm.trans owner)
  subst p
  have parentEq := congrArg (fun f : AuxFields.State α => f.parent v) fields
  have logical : VirtualTree.parent r s.tree v = some y := by
    simpa [VirtualTree.fields,AuxFields.put,oldFields,away,owner] using parentEq
  have parent := (VirtualTree.raw_nonroot r s.tree v y (head_nonroot E r old tree h rel x y target begins)).mp logical
  have depthEq := congrArg (fun f : AuxFields.State α => f.level v) fields
  have depth : s.tree.level v = some (old.level v) := by
    simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,away,mem] using depthEq
  exact ⟨⟨successor.mpr (ArxivBFSMonotonic.insert_includes E x y y v arc),
    by simp [selected,away,depth,parent]⟩,parent⟩

theorem after_written_head (before rest : List α) (q p : α)
    (fresh : q ∉ before) (different : p ≠ q) :
    p ∉ before ++ [q] ↔ (before ++ q::rest).idxOf q < (before ++ q::rest).idxOf p := by
  have atHead : (before ++ q::rest).idxOf q = before.length := by simp [List.idxOf_append,fresh]
  rw [atHead]
  by_cases member : p ∈ before
  · have earlier := List.idxOf_lt_length_of_mem member
    simp [List.idxOf_append,member,Nat.not_lt.mpr (Nat.le_of_lt earlier)]
  · simp [List.idxOf_append,List.idxOf_cons,member,different,Ne.symm different] <;> omega

theorem selected_tie_at_exit (depth : α → Option Nat) (parent : α → Option α)
    (q v p : α) (lvl : Nat) (before rest : List α)
    (fresh : q ∉ before) (away : v ≠ q) (level : depth v = some (lvl+1))
    (recorded : parent v = some p) (different : p ≠ q) :
    selected depth parent q lvl (before ++ [q]) v = true ↔
      (before ++ q::rest).idxOf q < (before ++ q::rest).idxOf p := by
  simpa [selected,away,level,recorded,different] using after_written_head before rest q p fresh different

theorem first_layer_head_queue (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ v, v ∈ succ y ↔ Dynamic.update true E x y y v = true) :
    ∃ w result done prior, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some result ∧
      AtCut r old x y target w w.last done result.run.body.state ∧ result.last = done.length ∧
      prior = old.order.take prior.length ∧
      done = (prior ++ old.children x) ++ y::suffixRows r old x y
        (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1) ∧
      OrdinaryBFSPreTail.CoveredAt old (old.level x) (old.order.idxOf x) prior ∧
      let s := result.run.body.state
      let next := rotate s.queues
      let select := selected s.tree.level s.tree.parent y target ((prior ++ old.children x) ++ [y])
      Described x y select s.tree.parent (succ y) s.queues ∧
      (∀ p, p ≠ y → next.here p = none) ∧
      (next.here y ≠ none ↔ ∃ v, Picked select (succ y) v) ∧
      (∀ v, v ∈ bucket next.here y ↔ Picked select (succ y) v ∧ s.tree.parent v ≠ some y) ∧
      (∀ v, next.monitor v = true ↔ Picked select (succ y) v ∧ s.tree.parent v = some y) ∧
      (∀ v, Picked select (succ y) v → AtDistance (Dynamic.update true E x y) r v (target+1)) ∧
      (∀ v, AtDistance (Dynamic.update true E x y) r v (target+1) →
        (∀ _ : v ∈ old.order, target+1 < old.level v) →
        v ∈ bucket next.here y ∨ next.monitor v = true) ∧
      (∀ v ∈ old.children y, next.monitor v = true) ∧
      (∀ v p, v ≠ y → s.tree.level v = some (target+1) → s.tree.parent v = some p → p ≠ y →
        (select v = true ↔ done.idxOf y < done.idxOf p)) := by
  obtain ⟨w,result,done,read,run,cut,last,_,_,_,⟨prior,retained,sequence,beforeCut,trace⟩,_,_,_⟩ :=
    run_first_layer E succ r old h tree rel sizes counts x y target begins
  let s := result.run.body.state
  let select := selected s.tree.level s.tree.parent y target ((prior ++ old.children x) ++ [y])
  have description := describe_head_trace E succ r old h tree rel x y target w.write prior s begins cut.fields trace
  obtain ⟨outside,awake,offers,watched,_⟩ := rotated_head x y select s.tree.parent (succ y) s.queues description
  have shape : done = (prior ++ old.children x) ++ y::suffixRows r old x y
      (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1) := by
    simpa [List.append_assoc] using sequence
  refine ⟨w,result,done,prior,read,run,cut,last,retained,shape,beforeCut,description,outside,awake,offers,watched,
    ?_,?_,?_,?_⟩
  · intro v pick
    exact selected_next_distance E r old h tree rel x y v target _ s begins cut.fields pick.2 ((successors v).mp pick.1)
  · intro v reach new
    have pick : Picked select (succ y) v := new_at_next_distance E succ r old h x y v target
      ((prior ++ old.children x) ++ [y]) s begins cut.fields (successors v) reach new
    by_cases owner : s.tree.parent v = some y
    · exact Or.inr ((watched v).mpr ⟨pick,owner⟩)
    · exact Or.inl ((offers v).mpr ⟨pick,owner⟩)
  · intro v child
    exact (watched v).mpr (head_child_is_selected E succ r old h tree rel x y v target
      ((prior ++ old.children x) ++ [y]) s begins cut.fields (successors v) child)
  · intro v p away level recorded different
    obtain ⟨_,_,_,fresh,_,_⟩ := trace
    let rest := suffixRows r old x y (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1)
    rw [shape]
    exact selected_tie_at_exit s.tree.level s.tree.parent y v p target (prior ++ old.children x)
      rest fresh away level recorded different

end DynamicLexBFS.OrdinaryBFSHeadQueueExit
