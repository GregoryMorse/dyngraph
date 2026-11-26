module
public import OrdinaryBFSFastAlignment

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. The active insertion's first parent can have an unchanged
child block or the initial offer. Derive the distinctness and fast-path
conditions at this dispatch from the old BFS and the window endpoints. -/
namespace DynamicLexBFS.OrdinaryBFSFirstDispatch
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSParentBody OrdinaryBFSParentLoop OrdinaryBFSParentEntry
open OrdinaryBFSInitialParent OrdinaryBFSFastAlignment OrdinaryBFSLiveParent
variable {α : Type} [DecidableEq α]

theorem initial_aligned (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (h : Valid E r old) (tree : VirtualTree.State α) (x y owner : α) (cut : Nat)
    (within : cut ≤ old.order.length) (disjoint : ∀ v ∈ old.children owner, v ∉ old.order.take cut)
    (test : fast (startBody old tree (cut+1) x y) owner (old.children owner)) :
    Aligned (fromState old (cut+1)) (old.children owner) := by
  cases row : old.children owner with
  | nil =>
    intro j v found
    simp at found
  | cons first rest =>
    have belongs : first ∈ old.children owner := by simp [row]
    have oldMem := (child_depth E r old h owner first belongs).1
    rw [row] at test
    have positioned : (fromState old (cut+1)).index first = some (cut+1) := test.2
    have original : (fromState old (cut+1)).index first = some (old.order.idxOf first+1) := by
      simp [fromState,h.index first,oldMem]
    have same : old.order.idxOf first = cut := by
      have eq := Option.some.inj (original.symm.trans positioned)
      omega
    have retainedRow : retained old owner (old.order.take cut) = first::rest := by
      unfold retained
      calc
        _ = old.children owner := List.filter_eq_self.mpr (fun v member => decide_eq_true (disjoint v member))
        _ = first::rest := row
    exact retained_aligned E r old h (cut+1) (fromState old (cut+1)) (old.order.take cut) owner first rest
      (begin_prefix E r old h cut within) retainedRow positioned (by rw [same]; exact fun _ mem => mem)

theorem run_first_parent (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (h : Valid E r old) (tree : VirtualTree.State α) (physical : VirtualTree.Model r tree)
    (presence : ∀ v, tree.present v = true ↔ v ∈ old.order) (succ : α → List α)
    (x y owner : α) (target : Nat) (w : Window) (count : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w)
    (first : owner = Relabel.position old.order r (w.first-1))
    (childRow : ChildRow r tree owner (old.children owner)) (size : count = (old.children owner).length) :
    let s := startBody old tree w.write x y
    ∃ out, s.numbering.read w.first = some owner ∧ runLiveParent succ r owner target s count = some out ∧
      Ready r (fromState old w.write)
        (old.order.take w.last ++ (old.children owner ++ bucket s.queues.here owner)) out.body.state ∧
      out.linkReads = guardReads s owner count + (if fast s owner (old.children owner) then 0 else count+1) := by
  obtain ⟨u,readU,level,positive,notAfter,tailInside,within,write,span⟩ := active_window E r old h x y target begins
  have same : u = w := Option.some.inj (readU.symm.trans read)
  subst u
  have nonempty : w.first ≤ w.last := Nat.le_trans notAfter tailInside
  have jInOld : w.first-1 < old.order.length := by omega
  have jInPrefix : w.first-1 < min w.last old.order.length := by omega
  have firstValue : old.order[w.first-1] = owner := by
    rw [first,Relabel.position_eq old.order r (w.first-1) jInOld]
  have inPrefix : owner ∈ old.order.take w.last := List.mem_take_iff_getElem.mpr ⟨_,jInPrefix,firstValue⟩
  have ownerDepth : old.level owner = old.level x := by
    rw [first]
    exact (span _ jInOld).mp ⟨by omega,by omega⟩
  have endIndex : old.ends (old.level x) = some w.last := by simpa [level] using last_read old r x target w read
  have disjoint (v : α) (child : v ∈ old.children owner) : v ∉ old.order.take w.last := by
    intro earlier
    have before := prefix_depth E r old h _ w.last endIndex v earlier
    have depth := (child_depth E r old h owner v child).2.2
    omega
  let s := startBody old tree w.write x y
  have field : s.numbering.read w.first = some owner := by
    simp [s,startBody,fromState,Nat.ne_of_gt positive,List.getElem?_eq_getElem jInOld,firstValue]
  have ready : Ready r (fromState old w.write) (old.order.take w.last) s := by
    simpa only [s,write] using start_ready E r old tree h physical presence w.last (by omega) within x y
  have distinct : (old.order.take w.last ++ (old.children owner ++ bucket s.queues.here owner)).Nodup := by
    by_cases same : owner = x
    · have items : bucket s.queues.here x = [y] := by simp [s,startBody,bucket,OrdinaryBFSInsertionQueues.start,setRow]
      rw [same,items]
      exact initially_distinct E r old h x y target w begins read
    · have items : bucket s.queues.here owner = [] := by
        simp [s,startBody,bucket,OrdinaryBFSInsertionQueues.start,setRow,same]
      simp only [items,List.append_nil]
      refine List.nodup_append.mpr ⟨h.view.bfs.2.1.take,?_,?_⟩
      · rw [h.childLists owner]
        exact h.view.bfs.2.1.filter _
      · intro v before q child same
        subst q
        exact disjoint v child before
  have safety : fast s owner (old.children owner) → Aligned s.numbering (old.children owner) := by
    intro test
    have test' : fast (startBody old tree (w.last+1) x y) owner (old.children owner) := by simpa only [s,write] using test
    simpa only [s,startBody,write] using initial_aligned E r old h tree x y owner w.last within disjoint test'
  obtain ⟨out,ran,after,_,reads,_,_⟩ := live_correct succ r _ _ s owner target _ count ready inPrefix childRow size distinct safety
  exact ⟨out,field,ran,after,by simpa only [size] using reads⟩

end DynamicLexBFS.OrdinaryBFSFirstDispatch
