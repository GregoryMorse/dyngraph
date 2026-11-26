module
public import OrdinaryBFSSecondHead
public import OrdinaryBFSCountedRowFrame
public import OrdinaryBFSInsertionOwnerRows

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Use the actual numbered head to split the second sweep.
The first segment reaches the head without changing any child count.
Resume from the same tree together with the size index produced by the
head's relocations. -/
namespace DynamicLexBFS.OrdinaryBFSCountedSecond
open OrdinaryBFSState OrdinaryBFSInitialParent OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSRemainingLayer OrdinaryBFSFirstLayerMetric
open OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow OrdinaryBFSSecondBeforeHead
open OrdinaryBFSSecondHead OrdinaryBFSPostTailRows OrdinaryBFSParentLoop OrdinaryBFSLiveChildChain OrdinaryBFSLiveParent
open OrdinaryBFSPreTailLoop OrdinaryBFSRowCounts OrdinaryBFSCountedParent OrdinaryBFSFirstLayerTree
open OrdinaryBFSCountedRowFrame
open OrdinaryBFSInsertionOwnerRows
open OrdinaryBFSHeadEffects OrdinaryBFSSecondFrontier OrdinaryBFSLayerTrace
variable {α : Type} [DecidableEq α]

structure ReachedHead (α : Type) where
  passed : CountedCursor α
  last : Nat

def runCountedToHead (succ : α → List α) (r y : α) (target previous : Nat) (first : LayerResult α)
    (sizes : α → Nat) : Option (ReachedHead α) := do
  let s := rotateState first.run.body.state
  let headRank ← s.numbering.index y
  let fuel := headRank-(previous+1)
  let before ← runRange succ r target sizes fuel previous s
  let owner ← before.body.state.numbering.read headRank
  let head ← runCountedParent succ r owner (target+1) before.body.state sizes
  return ⟨join ⟨before,sizes,fuel⟩ head,headRank⟩

def runCountedSecond (succ : α → List α) (r y : α) (target previous : Nat) (first : LayerResult α)
    (sizes : α → Nat) : Option (CountedCursor α) := do
  let head ← runCountedToHead succ r y target previous first sizes
  (runCountedRange succ r target (first.last-head.last) head.last head.passed.cursor.body.state
    head.passed.sizes).map (join head.passed)

theorem resume_from_head (succ : α → List α) (r y : α) (target previous : Nat) (first : LayerResult α)
    (sizes : α → Nat) (head : ReachedHead α) (run : runCountedToHead succ r y target previous first sizes = some head) :
    runCountedSecond succ r y target previous first sizes =
      (runCountedRange succ r target (first.last-head.last) head.last head.passed.cursor.body.state
        head.passed.sizes).map (join head.passed) := by
  simp [runCountedSecond,run]

theorem finish_at_head (succ : α → List α) (r y : α) (target previous : Nat) (first : LayerResult α)
    (sizes : α → Nat) (head : ReachedHead α) (run : runCountedToHead succ r y target previous first sizes = some head)
    (finished : head.last = first.last) :
    runCountedSecond succ r y target previous first sizes = some head.passed := by
  have remaining : first.last-head.last = 0 := by omega
  rw [resume_from_head succ r y target previous first sizes head run,remaining]
  simp [runCountedRange,join,combine]

theorem counted_second_head (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ v, v ∈ succ y ↔ Dynamic.update true E x y y v = true) :
    ∃ w first done head, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧
      AtCut r old x y target w w.last done first.run.body.state ∧ first.last = done.length ∧
      let nextSizes := afterSizes sizes x (old.parent y)
      let fuel := done.idxOf y-w.last
      let s := rotateState first.run.body.state
      runCountedToHead succ r y target w.last first nextSizes = some head ∧
      runRange succ r target nextSizes (fuel+1) w.last s = some head.passed.cursor ∧
      head.last = done.idxOf y+1 ∧
      Correct r head.passed.cursor.body.state.tree head.passed.sizes ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write)
        ((done ++ seenRows r old x y done w.last fuel) ++
          (afterRows old x y y ++ bucket s.queues.here y)) head.passed.cursor.body.state ∧
      head.passed.countUnits ≤ fuel+1+9*(bucket s.queues.here y).length ∧
      (∀ p, p ≠ y → ChildRow r head.passed.cursor.body.state.tree p
        ((afterRows old x y p).filter (fun v =>
          decide (VirtualTree.parent r head.passed.cursor.body.state.tree v = some p)))) ∧
      (∀ v, v ∉ bucket s.queues.here y →
        VirtualTree.parent r head.passed.cursor.body.state.tree v =
          VirtualTree.parent r first.run.body.state.tree v) ∧
      Effects r y (target+1) done (afterRows old x y y ++ bucket s.queues.here y) s
        head.passed.cursor.body.state ∧
      head.passed.cursor.body.adjacencyVisits =
        ((afterRows old x y y ++ bucket s.queues.here y).map (fun v => (succ v).length)).sum ∧
      (∀ p, p ≠ y → ChildRow r head.passed.cursor.body.state.tree p
        ((afterRows old x y p).filter (fun v => decide (v ∉ bucket s.queues.here y)))) ∧
      InitialRows (Dynamic.update true E x y) r old x y target done s ∧
      (∀ p q, p ∈ done → q ∈ done → p ≠ y → q ≠ y →
        old.order.idxOf p < old.order.idxOf q → done.idxOf p < done.idxOf q) ∧
      (∀ v ∈ afterRows old x y y ++ bucket s.queues.here y, Dynamic.update true E x y y v = true) ∧
      HeadTies (Dynamic.update true E x y) old y target done first.run.body.state ∧
      (∀ v, s.queues.exclude v = true ↔ v = y ∨ v ∈ afterRows old x y y ++ bucket s.queues.here y) ∧
      (∃ lead, lead.tree = first.run.body.state.tree ∧ lead.queues = s.queues ∧
        Trace succ r y (target+1) (fromState old w.write) (done ++ seenRows r old x y done w.last fuel)
          (afterRows old x y y ++ bucket s.queues.here y) lead head.passed.cursor.body.state) ∧
      head.passed.cursor.linkReads ≤ head.passed.cursor.body.childVisits+2*(fuel+1) ∧
      head.passed.cursor.body.treeUnits ≤ 36*head.passed.cursor.body.childVisits ∧
      ChildRow r head.passed.cursor.body.state.tree y (afterRows old x y y ++ bucket s.queues.here y) ∧
      (head.last < first.last → ∃ p,
        head.passed.cursor.body.state.numbering.read (head.last+1) = some p ∧
        AtDistance (Dynamic.update true E x y) r p target ∧
        ∃ row, ChildRow r head.passed.cursor.body.state.tree p row ∧ head.passed.sizes p = row.length) := by
  obtain ⟨w,first,done,lead,oldHead,out,read,firstRun,cut,last,lower,upper,_,leadRun,approached,_,_,headRead,
    headRun,joined,post,scanned,links,edits,initial,order,arcs,ties,exclusion⟩ :=
      run_through_head E succ r old h tree rel sizes counts x y target begins successors
  let G := Dynamic.update true E x y
  let f := first.run.body.state
  let s := rotateState f
  let nextSizes := afterSizes sizes x (old.parent y)
  let i := done.idxOf y
  let fuel := i-w.last
  let written := done ++ seenRows r old x y done w.last fuel
  let row := afterRows old x y y
  have mem : y ∈ done := List.idxOf_lt_length_iff.mp upper
  have atHead : done[i]? = some y := by rw [List.getElem?_eq_getElem upper,List.getElem_idxOf]
  have indexed : s.numbering.index y = some (i+1) := cut.ready.written.indexDone i y atHead
  have counted : Correct r lead.body.state.tree nextSizes := by
    intro p
    exact ⟨afterRows old x y p,approached.tree.symm ▸ cut.rows p,
      size_formula E r old h x y p target begins sizes counts⟩
  have real : ChildRow r lead.body.state.tree y row := approached.tree.symm ▸ cut.rows y
  obtain ⟨moved,actual,plain,after,maintained,charge,_⟩ :=
    counted_parent succ r (fromState old w.write) written lead.body.state y (target+1) row nextSizes
      approached.ready (List.mem_append_left _ mem) real counted approached.distinct approached.aligned
  have same : moved.cursor = oldHead := Option.some.inj (plain.symm.trans headRun)
  let head : ReachedHead α := ⟨join ⟨lead,nextSizes,fuel⟩ moved,i+1⟩
  have offset : (i+1)-(w.last+1) = fuel := by dsimp [fuel]; omega
  have yRead : lead.body.state.numbering.read (i+1) = some y := headRead
  have oldDispatch : runLiveParent succ r y (target+1) lead.body.state (nextSizes y) = some oldHead := headRun
  have lifted : runCountedToHead succ r y target w.last first nextSizes = some head := by
    have ranked : (rotateState first.run.body.state).numbering.index y = some (i+1) := indexed
    have reached : runRange succ r target nextSizes fuel w.last (rotateState first.run.body.state) = some lead := leadRun
    simp [runCountedToHead,ranked,offset,reached,yRead,actual,head]
  have adjacent : w.last+fuel = i := by dsimp [fuel]; omega
  have singleton : runRange succ r target nextSizes 1 (w.last+fuel) lead.body.state = some oldHead := by
    rw [adjacent]
    simp [runRange,yRead,oldDispatch,combine]
  have glued := run_range_join succ r target nextSizes fuel 1 w.last s lead oldHead leadRun singleton
  have cursor : head.passed.cursor = out := by
    have sameRun := Option.some.inj (glued.symm.trans joined)
    simpa only [head,join,same] using sameRun
  have restored : Correct r head.passed.cursor.body.state.tree head.passed.sizes := maintained
  have liveRows : ∀ p, ChildRow r lead.body.state.tree p (afterRows old x y p) :=
    fun p => approached.tree.symm ▸ cut.rows p
  obtain ⟨retained,parents⟩ := live_row_frame succ r (fromState old w.write) written lead.body.state y
    (target+1) row (nextSizes y) moved.cursor (afterRows old x y) liveRows approached.ready
    (List.mem_append_left _ mem) real (size_formula E r old h x y y target begins sizes counts)
    approached.distinct plain after.tree
  have liveLevel : (lead.body.state.tree.level y).getD 0+1 = target+1 := by simp [approached.depth]
  obtain ⟨effects,arcCount,trace⟩ := head_live succ r y (target+1) (fromState old w.write) written row
    lead.body.state moved.cursor (nextSizes y) approached.ready (List.mem_append_left _ mem) real
    (size_formula E r old h x y y target begins sizes counts) approached.distinct approached.other liveLevel
    approached.kinds approached.sleep plain
  let t := head.passed.cursor.body.state
  have offered (v : α) (mem : v ∈ bucket lead.body.state.queues.here y) :
      VirtualTree.parent r lead.body.state.tree v ≠ some y ∧ lead.body.state.queues.monitor v = false := by
    have kind := approached.kinds v (List.mem_append_right _ mem)
    rw [Kind,ite_eq_left mem] at kind
    exact ⟨fun parent => kind.1 ((VirtualTree.raw_nonroot r lead.body.state.tree v y approached.other).mp parent),kind.2⟩
  have headRow : ChildRow r t.tree y (row ++ bucket s.queues.here y) := by
    have liveRow := live_owner_row succ r (fromState old w.write) written lead.body.state y
      (target+1) (nextSizes y) moved.cursor (afterRows old x y) liveRows approached.ready
      (List.mem_append_left _ mem) (size_formula E r old h x y y target begins sizes counts)
      approached.distinct offered plain after.tree
    change ChildRow r moved.cursor.body.state.tree y
      (afterRows old x y y ++ bucket (rotateState f).queues.here y)
    rw [approached.queues] at liveRow
    exact liveRow
  have exactly : Effects r y (target+1) done (row ++ bucket s.queues.here y) s t := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro v relevant
      exact effects.written v (by simpa only [approached.queues] using relevant)
    · intro v outside
      have same := effects.parent v (by simpa only [approached.queues] using outside)
      exact same.trans (congrArg (fun tree => VirtualTree.parent r tree v) approached.tree)
    · intro v outside
      have same := effects.level v (by simpa only [approached.queues] using outside)
      exact same.trans (congrArg (fun tree : VirtualTree.State α => tree.level v) approached.tree)
    · intro p member
      have outside := effects.here p (List.mem_append_left _ member)
      rw [approached.queues] at outside
      exact outside
    · intro v outside p member nonroot owns
      have original : VirtualTree.parent r lead.body.state.tree v = some p := by rw [approached.tree]; exact owns
      have monitor := effects.monitor v (by simpa only [approached.queues] using outside) p
        (List.mem_append_left _ member) nonroot original
      rw [approached.queues] at monitor
      exact monitor
  have oldParents (v : α) (pending : v ∉ bucket s.queues.here y) :
      VirtualTree.parent r t.tree v = VirtualTree.parent r f.tree v := by
    have outside : v ∉ bucket lead.body.state.queues.here y := by rw [approached.queues]; exact pending
    exact (parents v outside).trans (congrArg (fun tree => VirtualTree.parent r tree v) approached.tree)
  have fixedRows (p : α) (different : p ≠ y) : ChildRow r t.tree p
      ((afterRows old x y p).filter (fun v => decide (v ∉ bucket s.queues.here y))) := by
    have found : ChildRow r t.tree p ((afterRows old x y p).filter
        (fun v => decide (VirtualTree.parent r t.tree v = some p))) := retained p different
    have eq : (afterRows old x y p).filter (fun v => decide (VirtualTree.parent r t.tree v = some p)) =
        (afterRows old x y p).filter (fun v => decide (v ∉ bucket s.queues.here y)) := by
      apply List.filter_congr
      intro v member
      by_cases pending : v ∈ bucket s.queues.here y
      · have now := (exactly.written v (List.mem_append_right _ pending)).1
        simp [now,pending,Ne.symm different]
      · have old := ((row_spec r f.tree cut.ready.tree p _ (cut.rows p)).2 v).mp member
        simp [oldParents v pending,old,pending]
    exact eq ▸ found
  have allArcs : head.passed.cursor.body.adjacencyVisits =
      ((row ++ bucket s.queues.here y).map (fun v => (succ v).length)).sum := by
    rw [cursor,scanned,←same]
    simpa only [approached.queues] using arcCount
  refine ⟨w,first,done,head,read,firstRun,cut,last,lifted,by simpa only [cursor] using joined,
    rfl,restored,by simpa only [cursor] using post,?_,retained,oldParents,exactly,allArcs,fixedRows,initial,order,arcs,ties,
    exclusion,⟨lead.body.state,approached.tree,approached.queues,by rw [approached.queues] at trace; exact trace⟩,
    by simpa only [cursor] using links,by simpa only [cursor] using edits,headRow,?_⟩
  · have charged : moved.countUnits ≤ 1+9*(bucket s.queues.here y).length := by
      simpa only [approached.queues] using charge
    change fuel+moved.countUnits ≤ fuel+1+9*(bucket s.queues.here y).length
    omega
  · intro remaining
    have before : w.last ≤ head.last := by change w.last ≤ i+1; omega
    have inside : head.last < done.length := last ▸ remaining
    obtain ⟨p,lookup,_,depth⟩ := (second_window E r old h x y target w done f begins read cut).2.2
      head.last before inside
    have point : done[head.last]? = some p := (cut.ready.written.readDone _ inside).symm.trans lookup
    have here : out.body.state.numbering.read (head.last+1) = some p := by
      rw [post.written.readDone _ (by simp only [List.length_append]; omega),
        List.getElem?_append_left (by simp only [List.length_append]; omega),List.getElem?_append_left inside]
      exact point
    exact ⟨p,by simpa only [cursor] using here,depth,restored p⟩

end DynamicLexBFS.OrdinaryBFSCountedSecond
