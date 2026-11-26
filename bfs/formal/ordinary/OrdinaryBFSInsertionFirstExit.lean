module
public import OrdinaryBFSInsertionNextDepth
public import OrdinaryBFSInsertionFirstOrder
public import OrdinaryBFSInsertionFirstEnds
public import OrdinaryBFSInsertionFirstRows

@[expose] public section

set_option autoImplicit false

/-! BFS:21 and BFS:25. The active first sweep runs the same outer
test as the later sweeps. Its selected-neighbor trace supplies the
next-work premise, including monitor-only work. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFirstExit
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionWindow OrdinaryBFSInsertionQueues
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerExit OrdinaryBFSFirstLayerTree OrdinaryBFSRemainingLayer
open OrdinaryBFSHeadQueueExit OrdinaryBFSSecondWindow OrdinaryBFSInitialParent OrdinaryBFSPostTailRows
open OrdinaryBFSInsertionBounds OrdinaryBFSInsertionStop OrdinaryBFSRowCounts Completion
open OrdinaryBFSInsertionLabels OrdinaryBFSInsertionFirstLabels OrdinaryBFSInsertionFirstOrder
open OrdinaryBFSInsertionNextDepth
open OrdinaryBFSInsertionFirstEnds OrdinaryBFSInsertionLevelArray
open OrdinaryBFSInsertionOwnerRows OrdinaryBFSInsertionFirstRows
variable {α : Type} [DecidableEq α]

theorem original_end_capacity (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (v : α) (known : v ∈ old.order) :
    old.level v < ends.size := by
  have present : old.level v ∈ old.order.map old.level := List.mem_map.mpr ⟨v,known,rfl⟩
  have entry : ends[old.level v]? =
      some ((old.order.map old.level).filter (fun k => decide (k ≤ old.level v))).length := by
    rw [stored,valid.ends]
    simp only [LevelEnds.endpoint,ite_eq_left present]
  exact (Array.getElem?_eq_some_iff.mp entry).1

theorem new_flag (r : α) (old : State α) (tree : VirtualTree.State α) (linked : Linked r old tree) (y : α) :
    (tree.level y).isNone = true ↔ y ∉ old.order := by
  rw [linked.levels]
  by_cases known : y ∈ old.order <;> simp [guardState,known]

structure FirstStage (G : α → α → Bool) (r : α) (old : State α)
    (w : Window) (target : Nat) (first : LayerResult α) (out : LevelExit) (done : List α) : Prop where
  ready : OrdinaryBFSParentBody.Ready r (fromState old w.write) done first.run.body.state
  labels : Labels G r done first.run.body.state.tree
  parentOrder : done.Pairwise (ParentOrder r first.run.body.state.tree done)
  returnedEnd : first.last = done.length
  nextRead : out.first = w.last+1
  last : out.last = done.length
  nonemptyLast : out.first ≤ out.last
  depth : out.depth = target
  endpoints : EndsAtExit out (done.map (storedLevel first.run.body.state.tree))
  rows : ∀ p ∈ done, storedLevel first.run.body.state.tree p < target →
    PrefixRow r first.run.body.state.tree done p
  stops : out.action ≠ .keepGoing → ∀ v, Reachable G r v ↔ v ∈ done
  nextExists : out.action = .keepGoing → ∃ v, AtDistance G r v (target+1)
  continues : out.action = .keepGoing → ∀ v ∈ old.order, old.level v < out.ends.size

theorem first_exit_exact (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ v, v ∈ succ y ↔ Dynamic.update true E x y y v = true)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (newNode : Bool)
    (newFlag : newNode = true ↔ y ∉ old.order) :
    ∃ w first out done, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧
      finishLevel ends newNode first.run.body.state.queues.laterPending (target-1)
        (fromState old w.write) first.run.body.state.numbering = some out ∧
      Correct r first.run.body.state.tree (afterSizes sizes x (old.parent y)) ∧
      FirstStage (Dynamic.update true E x y) r old w target first out done := by
  obtain ⟨w,first,done,prior,read,ran,cut,last,retained,emitted,beforeCut,_,outside,awake,offers,monitors,
    pickedDistance,needed,_,_⟩ :=
    first_layer_head_queue E succ r old valid tree linked sizes counts x y target begins successors
  obtain ⟨w',read',targetEq,_,_,_,_,write,_⟩ := active_window E r old valid x y target begins
  have same : w' = w := Option.some.inj (read'.symm.trans read)
  subst w'
  let G := Dynamic.update true E x y
  let s := first.run.body.state
  let lower := done.take w.last
  let layer := done.drop w.last
  have shape : lower ++ layer = done := List.take_append_drop _ _
  have ⟨bound,atDepth,_⟩ := second_window E r old valid x y target w done s begins read cut
  have lowerSize : lower.length = w.last := by simp [lower,Nat.min_eq_left (Nat.le_of_lt bound)]
  have through := (layer_semantics E r old valid x y target w done s begins read cut).1
  have headDepth : AtDistance G r y target :=
    (first_distances E r old valid x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
  have idleKnown (idle : ∀ p, s.queues.later p = none) (v : α) (metric : AtDistance G r v (target+1)) :
      v ∈ old.order := by
    by_cases known : v ∈ old.order
    · exact known
    · have work := needed v metric (fun oldMem => False.elim (known oldMem))
      have picked := work.elim (fun mem => ((offers v).mp mem).1) (fun mem => ((monitors v).mp mem).1)
      exact False.elim ((awake.mpr ⟨v,picked⟩) (idle y))
  have support (p : α) (active : s.queues.later p ≠ none) : p ∈ layer := by
    by_cases owner : p = y
    · subst p
      exact (atDepth y).mpr headDepth
    · exact False.elim (active (outside p owner))
  have witness (p : α) (active : s.queues.later p ≠ none) : ∃ v, AtDistance G r v (target+1) := by
    by_cases owner : p = y
    · subst p
      obtain ⟨v,picked⟩ := awake.mp active
      exact ⟨v,pickedDistance v picked⟩
    · exact False.elim (active (outside p owner))
  have stop := stop_on_split E r old valid x y w.write target newNode lower layer s newFlag
    (shape.symm ▸ cut.ready.written) (fun v => shape.symm ▸ through v) atDepth idleKnown cut.ready.marked support
  let action := decideExit newNode s.queues.laterPending done.length s.numbering.indexSize s.numbering.readSize w.last
  let updated := writeEnd ends newNode target done.length
  let out : LevelExit := ⟨w.last+1,done.length,target,action,trim updated target action⟩
  have depth : (target-1)+1 = target := by omega
  have previous : ends[target-1]? = some w.last := (stored _).trans (last_read old r x target w read)
  have previousAllocated := (Array.getElem?_eq_some_iff.mp previous).1
  have capacity := original_end_capacity E r old valid ends stored
  have finish : finishLevel ends newNode s.queues.laterPending (target-1)
      (fromState old w.write) s.numbering = some out := by
    simpa only [out,action,updated,depth] using finish_with_lengths (fromState old w.write) s.numbering
      w.last done.length write cut.ready.written.next ends newNode s.queues.laterPending (target-1) previous
  obtain ⟨lowerEnds,lowerLevels,layerLevels⟩ :=
    first_prefix_ends E r old valid x y target w done s begins read cut ends stored
  have head : ∃ v, AtDistance G r v ((target-1)+1) := ⟨y,depth.symm ▸ headDepth⟩
  have current := write_reachable_end E r old valid x y newNode newFlag ends (target-1) done.length
    previousAllocated capacity head
  have nonempty : layer ≠ [] := by
    intro empty
    have member := (atDepth y).mpr headDepth
    rw [show done.drop w.last = [] from empty] at member
    cases member
  have endpoints : EndsAtExit out (done.map (storedLevel s.tree)) := by
    have exactEnds := finish_written_layer ends newNode s.queues.laterPending (target-1)
      s.numbering.indexSize s.numbering.readSize lower layer old.level (storedLevel s.tree)
      lowerEnds previousAllocated (fun v mem => (lowerLevels v mem).1) (fun v mem => (lowerLevels v mem).2)
      (fun v mem => by simpa only [depth] using layerLevels v mem) nonempty
      (by simpa only [shape] using current)
    simpa only [out,action,updated,depth,shape,lowerSize] using exactEnds
  refine ⟨w,first,out,done,read,ran,finish,?_,cut.ready,first_labels E r old valid x y target w done s begins read cut,
    first_parent_order E r old valid x y target w done prior s begins read cut retained beforeCut emitted,
    last,rfl,rfl,bound,rfl,endpoints,
    first_processed_rows E r old valid x y target w done prior s begins read cut retained emitted,?_,?_,?_⟩
  · intro p
    exact ⟨afterRows old x y p,cut.rows p,size_formula E r old valid x y p target begins sizes counts⟩
  · simpa only [out,action,shape,lowerSize] using stop.1
  · intro continues
    exact continuing_has_next E r old valid x y w.write target newNode lower layer s
      (shape.symm ▸ cut.ready.written) (fun v => shape.symm ▸ through v) cut.ready.marked witness
      (by simpa only [out,action,shape,lowerSize] using continues)
  · intro continues
    have choose : action = .keepGoing := continues
    intro v known
    change old.level v < (trim updated target action).size
    rw [choose]
    exact Nat.lt_of_lt_of_le (capacity v known) (write_size_mono ends newNode target done.length)

end DynamicLexBFS.OrdinaryBFSInsertionFirstExit
