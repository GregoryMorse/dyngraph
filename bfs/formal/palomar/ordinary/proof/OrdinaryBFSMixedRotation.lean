module
public import OrdinaryBFSLiveSweepRun

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. A complete mixed sweep supplies the precise rotated
queue state. The log includes quiet writes for rank comparisons and
records offers only at actual scans. -/
namespace DynamicLexBFS.OrdinaryBFSMixedRotation
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSNextScanMetric OrdinaryBFSNextScanLog
open OrdinaryBFSLayerPredecessors OrdinaryBFSMixedChildren OrdinaryBFSLayerRecords OrdinaryBFSThirdFrontier
open OrdinaryBFSSecondWindow OrdinaryBFSFrontierPriority OrdinaryBFSLiveSweepRun OrdinaryBFSRowCounts
open OrdinaryBFSInsertionWindow OrdinaryBFSFirstLayerExit OrdinaryBFSSecondComplete OrdinaryBFSCountedSecond
open OrdinaryBFSCountedParent OrdinaryBFSPostTailRows
open OrdinaryBFSLiveSweepOrder
variable {α : Type} [DecidableEq α]

structure Rotation (G : α → α → Bool) (succ : α → List α) (r y : α) (old : State α) (lvl : Nat)
    (baseOrder written seen : List α) (s t : OrdinaryBFSParentBody.State α) (log : List (Batch α)) : Prop where
  recorded : Recorded G succ r y old lvl seen baseOrder written seen s.queues t.queues log
  queues : Rotated s.queues written old log (rotate t.queues)
  head : (rotate t.queues).exclude y = true
  exclusions : Exclusions G r old (lvl+1) (rotateState t)
  active : ∀ v ∈ written, Improved old (lvl+1) v → v ∈ seen
  original : ∀ v, AtDistance G r v (lvl+2) → s.queues.exclude v = false ∧
    VirtualTree.parent r t.tree v = old.parent v ∧ t.tree.level v = (oldFields old).level v
  covered : ∀ v, AtDistance G r v (lvl+2) → Improved old (lvl+2) v → v ∈ targets log
  firstImproved : ∀ b ∈ log, ∀ v ∈ b.hits, Improved old (lvl+2) v → Earliest G written b.scanner v
  equalTie : ∀ b ∈ log, ∀ v ∈ b.hits, ∀ p, old.level v = lvl+2 → old.parent v = some p →
    p ∈ written ∧ (p = b.scanner ∨ written.idxOf b.scanner < written.idxOf p)
  captureTie : ∀ left b right, log = left ++ b::right → b.scanner ∈ seen →
    ∀ v ∈ succ b.scanner, ∀ p, AtDistance G r v (lvl+2) → old.level v = lvl+2 → old.parent v = some p →
      (p = b.scanner ∨ written.idxOf b.scanner < written.idxOf p) → v ∈ targets (left ++ [b])

theorem record_sweep_exit (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target lvl write : Nat) (baseOrder layer prior written seen : List α)
    (s t : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) (past : target ≤ lvl+1)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl baseOrder layer prior s)
    (head : s.queues.exclude y = true) (emptyLater : ∀ p, s.queues.later p = none)
    (trace : Writes succ r (lvl+1) (fromState old write) baseOrder written seen s t)
    (unique : (baseOrder ++ written).Nodup)
    (coverage : ∀ v, v ∈ written ↔ AtDistance (Dynamic.update true E x y) r v (lvl+1))
    (flags : ∀ v, v ∈ seen ↔ v ∈ written ∧ s.queues.exclude v = true) :
    ∃ log, Rotation (Dynamic.update true E x y) succ r y old lvl baseOrder written seen s t log := by
  let G := Dynamic.update true E x y
  have distanceOf (v : α) (seenV : v ∈ seen) : AtDistance G r v (lvl+1) :=
    (coverage v).mp ((flags v).mp seenV).1
  have stable : Stable r y old seen s := ⟨entry.exclusions.original,fun v live => live.elim
    (fun eq => eq.symm ▸ head) (fun mem => ((flags v).mp mem).2)⟩
  have registered (v : α) (d : Nat) (atMost : d ≤ lvl+1) (distance : AtDistance G r v d)
      (improved : Improved old d v) : s.queues.exclude v = true := by
    by_cases early : d ≤ lvl
    · exact entry.exclusions.registered v d early distance improved
    · have same : d = lvl+1 := by omega
      subst d
      obtain ⟨p,_,mode⟩ := entry.route v distance
      cases mode with
      | promote _ offer _ => exact entry.marked.queued p v (Or.inl offer)
      | monitor _ watch _ _ => exact entry.marked.monitored v watch
      | retain _ _ _ known depth _ _ => exact False.elim ((Nat.ne_of_gt (improved known)) depth)
  have queued (p : α) : bucket s.queues.here p ⊆ seen := by
    intro v mem
    exact (flags v).mpr ⟨(coverage v).mpr (entry.offers p v mem).1,entry.marked.queued p v (Or.inl mem)⟩
  have closed : MarkedChildren old y seen baseOrder s.queues := by
    intro v p _ _ _ active before
    exact False.elim ((List.nodup_append.mp unique).2.2 p before p ((flags p).mp active).1 rfl)
  obtain ⟨log,recorded,final⟩ := studied_mixed_log E succ r x y old h lvl write seen distanceOf successors
    baseOrder written seen s t trace (List.nodup_append.mp unique).2.1 (fun _ mem => mem) (fun _ _ mem => mem)
    stable registered queued closed
  have rotated := summarize_rotation G succ r y old lvl seen baseOrder written seen s.queues t.queues log
    recorded (List.nodup_append.mp unique).2.1 emptyLater
  have freshNext (v : α) (distance : AtDistance G r v (lvl+2)) : s.queues.exclude v = false := by
    apply Bool.eq_false_iff.mpr
    intro marked
    obtain ⟨d,atMost,earlier⟩ := entry.exclusions.known v marked
    have same := distance_determined G r v (lvl+2) d distance earlier
    omega
  have cut (left right : List (Batch α)) (b : Batch α) (p : α) (split : log = left ++ b::right)
      (mem : p ∈ written) (different : p ≠ b.scanner) :
      p ∉ baseOrder ++ (visited left ++ [b.scanner]) ↔ written.idxOf b.scanner < written.idxOf p := by
    simpa only [List.nil_append,List.append_nil] using owner_after_scanner baseOrder [] written [] log left right b p
      recorded.sequence split (by simpa only [List.nil_append,List.append_nil] using unique)
      (by simpa only [List.nil_append,List.append_nil] using mem) different
  refine ⟨log,recorded,rotated,(rotated.excluded y).mpr (Or.inl head),?_,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · intro v marked
      rcases (rotated.excluded v).mp marked with before | after
      · obtain ⟨d,depth,metric⟩ := entry.exclusions.known v before
        exact ⟨d,by omega,metric⟩
      · exact ⟨lvl+2,Nat.le_refl _,recorded.sound v after⟩
    · intro v d depth distance improved
      exact (rotated.excluded v).mpr (Or.inl (registered v d depth distance improved))
    · exact final.original
  · intro v member improved
    exact (flags v).mpr ⟨member,registered v (lvl+1) (Nat.le_refl _) ((coverage v).mp member) improved⟩
  · intro v distance
    have absent : v ∉ written := by
      intro mem
      have same := distance_determined G r v (lvl+2) (lvl+1) distance ((coverage v).mp mem)
      omega
    obtain ⟨parent,level⟩ := unvisited_fields succ r (lvl+1) (fromState old write) baseOrder written seen s t trace v absent
    have fresh := freshNext v distance
    have old := entry.exclusions.original v fresh
    exact ⟨fresh,parent.trans old.1,level.trans old.2⟩
  · intro v distance improved
    have fresh := freshNext v distance
    have away : v ≠ y := by intro eq; rw [eq,head] at fresh; cases fresh
    have outside : v ∉ seen := by intro mem; rw [((flags v).mp mem).2] at fresh; cases fresh
    obtain ⟨q,metric,new,arc⟩ := some_improved_predecessor E r old h x y v target (lvl+1) begins past distance improved
    have visited : q ∈ seen := (flags q).mpr ⟨(coverage q).mpr metric,registered q _ (Nat.le_refl _) metric new⟩
    exact (recorded.improved v away outside improved ⟨q,visited,(successors q v).mpr arc⟩).resolve_right
      (fun tag => by rw [tag] at fresh; cases fresh)
  · intro b member v hit moved
    have node : b.scanner ∈ written := by rw [←recorded.sequence]; exact List.mem_map.mpr ⟨b,member,rfl⟩
    have edge := (successors b.scanner v).mp ((recorded.neighbors b member).subset hit)
    have distance := recorded.sound v (List.mem_flatMap.mpr ⟨b,member,hit⟩)
    refine ⟨node,edge,?_⟩
    intro q mem arc
    have metric := (coverage q).mp mem
    have new := all_improved_predecessors E r old h x y q v target (lvl+1) begins past distance moved arc
    have visited : q ∈ seen := (flags q).mpr ⟨mem,registered q _ (Nat.le_refl _) metric new⟩
    exact recorded.firstImproved b member v hit moved q visited ((successors q v).mpr arc)
  · intro b member v hit p depth parent
    have distance := recorded.sound v (List.mem_flatMap.mpr ⟨b,member,hit⟩)
    obtain ⟨_,_,metric,_⟩ := original_parent_at_equal_depth E r old h x y p v (lvl+1) distance depth parent
    have inWritten := (coverage p).mpr metric
    refine ⟨inWritten,?_⟩
    by_cases same : p = b.scanner
    · exact Or.inl same
    · obtain ⟨left,right,split⟩ := List.mem_iff_append.mp member
      exact Or.inr ((cut left right b p split inWritten same).mp
        (recorded.equalTie left b right split v hit p depth parent same))
  · intro left b right split seenB v edge p distance depth parent rule
    obtain ⟨_,_,metric,_⟩ := original_parent_at_equal_depth E r old h x y p v (lvl+1) distance depth parent
    have cutoff : p = b.scanner ∨ p ∉ baseOrder ++ (visited left ++ [b.scanner]) := by
      rcases rule with same | before
      · exact Or.inl same
      · have different : p ≠ b.scanner := by intro eq; rw [eq] at before; omega
        exact Or.inr ((cut left right b p split ((coverage p).mpr metric) different).mpr before)
    exact (recorded.captureTie left b right split seenB v edge p depth parent cutoff).resolve_right
      (fun tag => by simp [freshNext v distance] at tag)

theorem actual_third_rotation (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) :
    ∃ w first done second third written seen log, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧ first.last = done.length ∧
      let layer := secondLayer r old x y w done first.run.body.state
      let start := rotateState second.cursor.body.state
      runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some second ∧
      runCountedRange succ r (target+1) layer.length done.length start second.sizes = some third ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) ((done ++ layer) ++ written)
        third.cursor.body.state ∧ Correct r third.cursor.body.state.tree third.sizes ∧
      (∀ v, v ∈ written ↔ AtDistance (Dynamic.update true E x y) r v (target+2)) ∧
      (∀ v ∈ written, ∃ p, Earliest (Dynamic.update true E x y) layer p v ∧
        VirtualTree.parent r third.cursor.body.state.tree v = some p ∧
        third.cursor.body.state.tree.level v = some (target+2)) ∧
      Writes succ r (target+2) (fromState old w.write) (done ++ layer) written seen start third.cursor.body.state ∧
      third.cursor.body.adjacencyVisits = (seen.map (fun v => (succ v).length)).sum ∧
      (∀ v, v ∈ seen ↔ v ∈ written ∧ start.queues.exclude v = true) ∧
      written.Pairwise (QuietBefore old (target+2) start.queues) ∧
      Marked start.queues ∧
      Rotation (Dynamic.update true E x y) succ r y old (target+1) (done ++ layer) written seen
        start third.cursor.body.state log := by
  obtain ⟨w,first,done,second,third,written,seen,read,runFirst,last,runSecond,runThird,ready,maintained,
    coverage,labels,trace,visits,flags,order,head,entry⟩ :=
    actual_counted_third E succ r old h tree rel sizes counts x y target begins successors
  let layer := secondLayer r old x y w done first.run.body.state
  let start := rotateState second.cursor.body.state
  obtain ⟨log,rotation⟩ := record_sweep_exit E succ r old h x y target (target+1) w.write (done ++ layer) layer _
    written seen start third.cursor.body.state begins (by omega) successors entry head (fun _ => rfl)
    trace ready.written.unique coverage flags
  exact ⟨w,first,done,second,third,written,seen,log,read,runFirst,last,runSecond,runThird,ready,maintained,
    coverage,labels,trace,visits,flags,order,entry.marked,rotation⟩

end DynamicLexBFS.OrdinaryBFSMixedRotation
