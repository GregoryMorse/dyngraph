module
public import OrdinaryBFSThirdRows
public import OrdinaryBFSNextScanLog

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Rotate the actual returned scratch queues of the counted
second sweep. The rotated pending lists have their scan order, and
each new or shortened vertex at the following distance is covered. -/
namespace DynamicLexBFS.OrdinaryBFSThirdFrontier
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionWindow
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow
open OrdinaryBFSSecondComplete OrdinaryBFSAfterHeadRows OrdinaryBFSCountedSecond OrdinaryBFSPostTailRows
open OrdinaryBFSNextScanMetric OrdinaryBFSNextScanLog OrdinaryBFSLayerRecords OrdinaryBFSLayerScan
open OrdinaryBFSLayerPredecessors
open OrdinaryBFSLayerTrace OrdinaryBFSHeadEffects OrdinaryBFSCountedParent
open OrdinaryBFSRowCounts
open OrdinaryBFSQuietOrder
open OrdinaryBFSThirdRows OrdinaryBFSFastAlignment OrdinaryBFSParentLoop
open OrdinaryBFSFirstLayerParents
open OrdinaryBFSSecondBeforeHead OrdinaryBFSHeadQueueExit Completion
variable {α : Type} [DecidableEq α]

structure Rotated (s : Queues α) (scanners : List α) (old : State α) (log : List (Batch α))
    (next : Queues α) : Prop where
  sequence : visited log = scanners
  unique : (targets log).Nodup
  emptyOthers : ∀ p, p ∉ scanners → next.here p = none
  rows : ∀ b ∈ log, next.here b.scanner =
    if b.hits = [] then none else some (nonchildren old.parent b.scanner b.hits)
  monitor : ∀ v, next.monitor v = true ↔
    s.monitor v = true ∨ ∃ b ∈ log, v ∈ b.hits ∧ old.parent v = some b.scanner
  excluded : ∀ v, next.exclude v = true ↔ s.exclude v = true ∨ v ∈ targets log

theorem summarize_rotation (G : α → α → Bool) (succ : α → List α) (r y : α)
    (old : State α) (target : Nat) (all written emitted scans : List α) (s t : Queues α) (log : List (Batch α))
    (scanned : Recorded G succ r y old target all written emitted scans s t log)
    (unique : emitted.Nodup) (idle : ∀ p, s.later p = none) :
    Rotated s emitted old log (rotate t) := by
  have listUnique : (visited log).Nodup := scanned.sequence.symm ▸ unique
  obtain ⟨outside,rows⟩ := rotated_rows old.parent s log listUnique idle
  refine ⟨scanned.sequence,scanned.unique,?_,?_,?_,?_⟩
  · intro p none
    rw [scanned.exact]
    exact outside p (by rw [scanned.sequence]; exact none)
  · intro b mem
    rw [scanned.exact]
    exact rows b mem
  · intro v
    rw [scanned.exact]
    exact replay_monitor old.parent s log v
  · intro v
    rw [scanned.exact]
    exact replay_exclude old.parent s log v

theorem routed_batch (old : State α) (s next : Queues α) (scanners : List α) (log : List (Batch α))
    (rotated : Rotated s scanners old log next) (b : Batch α) (mem : b ∈ log) (v : α) (picked : v ∈ b.hits) :
    (old.parent v = some b.scanner ∧ next.monitor v = true ∧ next.here b.scanner ≠ none) ∨
      (old.parent v ≠ some b.scanner ∧ v ∈ bucket next.here b.scanner) := by
  have nonempty : b.hits ≠ [] := fun eq => by rw [eq] at picked; simp at picked
  have available := rotated.rows b mem
  rw [ite_eq_right nonempty] at available
  by_cases owns : old.parent v = some b.scanner
  · exact Or.inl ⟨owns,(rotated.monitor v).mpr (Or.inr ⟨b,mem,picked,owns⟩),
      by rw [available]; simp⟩
  · refine Or.inr ⟨owns,?_⟩
    rw [bucket,available]
    exact List.mem_filter.mpr ⟨picked,decide_eq_true owns⟩

theorem routed_hit (old : State α) (s next : Queues α) (scanners : List α) (log : List (Batch α))
    (rotated : Rotated s scanners old log next) (v : α) (hit : v ∈ targets log) :
    ∃ q ∈ scanners, (old.parent v = some q ∧ next.monitor v = true ∧ next.here q ≠ none) ∨
      (old.parent v ≠ some q ∧ v ∈ bucket next.here q) := by
  obtain ⟨b,mem,picked⟩ := List.mem_flatMap.mp hit
  have participating : b.scanner ∈ scanners := rotated.sequence ▸ List.mem_map.mpr ⟨b,mem,rfl⟩
  exact ⟨b.scanner,participating,routed_batch old s next scanners log rotated b mem v picked⟩

theorem offered_batch (old : State α) (s next : Queues α) (scanners : List α) (log : List (Batch α))
    (rotated : Rotated s scanners old log next) (p v : α) (offered : v ∈ bucket next.here p) :
    ∃ b ∈ log, b.scanner = p ∧ v ∈ b.hits ∧ old.parent v ≠ some p := by
  have participating : p ∈ scanners := by
    by_cases present : p ∈ scanners
    · exact present
    · simp [bucket,rotated.emptyOthers p present] at offered
  rw [←rotated.sequence] at participating
  obtain ⟨b,member,owner⟩ := List.mem_map.mp participating
  subst p
  have active := rotated.rows b member
  by_cases empty : b.hits = []
  · simp [empty] at active
    simp [bucket,active] at offered
  · rw [ite_eq_right empty] at active
    have hit : v ∈ nonchildren old.parent b.scanner b.hits := by simpa [bucket,active] using offered
    obtain ⟨chosen,different⟩ := List.mem_filter.mp hit
    exact ⟨b,member,rfl,chosen,of_decide_eq_true different⟩

theorem rotated_bucket_nodup (old : State α) (s next : Queues α) (scanners : List α) (log : List (Batch α))
    (rotated : Rotated s scanners old log next) (p : α) : (bucket next.here p).Nodup := by
  by_cases active : p ∈ scanners
  · rw [←rotated.sequence] at active
    obtain ⟨b,member,owner⟩ := List.mem_map.mp active
    subst p
    have row := rotated.rows b member
    by_cases empty : b.hits = []
    · simp [bucket,row,empty]
    · obtain ⟨front,back,split⟩ := List.mem_iff_append.mp member
      have apart : (targets front ++ (b.hits ++ targets back)).Nodup := by
        have all := rotated.unique
        rw [split] at all
        simpa [targets] using all
      have clean := (List.nodup_append.mp (List.nodup_append.mp apart).2.1).1
      rw [bucket,row,ite_eq_right empty]
      exact clean.filter _
  · simp [bucket,rotated.emptyOthers p active]

theorem interior_rank (before scanner after : List α) (q : α) (unique : (before ++ scanner ++ after).Nodup)
    (inside : q ∈ scanner) :
    (before ++ scanner ++ after).idxOf q = before.length+scanner.idxOf q := by
  have whole : (before ++ (scanner ++ after)).Nodup := by simpa only [List.append_assoc] using unique
  have outside : q ∉ before := fun member =>
    (List.nodup_append.mp whole).2.2 q member q (List.mem_append_left _ inside) rfl
  rw [List.append_assoc]
  simp [List.idxOf_append,outside,inside,Nat.add_comm]

theorem owner_after_scanner (done front scans back : List α)
    (log left right : List (Batch α)) (b : Batch α) (p : α)
    (order : visited log = scans) (split : log = left ++ b::right)
    (unique : (done ++ ((front ++ scans) ++ back)).Nodup)
    (owner : p ∈ (front ++ scans) ++ back) (different : p ≠ b.scanner) :
    p ∉ (done ++ front) ++ (visited left ++ [b.scanner]) ↔
      ((front ++ scans) ++ back).idxOf b.scanner < ((front ++ scans) ++ back).idxOf p := by
  have shape : (front ++ scans) ++ back = (front ++ visited left) ++ b.scanner :: (visited right ++ back) := by
    rw [←order,split]
    simp [visited,List.append_assoc]
  have outside : p ∉ done := fun mem => (List.nodup_append.mp unique).2.2 p mem p owner rfl
  have layerUnique := (List.nodup_append.mp unique).2.1
  rw [shape] at layerUnique
  have sourceFresh : b.scanner ∉ front ++ visited left := fun mem =>
    (List.nodup_append.mp layerUnique).2.2 b.scanner mem b.scanner (by simp) rfl
  rw [shape]
  have removeDone : p ∉ (done ++ front) ++ (visited left ++ [b.scanner]) ↔
      p ∉ (front ++ visited left) ++ [b.scanner] := by
    simp [List.mem_append,outside]
  exact removeDone.trans (after_written_head _ _ b.scanner p sourceFresh different)

theorem second_rotated_frontier (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) :
    ∃ w first done out log, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧ first.last = done.length ∧
      let f := first.run.body.state
      let layer := secondLayer r old x y w done f
      let scanned := headChildren old x y f
      let final := out.cursor.body.state
      let next := rotate final.queues
      runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some out ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) (done ++ layer) final ∧
      Correct r final.tree out.sizes ∧
      (∀ v, v ∈ layer ↔ AtDistance (Dynamic.update true E x y) r v (target+1)) ∧
      (∀ v, v ∈ done ++ layer ↔ ∃ d ≤ target+1, AtDistance (Dynamic.update true E x y) r v d) ∧
      (∀ p d, target+1 ≤ d → AtDistance (Dynamic.update true E x y) r p d →
        ChildRow r final.tree p (retained old p (done ++ layer))) ∧
      (∀ v, v ∉ done ++ layer → VirtualTree.parent r final.tree v = old.parent v ∧
        final.tree.level v = (oldFields old).level v) ∧
      (∀ p ∈ layer, final.tree.level p = some (target+1)) ∧
      (∀ q ∈ layer, Improved old (target+1) q → q ∈ scanned) ∧
      layer.Pairwise (fun q p => q ∉ scanned → p ∈ old.order → old.level p = target+1 →
        old.order.idxOf q < old.order.idxOf p) ∧
      Marked (rotateState f).queues ∧
      Rotated (rotateState f).queues scanned old log next ∧
      next.exclude y = true ∧
      Exclusions (Dynamic.update true E x y) r old (target+1) (rotateState final) ∧
      (∀ b ∈ log, b.hits.Sublist (succ b.scanner)) ∧
      (∀ v, AtDistance (Dynamic.update true E x y) r v (target+2) →
        (rotateState f).queues.exclude v = false ∧ VirtualTree.parent r final.tree v = old.parent v ∧
        final.tree.level v = (oldFields old).level v) ∧
      (∀ v ∈ targets log, AtDistance (Dynamic.update true E x y) r v (target+2) ∧
        VirtualTree.parent r final.tree v = old.parent v ∧ final.tree.level v = (oldFields old).level v) ∧
      (∀ b ∈ log, ∀ v ∈ b.hits, Improved old (target+2) v →
        Earliest (Dynamic.update true E x y) layer b.scanner v) ∧
      (∀ b ∈ log, ∀ v ∈ b.hits, ∀ p, old.level v = target+2 → old.parent v = some p →
        p ∈ layer ∧ (p = b.scanner ∨ layer.idxOf b.scanner < layer.idxOf p)) ∧
      (∀ left b right, log = left ++ b::right → ∀ v ∈ succ b.scanner, ∀ p,
        AtDistance (Dynamic.update true E x y) r v (target+2) →
        old.level v = target+2 → old.parent v = some p →
        (p = b.scanner ∨ layer.idxOf b.scanner < layer.idxOf p) → v ∈ targets (left ++ [b])) ∧
      (∀ v, AtDistance (Dynamic.update true E x y) r v (target+2) → Improved old (target+2) v →
        v ∈ targets log ∧ ∃ q ∈ layer, v ∈ bucket next.here q ∨ (next.here q ≠ none ∧ next.monitor v = true)) := by
  obtain ⟨w,first,done,out,read,firstRun,last,cut,secondRun,sizesOk,ready,_,coverage,labels,_,_,_,_,tag,shorter,
    lead,scanExit,startTree,startQueues,endTree,endQueues,seed,trace,_⟩ :=
      counted_second_complete E succ r old h tree rel sizes counts x y target begins (successors y)
  let f := first.run.body.state
  let layer := secondLayer r old x y w done f
  let scans := headChildren old x y f
  let earlier := seenRows r old x y done w.last (done.idxOf y-w.last)
  let later := segment r (keptRows old x y f) done (done.idxOf y+1) (done.length-(done.idxOf y+1))
  let G := Dynamic.update true E x y
  have included : scans ⊆ layer := fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)
  have prefixDepth := (layer_semantics E r old h x y target w done f begins read cut).1
  have upto := through_layer G r target done layer prefixDepth coverage
  have rowAt (p : α) (d : Nat) (later : target+1 ≤ d) (metric : AtDistance G r p d) :
      ChildRow r out.cursor.body.state.tree p (retained old p (done ++ layer)) := by
    rw [←endTree]
    exact retained_after_second E r old h x y target w done f scanExit seed p d later metric
  have scanners (q : α) (mem : q ∈ scans) : AtDistance G r q (target+1) :=
    (coverage q).mp (included mem)
  have init : Stable r y old scans lead := by
    constructor
    · intro v unmarked
      have away : v ≠ y := by
        intro same
        have marked := startQueues.symm ▸ (tag v).mpr (Or.inl same)
        simp [unmarked] at marked
      have parent := congrArg (fun field : AuxFields.State α => field.parent v) cut.fields
      have level := congrArg (fun field : AuxFields.State α => field.level v) cut.fields
      rw [startTree]
      exact ⟨by simpa [VirtualTree.fields,AuxFields.put,oldFields,away] using parent,
        by simpa [VirtualTree.fields,AuxFields.put,away] using level⟩
    · intro v covered
      rw [startQueues]
      exact (tag v).mpr covered
  have registered : ∀ v d, d ≤ target+1 → AtDistance G r v d → Improved old d v →
      lead.queues.exclude v = true := by
    intro v d bounded metric changed
    apply init.marked
    by_cases firstLayer : d ≤ target
    · rcases (first_distances E r old h x y target begins v d firstLayer).mp metric with head | kept
      · exact Or.inl head.1
      · exact False.elim ((Nat.ne_of_gt (changed kept.2.1)) kept.2.2)
    · have same : d = target+1 := by omega
      subst d
      exact Or.inr (shorter v metric changed)
  have work (p : α) : bucket lead.queues.here p ⊆ scans := by
    rw [startQueues]
    by_cases same : p = y
    · subst p
      intro v mem
      exact List.mem_append_right _ mem
    · simp [bucket,seed.initial.emptyOthers p same]
  have atStart : MarkedChildren old y scans (done ++ earlier) lead.queues := by
    intro v p _ _ _ scanned written
    have unique : ((done ++ earlier) ++ (scans ++ later)).Nodup := by
      simpa [layer,secondLayer,earlier,scans,later,List.append_assoc] using ready.written.unique
    exact False.elim ((List.nodup_append.mp unique).2.2 p written p (List.mem_append_left _ scanned) rfl)
  have scansUnique : scans.Nodup := by
    have clean := (List.nodup_append.mp ready.written.unique).2.1
    unfold secondLayer at clean
    exact (List.nodup_append.mp (List.nodup_append.mp clean).1).2.1
  obtain ⟨log,proof,finalStable⟩ := studied_scan_log E succ r x y y old h target w.write scans scanners successors
    (done ++ earlier) scans lead scanExit trace scansUnique (fun _ mem => mem) init registered work atStart
  have asReturned : Recorded G succ r y old target scans (done ++ earlier) scans scans
      (rotateState f).queues out.cursor.body.state.queues log := by
    rw [←startQueues,←endQueues]
    exact proof
  have rotated := summarize_rotation G succ r y old target scans _ scans scans _ _ log asReturned scansUnique (fun _ => rfl)
  have headMarked := (rotated.excluded y).mpr (Or.inl ((tag y).mpr (Or.inl rfl)))
  have exclusions : Exclusions G r old (target+1) (rotateState out.cursor.body.state) := by
    constructor
    · intro v marked
      rcases (rotated.excluded v).mp marked with previous | hit
      · rcases (tag v).mp previous with head | scanned
        · subst v
          exact ⟨target,by omega,(head_bounds E r old h x y target w done f scanExit seed).2.2⟩
        · exact ⟨target+1,by omega,scanners v scanned⟩
      · exact ⟨target+2,Nat.le_refl _,proof.sound v hit⟩
    · intro v d depth distance improved
      exact (rotated.excluded v).mpr (Or.inl (startQueues ▸ registered v d depth distance improved))
    · intro v fresh
      change out.cursor.body.state.queues.exclude v = false at fresh
      rw [←endQueues] at fresh
      simpa only [rotateState,endTree] using finalStable.original v fresh
  have notRegistered (v : α) (distance : AtDistance G r v (target+2)) : lead.queues.exclude v = false := by
    apply Bool.eq_false_iff.mpr
    intro marked
    rw [startQueues,tag v] at marked
    rcases marked with head | current
    · subst v
      have headDistance := (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr
        (Or.inl ⟨rfl,rfl⟩)
      have equal := distance_determined G r y (target+2) target distance headDistance
      omega
    · have equal := distance_determined G r v (target+2) (target+1) distance (scanners v current)
      omega
  have afterOwner (left right : List (Batch α)) (b : Batch α) (p : α) (split : log = left ++ b::right)
      (owner : p ∈ layer) (different : p ≠ b.scanner) :
      p ∉ (done ++ earlier) ++ (visited left ++ [b.scanner]) ↔
        layer.idxOf b.scanner < layer.idxOf p :=
    owner_after_scanner done earlier scans later log left right b p proof.sequence split ready.written.unique
      owner different
  have unwritten (v : α) (absent : v ∉ done ++ layer) :
      VirtualTree.parent r out.cursor.body.state.tree v = old.parent v ∧
        out.cursor.body.state.tree.level v = (oldFields old).level v := by
    have outside : v ∉ scans := fun mem => absent (List.mem_append_right _ (included mem))
    have different : v ≠ y := by
      intro eq
      subst v
      have yRank := (head_bounds E r old h x y target w done f scanExit seed).2.1
      exact absent (List.mem_append_left _ (List.idxOf_lt_length_iff.mp yRank))
    have unmarked : lead.queues.exclude v = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      rw [startQueues,tag v] at hit
      exact hit.elim different outside
    have kept := traced_unvisited succ r y (target+1) (fromState old w.write) _ scans lead scanExit trace v outside
    have oldValue := init.original v unmarked
    rw [←endTree]
    exact ⟨kept.1.trans oldValue.1,kept.2.trans oldValue.2⟩
  have original (v : α) (distance : AtDistance G r v (target+2)) :
      (rotateState f).queues.exclude v = false ∧ VirtualTree.parent r out.cursor.body.state.tree v = old.parent v ∧
        out.cursor.body.state.tree.level v = (oldFields old).level v := by
    have unmarked := notRegistered v distance
    have outside : v ∉ scans := by
      intro inside
      have oldTag := init.marked v (Or.inr inside)
      simp [unmarked] at oldTag
    have kept := traced_unvisited succ r y (target+1) (fromState old w.write) _ scans lead scanExit trace v outside
    have oldValue := init.original v unmarked
    rw [←endTree]
    exact ⟨startQueues ▸ unmarked,kept.1.trans oldValue.1,kept.2.trans oldValue.2⟩
  refine ⟨w,first,done,out,log,read,firstRun,last,secondRun,ready,sizesOk,coverage,upto,rowAt,unwritten,
    fun p mem => (labels p mem).1,
    fun q member changed => shorter q ((coverage q).mp member) changed,
    quiet_order E r old h x y target w done f scanExit seed,rotate_marked f.queues cut.ready.marked,
    rotated,headMarked,exclusions,proof.neighbors,original,?_,?_,?_,?_,?_⟩
  · intro v mem
    have distance := proof.sound v mem
    exact ⟨distance,(original v distance).2⟩
  · intro b inLog v chosen improved
    have bScanned : b.scanner ∈ scans := by
      rw [←proof.sequence]
      exact List.mem_map.mpr ⟨b,inLog,rfl⟩
    have fromB := (successors b.scanner v).mp ((proof.neighbors b inLog).subset chosen)
    have vDist := proof.sound v (List.mem_flatMap.mpr ⟨b,inLog,chosen⟩)
    refine ⟨included bScanned,fromB,?_⟩
    intro p pMem pArc
    have pDist := (coverage p).mp pMem
    have pNew := all_improved_predecessors E r old h x y p v target (target+1) begins
      (Nat.le_succ _) vDist improved pArc
    have pScanned := shorter p pDist pNew
    have scanOrder := proof.firstImproved b inLog v chosen improved p pScanned ((successors p v).mpr pArc)
    have layerUnique := (List.nodup_append.mp ready.written.unique).2.1
    have rank (q : α) (mem : q ∈ scans) :
        layer.idxOf q = (seenRows r old x y done w.last (done.idxOf y-w.last)).length+scans.idxOf q :=
      interior_rank _ _ _ q layerUnique mem
    rw [rank b.scanner bScanned,rank p pScanned]
    omega
  · intro b inLog v selected p originalLevel previous
    have vDist := proof.sound v (List.mem_flatMap.mpr ⟨b,inLog,selected⟩)
    obtain ⟨_,_,pDist,_⟩ := original_parent_at_equal_depth E r old h x y p v (target+1) vDist
      originalLevel previous
    refine ⟨(coverage p).mpr pDist,?_⟩
    by_cases same : p = b.scanner
    · exact Or.inl same
    · obtain ⟨left,right,split⟩ := List.mem_iff_append.mp inLog
      have cutoff := proof.equalTie left b right split v selected p originalLevel previous same
      exact Or.inr ((afterOwner left right b p split ((coverage p).mpr pDist) same).mp cutoff)
  · intro left b right split v neighbor p distance originalLevel previous condition
    obtain ⟨_,_,pDist,_⟩ := original_parent_at_equal_depth E r old h x y p v (target+1) distance
      originalLevel previous
    have cutoff : p = b.scanner ∨ p ∉ (done ++ earlier) ++ (visited left ++ [b.scanner]) := by
      rcases condition with same | before
      · exact Or.inl same
      · have diff : p ≠ b.scanner := by
          intro eq
          rw [eq] at before
          exact (Nat.lt_irrefl _) before
        exact Or.inr ((afterOwner left right b p split ((coverage p).mpr pDist) diff).mpr before)
    have scanned : b.scanner ∈ scans := by
      rw [←proof.sequence]
      exact List.mem_map.mpr ⟨b,List.mem_iff_append.mpr ⟨left,right,split⟩,rfl⟩
    have observed := proof.captureTie left b right split scanned v neighbor p originalLevel previous cutoff
    exact observed.resolve_right (fun marked => by simp [notRegistered v distance] at marked)
  · intro v distance new
    have headDistance := (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
    have away : v ≠ y := by
      intro same
      have both := distance_determined G r y (target+2) target (same ▸ distance) headDistance
      omega
    have outside : v ∉ scans := by
      intro inside
      have both := distance_determined G r v (target+2) (target+1) distance (scanners v inside)
      omega
    obtain ⟨p,parentDepth,pNew,edge⟩ := some_improved_predecessor E r old h x y v target (target+1)
      begins (Nat.le_succ _) distance new
    have saw := proof.improved v away outside new ⟨p,shorter p parentDepth pNew,(successors p v).mpr edge⟩
    have hit : v ∈ targets log := saw.resolve_right (fun known => by simp [notRegistered v distance] at known)
    obtain ⟨q,mem,routed⟩ := routed_hit old _ _ scans log rotated v hit
    exact ⟨hit,q,included mem,routed.elim (fun data => Or.inr ⟨data.2.2,data.2.1⟩) (fun data => Or.inl data.2)⟩

end DynamicLexBFS.OrdinaryBFSThirdFrontier
