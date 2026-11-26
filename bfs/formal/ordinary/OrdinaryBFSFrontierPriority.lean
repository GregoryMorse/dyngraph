module
public import OrdinaryBFSThirdFrontier

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Compare all predecessors for the actual rotated third
frontier, including the vertices that retained an unchanged row. -/
namespace DynamicLexBFS.OrdinaryBFSFrontierPriority
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerParents
open OrdinaryBFSFirstLayerExit OrdinaryBFSSecondComplete OrdinaryBFSSecondWindow OrdinaryBFSAfterHeadRows
open OrdinaryBFSSecondBeforeHead OrdinaryBFSInsertionWindow OrdinaryBFSInsertionQueues
open OrdinaryBFSNumberingSweep OrdinaryBFSRowCounts OrdinaryBFSCountedSecond OrdinaryBFSLayerRecords
open OrdinaryBFSPostTailRows
open OrdinaryBFSFastAlignment OrdinaryBFSParentLoop
open OrdinaryBFSLayerPredecessors OrdinaryBFSNextScanMetric OrdinaryBFSThirdFrontier Completion
open OrdinaryBFSNextScanLog
variable {α : Type} [DecidableEq α]

inductive Route (old : State α) (next : Queues α) (scans : List α) (p v : α) (lvl : Nat) : Prop
  | promote (changes : old.parent v ≠ some p) (work : v ∈ bucket next.here p) (quiet : next.monitor v = false)
  | monitor (retains : old.parent v = some p) (work : next.monitor v = true) (active : next.here p ≠ none)
      (noOffer : ∀ q, v ∉ bucket next.here q)
  | retain (retains : old.parent v = some p) (quiet : next.monitor v = false)
      (noOffer : ∀ q, v ∉ bucket next.here q) (known : v ∈ old.order) (depth : old.level v = lvl)
      (silentOwner : p ∉ scans) (unmarked : next.exclude v = false)

structure SweepEntry (G : α → α → Bool) (r : α) (old : State α) (lvl : Nat)
    (baseOrder layer scans : List α) (s : OrdinaryBFSParentBody.State α) : Prop where
  through : ∀ v, v ∈ baseOrder ↔ ∃ d ≤ lvl, AtDistance G r v d
  owners : ∀ p, p ∈ layer ↔ AtDistance G r p lvl
  rows : ∀ p d, lvl ≤ d → AtDistance G r p d → ChildRow r s.tree p (retained old p baseOrder)
  original : ∀ v, v ∉ baseOrder → VirtualTree.parent r s.tree v = old.parent v ∧
    s.tree.level v = (oldFields old).level v
  quietOrder : layer.Pairwise (fun q p => q ∉ scans → p ∈ old.order → old.level p = lvl →
    old.order.idxOf q < old.order.idxOf p)
  route : ∀ v, AtDistance G r v (lvl+1) → ∃ p, Earliest G layer p v ∧ Route old s.queues scans p v (lvl+1)
  offers : ∀ p v, v ∈ bucket s.queues.here p → AtDistance G r v (lvl+1) ∧ Earliest G layer p v
  offerNodup : ∀ p, (bucket s.queues.here p).Nodup
  marked : Marked s.queues
  exclusions : Exclusions G r old lvl s

theorem prior_scanner (log left right : List (Batch α)) (b : Batch α) (q : α)
    (split : log = left ++ b::right) (unique : (visited log).Nodup)
    (before : (visited log).idxOf q < (visited log).idxOf b.scanner) :
    q ∈ visited left := by
  have shape : visited log = visited left ++ b.scanner::visited right := by
    rw [split]
    simp [visited]
  rw [shape] at unique before
  have fresh : b.scanner ∉ visited left := fun mem =>
    (List.nodup_append.mp unique).2.2 b.scanner mem b.scanner (by simp) rfl
  by_cases found : q ∈ visited left
  · exact found
  · simp [List.idxOf_append,fresh,found] at before
    omega

omit [DecidableEq α] in
theorem prefix_target (log left right : List (Batch α)) (b : Batch α) (v : α)
    (split : log = left ++ b::right) (picked : v ∈ targets (left ++ [b])) :
    v ∈ targets log := by
  obtain ⟨batch,member,hit⟩ := List.mem_flatMap.mp picked
  refine List.mem_flatMap.mpr ⟨batch,?_,hit⟩
  rw [split]
  rcases List.mem_append.mp member with earlier | atHead
  · exact List.mem_append_left _ earlier
  · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp atHead)))

theorem quiet_after_original_parent (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v p q : α) (target : Nat) (layer scans : List α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (coverage : ∀ u, u ∈ layer ↔ AtDistance (Dynamic.update true E x y) r u (target+1))
    (active : ∀ u ∈ layer, Improved old (target+1) u → u ∈ scans)
    (order : layer.Pairwise (fun b a => b ∉ scans → a ∈ old.order → old.level a = target+1 →
      old.order.idxOf b < old.order.idxOf a))
    (vDistance : AtDistance (Dynamic.update true E x y) r v (target+2))
    (oldDepth : old.level v = target+2) (owner : old.parent v = some p)
    (qMem : q ∈ layer) (qQuiet : q ∉ scans) (qEdge : Dynamic.update true E x y q v = true) :
    layer.idxOf p ≤ layer.idxOf q := by
  have qOld := ((retaining_original_depth E r old h x y q (target+1) ((coverage q).mp qMem))).resolve_left
    (fun improved => qQuiet (active q qMem improved))
  obtain ⟨pOld,pLevel,pDistance,_⟩ := original_parent_at_equal_depth E r old h x y p v (target+1)
    vDistance oldDepth owner
  have pMem := (coverage p).mpr pDistance
  have vRoot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at oldDepth; omega
  have first : ParentState.first E r old.order v = some p := h.earliest ▸ owner
  have oldEdge : E q v = true := by
    rw [←edge_into_later_layer E r old h x y q v target (target+2) begins (by omega) vDistance]
    exact qEdge
  have original := earliest_le E r old.order v p q h.view.bfs.2.1 vRoot first qOld.1 oldEdge
  apply Nat.le_of_not_gt
  intro earlier
  have comparison := List.pairwise_iff_getElem.mp order (layer.idxOf q) (layer.idxOf p)
    (List.idxOf_lt_length_of_mem qMem) (List.idxOf_lt_length_of_mem pMem) earlier
  simp only [List.getElem_idxOf] at comparison
  have contrary := comparison qQuiet pOld pLevel
  omega

theorem actual_third_frontier_priority (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) :
    ∃ w first done out log, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧ first.last = done.length ∧
      let f := first.run.body.state
      let layer := secondLayer r old x y w done f
      let final := out.cursor.body.state
      let next := rotate final.queues
      runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some out ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) (done ++ layer) final ∧
      Correct r final.tree out.sizes ∧
      (∀ v, v ∈ layer ↔ AtDistance (Dynamic.update true E x y) r v (target+1)) ∧
      (∀ p ∈ layer, final.tree.level p = some (target+1)) ∧
      Rotated (rotateState f).queues (headChildren old x y f) old log next ∧
      (∀ v, AtDistance (Dynamic.update true E x y) r v (target+2) →
        VirtualTree.parent r final.tree v = old.parent v ∧ final.tree.level v = (oldFields old).level v) ∧
      (∀ v ∈ targets log, AtDistance (Dynamic.update true E x y) r v (target+2) ∧
        VirtualTree.parent r final.tree v = old.parent v ∧ final.tree.level v = (oldFields old).level v) ∧
      (∀ b ∈ log, ∀ v ∈ b.hits, Earliest (Dynamic.update true E x y) layer b.scanner v) ∧
      (∀ v, AtDistance (Dynamic.update true E x y) r v (target+2) → v ∉ targets log →
        ∃ p, old.parent v = some p ∧ Earliest (Dynamic.update true E x y) layer p v) ∧
      next.exclude y = true ∧
      SweepEntry (Dynamic.update true E x y) r old (target+1) (done ++ layer) layer
        (headChildren old x y f) (rotateState final) := by
  obtain ⟨w,first,done,out,log,read,runFirst,last,runSecond,ready,sizesOk,coverage,upto,rows,unwritten,levels,active,order,
    initialMarked,rotated,headMarked,exclusions,neighbors,
    original,sound,improved,accepted,capture,needed⟩ :=
      second_rotated_frontier E succ r old h tree rel sizes counts x y target begins successors
  let f := first.run.body.state
  let layer := secondLayer r old x y w done f
  let scans := headChildren old x y f
  let G := Dynamic.update true E x y
  have layerUnique := (List.nodup_append.mp ready.written.unique).2.1
  have inLayer : scans ⊆ layer := fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)
  have scansUnique : scans.Nodup := by
    unfold secondLayer at layerUnique
    exact (List.nodup_append.mp (List.nodup_append.mp layerUnique).1).2.1
  have rank (q : α) (mem : q ∈ scans) :
      layer.idxOf q = (seenRows r old x y done w.last (done.idxOf y-w.last)).length+scans.idxOf q :=
    interior_rank _ _ _ q layerUnique mem
  have sequence : visited log = scans := rotated.sequence
  have logUnique : (visited log).Nodup := by rw [sequence]; exact scansUnique
  have source (b : Batch α) (mem : b ∈ log) : b.scanner ∈ scans := by
    rw [←sequence]
    exact List.mem_map.mpr ⟨b,mem,rfl⟩
  have sourceFor (q : α) (member : q ∈ scans) : ∃ b ∈ log, b.scanner = q := by
    have observed : q ∈ visited log := by rw [sequence]; exact member
    exact List.mem_map.mp observed
  have oldOwner (v : α) (vOld : v ∈ old.order) (oldDepth : old.level v = target+2) :
      ∃ p, old.parent v = some p := by
    have nonroot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at oldDepth; omega
    obtain ⟨p,_,_,parent,_⟩ := h.view.parents v vOld nonroot
    exact ⟨p,parent⟩
  have quiet (v p q : α) (vDistance : AtDistance G r v (target+2))
      (oldDepth : old.level v = target+2) (stored : old.parent v = some p) (qMem : q ∈ layer)
      (qQuiet : q ∉ scans) (edge : G q v = true) : layer.idxOf p ≤ layer.idxOf q :=
    quiet_after_original_parent E r old h x y v p q target layer scans begins coverage active order vDistance
      oldDepth stored qMem qQuiet edge
  have chosen : ∀ b ∈ log, ∀ v ∈ b.hits, Earliest G layer b.scanner v := by
    intro b bMem v hit
    have vDistance := (sound v (List.mem_flatMap.mpr ⟨b,bMem,hit⟩)).1
    rcases retaining_original_depth E r old h x y v (target+2) vDistance with changed | ⟨vOld,oldDepth⟩
    · exact improved b bMem v hit changed
    · obtain ⟨p,stored⟩ := oldOwner v vOld oldDepth
      have bScanned := source b bMem
      have parent := (accepted b bMem v hit p oldDepth stored).2
      have winsOwner : layer.idxOf b.scanner ≤ layer.idxOf p := by
        rcases parent with same | earlier
        · simp [same]
        · exact Nat.le_of_lt earlier
      refine ⟨inLayer bScanned,(successors b.scanner v).mp ((neighbors b bMem).subset hit),?_⟩
      intro q qMem edge
      by_cases qScanned : q ∈ scans
      · apply Nat.le_of_not_gt
        intro earlier
        obtain ⟨left,right,split⟩ := List.mem_iff_append.mp bMem
        have atScans : scans.idxOf q < scans.idxOf b.scanner := by
          rw [rank q qScanned,rank b.scanner bScanned] at earlier
          omega
        have earlyBatch := prior_scanner log left right b q split logUnique (by rw [sequence]; exact atScans)
        obtain ⟨c,cLeft,same⟩ := List.mem_map.mp earlyBatch
        obtain ⟨prefixLog,middle,decompose⟩ := List.mem_iff_append.mp cLeft
        have shape : log = prefixLog ++ c::(middle ++ b::right) := by rw [split,decompose]; simp
        have captured := capture prefixLog c (middle ++ b::right) shape v
          ((successors c.scanner v).mpr (same.symm ▸ edge)) p vDistance oldDepth stored
          (Or.inr (by rw [same]; exact Nat.lt_of_lt_of_le earlier winsOwner))
        have inLeft : v ∈ targets left := prefix_target left prefixLog middle c v decompose captured
        have listShape : targets log = targets left ++ (b.hits ++ targets right) := by
          rw [split]
          simp [targets]
        have unique := rotated.unique
        rw [listShape] at unique
        exact (List.nodup_append.mp unique).2.2 v inLeft v (List.mem_append_left _ hit) rfl
      · exact Nat.le_trans winsOwner (quiet v p q vDistance oldDepth stored qMem qScanned edge)
  have untouched : ∀ v, AtDistance G r v (target+2) → v ∉ targets log →
      v ∈ old.order ∧ old.level v = target+2 ∧
        ∃ p, old.parent v = some p ∧ Earliest G layer p v ∧ p ∉ scans := by
    intro v vDistance unqueued
    rcases retaining_original_depth E r old h x y v (target+2) vDistance with changed | ⟨vOld,oldDepth⟩
    · exact False.elim (unqueued (needed v vDistance changed).1)
    · obtain ⟨p,stored⟩ := oldOwner v vOld oldDepth
      obtain ⟨_,_,pDistance,edge⟩ := original_parent_at_equal_depth E r old h x y p v (target+1) vDistance
        oldDepth stored
      have silent : p ∉ scans := by
        intro wasScanned
        obtain ⟨b,member,owner⟩ := sourceFor p wasScanned
        obtain ⟨left,right,split⟩ := List.mem_iff_append.mp member
        have captured := capture left b right split v ((successors b.scanner v).mpr (owner.symm ▸ edge))
          p vDistance oldDepth stored (Or.inl owner.symm)
        exact unqueued (prefix_target log left right b v split captured)
      refine ⟨vOld,oldDepth,p,stored,⟨(coverage p).mpr pDistance,edge,?_⟩,silent⟩
      intro q qMem opponent
      by_cases qScanned : q ∈ scans
      · apply Nat.le_of_not_gt
        intro earlier
        obtain ⟨c,cMem,same⟩ := sourceFor q qScanned
        obtain ⟨left,right,split⟩ := List.mem_iff_append.mp cMem
        have captured := capture left c right split v ((successors c.scanner v).mpr (same.symm ▸ opponent))
          p vDistance oldDepth stored (Or.inr (by rw [same]; exact earlier))
        exact unqueued (prefix_target log left right c v split captured)
      · exact quiet v p q vDistance oldDepth stored qMem qScanned opponent
  refine ⟨w,first,done,out,log,read,runFirst,last,runSecond,ready,sizesOk,coverage,levels,rotated,
    fun v metric => (original v metric).2,sound,chosen,?_,headMarked,?_⟩
  · intro v metric absent
    obtain ⟨_,_,p,stored,earliest,_⟩ := untouched v metric absent
    exact ⟨p,stored,earliest⟩
  · refine ⟨upto,coverage,rows,unwritten,order,?_,?_,rotated_bucket_nodup _ _ _ _ _ rotated,
      rotate_marked _ ready.marked,exclusions⟩
    · intro v distance
      by_cases scheduled : v ∈ targets log
      · obtain ⟨b,member,hit⟩ := List.mem_flatMap.mp scheduled
        refine ⟨b.scanner,chosen b member v hit,?_⟩
        rcases routed_batch _ _ _ _ _ rotated b member v hit with kept | moved
        · refine .monitor kept.1 kept.2.1 kept.2.2 ?_
          intro q offer
          obtain ⟨a,present,owner,chosen,different⟩ := offered_batch _ _ _ _ _ rotated q v offer
          have eq := target_batch_unique log rotated.unique a b v present member chosen hit
          subst a
          exact different (owner ▸ kept.1)
        · refine .promote moved.1 moved.2 (Bool.eq_false_iff.mpr ?_)
          intro watched
          rcases (rotated.monitor v).mp watched with oldWatch | ⟨a,present,chosen,owns⟩
          · have marked := initialMarked.monitored v oldWatch
            have fresh := (original v distance).1
            simp [fresh] at marked
          · have eq := target_batch_unique log rotated.unique a b v present member chosen hit
            subst a
            exact moved.1 owns
      · obtain ⟨known,depth,p,stored,earliest,silent⟩ := untouched v distance scheduled
        let next := rotate out.cursor.body.state.queues
        have marked : Marked next := rotate_marked _ ready.marked
        have absent : next.exclude v ≠ true := by
          intro present
          rcases (rotated.excluded v).mp present with older | captured
          · have fresh := (original v distance).1
            simp [fresh] at older
          · exact scheduled captured
        exact ⟨p,earliest,.retain stored
          (Bool.eq_false_iff.mpr (fun work => absent (marked.monitored v work)))
          (fun q offer => absent (marked.queued q v (Or.inl offer))) known depth silent (Bool.eq_false_iff.mpr absent)⟩
    · intro p v offer
      obtain ⟨b,member,owner,hit,_⟩ := offered_batch _ _ _ _ _ rotated p v offer
      exact ⟨(sound v (List.mem_flatMap.mpr ⟨b,member,hit⟩)).1,owner ▸ chosen b member v hit⟩

end DynamicLexBFS.OrdinaryBFSFrontierPriority
