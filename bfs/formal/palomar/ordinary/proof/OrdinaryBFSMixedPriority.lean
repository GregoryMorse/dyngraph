module
public import OrdinaryBFSMixedRotation

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Interpret the next queue after a mixed sweep against the
entire emitted layer, including the quiet candidates for each parent. -/
namespace DynamicLexBFS.OrdinaryBFSMixedPriority
open OrdinaryBFSState OrdinaryBFSFirstLayerParents OrdinaryBFSFirstLayerMetric
open OrdinaryBFSFrontierPriority OrdinaryBFSMixedRotation OrdinaryBFSLayerPredecessors
open OrdinaryBFSNextScanMetric OrdinaryBFSNextScanLog OrdinaryBFSInsertionQueues
open OrdinaryBFSThirdFrontier OrdinaryBFSLayerRecords OrdinaryBFSLiveSweepRows Completion
variable {α : Type} [DecidableEq α]

theorem quiet_competitor (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v p q : α) (target lvl : Nat) (layer seen : List α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) (past : target ≤ lvl)
    (coverage : ∀ u, u ∈ layer ↔ AtDistance (Dynamic.update true E x y) r u lvl)
    (active : ∀ u ∈ layer, Improved old lvl u → u ∈ seen)
    (order : layer.Pairwise (fun b a => b ∉ seen → a ∈ old.order → old.level a = lvl →
      old.order.idxOf b < old.order.idxOf a))
    (distance : AtDistance (Dynamic.update true E x y) r v (lvl+1))
    (depth : old.level v = lvl+1) (parent : old.parent v = some p)
    (qMem : q ∈ layer) (quiet : q ∉ seen) (edge : Dynamic.update true E x y q v = true) :
    layer.idxOf p ≤ layer.idxOf q := by
  let G := Dynamic.update true E x y
  have qOld := (retaining_original_depth E r old h x y q lvl ((coverage q).mp qMem)).resolve_left
    (fun changed => quiet (active q qMem changed))
  obtain ⟨pOld,pDepth,pMetric,_⟩ := original_parent_at_equal_depth E r old h x y p v lvl distance depth parent
  have pMem := (coverage p).mpr pMetric
  have nonroot : v ≠ r := by intro same; rw [same,h.view.root_level] at depth; omega
  have first : ParentState.first E r old.order v = some p := h.earliest ▸ parent
  have oldArc : E q v = true := by
    rw [←edge_into_later_layer E r old h x y q v target (lvl+1) begins (by omega) distance]
    exact edge
  have original := earliest_le E r old.order v p q h.view.bfs.2.1 nonroot first qOld.1 oldArc
  apply Nat.le_of_not_gt
  intro earlier
  have comparison := List.pairwise_iff_getElem.mp order (layer.idxOf q) (layer.idxOf p)
    (List.idxOf_lt_length_of_mem qMem) (List.idxOf_lt_length_of_mem pMem) earlier
  simp only [List.getElem_idxOf] at comparison
  exact (Nat.not_lt_of_ge original) (comparison quiet pOld pDepth)

structure Priority (G : α → α → Bool) (r : α) (old : State α) (lvl : Nat)
    (layer seen : List α) (next : Queues α) : Prop where
  route : ∀ v, AtDistance G r v (lvl+1) → ∃ p, Earliest G layer p v ∧ Route old next seen p v (lvl+1)
  offers : ∀ p v, v ∈ bucket next.here p → AtDistance G r v (lvl+1) ∧ Earliest G layer p v
  offerNodup : ∀ p, (bucket next.here p).Nodup

theorem prioritize_rotation (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target lvl : Nat) (baseOrder layer seen : List α)
    (s t : OrdinaryBFSParentBody.State α) (log : List (Batch α))
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) (past : target ≤ lvl+1)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (unique : layer.Nodup)
    (coverage : ∀ v, v ∈ layer ↔ AtDistance (Dynamic.update true E x y) r v (lvl+1))
    (active : ∀ v ∈ layer, Improved old (lvl+1) v → v ∈ seen)
    (order : layer.Pairwise (fun b a => b ∉ seen → a ∈ old.order → old.level a = lvl+1 →
      old.order.idxOf b < old.order.idxOf a))
    (scanned : List.Subset seen layer) (before : Marked s.queues) (after : Marked t.queues)
    (rot : Rotation (Dynamic.update true E x y) succ r y old lvl baseOrder layer seen s t log) :
    Priority (Dynamic.update true E x y) r old (lvl+1) layer seen (rotate t.queues) := by
  let G := Dynamic.update true E x y
  let next := rotate t.queues
  have logUnique : (visited log).Nodup := rot.recorded.sequence.symm ▸ unique
  have sourceFor (q : α) (member : q ∈ layer) : ∃ b ∈ log, b.scanner = q := by
    have found : q ∈ visited log := rot.recorded.sequence.symm ▸ member
    exact List.mem_map.mp found
  have oldOwner (v : α) (member : v ∈ old.order) (depth : old.level v = lvl+2) :
      ∃ p, old.parent v = some p := by
    have nonroot : v ≠ r := by intro same; rw [same,h.view.root_level] at depth; omega
    obtain ⟨p,_,_,parent,_⟩ := h.view.parents v member nonroot
    exact ⟨p,parent⟩
  have quiet (v p q : α) (distance : AtDistance G r v (lvl+2))
      (depth : old.level v = lvl+2) (parent : old.parent v = some p)
      (qMem : q ∈ layer) (silent : q ∉ seen) (arc : G q v = true) : layer.idxOf p ≤ layer.idxOf q :=
    quiet_competitor E r old h x y v p q target (lvl+1) layer seen begins past coverage active order
      distance depth parent qMem silent arc
  have chosen (b : Batch α) (member : b ∈ log) (v : α) (hit : v ∈ b.hits) : Earliest G layer b.scanner v := by
    have distance := rot.recorded.sound v (List.mem_flatMap.mpr ⟨b,member,hit⟩)
    rcases retaining_original_depth E r old h x y v (lvl+2) distance with changed | ⟨vOld,depth⟩
    · exact rot.firstImproved b member v hit changed
    · obtain ⟨p,parent⟩ := oldOwner v vOld depth
      have nonempty : b.hits ≠ [] := fun none => by rw [none] at hit; cases hit
      have source := rot.recorded.source b member nonempty
      have prior : layer.idxOf b.scanner ≤ layer.idxOf p := by
        rcases (rot.equalTie b member v hit p depth parent).2 with same | less
        · simp [same]
        · exact Nat.le_of_lt less
      refine ⟨scanned source,(successors b.scanner v).mp ((rot.recorded.neighbors b member).subset hit),?_⟩
      intro q qMem edge
      by_cases loud : q ∈ seen
      · apply Nat.le_of_not_gt
        intro earlier
        obtain ⟨left,right,split⟩ := List.mem_iff_append.mp member
        have found := prior_scanner log left right b q split logUnique
          (by rw [rot.recorded.sequence]; exact earlier)
        obtain ⟨c,cLeft,same⟩ := List.mem_map.mp found
        obtain ⟨prefixLog,middle,cut⟩ := List.mem_iff_append.mp cLeft
        have shape : log = prefixLog ++ c::(middle ++ b::right) := by rw [split,cut]; simp
        have caught := rot.captureTie prefixLog c (middle ++ b::right) shape (same.symm ▸ loud) v
          ((successors c.scanner v).mpr (same.symm ▸ edge)) p distance depth parent
          (Or.inr (by rw [same]; exact Nat.lt_of_lt_of_le earlier prior))
        have inLeft := prefix_target left prefixLog middle c v cut caught
        have noRepeat := rot.queues.unique
        rw [split] at noRepeat
        simp only [targets,List.flatMap_append,List.flatMap_cons] at noRepeat
        exact (List.nodup_append.mp noRepeat).2.2 v inLeft v (List.mem_append_left _ hit) rfl
      · exact Nat.le_trans prior (quiet v p q distance depth parent qMem loud edge)
  have untouched (v : α) (distance : AtDistance G r v (lvl+2)) (absent : v ∉ targets log) :
      v ∈ old.order ∧ old.level v = lvl+2 ∧
        ∃ p, old.parent v = some p ∧ Earliest G layer p v ∧ p ∉ seen := by
    rcases retaining_original_depth E r old h x y v (lvl+2) distance with changed | ⟨vOld,depth⟩
    · exact False.elim (absent (rot.covered v distance changed))
    · obtain ⟨p,parent⟩ := oldOwner v vOld depth
      obtain ⟨_,_,pDistance,edge⟩ := original_parent_at_equal_depth E r old h x y p v (lvl+1) distance depth parent
      have pMem := (coverage p).mpr pDistance
      have impossible (q : α) (qMem : q ∈ layer) (loud : q ∈ seen) (arc : G q v = true)
          (rule : p = q ∨ layer.idxOf q < layer.idxOf p) : False := by
        obtain ⟨b,member,same⟩ := sourceFor q qMem
        obtain ⟨left,right,split⟩ := List.mem_iff_append.mp member
        have caught := rot.captureTie left b right split (same.symm ▸ loud) v
          ((successors b.scanner v).mpr (same.symm ▸ arc)) p distance depth parent (same.symm ▸ rule)
        exact absent (prefix_target log left right b v split caught)
      refine ⟨vOld,depth,p,parent,⟨pMem,edge,?_⟩,fun loud => impossible p pMem loud edge (Or.inl rfl)⟩
      intro q qMem arc
      by_cases loud : q ∈ seen
      · exact Nat.le_of_not_gt (fun earlier => impossible q qMem loud arc (Or.inr earlier))
      · exact quiet v p q distance depth parent qMem loud arc
  refine ⟨?_,?_,rotated_bucket_nodup _ _ _ _ _ rot.queues⟩
  · intro v distance
    by_cases captured : v ∈ targets log
    · obtain ⟨b,member,hit⟩ := List.mem_flatMap.mp captured
      refine ⟨b.scanner,chosen b member v hit,?_⟩
      rcases routed_batch _ _ _ _ _ rot.queues b member v hit with kept | moved
      · refine .monitor kept.1 kept.2.1 kept.2.2 ?_
        intro q offer
        obtain ⟨a,present,owner,picked,different⟩ := offered_batch _ _ _ _ _ rot.queues q v offer
        have same := target_batch_unique log rot.queues.unique a b v present member picked hit
        subst a
        exact different (owner ▸ kept.1)
      · refine .promote moved.1 moved.2 (Bool.eq_false_iff.mpr ?_)
        intro watched
        rcases (rot.queues.monitor v).mp watched with oldWatch | ⟨a,present,picked,owns⟩
        · have mark := before.monitored v oldWatch
          simp [(rot.original v distance).1] at mark
        · have same := target_batch_unique log rot.queues.unique a b v present member picked hit
          subst a
          exact moved.1 owns
    · obtain ⟨known,depth,p,parent,earliest,silent⟩ := untouched v distance captured
      have marked : Marked next := rotate_marked _ after
      have absent : next.exclude v ≠ true := by
        intro present
        rcases (rot.queues.excluded v).mp present with prior | find
        · simp [(rot.original v distance).1] at prior
        · exact captured find
      exact ⟨p,earliest,.retain parent
        (Bool.eq_false_iff.mpr (fun work => absent (marked.monitored v work)))
        (fun q offer => absent (marked.queued q v (Or.inl offer))) known depth silent (Bool.eq_false_iff.mpr absent)⟩
  · intro p v offer
    obtain ⟨b,member,owner,hit,_⟩ := offered_batch _ _ _ _ _ rot.queues p v offer
    exact ⟨rot.recorded.sound v (List.mem_flatMap.mpr ⟨b,member,hit⟩),owner ▸ chosen b member v hit⟩

end DynamicLexBFS.OrdinaryBFSMixedPriority
