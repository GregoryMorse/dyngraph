module
public import OrdinaryBFSDeletionCompletedRows
public import OrdinaryBFSDeletionFirstControl
public import OrdinaryBFSDeletionBoundary

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29. Each actual repair step preserves the linked certificate
invariants or returns complete updated reachability. A continuation
consumes at least one slot of the old reachable numbering. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLoop
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionControl OrdinaryBFSDeletionFirstControl OrdinaryBFSDeletionAdvance
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionLayerParents OrdinaryBFSDeletionExecuteLayer
open OrdinaryBFSDeletionStoredLevels OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionCompletedRows
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionRepairState OrdinaryBFSNumberingSweep
open OrdinaryBFSParentLoop OrdinaryBFSInsertionOwnerRows OrdinaryBFSFirstLayerParents ArxivBFSBridge Completion
open OrdinaryBFSDeletionBoundary OrdinaryBFSDeletionParentRanks OrdinaryBFSInsertionLabels OrdinaryBFSInsertionLayerOrder
variable {α : Type} [DecidableEq α]

structure SweepInvariant (G : α → α → Bool) (r y : α) (old : State α) (tree : VirtualTree.State α)
    (scan : Scan α) (base : Numbering α) (s : Sweep α) (done : List α) (depth : Nat) : Prop where
  depthEq : s.depth = depth+1
  positive : 0 < s.window.first
  nonempty : s.window.first ≤ s.window.last
  cursor : s.body.numbering.next = s.window.last+1
  endSlot : s.depth-1 ≤ s.ends.size
  ready : TreeReady r s.body
  pending : Pending scan s.body
  domain : s.body.tree.present = tree.present
  numbered : Prefix base s.body.numbering done
  metric : LayerFacts G r y old s.body done s.window.first (s.window.last+1-s.window.first) depth
  parents : PrefixParents G r s.body done
  levels : StoredLevels G r old s.body done
  unaffected : done.Pairwise (OutsideOrder old y)
  ordered : done.Pairwise (DepthOrder G r)
  completed : CompletedRows G r s.body done depth
  future : FutureRows G r old s.body depth
  root : done.head? = some r
  parentOrder : done.Pairwise (ParentOrder r s.body.tree done)
  boundaries : ∀ k < depth, s.ends[k]? = LevelEnds.endpoint (done.map (storedLevel s.body.tree)) k

structure StoppedInvariant (G : α → α → Bool) (r y : α) (old : State α) (tree : VirtualTree.State α)
    (scan : Scan α) (base : Numbering α) (final : Final α) (done : List α) (depth : Nat) : Prop where
  ready : TreeReady r final.body
  pending : Pending scan final.body
  domain : final.body.tree.present = tree.present
  numbered : Prefix base final.body.numbering done
  reached : ∀ v, v ∈ done ↔ Reachable G r v
  through : ∀ v, v ∈ done ↔ ∃ k, k ≤ depth+1 ∧ AtDistance G r v k
  parents : PrefixParents G r final.body done
  levels : StoredLevels G r old final.body done
  unaffected : done.Pairwise (OutsideOrder old y)
  ordered : done.Pairwise (DepthOrder G r)
  completed : CompletedRows G r final.body done (depth+1)
  future : FutureRows G r old final.body (depth+1)
  excluded : ∀ v, final.body.excluded v = true ↔ v ∈ done ∧ OrdinaryBFSDeletionPrescan.Below old.parent y v
  endSize : final.ends.size = depth+1
  lastEnd : ∃ last, final.ends[depth]? = some last ∧ last ≤ done.length
  root : done.head? = some r
  parentOrder : done.Pairwise (ParentOrder r final.body.tree done)
  boundaries : ∀ k ≤ depth, final.ends[k]? = LevelEnds.endpoint (done.map (storedLevel final.body.tree)) k
  ownerDepth : depth ∈ done.map (storedLevel final.body.tree)
  unwritten : ∀ v, v ∉ done → VirtualTree.parent r final.body.tree v = if v = y then none else old.parent v

theorem sweep_step (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (base : Numbering α) (baseSize : base.readSize = old.order.length)
    (s : Sweep α) (done : List α) (depth : Nat)
    (h : SweepInvariant (Dynamic.update false E x y) r y old tree scan base s done depth) :
    (∃ final complete, step r scan s = some (.done final) ∧
      StoppedInvariant (Dynamic.update false E x y) r y old tree scan base final complete depth) ∨
    (∃ next more, step r scan s = some (.again next) ∧ remaining next < remaining s ∧
      SweepInvariant (Dynamic.update false E x y) r y old tree scan base next more (depth+1)) := by
  let G := Dynamic.update false E x y
  let i := s.window.first
  let fuel := s.window.last+1-i
  have existing (p : α) : ∃ row, ChildRow r s.body.tree p row := by
    obtain ⟨row,phys,_⟩ := h.ready.counts p
    exact ⟨row,phys⟩
  let row (p : α) := Classical.choose (existing p)
  have physical (p : α) : ChildRow r s.body.tree p (row p) := Classical.choose_spec (existing p)
  have orderedRows (p : α) (owner : OwnerInWindow s.body i fuel p) : (row p).Sublist (old.children p) := by
    obtain ⟨oldRow,stored,sub⟩ := h.future p depth (Nat.le_refl _) ((h.metric.owners p).1 owner)
    rw [child_row_unique r s.body.tree p _ oldRow (physical p) stored]
    exact sub
  have room : i+fuel ≤ s.body.numbering.next := by
    have cursor := h.cursor
    have ordered := h.nonempty
    dsimp [i,fuel]
    omega
  obtain ⟨out,returned,ready,pending,domain,numbered,levels,layer,covered,unaffected,emittedOrder,parents,frame,
    marks,completed,preserved,untouched⟩ := execute_layer E r x y old valid tree linked sizes counts pred edges
      cut scan scanned s.body base done i fuel depth h.metric h.numbered h.unaffected h.positive room
      h.ready h.pending h.domain h.levels row physical orderedRows
  let complete := done ++ out.written
  have priorMetric (v : α) (mem : v ∈ done) : ∃ d, AtDistance G r v d := by
    obtain ⟨d,_,metric⟩ := (h.metric.covered v).1 mem
    exact ⟨d,metric⟩
  have original := prefix_labels G r old s.body done h.root h.levels h.parents h.ordered priorMetric
  have rootParent : VirtualTree.parent r s.body.tree r = none := by
    simp only [VirtualTree.parent,h.ready.model.root_parent]
  have stable (v : α) (mem : v ∈ done) := frame v (fun new =>
    (List.nodup_append.mp numbered.unique).2.2 v mem v new rfl)
  have parentRanks := append_parent_order G r done out.written s.body.tree out.body.tree depth original
    rootParent h.metric.covered stable h.parentOrder emittedOrder
    (fun v mem => by
      obtain ⟨p,inPrior,_,chosen,first⟩ := parents v mem
      exact ⟨p,earliest_restrict G done out.written p v inPrior first,chosen⟩)
    (fun v => (layer v).1)
  have root : complete.head? = some r := by simp [complete,List.head?_append,h.root]
  have slotInPrefix : i-1 < done.length := by
    have hi := h.nonempty
    have lo := h.positive
    have index := h.numbered.next
    have cursor := h.cursor
    dsimp [i]
    omega
  let owner := done[i-1]
  have inPrefix : owner ∈ done := List.getElem_mem slotInPrefix
  have ownerRead : s.body.numbering.read i = some owner := by
    have read := h.numbered.readDone (i-1) slotInPrefix
    have lo : 0 < i := h.positive
    rw [show i-1+1 = i by omega,List.getElem?_eq_getElem slotInPrefix] at read
    exact read
  have iWindow : i < i+fuel := by
    have hi := h.nonempty
    dsimp [i,fuel]
    omega
  have metricOwner := (h.metric.owners owner).1 ⟨i,Nat.le_refl _,iWindow,ownerRead⟩
  have ownerLevel : depth ∈ complete.map (storedLevel out.body.tree) :=
    List.mem_map.mpr ⟨owner,List.mem_append_left _ inPrefix,
      by simp [storedLevel,levels.seen owner (List.mem_append_left _ inPrefix) depth metricOwner]⟩
  have boundaryCurrent := owner_boundary G r old s.body done depth h.levels
    (fun v mem => (h.metric.covered v).1 mem) ⟨owner,inPrefix,metricOwner⟩
  have sameEnd (k : Nat) (lo : k ≤ depth) := retained_boundary G r old s.body out.body done out.written
    depth h.levels levels priorMetric (fun v => (layer v).1) k lo
  have oldEnd : s.window.last = done.length := by
    have a := h.cursor
    have b := h.numbered.next
    omega
  have ordered := append_depth_order G r done out.written depth h.ordered
    (fun v mem => (h.metric.covered v).1 mem) (fun v => (layer v).1)
  have rows := extend_completed_rows G r y old s.body done i fuel depth out h.metric h.completed numbered.unique
    (fun v mem => by
      obtain ⟨p,_,dist,selected,_⟩ := parents v mem
      exact ⟨p,dist,selected⟩) frame completed preserved
  have future := extend_future_rows G r y old s.body done i fuel depth out h.metric h.future row physical untouched
  have earliest (v : α) (mem : v ∈ out.written) : ∃ p, p ∈ done ∧
      VirtualTree.parent r out.body.tree v = some p ∧ Earliest G complete p v := by
    obtain ⟨p,prior,_,selected,first⟩ := parents v mem
    exact ⟨p,prior,selected,first⟩
  have actual : runWindow r s.depth scan fuel i s.body = some out := by
    simpa only [h.depthEq] using returned
  have stepEq : step r scan s = finish s out := by
    unfold step
    change ((runWindow r s.depth scan fuel i s.body).bind (finish s)) = _
    rw [actual]
    rfl
  have positive : 0 < s.depth := by rw [h.depthEq]; omega
  obtain ⟨action,advanced⟩ := finish_available s out h.endSlot
  cases action with
  | done final =>
    obtain ⟨body,size,last,previous⟩ := finish_done_boundary s out final positive h.endSlot advanced
    obtain ⟨recorded,record,_,_⟩ := record_available s.ends (s.depth-1) s.window.last h.endSlot
    have cursor : out.body.numbering.next = s.body.numbering.next+out.written.length := by
      rw [numbered.next,h.numbered.next,List.length_append]
      omega
    have stop := (finish_stops s out recorded record h.cursor cursor).1 ⟨final,advanced⟩
    have reached := complete_at_stop E r x y old valid (depth+1) base done out baseSize numbered layer covered stop
    have allParents := extend_prefix_parents G r s.body out done depth h.parents numbered.unique
      (fun v => (layer v).1) (fun v mem => by
        obtain ⟨p,_,selected,first⟩ := earliest v mem
        exact ⟨p,selected,first⟩) frame
    have flags (v : α) : out.body.excluded v = true ↔ v ∈ complete ∧ OrdinaryBFSDeletionPrescan.Below old.parent y v := by
      dsimp [complete]
      rw [marks,h.metric.excluded,List.mem_append,or_and_right]
    have lastExact : final.ends[depth]? = some s.window.last := by simpa only [h.depthEq,Nat.add_sub_cancel] using last
    have lastBound : s.window.last ≤ complete.length := by
      have prior := h.numbered.next
      have bound := h.cursor
      dsimp [complete]
      simp only [List.length_append]
      omega
    refine .inl ⟨final,complete,stepEq.trans advanced,?_⟩
    refine ⟨body.symm ▸ ready,body.symm ▸ pending,by rw [body]; exact domain,
      body.symm ▸ numbered,reached,covered,body.symm ▸ allParents,body.symm ▸ levels,
      unaffected,ordered,body.symm ▸ rows,body.symm ▸ future,by rw [body]; exact flags,
      size.trans h.depthEq,⟨s.window.last,lastExact,lastBound⟩,root,by rw [body]; exact parentRanks,?_,?_,?_⟩
    · intro k lo
      rw [body,sameEnd k lo]
      by_cases here : k = depth
      · subst k
        rw [lastExact,oldEnd,boundaryCurrent]
      · have prior : k < depth := by omega
        have before : k < s.depth-1 := by rw [h.depthEq]; omega
        rw [previous k before,h.boundaries k prior]
    · rw [body]
      exact ownerLevel
    · intro v fresh
      rw [body,frame v (fun mem => fresh (List.mem_append_right _ mem))]
      exact h.metric.unwritten v (fun mem => fresh (List.mem_append_left _ mem))
  | again next =>
    obtain ⟨body,nextDepth,first,last,_,span,_,_,measure⟩ := finish_continues base s next out done
      h.numbered numbered h.cursor advanced
    obtain ⟨_,canRecord,current,previous⟩ := finish_again_boundary s next out positive h.endSlot advanced
    obtain ⟨facts,allParents⟩ := continue_layer_facts G r y old base s next out done depth h.metric h.numbered
      h.parents numbered h.cursor layer covered earliest frame marks advanced
    have nextPos : 0 < next.window.first := by rw [first,h.numbered.next]; omega
    refine .inr ⟨next,complete,stepEq.trans advanced,measure,?_⟩
    refine ⟨by rw [nextDepth,h.depthEq],nextPos,span,by rw [body,last],canRecord,
      body.symm ▸ ready,body.symm ▸ pending,by rw [body]; exact domain,
      body.symm ▸ numbered,facts,allParents,body.symm ▸ levels,unaffected,ordered,
      body.symm ▸ rows,body.symm ▸ future,root,by rw [body]; exact parentRanks,?_⟩
    intro k bound
    have lo : k ≤ depth := by omega
    rw [body,sameEnd k lo]
    by_cases here : k = depth
    · subst k
      have latest : next.ends[depth]? = some s.window.last := by
        simpa only [h.depthEq,Nat.add_sub_cancel] using current
      rw [latest,oldEnd,boundaryCurrent]
    · have prior : k < depth := by omega
      have before : k < s.depth-1 := by rw [h.depthEq]; omega
      rw [previous k before,h.boundaries k prior]

theorem run_repair_total (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (base : Numbering α) (baseSize : base.readSize = old.order.length) (fuel : Nat)
    (s : Sweep α) (done : List α) (depth : Nat) (room : remaining s < fuel)
    (h : SweepInvariant (Dynamic.update false E x y) r y old tree scan base s done depth) :
    ∃ final complete lastDepth, runRepair r scan fuel s = some final ∧ depth ≤ lastDepth ∧
      StoppedInvariant (Dynamic.update false E x y) r y old tree scan base final complete lastDepth := by
  induction fuel generalizing s done depth with
  | zero => omega
  | succ fuel ih =>
    rcases sweep_step E r x y old valid tree linked sizes counts pred edges cut scan scanned base baseSize
      s done depth h with ⟨final,complete,stop,checked⟩ | ⟨next,more,again,decreases,checked⟩
    · exact ⟨final,complete,depth,by simp [runRepair,stop],Nat.le_refl _,checked⟩
    · obtain ⟨final,complete,last,repaired,later,finalFacts⟩ := ih next more (depth+1) (by omega) checked
      exact ⟨final,complete,last,by simpa [runRepair,again] using repaired,by omega,finalFacts⟩

end DynamicLexBFS.OrdinaryBFSDeletionLoop
