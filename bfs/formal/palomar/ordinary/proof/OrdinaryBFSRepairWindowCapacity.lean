module
public import OrdinaryBFSDeletionScratch
public import OrdinaryBFSNumberingCapacity
public import OrdinaryBFSDeletionLoop

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Bound simultaneously live copies of
the output of a deletion window, and the numbering tables at its exit. -/
namespace DynamicLexBFS.OrdinaryBFSRepairWindowCapacity
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerTree
open OrdinaryBFSParentLoop OrdinaryBFSInsertionOwnerRows
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionLoop OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionExecuteLayer OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionCompletedRows
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionRepairWindow OrdinaryBFSListCharge
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedDispatch OrdinaryBFSMeteredOwner OrdinaryBFSMeteredRepair
open OrdinaryBFSNumberingCapacity
open OrdinaryBFSInsertionStop OrdinaryBFSInsertionLabels OrdinaryBFSDeletionStoredLevels OrdinaryBFSFirstLayerMetric
open OrdinaryBFSBoundaryEdits OrdinaryBFSIndexedRepair
open OrdinaryBFSDeletionCost OrdinaryBFSDeletionLoopEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstControl
open OrdinaryBFSIndexedPrescan OrdinaryBFSMeteredPrescan OrdinaryBFSIndexedIncoming
open OrdinaryBFSRowCounts
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSMixedStep
variable {α : Type} [DecidableEq α]

/-- The window retains the already produced blocks while recursing. At a
join, the returned tail can be shared and at most the front list is copied. -/
inductive WindowLists (r : α) (level : Nat) (monitor : α → Bool) (table : Index α) (n : Nat) :
    Nat → Nat → Nat → Body α → Prop where
  | stop {saved cursor s} : saved ≤ n → WindowLists r level monitor table n saved 0 cursor s
  | join {saved fuel cursor s owner block tail}
      (read : s.numbering.read cursor = some owner)
      (computed : meter r owner level monitor table s = some block)
      (recurred : windowMetered r level monitor table fuel (cursor+1) block.1.1.body = some tail)
      (peak : saved+block.1.1.written.length+tail.1.1.written.length+block.1.1.written.length ≤ 2*n)
      (later : WindowLists r level monitor table n (saved+block.1.1.written.length) fuel (cursor+1) block.1.1.body) :
      WindowLists r level monitor table n saved (fuel+1) cursor s

theorem list_copies (r : α) (level : Nat) (monitor : α → Bool) (table : Index α) (n : Nat)
    (saved fuel cursor : Nat) (s : Body α) (out : (Result α × RowWork) × Nat)
    (ran : windowMetered r level monitor table fuel cursor s = some out)
    (within : saved+out.1.1.written.length ≤ n) :
    WindowLists r level monitor table n saved fuel cursor s := by
  induction fuel generalizing saved cursor s out with
  | zero => exact .stop (by omega)
  | succ fuel ih =>
    cases read : s.numbering.read cursor with
    | none => simp [windowMetered,read] at ran
    | some owner =>
      cases computed : meter r owner level monitor table s with
      | none => simp [windowMetered,read,computed] at ran
      | some block =>
        cases later : windowMetered r level monitor table fuel (cursor+1) block.1.1.body with
        | none => simp [windowMetered,read,computed,later] at ran
        | some tail =>
          have result : out.1.1.written = block.1.1.written ++ tail.1.1.written := by
            have shape : ((⟨tail.1.1.body,block.1.1.written ++ tail.1.1.written⟩,block.1.2.add tail.1.2),
                block.2+tail.2+(5*block.1.1.written.length+1)+8*block.1.2.reads+16) = out := by
              simpa [windowMetered,read,computed,later,mapped_onto] using ran
            rw [←shape]
          rw [result,List.length_append] at within
          exact .join read computed later (by omega) (ih _ _ _ tail later (by omega))

theorem window_capacity (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (table : Index α) (model : Represents table scan.candidates)
    (write : Nat) (s : Sweep α) (done vertices : List α) (depth : Nat)
    (h : SweepInvariant (Dynamic.update false E x y) r y old tree scan (fromState old write) s done depth)
    (allVertices : ∀ v, v ∈ vertices) :
    let fuel := s.window.last+1-s.window.first
    let n := vertices.length
    ∃ out, windowMetered r s.depth scan.monitor table fuel s.window.first s.body = some out ∧
      (done ++ out.1.1.written).Nodup ∧
      out.1.1.body.numbering.indexSize ≤ n ∧ out.1.1.body.numbering.readSize ≤ n ∧
      WindowLists r s.depth scan.monitor table n 0 fuel s.window.first s.body := by
  let i := s.window.first
  let fuel := s.window.last+1-i
  let base := fromState old write
  have existing (p : α) : ∃ row, ChildRow r s.body.tree p row := by
    obtain ⟨row,physical,_⟩ := h.ready.counts p
    exact ⟨row,physical⟩
  let row (p : α) := Classical.choose (existing p)
  have physical (p : α) : ChildRow r s.body.tree p (row p) := Classical.choose_spec (existing p)
  have orderedRows (p : α) (owner : OwnerInWindow s.body i fuel p) : (row p).Sublist (old.children p) := by
    obtain ⟨previous,stored,sub⟩ := h.future p depth (Nat.le_refl _) ((h.metric.owners p).1 owner)
    rw [child_row_unique r s.body.tree p _ previous (physical p) stored]
    exact sub
  have room : i+fuel ≤ s.body.numbering.next := by
    have cursor := h.cursor
    have ordered := h.nonempty
    dsimp [i,fuel]
    omega
  obtain ⟨plain,returned,_,_,_,numbered,_⟩ := execute_layer E r x y old valid tree linked sizes counts
    pred edges cut scan scanned s.body base done i fuel depth h.metric h.numbered h.unaffected
    h.positive room h.ready h.pending h.domain h.levels row physical orderedRows
  have projected := (window_meter_refines r s.depth scan table model fuel i s.body).1
  have reference := window_refines r s.depth scan table model fuel i s.body
  rw [←h.depthEq] at returned
  rw [←projected,returned] at reference
  generalize ran : windowMetered r s.depth scan.monitor table fuel i s.body = measured at reference
  cases measured with
  | none => simp at reference
  | some out =>
    have same : out.1.1 = plain := by simpa using reference
    have prefixOccupancy := prefix_capacity E r old valid write plain.body.numbering (done ++ plain.written)
      vertices numbered allVertices
    have unique : (done ++ out.1.1.written).Nodup := by rw [same]; exact numbered.unique
    have length := unique.length_le_of_subset (fun v _ => allVertices v)
    have both : out.1.1.body.numbering.indexSize ≤ vertices.length ∧
        out.1.1.body.numbering.readSize ≤ vertices.length := by
      rw [same]
      exact ⟨prefixOccupancy.1,prefixOccupancy.2.1⟩
    refine ⟨out,ran,unique,both.1,both.2,list_copies r s.depth scan.monitor table vertices.length 0 fuel i s.body
      out ran ?_⟩
    simp only [List.length_append] at length
    omega

def WindowOutputFits (n : Nat) (out : Result α) : Prop :=
  out.written.length ≤ n ∧ out.body.numbering.indexSize ≤ n ∧ out.body.numbering.readSize ≤ n

theorem sweep_depth_capacity (G : α → α → Bool) (r y : α) (old : State α)
    (tree : VirtualTree.State α) (scan : Scan α) (base : Numbering α) (s : Sweep α)
    (done : List α) (depth : Nat) (h : SweepInvariant G r y old tree scan base s done depth) :
    s.depth ≤ done.length := by
  let i := s.window.first
  have positive : 0 < i := h.positive
  have nonempty : i ≤ s.window.last := h.nonempty
  have cursor := h.cursor
  have next := h.numbered.next
  have bound : i-1 < done.length := by omega
  have stored := h.numbered.readDone (i-1) bound
  rw [show i-1+1=i by omega,List.getElem?_eq_getElem bound] at stored
  have owner : OwnerInWindow s.body i (s.window.last+1-i) done[i-1] :=
    ⟨i,Nat.le_refl _,by omega,stored⟩
  have distance := (h.metric.owners done[i-1]).1 owner
  have slots : List.range s.depth ⊆ done.map (storedLevel s.body.tree) := by
    intro k here
    have smaller := List.mem_range.mp here
    obtain ⟨v,shortest⟩ := shortest_prefix G r k depth _ distance (by have eq := h.depthEq; omega)
    have included := (h.metric.covered v).2 ⟨k,by have eq := h.depthEq; omega,shortest⟩
    exact List.mem_map.mpr ⟨v,included,by simp [storedLevel,h.levels.seen v included k shortest]⟩
  simpa only [List.length_range,List.length_map] using List.nodup_range.length_le_of_subset slots

def actionEnds : Action α → Array Nat
  | .done value => value.ends
  | .again next => next.ends

omit [DecidableEq α] in
theorem finish_array_fit (s : Sweep α) (out : Result α) (action : Action α) (charge n : Nat)
    (oldFit : s.ends.size ≤ n) (depthPositive : 0 < s.depth) (depthFit : s.depth ≤ n)
    (written : finishIndexed s out = some (action,charge)) :
    (∃ intermediate, recordEnd s.ends (s.depth-1) s.window.last = some intermediate ∧
      intermediate.size ≤ n) ∧ (actionEnds action).size ≤ n := by
  obtain ⟨changed,recorded,_⟩ := finish_edits s out action charge written
  have fit : changed.size ≤ n := by
    by_cases atEnd : s.depth-1 = s.ends.size
    · have eq : s.ends.push s.window.last = changed := by simpa [recordEnd,atEnd] using recorded
      rw [←eq,Array.size_push]
      omega
    · by_cases inside : s.depth-1 < s.ends.size
      · have eq : s.ends.setIfInBounds (s.depth-1) s.window.last = changed := by
          simpa [recordEnd,atEnd,inside] using recorded
        simpa [←eq] using oldFit
      · simp [recordEnd,atEnd,inside] at recorded
  have returned := (finish_value s out).symm.trans (congrArg (Option.map Prod.fst) written)
  refine ⟨⟨changed,recorded,fit⟩,?_⟩
  by_cases stop : out.body.numbering.readSize < out.body.numbering.next ∨
      out.body.numbering.next = s.window.last+1
  · have equality : Action.done ⟨out.body,changed.extract 0 s.depth⟩ = action := by
      simpa [finish,recorded,stop] using returned
    rw [←equality]
    simp only [actionEnds,Array.size_extract,Nat.sub_zero]
    exact Nat.le_trans (Nat.min_le_left _ _) depthFit
  · have equality : Action.again ⟨out.body,⟨s.body.numbering.next,out.body.numbering.next-1,
        out.body.numbering.next⟩,s.depth+1,changed⟩ = action := by
      simpa [finish,recorded,stop] using returned
    rw [←equality]
    exact fit

/-- A successful metered repair delivers a bounded, actual owner window
in each layer, following precisely the branch taken by the indexed end write. -/
inductive RepairWindows (r : α) (levelScan : Scan α) (table : Index α) (n : Nat) :
    Nat → Sweep α → Prop where
  | stop {remaining s block final charge}
      (ran : windowMetered r s.depth levelScan.monitor table
        (s.window.last+1-s.window.first) s.window.first s.body = some block)
      (buffer : WindowLists r s.depth levelScan.monitor table n 0
        (s.window.last+1-s.window.first) s.window.first s.body)
      (fits : WindowOutputFits n block.1.1)
      (finished : finishIndexed s block.1.1 = some (.done final,charge))
      (arrayFit : (∃ intermediate, recordEnd s.ends (s.depth-1) s.window.last = some intermediate ∧
        intermediate.size ≤ n) ∧ final.ends.size ≤ n) :
      RepairWindows r levelScan table n (remaining+1) s
  | continue {remaining s block next charge}
      (ran : windowMetered r s.depth levelScan.monitor table
        (s.window.last+1-s.window.first) s.window.first s.body = some block)
      (buffer : WindowLists r s.depth levelScan.monitor table n 0
        (s.window.last+1-s.window.first) s.window.first s.body)
      (fits : WindowOutputFits n block.1.1)
      (finished : finishIndexed s block.1.1 = some (.again next,charge))
      (arrayFit : (∃ intermediate, recordEnd s.ends (s.depth-1) s.window.last = some intermediate ∧
        intermediate.size ≤ n) ∧ next.ends.size ≤ n)
      (later : RepairWindows r levelScan table n remaining next) :
      RepairWindows r levelScan table n (remaining+1) s

theorem repair_windows (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (table : Index α) (model : Represents table scan.candidates)
    (write fuel : Nat) (s : Sweep α) (done vertices : List α) (depth : Nat)
    (h : SweepInvariant (Dynamic.update false E x y) r y old tree scan (fromState old write) s done depth)
    (allVertices : ∀ v, v ∈ vertices) (initialEnds : s.ends.size ≤ vertices.length)
    (out : (Final α × RepairWork) × Nat)
    (ran : repairMetered r scan.monitor table fuel s = some out) :
    RepairWindows r scan table vertices.length fuel s := by
  induction fuel generalizing s done depth out with
  | zero => simp [repairMetered] at ran
  | succ fuel ih =>
    obtain ⟨block,window,unique,indexBound,readBound,buffer⟩ :=
      window_capacity E r x y old valid tree linked sizes counts pred edges cut scan scanned
        table model write s done vertices depth h allVertices
    have total := unique.length_le_of_subset (fun v _ => allVertices v)
    have fits : WindowOutputFits vertices.length block.1.1 := by
      rw [List.length_append] at total
      exact ⟨by omega,indexBound,readBound⟩
    let size := s.window.last+1-s.window.first
    have indexed : windowIndexed r s.depth scan.monitor table size s.window.first s.body = some block.1 := by
      have projection := (window_meter_refines r s.depth scan table model size s.window.first s.body).1
      rw [window] at projection
      exact projection.symm
    have plain : runWindow r s.depth scan size s.window.first s.body = some block.1.1 := by
      have projection := window_refines r s.depth scan table model size s.window.first s.body
      rw [indexed] at projection
      exact projection.symm
    have baseSize : (fromState old write).readSize = old.order.length := rfl
    cases decision : finishIndexed s block.1.1 with
    | none => simp [repairMetered,window,decision] at ran
    | some result =>
      obtain ⟨action,charge⟩ := result
      have logical : step r scan s = some action := by
        have finishResult := (finish_value s block.1.1).symm
        rw [decision] at finishResult
        simpa [step,plain,size] using finishResult
      have sizeCap : s.depth ≤ vertices.length := Nat.le_trans
        (sweep_depth_capacity _ r y old tree scan _ s done depth h)
        (h.numbered.unique.length_le_of_subset (fun v _ => allVertices v))
      have positive : 0 < s.depth := by rw [h.depthEq]; omega
      have arrayFit := finish_array_fit s block.1.1 action charge vertices.length initialEnds positive sizeCap decision
      cases action with
      | done final => exact .stop window buffer fits decision arrayFit
      | again next =>
        rcases sweep_step E r x y old valid tree linked sizes counts pred edges cut scan scanned
            (fromState old write) baseSize s done depth h with
          ⟨finished,_,stop,_⟩ | ⟨continued,more,again,_,nextInvariant⟩
        · rw [logical] at stop
          cases stop
        · have same : next = continued := by simpa only [logical,Option.some.injEq,Action.again.injEq] using again
          subst continued
          cases rest : repairMetered r scan.monitor table fuel next with
          | none => simp [repairMetered,window,decision,rest] at ran
          | some data =>
            have later := ih next more (depth+1) nextInvariant arrayFit.2 data rest
            exact .continue window buffer fits decision arrayFit later

theorem deleted_tree_edge_windows (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (cached : Numbering α) (stored : cached = fromState old cached.next)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (out : MeteredReturn α) (ran : deleteMetered old r tree sizes ends cached x y pred = some out) :
    ∃ prescan sweep charge scan,
      prepareMetered old r tree sizes ends cached x y pred = some (.repair prescan sweep charge) ∧
      prescan.data.1.monitor = scan.monitor ∧ Represents prescan.data.1.table scan.candidates ∧
      RepairWindows r scan prescan.data.1.table vertices.length (remaining sweep+1) sweep := by
  obtain ⟨start,entered,scanned,facts⟩ := first_guard_facts E r x y old valid tree linked sizes counts pred edges cut
  obtain ⟨visits,indexed,logical,walked,_,hadIndex,other,represented,projected,_⟩ :=
    tree_prescan_touches E r x y old valid tree linked sizes counts cut pred
  obtain ⟨prescan,scanRan,sameIndex,_,_⟩ := linked_meter_of_walk old r tree linked sizes counts x y pred visits walked
  have sameScan : logical = start.scan := Option.some.inj (other.symm.trans scanned)
  subst logical
  have equalData : prescan.data = indexed := Option.some.inj (sameIndex.symm.trans hadIndex)
  rw [←equalData] at represented projected
  have monitor : prescan.data.1.monitor = start.scan.monitor := congrArg Scan.monitor projected
  have flags : prescan.data.1.unreachable = start.scan.unreachable := congrArg Scan.unreachable projected
  have size : cached.readSize = old.order.length := congrArg Numbering.readSize stored
  let sweep := initialSweep start ends
  let charge := (VirtualEdges.removeEdge r tree x y).2+sizeChangeUnits (some x) none+44
  have prepared : prepareMetered old r tree sizes ends cached x y pred = some (.repair prescan sweep charge) :=
    prepare_meter_active old r tree sizes ends endsSpec cached stored x y pred start prescan scanned
      (by simpa only [size] using scanRan) flags entered
  have initial := prepared_sweep_invariant E r x y old valid tree linked sizes pred cut start entered facts ends endsSpec
  rw [facts.numbering] at initial
  have available : sweep.ends.size ≤ vertices.length :=
    Nat.le_trans (OrdinaryBFSCertificateCounts.boundaries_le_order E r
      (⟨old,tree,sizes,ends⟩ : OrdinaryBFSMixedStep.Certificate α) ⟨valid,linked,counts,endsSpec⟩)
      (valid.view.bfs.2.1.length_le_of_subset (fun v _ => allVertices v))
  cases measured : repairMetered r start.scan.monitor prescan.data.1.table (remaining sweep+1) sweep with
  | none =>
    have noRun : repairMetered r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep = none := by
      simpa only [monitor] using measured
    simp [deleteMetered,prepared,noRun] at ran
  | some result =>
    exact ⟨prescan,sweep,charge,start.scan,prepared,monitor,represented,
      repair_windows E r x y old valid tree linked sizes counts pred edges cut start.scan scanned
        prescan.data.1.table represented start.window.write (remaining sweep+1) sweep
        (old.order.take start.window.last) vertices (old.level x) initial allVertices available result measured⟩

theorem indexed_graph_delete_windows (E : α → α → Bool) (r x y : α)
    (graph : GraphIndex α) (succ pred : α → List α) (stored : Stores graph E succ pred)
    (before : Certificate α) (valid : ValidCertificate E r before) (cut : before.view.parent y = some x)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) :
    let edited := (edit false graph x y).1
    let reverse := rowsOf edited.predecessor
    let cached := fromState before.view 1
    ∃ out prescan sweep charge scan,
      deleteMetered before.view r before.tree before.sizes before.ends cached x y reverse = some out ∧
      prepareMetered before.view r before.tree before.sizes before.ends cached x y reverse =
        some (.repair prescan sweep charge) ∧
      prescan.data.1.monitor = scan.monitor ∧ Represents prescan.data.1.table scan.candidates ∧
      RepairWindows r scan prescan.data.1.table vertices.length (remaining sweep+1) sweep := by
  let edited := (edit false graph x y).1
  let reverse := rowsOf edited.predecessor
  let cached := fromState before.view 1
  have actual := (edit_correct false E graph succ pred stored x y).1
  have lookup := (rows_exact (Dynamic.update false E x y) edited _ _ actual).2
  have exactRows (b a : α) : a ∈ reverse b ↔ Dynamic.update false E x y a b = true := by
    unfold reverse
    rw [lookup]
    exact actual.predecessor a b
  obtain ⟨out,_,ran,_⟩ := delete_cost_tree E r x y before.view valid.view before.tree valid.linked
    before.sizes valid.cached before.ends valid.endpoints cached rfl reverse exactRows cut
  obtain ⟨prescan,sweep,charge,scan,entered,monitor,table,windows⟩ :=
    deleted_tree_edge_windows E r x y before.view valid.view before.tree valid.linked before.sizes
      valid.cached before.ends valid.endpoints cached rfl reverse exactRows cut vertices allVertices out ran
  exact ⟨out,prescan,sweep,charge,scan,ran,entered,monitor,table,windows⟩

end DynamicLexBFS.OrdinaryBFSRepairWindowCapacity
