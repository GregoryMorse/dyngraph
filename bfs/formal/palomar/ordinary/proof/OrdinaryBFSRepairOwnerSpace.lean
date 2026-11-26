module
public import OrdinaryBFSRepairOwnerCapacity

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Lift the joint owner bound from one certified window to all
executed windows of the metered tree-edge deletion. -/
namespace DynamicLexBFS.OrdinaryBFSRepairOwnerSpace
open OrdinaryBFSRepairOwnerCapacity OrdinaryBFSRepairWindowCapacity
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerTree
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionControl OrdinaryBFSDeletionLoop OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionFlagPartition
open OrdinaryBFSDeletionFirstWindow OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSDeletionSweepLinkStorage OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedDispatch OrdinaryBFSBoundaryEdits
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSMeteredRepair OrdinaryBFSIndexedRepair
open OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstControl OrdinaryBFSDeletionLoopEntry
open OrdinaryBFSDeletionCost OrdinaryBFSMixedStep OrdinaryBFSDeletionEntryLinkStorage
open OrdinaryBFSIndexedPrescan OrdinaryBFSMeteredPrescan OrdinaryBFSIndexedIncoming OrdinaryBFSRowCounts
open ArxivBFSBridge
variable {α : Type} [DecidableEq α]

theorem certified_owner_window (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (table : Index α) (model : Represents table scan.candidates)
    (write : Nat) (s : Sweep α) (done vertices : List α) (depth : Nat)
    (h : SweepInvariant (Dynamic.update false E x y) r y old tree scan (fromState old write) s done depth)
    (allVertices : ∀ v, v ∈ vertices) (sparse : TreeSupport r s.body.tree)
    (block : (Result α × RowWork) × Nat)
    (ran : windowMetered r s.depth scan.monitor table (s.window.last+1-s.window.first) s.window.first s.body =
      some block) :
    OwnerWindows r s.depth scan table vertices.length 0 (s.window.last+1-s.window.first) s.window.first s.body ∧
      TreeSupport r block.1.1.body.tree := by
  let i := s.window.first
  let fuel := s.window.last+1-i
  have positive : 0 < i := h.positive
  have room : i+fuel ≤ s.body.numbering.next := by
    have cursor := h.cursor
    have ordered := h.nonempty
    dsimp [i,fuel]
    omega
  obtain ⟨other,checked,unique,_,_,_⟩ :=
    window_capacity E r x y old valid tree linked sizes counts pred edges cut scan scanned table model
      write s done vertices depth h allVertices
  have sameBlock := Option.some.inj (checked.symm.trans ran)
  subst other
  have count := unique.length_le_of_subset (fun v _ => allVertices v)
  rw [List.length_append] at count
  have scope := (linked_scan_partition E r x y old valid tree linked sizes counts cut pred edges scan scanned).1
  obtain ⟨actual,computed,listed,_,_,_⟩ := linked_scan_correct E r x y old valid tree linked sizes counts cut pred edges
  have sameScan := Option.some.inj (scanned.symm.trans computed)
  subst actual
  have targets (p v : α) (mem : v ∈ scan.candidates p) : Below old.parent y v := ((listed p v).1 mem).1
  have offered (p v : α) (mem : v ∈ scan.candidates p) : v ≠ r ∧ p ≠ v ∧ s.body.tree.present v = true := by
    obtain ⟨inside,_,separate,_⟩ := (listed p v).1 mem
    have notY : y ≠ r := by
      intro same
      rw [same,valid.view.root_parent] at cut
      cases cut
    refine ⟨fun root => root_outside E r y old valid notY (root ▸ inside),separate,?_⟩
    rw [h.domain]
    exact (linked_presence r old tree linked v).2 (subtree_present E r x y v old valid cut inside)
  have owners (j : Nat) (lo : i ≤ j) (hi : j < i+fuel) :
      ∃ p, s.body.numbering.read j = some p ∧ s.body.tree.present p = true := by
    have cursor := h.numbered.next
    have bound : j-1 < done.length := by omega
    have record := h.numbered.readDone (j-1) bound
    rw [show j-1+1 = j by omega,List.getElem?_eq_getElem bound] at record
    obtain ⟨k,_,metric⟩ := (h.metric.covered done[j-1]).1 (List.getElem_mem bound)
    refine ⟨done[j-1],record,?_⟩
    rw [h.domain]
    exact (linked_presence r old tree linked _).2 (old_member_from_walk E r x y _ old valid k metric.1)
  exact window_owners E r old valid s.depth scan table model (Below old.parent y) scope targets
    vertices allVertices write 0 fuel i s.body done h.ready h.pending sparse h.numbered offered owners room block ran
    unique (by omega)

inductive RepairOwners (r : α) (scan : Scan α) (table : Index α) (n : Nat) :
    Nat → Sweep α → Final α → Prop where
  | stop {fuel s block final charge}
      (owners : OwnerWindows r s.depth scan table n 0 (s.window.last+1-s.window.first) s.window.first s.body)
      (ran : windowMetered r s.depth scan.monitor table (s.window.last+1-s.window.first) s.window.first s.body =
        some block)
      (arrays : s.ends.size ≤ n ∧ final.ends.size ≤ n)
      (closed : finishIndexed s block.1.1 = some (.done final,charge)) :
      RepairOwners r scan table n (fuel+1) s final
  | next {fuel s block later final charge}
      (owners : OwnerWindows r s.depth scan table n 0 (s.window.last+1-s.window.first) s.window.first s.body)
      (ran : windowMetered r s.depth scan.monitor table (s.window.last+1-s.window.first) s.window.first s.body =
        some block)
      (arrays : s.ends.size ≤ n ∧ later.ends.size ≤ n)
      (closed : finishIndexed s block.1.1 = some (.again later,charge))
      (tail : RepairOwners r scan table n fuel later final) :
      RepairOwners r scan table n (fuel+1) s final

theorem repair_owner_space (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (table : Index α) (model : Represents table scan.candidates) (write fuel : Nat) (s : Sweep α)
    (done vertices : List α) (depth : Nat) (allVertices : ∀ v, v ∈ vertices)
    (h : SweepInvariant (Dynamic.update false E x y) r y old tree scan (fromState old write) s done depth)
    (sparse : TreeSupport r s.body.tree) (array : s.ends.size ≤ vertices.length)
    (windows : RepairWindows r scan table vertices.length fuel s)
    (out : (Final α × RepairWork) × Nat) (executed : repairMetered r scan.monitor table fuel s = some out) :
    RepairOwners r scan table vertices.length fuel s out.1.1 ∧ TreeSupport r out.1.1.body.tree := by
  induction windows generalizing done depth out with
  | @stop fuel s block final charge ran _ _ closed arrays =>
    obtain ⟨owners,represented⟩ := certified_owner_window E r x y old valid tree linked sizes counts pred edges
      cut scan scanned table model write s done vertices depth h allVertices sparse block ran
    have endTree := finish_tree s block.1.1 (.done final)
      ((finish_value s block.1.1).symm.trans (congrArg (Option.map Prod.fst) closed))
    have same : final = out.1.1 := by
      have shape : ((final,⟨block.1.2,1,charge⟩),block.2+24+8*charge) = out := by
        simpa [repairMetered,ran,closed] using executed
      exact congrArg (fun data : (Final α × RepairWork) × Nat => data.1.1) shape
    have kept : TreeSupport r final.body.tree := by
      change final.body.tree = block.1.1.body.tree at endTree
      rw [endTree]
      exact represented
    rw [←same]
    exact ⟨.stop owners ran ⟨array,arrays.2⟩ closed,kept⟩
  | @«continue» fuel s block next charge ran _ _ closed arrays tail ih =>
    obtain ⟨owners,represented⟩ := certified_owner_window E r x y old valid tree linked sizes counts pred edges
      cut scan scanned table model write s done vertices depth h allVertices sparse block ran
    have finished : finish s block.1.1 = some (.again next) :=
      (finish_value s block.1.1).symm.trans (congrArg (Option.map Prod.fst) closed)
    have nextSparse : TreeSupport r next.body.tree := by
      have endTree : next.body.tree = block.1.1.body.tree := finish_tree s block.1.1 (.again next) finished
      rw [endTree]
      exact represented
    let count := s.window.last+1-s.window.first
    have indexed : windowIndexed r s.depth scan.monitor table count s.window.first s.body = some block.1 := by
      have projected := (window_meter_refines r s.depth scan table model count s.window.first s.body).1
      rw [ran] at projected
      exact projected.symm
    have plain : runWindow r s.depth scan count s.window.first s.body = some block.1.1 := by
      have projected := window_refines r s.depth scan table model count s.window.first s.body
      rw [indexed] at projected
      exact projected.symm
    have nextStep : step r scan s = some (.again next) := by
      unfold step
      change (runWindow r s.depth scan count s.window.first s.body).bind (finish s) = _
      rw [plain]
      exact finished
    rcases sweep_step E r x y old valid tree linked sizes counts pred edges cut scan scanned
        (fromState old write) rfl s done depth h with
      ⟨finished,_,stop,_⟩ | ⟨continued,more,again,_,nextInvariant⟩
    · rw [nextStep] at stop
      cases stop
    · have same : next = continued := by simpa only [nextStep,Option.some.injEq,Action.again.injEq] using again
      subst continued
      cases moreWork : repairMetered r scan.monitor table fuel next with
      | none => simp [repairMetered,ran,closed,moreWork] at executed
      | some data =>
        have shape : ((data.1.1,⟨block.1.2.add data.1.2.rows,data.1.2.layers+1,
            charge+data.1.2.boundaryEdits⟩),block.2+24+8*charge+data.2) = out := by
          simpa [repairMetered,ran,closed,moreWork] using executed
        have sameOutput := congrArg (fun info : (Final α × RepairWork) × Nat => info.1.1) shape
        obtain ⟨later,kept⟩ := ih more (depth+1) nextInvariant nextSparse arrays.2 data moreWork
        rw [←sameOutput]
        exact ⟨.next owners ran ⟨array,arrays.2⟩ closed later,kept⟩

theorem prepared_owner_space (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree) (cut : c.view.parent y = some x)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (out : MeteredReturn α)
    (ran : deleteMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y pred = some out) :
    ∃ prescan sweep charge scan result,
      linkedMetered c.view r c.tree c.sizes c.view.order.length x y pred = some prescan ∧
      prepareMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y pred =
        some (.repair prescan sweep charge) ∧
      prescan.data.1.monitor = scan.monitor ∧ Represents prescan.data.1.table scan.candidates ∧
      repairMetered r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep = some result ∧
      RepairOwners r scan prescan.data.1.table vertices.length (remaining sweep+1) sweep result.1.1 ∧
      TreeSupport r result.1.1.body.tree ∧
      prescan.data.1.reverseLog = scan.reverseLog ∧
      linkedScan c.view r c.tree c.sizes x y pred = some scan ∧
      ∃ write done depth, StoppedInvariant (Dynamic.update false E x y) r y c.view c.tree scan
        (fromState c.view write) result.1.1 done depth := by
  let old := c.view
  let cached := fromState old 1
  obtain ⟨start,entered,scanned,facts⟩ := first_guard_facts E r x y old valid.view c.tree valid.linked
    c.sizes valid.cached pred edges cut
  obtain ⟨visits,indexed,logical,walked,_,hadIndex,other,represented,projected,_⟩ :=
    tree_prescan_touches E r x y old valid.view c.tree valid.linked c.sizes valid.cached cut pred
  obtain ⟨prescan,metered,sameIndex,_,_⟩ := linked_meter_of_walk old r c.tree valid.linked c.sizes valid.cached
    x y pred visits walked
  have sameScan : logical = start.scan := Option.some.inj (other.symm.trans scanned)
  subst logical
  have sameData : prescan.data = indexed := Option.some.inj (sameIndex.symm.trans hadIndex)
  rw [←sameData] at represented projected
  have monitor : prescan.data.1.monitor = start.scan.monitor := congrArg Scan.monitor projected
  have flags : prescan.data.1.unreachable = start.scan.unreachable := congrArg Scan.unreachable projected
  have log : prescan.data.1.reverseLog = start.scan.reverseLog := congrArg Scan.reverseLog projected
  let sweep := initialSweep start c.ends
  let charge := (VirtualEdges.removeEdge r c.tree x y).2+sizeChangeUnits (some x) none+44
  have initial := prepared_sweep_invariant E r x y old valid.view c.tree valid.linked c.sizes pred cut
    start entered facts c.ends valid.endpoints
  rw [facts.numbering] at initial
  have bound : sweep.ends.size ≤ vertices.length := Nat.le_trans
    (OrdinaryBFSCertificateCounts.boundaries_le_order E r c valid)
    (valid.view.view.bfs.2.1.length_le_of_subset (fun v _ => allVertices v))
  have owned : VirtualTree.parent r c.tree y = some x := by
    have parent := congrArg (fun fields : AuxFields.State α => fields.parent y)
      (linked_fields E r old c.tree valid.view valid.linked)
    exact parent.trans cut
  have initialSparse := OrdinaryBFSDeletionEntryLinkStorage.prepare_supported r x y old c.tree c.sizes pred
    valid.linked.model sparse start entered c.ends owned
  have prepared : prepareMetered old r c.tree c.sizes c.ends cached x y pred = some (.repair prescan sweep charge) :=
    prepare_meter_active old r c.tree c.sizes c.ends valid.endpoints cached rfl x y pred start prescan scanned
      metered flags entered
  cases executed : repairMetered r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep with
  | none => simp [deleteMetered,prepared,executed,old,cached] at ran
  | some outcome =>
    have same : repairMetered r start.scan.monitor prescan.data.1.table (remaining sweep+1) sweep =
        some outcome := by simpa only [monitor] using executed
    have windows := repair_windows E r x y old valid.view c.tree valid.linked c.sizes valid.cached pred edges
      cut start.scan scanned prescan.data.1.table represented start.window.write (remaining sweep+1) sweep
      (old.order.take start.window.last) vertices (old.level x) initial allVertices bound outcome same
    have live := repair_owner_space E r x y old valid.view c.tree valid.linked c.sizes valid.cached pred edges
      cut start.scan scanned prescan.data.1.table represented start.window.write (remaining sweep+1) sweep
      (old.order.take start.window.last) vertices (old.level x) allVertices initial initialSparse bound windows outcome same
    obtain ⟨final,complete,depth,finalRun,_,stopped⟩ :=
      run_repair_total E r x y old valid.view c.tree valid.linked c.sizes valid.cached pred edges cut start.scan scanned
        (fromState old start.window.write) rfl (remaining sweep+1) sweep (old.order.take start.window.last)
        (old.level x) (by omega) initial
    have meteredProjection := (repair_meter_refines r start.scan prescan.data.1.table represented
      (remaining sweep+1) sweep).1
    have projection := repair_refines r start.scan prescan.data.1.table represented (remaining sweep+1) sweep
    rw [←meteredProjection,same,finalRun] at projection
    have eq : outcome.1.1 = final := by simpa using projection
    exact ⟨prescan,sweep,charge,start.scan,outcome,metered,prepared,monitor,represented,executed,live.1,live.2,log,
      scanned,start.window.write,complete,depth,by rwa [eq]⟩

end DynamicLexBFS.OrdinaryBFSRepairOwnerSpace
