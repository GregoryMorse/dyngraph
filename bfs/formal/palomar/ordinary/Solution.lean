module
public import OrdinaryBFSPaperCuts
public import OrdinaryBFSSourceSCCWitness
public import ArxivBFSNumberingLists

@[expose] public section

set_option autoImplicit false

/-! A fixed-root directed BFS certificate with arbitrary arc insertions and
deletions. The work coordinates count visits with multiplicity. The unit
operations are word-RAM operations with a unit-cost dictionary interface. -/
namespace DynamicBFS
open DynamicLexBFS
open OrdinaryBFSAdjacencyStorage OrdinaryBFSGraphHistory OrdinaryBFSGraphEdit
open OrdinaryBFSMixedStepRecords OrdinaryBFSPaperHistory OrdinaryBFSPaperCuts
open OrdinaryBFSInitializationCost
variable {α : Type}

abbrev ArcEdit (α : Type) := Bool × α × α

def edit [DecidableEq α] (E : α → α → Bool) (op : ArcEdit α) (u v : α) : Bool :=
  if u = op.2.1 then (if v = op.2.2 then op.1 else E op.2.1 v) else E u v

def after [DecidableEq α] (E : α → α → Bool) : List (ArcEdit α) → α → α → Bool
  | [] => E
  | op :: rest => after (edit E op) rest

inductive Walk (E : α → α → Bool) (r : α) : α → Nat → Prop where
  | root : Walk E r r 0
  | step {u v k} : Walk E r u k → E u v = true → Walk E r v (k+1)

inductive Route (E : α → α → Bool) (r : α) : α → Nat → List α → Prop where
  | root : Route E r r 0 [r]
  | step {u v k xs} : Route E r u k xs → E u v = true → Route E r v (k+1) (xs ++ [v])

def Reachable (E : α → α → Bool) (r v : α) : Prop :=
  ∃ d, Walk E r v d

def ThreePoint (E : α → α → Bool) (r : α) (order : List α) : Prop :=
  ∀ i j k, i < j → j < k → k < order.length →
    E (order.getD i r) (order.getD k r) = true →
    E (order.getD i r) (order.getD j r) = false →
    ∃ q, q < i ∧ E (order.getD q r) (order.getD j r) = true

structure View (α : Type) where
  order : List α
  parent : α → Option α
  depth : α → Nat

def Valid (E : α → α → Bool) (r : α) (view : View α) : Prop :=
  view.order.head? = some r ∧ view.order.Nodup ∧
  (∀ v, Reachable E r v ↔ v ∈ view.order) ∧ ThreePoint E r view.order ∧
  view.parent r = none ∧ view.depth r = 0 ∧
  (∀ v ∈ view.order, Walk E r v (view.depth v) ∧ ∀ k, Walk E r v k → view.depth v ≤ k) ∧
  (∀ i j, i ≤ j → j < view.order.length → view.depth (view.order.getD i r) ≤ view.depth (view.order.getD j r)) ∧
  (∀ v, v ∉ view.order → view.parent v = none) ∧
  (∀ v, v ∈ view.order → v ≠ r → ∃ p,
    p ∈ view.order ∧ E p v = true ∧ view.parent v = some p ∧ view.depth v = view.depth p + 1)

structure Work where
  parents : Nat
  children : Nat
  cleanup : Nat
  adjacency : Nat
  layers : Nat
  boundaries : Nat
  ancestorReads : Nat

def Work.volume (w : Work) : Nat :=
  1 + w.parents + w.children + w.cleanup + w.adjacency + w.layers + w.boundaries + w.ancestorReads

/- The solution supplies the indexed state and its metered operations. The
   mathematical walk, output, history and work formulas above and below
   are part of the independent statement. -/
def Snapshot (_α : Type) : Type := OrdinaryBFSGraphHistory.Snapshot _α

def viewOf (_s : Snapshot α) : View α := ⟨_s.cert.view.order, _s.cert.view.parent, _s.cert.view.level⟩

def initRAM [DecidableEq α] (_r : α) (_vertices : List α) (_succ : α → List α)
    (_start : Snapshot α) (_cost : Nat) : Prop := by
  exact let registered := buildInto (outgoing _vertices _succ) indexedEmpty
    ∃ initTime, _start.graph = registered.1 ∧
      initializeMetered _succ _r _vertices = some (_start.cert, initTime) ∧ _cost = registered.2 + initTime

def ready [DecidableEq α] (_r : α) (_vertices : List α) (_E : α → α → Bool)
    (_s : Snapshot α) : Prop := Maintains _E _r _s ∧ CutRecords _vertices _s

def step [DecidableEq α] (_r : α) (_vertices : List α) (_E : α → α → Bool)
    (_op : ArcEdit α) (_s _t : Snapshot α) (_counts : Work) (_cost : Nat) : Prop := by
  exact ∃ units,
    let c : OrdinaryBFSDeletionCost.Work :=
      ⟨_counts.parents, _counts.children, _counts.cleanup, _counts.adjacency,
        _counts.layers, _counts.boundaries, _counts.ancestorReads⟩
    StepRecords _r _vertices _E _s _t _op.1 _op.2.1 _op.2.2 c units ∧
    OrdinaryBFSPublishedLocality.RetainedStep _r _s _t _op.1 _op.2.1 _op.2.2 ∧
    UpdateReads _r _vertices _s _t _op.2.1 _op.2.2 c units _op.1 ∧
    _cost = (OrdinaryBFSGraphEdit.edit _op.1 _s.graph _op.2.1 _op.2.2).2 + units

def reachQuery (_s : Snapshot α) (_v : α) : Bool × Nat := OrdinaryBFSHistoryQueries.reachQuery _s.cert.tree _v

def pathQuery [DecidableEq α] (_r : α) (_s : Snapshot α) (_v : α) : Option (Option (List α) × Nat) := (OrdinaryBFSPathQuery.query _r _s.cert.tree _v).map fun a => (a.vertices, a.units)

inductive History [DecidableEq α] (r : α) (vertices : List α) :
    (α → α → Bool) → Snapshot α → List (ArcEdit α) → Snapshot α → Nat → Nat → Prop where
  | nil {E s} (holds : ready r vertices E s) : History r vertices E s [] s 0 0
  | cons {E s t f op rest counts charge time volume}
      (stepRan : step r vertices E op s t counts charge)
      (tail : History r vertices (edit E op) t rest f time volume) :
      History r vertices E s (op :: rest) f (charge + time) (counts.volume + volume)

abbrev QueryCorrect [DecidableEq α] (E : α → α → Bool) (r : α) (s : Snapshot α) : Prop :=
  ∀ v, ((reachQuery s v).1 = true ↔ Reachable E r v) ∧ (reachQuery s v).2 = 2 ∧
    (Reachable E r v → ∃ path,
      let d := (viewOf s).depth v
      pathQuery r s v = some (some path, 6*d+10) ∧ path.Nodup ∧
      Route E r v d path ∧ path.length = d+1 ∧ (∀ k, Walk E r v k → d ≤ k)) ∧
    (¬ Reachable E r v → pathQuery r s v = some (none, 4))

theorem step_charge [DecidableEq α] (r : α) (vertices : List α) (E : α → α → Bool)
    (op : ArcEdit α) (s t : Snapshot α) (counts : Work) (cost : Nat)
    (executed : step r vertices E op s t counts cost) :
    cost ≤ 4116 * counts.volume := by
  obtain ⟨_, ran, _, _, equal⟩ := executed
  rw [equal]
  exact ran.cost

private theorem after_eq [DecidableEq α] (E : α → α → Bool) (ops : List (ArcEdit α)) :
    after E ops = graphAfterEdits E ops := by
  induction ops generalizing E with
  | nil => rfl
  | cons op tail ih =>
    rcases op with ⟨add, x, y⟩
    exact ih (Dynamic.update add E x y)

private theorem exportHistory [DecidableEq α] {r : α} {vertices : List α}
    {E : α → α → Bool} {s f : Snapshot α} {ops : List (ArcEdit α)} {time volume : Nat}
    (run : PaperHistory r vertices E s ops f time volume) :
    History r vertices E s ops f time volume := by
  induction run with
  | nil h fit => exact .nil ⟨h, fit⟩
  | @cons E s t f add x y rest counts units time volume ran writes reads tail ih =>
    let w : Work :=
      ⟨counts.parents, counts.children, counts.cleanup, counts.adjacency,
        counts.layers, counts.boundaries, counts.ancestorReads⟩
    have metered : step r vertices E (add,x,y) s t w
        ((OrdinaryBFSGraphEdit.edit add s.graph x y).2 + units) :=
      ⟨units, ran, writes, reads, rfl⟩
    exact .cons metered ih

private theorem walk_to_interface {E : α → α → Bool} {r v : α} {k : Nat}
    (seen : Metric.Walk E r v k) : Walk E r v k := by
  induction seen with
  | root => exact .root
  | step _ arc ih => exact .step ih arc

private theorem walk_to_solution {E : α → α → Bool} {r v : α} {k : Nat}
    (seen : Walk E r v k) : Metric.Walk E r v k := by
  induction seen with
  | root => exact .root
  | step _ arc ih => exact .step ih arc

private theorem reachable_iff (E : α → α → Bool) (r v : α) :
    Reachable E r v ↔ Completion.Reachable E r v := by
  constructor
  · rintro ⟨d, path⟩
    exact Metric.walk_reachable E r (walk_to_solution path)
  · intro seen
    induction seen with
    | root => exact ⟨0, .root⟩
    | step _ arc ih =>
      obtain ⟨k, path⟩ := ih
      exact ⟨k+1, .step path arc⟩

private theorem exportView {E : α → α → Bool} {r : α} {s : Snapshot α}
    (view : ArxivBFSBridge.ValidView E r s.cert.view.order s.cert.view.parent s.cert.view.level) :
    Valid E r (viewOf s) := by
  refine ⟨view.bfs.1, view.bfs.2.1, ?_, view.bfs.2.2.2, view.root_parent,
    view.root_level, ?_, view.sorted, view.outside, view.parents⟩
  · intro v
    exact (reachable_iff E r v).trans (view.bfs.2.2.1 v)
  · intro v member
    have d := view.shortest v member
    exact ⟨walk_to_interface d.1, fun k path => d.2 k (walk_to_solution path)⟩

private theorem route_to_interface {E : α → α → Bool} {r v : α} {d : Nat} {path : List α}
    (route : OrdinaryBFSPathQuery.Route E r v d path) : Route E r v d path := by
  induction route with
  | root => exact .root
  | step _ arc ih => exact .step ih arc

private theorem exportQueries [DecidableEq α] {E : α → α → Bool} {r : α} {s : Snapshot α}
    (queries : OrdinaryBFSHistoryQueries.QueryReady E r s.cert) : QueryCorrect E r s := by
  intro v
  obtain ⟨reach, reachCost, found, missing⟩ := queries v
  have eq := reachable_iff E r v
  refine ⟨reach.trans eq.symm, reachCost, ?_, ?_⟩
  · intro member
    obtain ⟨p, ran, uniq, route, shortest⟩ := found (eq.mp member)
    have len := OrdinaryBFSPathQuery.vertices_count E r v (s.cert.view.level v) p route
    have time : 6*p.length+4 = 6*(viewOf s).depth v+10 := by
      change p.length = s.cert.view.level v+1 at len
      change _ = 6*s.cert.view.level v+10
      omega
    refine ⟨p, ?_, uniq, route_to_interface route, len, ?_⟩
    · simp [pathQuery, ran, time]
    · intro k path
      exact shortest k (walk_to_solution path)
  · intro absent
    simp [pathQuery, missing (fun seen => absent (eq.mpr seen))]

theorem initialized_updates [DecidableEq α] (E : α → α → Bool) (r : α) (vertices : List α)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (succ : α → List α)
    (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup)
    (ops : List (ArcEdit α)) :
    ∃ start final setup time volume,
      initRAM r vertices succ start setup ∧ History r vertices E start ops final time volume ∧
      setup + time ≤ 120*(1+vertices.length+(vertices.flatMap succ).length)+4116*volume ∧
      ∀ passed pending, ops = passed ++ pending →
        ∃ cut leftTime rightTime leftVolume rightVolume,
          History r vertices E start passed cut leftTime leftVolume ∧
          History r vertices (after E passed) cut pending final rightTime rightVolume ∧
          ready r vertices (after E passed) cut ∧
          Valid (after E passed) r (viewOf cut) ∧ QueryCorrect (after E passed) r cut ∧
          time = leftTime+rightTime ∧ volume = leftVolume+rightVolume := by
  obtain ⟨start, final, initTime, time, volume, graph, initRan, trace, cost, cuts⟩ :=
    initialized_paper_cuts E r vertices all unique succ rows distinct ops
  let reg := buildInto (outgoing vertices succ) indexedEmpty
  have arcCount : (outgoing vertices succ).length = (vertices.flatMap succ).length := by
    simp only [outgoing, slots, List.length_flatMap, List.length_map]
  refine ⟨start, final, reg.2 + initTime, time, volume, ⟨initTime, graph, initRan, rfl⟩,
    exportHistory trace, ?_, ?_⟩
  · rw [← arcCount]
    exact cost
  · intro passed pending split
    obtain ⟨cut, lt, rt, lv, rv, left, right, maintains, records, queries, ht, hv⟩ :=
      cuts passed pending split
    rw [after_eq]
    exact ⟨cut, lt, rt, lv, rv, exportHistory left, exportHistory right,
      ⟨maintains, records⟩, exportView maintains.valid.view.view, exportQueries queries, ht, hv⟩

/-! Finite covers count fixed-size records in the word-RAM layout. The
certificate and both graph indexes occupy the same state at each write. -/
structure ResidentLayout where
  successorRecords : Nat
  predecessorRecords : Nat
  childLinks : Nat
  rootLinks : Nat
  numbered : Nat
  boundaries : Nat

def ResidentLayout.certificate (c : ResidentLayout) (n : Nat) : Nat :=
  c.childLinks + c.rootLinks + 2*c.numbered + c.boundaries + 5*n

def ResidentLayout.total (c : ResidentLayout) (n : Nat) : Nat :=
  c.successorRecords + c.predecessorRecords + c.childLinks + c.rootLinks +
    2*c.numbered + c.boundaries + 7*n

def resident (_s : Snapshot α) (_layout : ResidentLayout) : Prop := ∃ (forward backward : OrdinaryBFSDeletionRepairSpace.Keys α)
    (child root : List (OwnedChildLists.Address α)),
    OrdinaryBFSDeletionRepairSpace.Covers _s.graph.successor forward ∧
    OrdinaryBFSDeletionRepairSpace.Covers _s.graph.predecessor backward ∧
    OrdinaryBFSChildFamilyStorage.DefaultOutside _s.cert.tree.children child ∧
    OrdinaryBFSChildFamilyStorage.DefaultOutside _s.cert.tree.roots root ∧
    _layout = ⟨forward.size, backward.size, child.length, root.length,
      _s.cert.view.order.length, _s.cert.ends.size⟩

def arcCount [DecidableEq α] (_vertices : List α) (_s : Snapshot α) : Nat := arcsAt _vertices _s

inductive GraphWrite where
  | before
  | forward
  | both

def atGraphWrite [DecidableEq α] (_op : ArcEdit α) (_s : Snapshot α)
    (_phase : GraphWrite) : Snapshot α := match _phase with
  | .before => _s
  | .forward => ⟨(writeForward _op.1 _s.graph _op.2.1 _op.2.2).1, _s.cert⟩
  | .both => ⟨(OrdinaryBFSGraphEdit.edit _op.1 _s.graph _op.2.1 _op.2.2).1, _s.cert⟩

private theorem exportStored [DecidableEq α] {s : Snapshot α} {n m : Nat}
    (fit : OrdinaryBFSPersistentRecords.StoredRecords s n m) :
    ∃ c, resident s c ∧ c.total n ≤ 16*n+4*m := by
  obtain ⟨f,b,child,root,hf,hb,hc,hr,bound⟩ := fit
  exact ⟨⟨f.size,b.size,child.length,root.length,s.cert.view.order.length,s.cert.ends.size⟩,
    ⟨f,b,child,root,hf,hb,hc,hr,rfl⟩,bound⟩

theorem published_space [DecidableEq α] (r : α) (vertices : List α)
    (E : α → α → Bool) (s : Snapshot α) (good : ready r vertices E s) :
    (∃ c, resident s c ∧ c.certificate vertices.length ≤ 12*vertices.length) ∧
    (∃ c, resident s c ∧ c.total vertices.length ≤
      16*vertices.length + 4*arcCount vertices s) := by
  obtain ⟨child,root,hc,hr,bound⟩ := good.2.1
  obtain ⟨f,b,_,_,hf,hb,_,_,_⟩ := good.2.2
  refine ⟨⟨⟨f.size,b.size,child.length,root.length,s.cert.view.order.length,s.cert.ends.size⟩,
    ⟨f,b,child,root,hf,hb,hc,hr,rfl⟩,bound⟩, exportStored good.2.2⟩

theorem graph_write_space [DecidableEq α] (r : α) (vertices : List α)
    (E : α → α → Bool) (op : ArcEdit α) (s t : Snapshot α) (counts : Work) (cost : Nat)
    (executed : step r vertices E op s t counts cost) :
    (∀ phase, viewOf (atGraphWrite op s phase) = viewOf s) ∧
    (∃ c, resident (atGraphWrite op s .before) c ∧
      c.total vertices.length ≤ 16*vertices.length + 4*arcCount vertices s) ∧
    (∃ c, resident (atGraphWrite op s .forward) c ∧
      c.total vertices.length ≤ 16*vertices.length + 4*(arcCount vertices s+1)) ∧
    (∃ c, resident (atGraphWrite op s .both) c ∧
      c.total vertices.length ≤ 16*vertices.length + 4*(arcCount vertices s+1)) ∧
    (∃ c, resident t c ∧ c.total vertices.length ≤ 16*vertices.length + 4*arcCount vertices t) := by
  obtain ⟨_,ran,_,_,_⟩ := executed
  obtain ⟨prior,forward,afterWrite⟩ := ran.editSpace
  exact ⟨fun phase => by cases phase <;> rfl,
    exportStored prior, exportStored forward, exportStored afterWrite, exportStored ran.after.2⟩


/-! Row-by-row extra space for constructing the initial FIFO certificate.
The active row buffer and current certificate are counted together. -/
def FifoState (_α : Type) : Type := OrdinaryBFSState.State _α

structure FifoView (α : Type) where
  order : List α
  depth : α → Nat
  children : α → List α
  number : α → Option Nat

def fifoView (_s : FifoState α) : FifoView α := ⟨_s.order,_s.level,_s.children,_s.index⟩

def fifoSeed [DecidableEq α] (_r : α) : FifoState α := OrdinaryBFSQueue.seed _r

def fifoPush [DecidableEq α] (_s : FifoState α) (_owner _v : α) (_depth : Nat) :
    FifoState α := OrdinaryBFSQueue.push _s _owner _v _depth

abbrev fifoSlots (vertices : List α) (s : FifoState α) (buffer : Nat) : Nat :=
  let snap := fifoView s
  4*snap.order.length + (vertices.map (fun v => (snap.children v).length)).sum +
    3*vertices.length + buffer + 1

abbrev fifoAdvance [DecidableEq α] (owner : α) (depth : Nat) (s : FifoState α) (v : α) : FifoState α :=
  if ((fifoView s).number v).isSome then s else fifoPush s owner v depth

abbrev fifoScan [DecidableEq α] (owner : α) (depth : Nat) (row : List α) (s : FifoState α) :
    FifoState α :=
  row.foldl (fifoAdvance owner depth) s

inductive RowSpace [DecidableEq α] (vertices : List α) (buffer : Nat) (owner : α) (depth : Nat) :
    List α → FifoState α → Prop where
  | stop {s} (count : fifoSlots vertices s buffer ≤ 9*vertices.length+1) : RowSpace vertices buffer owner depth [] s
  | scan {v rest s} (count : fifoSlots vertices s buffer ≤ 9*vertices.length+1)
      (tail : RowSpace vertices buffer owner depth rest (fifoAdvance owner depth s v)) :
      RowSpace vertices buffer owner depth (v::rest) s

inductive FifoSpace [DecidableEq α] (vertices : List α) (succ : α → List α) : Nat → Nat → FifoState α → Prop where
  | zero {i s} (count : fifoSlots vertices s 0 ≤ 9*vertices.length+1) : FifoSpace vertices succ 0 i s
  | stop {fuel i s} (count : fifoSlots vertices s 0 ≤ 9*vertices.length+1)
      (none : (fifoView s).order[i]? = none) : FifoSpace vertices succ (fuel+1) i s
  | read {fuel i s u} (selected : (fifoView s).order[i]? = some u)
      (row : RowSpace vertices (succ u).length u ((fifoView s).depth u+1) (succ u) s)
      (rest : FifoSpace vertices succ fuel (i+1) (fifoScan u ((fifoView s).depth u+1) (succ u) s)) :
      FifoSpace vertices succ (fuel+1) i s

private theorem fifo_scan_eq [DecidableEq α] (u : α) (depth : Nat) (row : List α)
    (s : FifoState α) : fifoScan u depth row s = OrdinaryBFSQueue.scan u depth row s := by
  induction row generalizing s with
  | nil => rfl
  | cons v rest ih =>
    exact ih (fifoAdvance u depth s v)

private theorem exportRow [DecidableEq α] {vertices : List α} {buffer : Nat} {owner : α} {depth : Nat}
    {row : List α} {s : FifoState α}
    (run : OrdinaryBFSFifoRecords.RowRecords vertices buffer owner depth row s) :
    RowSpace vertices buffer owner depth row s := by
  induction run with
  | stop bounds => exact .stop bounds.2
  | scan bounds _ ih => exact .scan bounds.2 ih

private theorem exportFifo [DecidableEq α] {vertices : List α} {succ : α → List α} {fuel i : Nat}
    {s : FifoState α} (run : OrdinaryBFSFifoRecords.FifoRecordTrace vertices succ fuel i s) :
    FifoSpace vertices succ fuel i s := by
  induction run with
  | zero bounds => exact .zero bounds.2
  | stop bounds done => exact .stop bounds.2 done
  | @read fuel i s u selected row _ ih =>
    have same := fifo_scan_eq u (s.level u+1) (succ u) (show FifoState α from s)
    exact .read selected (exportRow row) (Eq.mpr (congrArg (FifoSpace vertices succ fuel (i+1)) same) ih)

theorem initialization_fifo_space [DecidableEq α] (E : α → α → Bool) (r : α)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup)
    (succ : α → List α) (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup) :
    FifoSpace vertices succ vertices.length 0 (fifoSeed r) := by
  have source := OrdinaryBFSStaticAndSetup.static_bfs E r vertices all unique succ rows distinct
  exact exportFifo source.2.2.2

/-! During a tree-edge deletion the prescan's candidate table is a
sparse index of occupied (predecessor,vertex) keys. -/
def deletionCandidateCover [DecidableEq α] (_r : α) (_x _y : α) (_s _t : Snapshot α)
    (_keys : List (α × α)) : Prop := by
  let c := _s.cert
  let cached := OrdinaryBFSNumberingSweep.fromState c.view 1
  let pred := OrdinaryBFSGraphStep.rowsOf _t.graph.predecessor
  exact ∃ out scan sweep entry,
    OrdinaryBFSDeletionCost.deleteMetered c.view _r c.tree c.sizes c.ends cached _x _y pred = some out ∧
    OrdinaryBFSDeletionPublication.Published _r c _t.cert out.value ∧
    OrdinaryBFSDeletionCost.prepareMetered c.view _r c.tree c.sizes c.ends cached _x _y pred =
      some (.repair scan sweep entry) ∧
    ∀ a b, scan.data.1.table.seen (a,b) = true → (a,b) ∈ _keys

theorem deletion_candidate_space [DecidableEq α] (r x y : α) (vertices : List α)
    (E : α → α → Bool) (s t : Snapshot α) (counts : Work) (cost : Nat)
    (good : ready r vertices E s) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup)
    (executed : step r vertices E (false,x,y) s t counts cost)
    (treeEdge : (viewOf s).parent y = some x) :
    ∃ keys, deletionCandidateCover r x y s t keys ∧ keys.length ≤ arcCount vertices t := by
  obtain ⟨_,ran,_,_,_⟩ := executed
  obtain ⟨out,scan,sweep,entry,_,deleted,published,prepared,_,keys,cap,cover⟩ :=
    OrdinaryBFSPaperSpace.metered_candidate_entries E r x y vertices all unique s t good.1 _ _ ran treeEdge
  exact ⟨keys,⟨out,scan,sweep,entry,deleted,published,prepared,cover⟩,cap⟩


/-! A simultaneous repair observation counts both adjacency indexes,
the live tree links and numbering cells, both boundary arrays when
a replacement overlaps its input, and the occupied scratch records. -/
structure RepairLayout where
  successorRecords : Nat
  predecessorRecords : Nat
  candidateRecords : Nat
  childLinks : Nat
  rootLinks : Nat
  numbering : Nat
  inverse : Nat
  oldBoundary : Nat
  newBoundary : Nat
  journals : Nat
  scratch : Nat

def RepairLayout.slots (s : RepairLayout) : Nat :=
  s.successorRecords + s.predecessorRecords + s.candidateRecords +
    s.childLinks + s.rootLinks + s.numbering + s.inverse +
    s.oldBoundary + s.newBoundary + s.journals + s.scratch

def insertionUnchanged [DecidableEq α] (_r _x _y : α) (_vertices : List α) (_s : Snapshot α) : Prop :=
  by
  let c := _s.cert
  let edited := (OrdinaryBFSGraphEdit.edit true _s.graph _x _y).1
  let rows := OrdinaryBFSGraphStep.rowsOf edited.successor
  let cached := OrdinaryBFSNumberingSweep.fromState c.view 1
  exact ∃ units, OrdinaryBFSInsertionCost.insertMetered rows _r c.tree cached c.sizes c.ends
    _x _y (_vertices.length+1) = some (.unchanged units)

def firstInsertionBoundary [DecidableEq α] (_r _x _y : α) (_s : Snapshot α) (_layout : RepairLayout) : Prop :=
  by
  let c := _s.cert
  let edited := (OrdinaryBFSGraphEdit.edit true _s.graph _x _y).1
  let rows := OrdinaryBFSGraphStep.rowsOf edited.successor
  let cached := OrdinaryBFSNumberingSweep.fromState c.view 1
  exact ∃ target first, ∃ (f b : OrdinaryBFSDeletionRepairSpace.Keys α)
      (child root : List (OwnedChildLists.Address α)),
    OrdinaryBFSIndexedFirstLayer.firstIndexed rows _r c.tree cached c.sizes c.ends _x _y target = some first ∧
    let body := first.run.body
    let nextEnds := (OrdinaryBFSIndexedLevelExit.writeIndexed c.ends (c.tree.level _y).isNone
      (target-1+1) (body.numbering.next-1)).1
    OrdinaryBFSDeletionRepairSpace.Covers edited.successor f ∧
    OrdinaryBFSDeletionRepairSpace.Covers edited.predecessor b ∧
    OrdinaryBFSChildFamilyStorage.DefaultOutside body.tree.children child ∧
    OrdinaryBFSChildFamilyStorage.DefaultOutside body.tree.roots root ∧
    _layout = ⟨f.size,b.size,0,child.length,root.length,body.numbering.indexSize,
      body.numbering.readSize,c.ends.size,nextEnds.size,
      OrdinaryBFSInsertionQueueSpace.liveJournalSize body.queues,
      OrdinaryBFSInsertionQueueSpace.sparseTableSlots body.queues⟩

theorem insertion_first_boundary_space [DecidableEq α] (r x y : α) (vertices : List α)
    (E : α → α → Bool) (s t : Snapshot α) (counts : Work) (cost : Nat)
    (executed : step r vertices E (true,x,y) s t counts cost) :
    insertionUnchanged r x y vertices s ∨
    ∃ layout, firstInsertionBoundary r x y s layout ∧
      layout.slots+7*vertices.length ≤ 38*vertices.length+4*arcCount vertices t+1 := by
  obtain ⟨_,ran,_,_,_⟩ := executed
  obtain ⟨result,finished,lifetime,_,_⟩ := ran.phases
  cases result with
  | unchanged units => exact Or.inl ⟨units,finished⟩
  | repaired out =>
    obtain ⟨target,active,work,_,records,_,_,_,_,_,_⟩ := lifetime
    obtain ⟨_,first,action,_,firstRan,_,boundary,_⟩ := records
    let c := s.cert
    let edited := (OrdinaryBFSGraphEdit.edit true s.graph x y).1
    let m := (outgoing vertices (OrdinaryBFSGraphStep.rowsOf edited.successor)).length
    let body := first.run.body
    let nextEnds := (OrdinaryBFSIndexedLevelExit.writeIndexed c.ends (c.tree.level y).isNone
      (target-1+1) (body.numbering.next-1)).1
    obtain ⟨f,b,child,root,hf,hb,hc,hr,_,bound⟩ :=
      OrdinaryBFSPaperSpace.insertion_boundary_overlap edited c.ends (c.tree.level y).isNone
        (target-1) vertices.length m ⟨first.run,action⟩ boundary
    let layout : RepairLayout := ⟨f.size,b.size,0,child.length,root.length,body.numbering.indexSize,
      body.numbering.readSize,c.ends.size,nextEnds.size,
      OrdinaryBFSInsertionQueueSpace.liveJournalSize body.queues,
      OrdinaryBFSInsertionQueueSpace.sparseTableSlots body.queues⟩
    have same : arcCount vertices t = m := by
      unfold arcCount arcsAt
      rw [ran.graph]
    refine Or.inr ⟨layout,⟨target,first,f,b,child,root,firstRan,hf,hb,hc,hr,rfl⟩,?_⟩
    rw [same]
    simpa only [RepairLayout.slots,layout,Nat.add_zero] using bound

def deletionDetachment [DecidableEq α] (_r _x _y : α) (_s _t : Snapshot α) (_layout : RepairLayout) : Prop :=
  by
  let c := _s.cert
  let cached := OrdinaryBFSNumberingSweep.fromState c.view 1
  let edited := (OrdinaryBFSGraphEdit.edit false _s.graph _x _y).1
  let pred := OrdinaryBFSGraphStep.rowsOf edited.predecessor
  exact ∃ out scan sweep entry, ∃ (f b p : OrdinaryBFSDeletionRepairSpace.Keys α)
      (child root : List (OwnedChildLists.Address α)),
    OrdinaryBFSDeletionCost.deleteMetered c.view _r c.tree c.sizes c.ends cached _x _y pred = some out ∧
    OrdinaryBFSDeletionPublication.Published _r c _t.cert out.value ∧
    OrdinaryBFSDeletionCost.prepareMetered c.view _r c.tree c.sizes c.ends cached _x _y pred =
      some (.repair scan sweep entry) ∧
    OrdinaryBFSDeletionRepairSpace.Covers edited.successor f ∧
    OrdinaryBFSDeletionRepairSpace.Covers edited.predecessor b ∧
    OrdinaryBFSDeletionRepairSpace.Covers scan.data.1.table p ∧
    OrdinaryBFSChildFamilyStorage.DefaultOutside (OwnedChildLists.append c.tree.children _r _y).1 child ∧
    OrdinaryBFSChildFamilyStorage.DefaultOutside c.tree.roots root ∧
    _layout = ⟨f.size,b.size,p.size,child.length,root.length,cached.indexSize,cached.readSize,
      c.ends.size,0,scan.data.1.reverseLog.length,0⟩

theorem deletion_detachment_space [DecidableEq α] (r x y : α) (vertices : List α)
    (E : α → α → Bool) (s t : Snapshot α) (counts : Work) (cost : Nat)
    (executed : step r vertices E (false,x,y) s t counts cost)
    (treeEdge : (viewOf s).parent y = some x) :
    ∃ layout, deletionDetachment r x y s t layout ∧
      layout.slots+12*vertices.length ≤ 35*vertices.length+6*arcCount vertices t+1 := by
  obtain ⟨_,ran,_,_,_⟩ := executed
  obtain ⟨out,deleted,published,_,_,caseProof⟩ := ran.phases
  rcases caseProof with ⟨notTree,_⟩ | ⟨_,active⟩
  · exact False.elim (notTree treeEdge)
  · obtain ⟨scan,sweep,entry,_,_,_,prepared,_,detached,_,_,_,_,_,_,_⟩ := active
    obtain ⟨f,b,p,child,root,hf,hb,hp,hc,hr,bound⟩ := detached
    let c := s.cert
    let cached := OrdinaryBFSNumberingSweep.fromState c.view 1
    let layout : RepairLayout := ⟨f.size,b.size,p.size,child.length,root.length,
      cached.indexSize,cached.readSize,c.ends.size,0,scan.data.1.reverseLog.length,0⟩
    refine ⟨layout,⟨out,scan,sweep,entry,f,b,p,child,root,deleted,published,prepared,hf,hb,hp,hc,hr,rfl⟩,?_⟩
    unfold arcCount arcsAt
    rw [ran.graph]
    simpa only [RepairLayout.slots,layout,Nat.add_zero,OrdinaryBFSDeletionRepairSpace.vertexTableSlots,
      show 3*vertices.length+4*vertices.length+vertices.length+4*vertices.length = 12*vertices.length by omega] using bound

/-! Distinct source roots share a directed chain. The sum of the sizes
of their individual numberings is quadratic in a sparse graph. -/
def BFSOrder (E : α → α → Bool) (r : α) (order : List α) : Prop :=
  order.head? = some r ∧ order.Nodup ∧
    (∀ v, Reachable E r v ↔ v ∈ order) ∧ ThreePoint E r order

private theorem bfsOrder_iff (E : α → α → Bool) (r : α) (order : List α) :
    BFSOrder E r order ↔ ArxivBFSBridge.BFSOrder E r order := by
  constructor
  · rintro ⟨h,n,covered,three⟩
    exact ⟨h,n,fun v => (reachable_iff E r v).symm.trans (covered v),three⟩
  · rintro ⟨h,n,covered,three⟩
    exact ⟨h,n,fun v => (reachable_iff E r v).trans (covered v),three⟩

abbrev SourceVertex (k : Nat) := Sum (Fin k) (Fin (k+1))

def sourceEdge (k : Nat) : SourceVertex k → SourceVertex k → Bool
  | .inl _, .inr j => decide (j.val = 0)
  | .inr i, .inr j => decide (j.val = i.val+1)
  | _, _ => false

def sourceVertices (k : Nat) : List (SourceVertex k) :=
  (List.finRange k).map Sum.inl ++ (List.finRange (k+1)).map Sum.inr

def sourceArcs (k : Nat) : List (SourceVertex k × SourceVertex k) :=
  (List.finRange k).map (fun i => (.inl i,.inr 0)) ++
  (List.finRange k).map (fun i => (.inr i.castSucc,.inr i.succ))

theorem separate_source_numberings (k : Nat) (positive : 0 < k) :
    (sourceVertices k).length = 2*k+1 ∧ (sourceArcs k).length = 2*k ∧ (sourceArcs k).Nodup ∧
    (∀ u v, (u,v) ∈ sourceArcs k ↔ sourceEdge k u v = true) ∧
    (∀ u v, Reachable (sourceEdge k) u v → Reachable (sourceEdge k) v u → u = v) ∧
    (∀ v, (∀ u, sourceEdge k u v = true → Reachable (sourceEdge k) v u) ↔
      ∃ s : Fin k, v = .inl s) ∧
    (∃ orders : Fin k → List (SourceVertex k), ∀ s, BFSOrder (sourceEdge k) (.inl s) (orders s)) ∧
    ∀ orders : Fin k → List (SourceVertex k),
      (∀ s, BFSOrder (sourceEdge k) (.inl s) (orders s)) →
      ((List.finRange k).map (fun s => (orders s).length)).sum = k*(k+2) := by
  have exact := OrdinaryBFSSourceSCCWitness.sparse_quadratic_witness k
  refine ⟨exact.1,exact.2.1,exact.2.2.1,OrdinaryBFSSourceSCCWitness.arcs_exact k,?_,?_,?_,?_⟩
  · intro u v h₁ h₂
    exact OrdinaryBFSSourceSCCWitness.singleton_scc k u v ((reachable_iff _ _ _).mp h₁) ((reachable_iff _ _ _).mp h₂)
  · intro v
    simp only [reachable_iff]
    exact OrdinaryBFSSourceSCCWitness.source_sccs k positive v
  · exact ⟨fun s => Completion.search (sourceEdge k) (.inl s) (sourceVertices k),
      fun s => (bfsOrder_iff _ _ _).mpr (OrdinaryBFSSourceSCCWitness.actual_orders k s)⟩
  · exact fun orders holds => OrdinaryBFSSourceSCCWitness.separate_trees_quadratic k orders (fun s => (bfsOrder_iff _ _ _).mp (holds s))

def virtualEdge (k : Nat) : Option (SourceVertex k) → Option (SourceVertex k) → Bool
  | none, some (.inl _) => true
  | some u, some v => sourceEdge k u v
  | _, _ => false

theorem virtual_root_domain (k : Nat) (s q : Fin k) (other : s ≠ q)
    (old : List (SourceVertex k)) (augmented : List (Option (SourceVertex k)))
    (oldOrder : BFSOrder (sourceEdge k) (.inl s) old)
    (newOrder : BFSOrder (virtualEdge k) none augmented) :
    .inl q ∉ old ∧ some (.inl q) ∈ augmented ∧ augmented.head? = some none := by
  exact OrdinaryBFSSourceSCCWitness.virtual_root_has_different_domain k s q other old augmented
    ((bfsOrder_iff _ _ _).mp oldOrder) ((bfsOrder_iff _ _ _).mp newOrder)

/-! The first-layer order is fixed. The second-layer order can choose
either order in the first child block, but distinct parent blocks
must follow their parent order. -/
inductive NumberVertex (k : Nat) where
  | root
  | a (index : Fin k)
  | b (index : Fin k)
  deriving DecidableEq

def numberEdge {k : Nat} (inserted : Bool) : NumberVertex k → NumberVertex k → Bool
  | .root, .a _ => true
  | .a i, .b j => decide (i = j ∨ inserted = true ∧ i.val = 0 ∧ j.val+1 = k)
  | _, _ => false

def numberLevel {k : Nat} : NumberVertex k → Nat
  | .root => 0
  | .a _ => 1
  | .b _ => 2

def numberParent {k : Nat} (inserted : Bool) : NumberVertex k → Option (NumberVertex k)
  | .root => none
  | .a _ => some .root
  | .b i =>
    some (.a (if inserted = true ∧ i.val+1 = k then ⟨0, Nat.zero_lt_of_lt i.isLt⟩ else i))

def numberRank {k : Nat} : NumberVertex k → Nat
  | .root => 0
  | .a i => i.val+1
  | .b i => k+i.val+1

def parentRank {k : Nat} (i : Fin k) : Nat := if i.val+1 = k then 0 else i.val

structure NumberOrder (k : Nat) where
  position : Fin k → Fin k
  inverse : Fin k → Fin k
  vertex_position : ∀ i, inverse (position i) = i
  position_vertex : ∀ i, position (inverse i) = i
  parent_order : ∀ i j, parentRank i < parentRank j → (position i).val < (position j).val

def numberAt {k : Nat} (inverse : Fin k → Fin k) (p : Fin (2*k+1)) : NumberVertex k :=
  if hz : p.val = 0 then .root else
    if ha : p.val ≤ k then
      .a ⟨p.val-1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hz) Nat.one_pos) ha⟩
    else
      let width := (congrArg (fun n : Nat => n+1) (Nat.two_mul k)).trans (Nat.add_right_comm k k 1)
      .b (inverse ⟨p.val-(k+1), Nat.sub_lt_left_of_lt_add (Nat.lt_of_not_ge ha) (width ▸ p.isLt)⟩)


open ArxivBFSNumberingFamily (Vertex)

private def toNumber {k : Nat} : Vertex k → NumberVertex k
  | .root => .root
  | .a i => .a i
  | .b i => .b i

private def fromNumber {k : Nat} : NumberVertex k → Vertex k
  | .root => .root
  | .a i => .a i
  | .b i => .b i

private theorem number_involutive {k : Nat} (v : Vertex k) : fromNumber (toNumber v) = v := by
  cases v <;> rfl

private theorem number_surjective {k : Nat} (v : NumberVertex k) : toNumber (fromNumber v) = v := by
  cases v <;> rfl

private theorem number_injective {k : Nat} {u v : Vertex k} (same : toNumber u = toNumber v) :
    u = v := by
  simpa only [number_involutive] using congrArg fromNumber same

private theorem number_edge {k : Nat} (added : Bool) (u v : Vertex k) :
    numberEdge added (toNumber u) (toNumber v) = ArxivBFSNumberingFamily.edge added u v := by
  cases u <;> cases v <;> rfl

private theorem walk_number_up {k : Nat} {added : Bool} {v : Vertex k} {d : Nat}
    (walk : Metric.Walk (ArxivBFSNumberingFamily.edge added) .root v d) :
    Walk (numberEdge added) .root (toNumber v) d := by
  induction walk with
  | root => exact .root
  | step _ edge ih => exact .step ih (by rw [number_edge]; exact edge)

private theorem walk_number_down {k : Nat} {added : Bool} {v : NumberVertex k} {d : Nat}
    (walk : Walk (numberEdge added) .root v d) :
    Metric.Walk (ArxivBFSNumberingFamily.edge added) .root (fromNumber v) d := by
  induction walk with
  | root => exact .root
  | step _ edge ih =>
    exact .step ih (by rw [← number_edge]; simpa only [number_surjective] using edge)

private theorem number_at_mapped {k : Nat} (old : List (Vertex k)) (i : Nat) :
    (old.map toNumber).getD i .root = toNumber (old.getD i .root) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases old[i]? <;> rfl

private theorem number_order_up {k : Nat} (added : Bool) (old : List (Vertex k))
    (valid : ArxivBFSBridge.BFSOrder (ArxivBFSNumberingFamily.edge added) .root old) :
    BFSOrder (numberEdge added) .root (old.map toNumber) := by
  refine ⟨by simp [valid.1,toNumber],?_,?_,?_⟩
  · exact OrdinaryBFSSourceSCCWitness.nodup_mapped old valid.2.1 toNumber (fun {_ _} equal => number_injective equal)
  · intro v
    constructor
    · rintro ⟨d,walk⟩
      apply List.mem_map.mpr
      exact ⟨fromNumber v, (valid.2.2.1 _).mp (Metric.walk_reachable _ _ (walk_number_down walk)),
        number_surjective v⟩
    · rintro seen
      obtain ⟨u,hit,eq⟩ := List.mem_map.mp seen
      rw [← eq]
      have h := (reachable_iff _ _ _).mpr ((valid.2.2.1 u).mpr hit)
      obtain ⟨d,walk⟩ := h
      exact ⟨d,walk_number_up (walk_to_solution walk)⟩
  · intro i j l ij jl limit hit miss
    simp only [List.length_map] at limit
    simp only [number_at_mapped,number_edge] at hit miss
    obtain ⟨q,less,edge⟩ := valid.2.2.2 i j l ij jl limit hit miss
    exact ⟨q,less,by simpa only [number_at_mapped,number_edge,Relabel.position] using edge⟩

private theorem number_output_map {k : Nat} (inverse : Fin k → Fin k) :
    (List.ofFn (ArxivBFSNumberingPolicy.outputAt inverse)).map toNumber =
      List.ofFn (numberAt inverse) := by
  rw [List.map_ofFn]
  congr 1
  funext p
  simp only [Function.comp_apply,ArxivBFSNumberingPolicy.outputAt,numberAt]
  split <;> first | rfl | split <;> rfl

private theorem number_levels_equal {k : Nat} (v : Vertex k) :
    numberLevel (toNumber v) = ArxivBFSNumberingFamily.level v := by
  cases v <;> rfl

private theorem number_rank_equal {k : Nat} (v : Vertex k) :
    numberRank (toNumber v) = ArxivBFSNumberingPolicy.vertexRank v := by
  cases v <;> rfl

private theorem number_parent_mapped {k : Nat} (added : Bool) (v : Vertex k) :
    (ArxivBFSNumberingFamily.parent added v).map toNumber = numberParent added (toNumber v) := by
  cases v <;> rfl

private theorem number_option_injective {k : Nat} (u v : Option (Vertex k))
    (equal : u.map toNumber = v.map toNumber) : u = v := by
  cases u with
  | none => cases v <;> simp_all
  | some u =>
    cases v with
    | none => simp at equal
    | some v => exact congrArg some (number_injective (Option.some.inj equal))

theorem one_arc_numbering (k : Nat) (size : 3 ≤ k) (order : NumberOrder k) :
    let positive := Nat.lt_of_lt_of_le (Nat.succ_pos 2) size
    let old := List.ofFn (numberAt (fun i : Fin k => i))
    let new := List.ofFn (numberAt order.inverse)
    numberEdge (k:=k) true =
      edit (numberEdge false) (true,.a ⟨0, positive⟩,.b ⟨k-1, Nat.sub_lt positive Nat.one_pos⟩) ∧
    BFSOrder (numberEdge false) .root old ∧ BFSOrder (numberEdge true) .root new ∧
    (∀ inserted (v : NumberVertex k), Walk (numberEdge inserted) .root v (numberLevel v) ∧
      ∀ d, Walk (numberEdge inserted) .root v d → numberLevel v ≤ d) ∧
    (∀ inserted (v : NumberVertex k), v ≠ .root → ∃ p,
      numberParent inserted v = some p ∧ numberEdge inserted p v = true ∧
      ∀ u, numberEdge inserted u v = true → numberRank p ≤ numberRank u) ∧
    (∃ target : NumberVertex k, numberParent true target ≠ numberParent false target ∧
      ∀ v, v ≠ target → numberParent true v = numberParent false v) ∧
    ∃ positions : Fin (k-1) → Fin (2*k+1),
      (∀ i j, positions i = positions j → i = j) ∧
      ∀ j, new.getD (positions j).val .root ≠ old.getD (positions j).val .root := by
  let checked : ArxivBFSNumberingPolicy.Order k :=
    ⟨order.position,order.inverse,order.vertex_position,order.position_vertex,order.parent_order⟩
  obtain ⟨before,after,positions,unique,changed⟩ :=
    ArxivBFSNumberingLists.list_numbering_witness k size checked
  refine ⟨?_,?_,?_,?_,?_,?_,positions,unique,?_⟩
  · funext u v
    rw [← number_surjective u, ← number_surjective v]
    rw [number_edge,ArxivBFSNumberingFamily.insertion_graph k (by omega)]
    cases fromNumber u <;> cases fromNumber v <;>
      simp [Dynamic.update,Dynamic.changed,edit,toNumber,numberEdge,ArxivBFSNumberingFamily.edge]
  · exact number_output_map (fun i : Fin k => i) ▸ number_order_up false _ before
  · exact number_output_map order.inverse ▸ number_order_up true _ after
  · intro added v
    have h := ArxivBFSNumberingFamily.shortest added (fromNumber v)
    refine ⟨?_,?_⟩
    · have walk := walk_number_up h.1
      rw [← number_levels_equal,number_surjective] at walk
      exact walk
    · intro d walk
      have bound := h.2 d (walk_number_down walk)
      rwa [← number_levels_equal,number_surjective] at bound
  · intro added v other
    have other' : fromNumber v ≠ .root := by
      intro same
      apply other
      have eq := congrArg toNumber same
      rw [number_surjective] at eq
      exact eq
    obtain ⟨p,chosen,edge,first⟩ := ArxivBFSNumberingPolicy.earliest_parent added (fromNumber v) other'
    refine ⟨toNumber p,?_,?_,?_⟩
    · simpa only [number_parent_mapped,number_surjective,Option.map_some] using congrArg (Option.map toNumber) chosen
    · rw [← number_surjective v,number_edge]
      exact edge
    · intro u eligible
      have oldEdge : ArxivBFSNumberingFamily.edge added (fromNumber u) (fromNumber v) = true := by
        rw [← number_edge]
        simpa only [number_surjective] using eligible
      simpa only [← number_rank_equal,number_surjective] using first _ oldEdge
  · obtain ⟨target,changeParent,ordinary⟩ := ArxivBFSNumberingFamily.one_parent_changes k (by omega)
    refine ⟨toNumber target,?_,?_⟩
    · intro same
      apply changeParent
      apply number_option_injective
      simpa only [number_parent_mapped] using same
    · intro v other
      have notTarget : fromNumber v ≠ target := by
        intro equal
        apply other
        simpa only [number_surjective] using congrArg toNumber equal
      have eq := congrArg (Option.map toNumber) (ordinary _ notTarget)
      simpa only [number_parent_mapped,number_surjective] using eq
  · intro j eq
    apply changed j
    rw [← number_output_map order.inverse,← number_output_map (fun i : Fin k => i),
        number_at_mapped,number_at_mapped] at eq
    exact number_injective eq


end DynamicBFS
