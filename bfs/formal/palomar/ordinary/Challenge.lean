module

@[expose] public section

set_option autoImplicit false

/-! A fixed-root directed BFS certificate with arbitrary arc insertions and
deletions. The work coordinates count visits with multiplicity. The unit
operations are word-RAM operations with a unit-cost dictionary interface. -/
namespace DynamicBFS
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
def Snapshot (_α : Type) : Type := by sorry

def viewOf (_s : Snapshot α) : View α := by sorry

def initRAM [DecidableEq α] (_r : α) (_vertices : List α) (_succ : α → List α)
    (_start : Snapshot α) (_cost : Nat) : Prop := by sorry

def ready [DecidableEq α] (_r : α) (_vertices : List α) (_E : α → α → Bool)
    (_s : Snapshot α) : Prop := by sorry

def step [DecidableEq α] (_r : α) (_vertices : List α) (_E : α → α → Bool)
    (_op : ArcEdit α) (_s _t : Snapshot α) (_counts : Work) (_cost : Nat) : Prop := by sorry

def reachQuery (_s : Snapshot α) (_v : α) : Bool × Nat := by sorry

def pathQuery [DecidableEq α] (_r : α) (_s : Snapshot α) (_v : α) : Option (Option (List α) × Nat) := by sorry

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
    cost ≤ 4116 * counts.volume := by sorry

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
          time = leftTime+rightTime ∧ volume = leftVolume+rightVolume := by sorry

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

def resident (_s : Snapshot α) (_layout : ResidentLayout) : Prop := by sorry

def arcCount [DecidableEq α] (_vertices : List α) (_s : Snapshot α) : Nat := by sorry

inductive GraphWrite where
  | before
  | forward
  | both

def atGraphWrite [DecidableEq α] (_op : ArcEdit α) (_s : Snapshot α)
    (_phase : GraphWrite) : Snapshot α := by sorry

theorem published_space [DecidableEq α] (r : α) (vertices : List α)
    (E : α → α → Bool) (s : Snapshot α) (good : ready r vertices E s) :
    (∃ c, resident s c ∧ c.certificate vertices.length ≤ 12*vertices.length) ∧
    (∃ c, resident s c ∧ c.total vertices.length ≤
      16*vertices.length + 4*arcCount vertices s) := by sorry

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
    (∃ c, resident t c ∧ c.total vertices.length ≤ 16*vertices.length + 4*arcCount vertices t) := by sorry


/-! Row-by-row extra space for constructing the initial FIFO certificate.
The active row buffer and current certificate are counted together. -/
def FifoState (_α : Type) : Type := by sorry

structure FifoView (α : Type) where
  order : List α
  depth : α → Nat
  children : α → List α
  number : α → Option Nat

def fifoView (_s : FifoState α) : FifoView α := by sorry

def fifoSeed [DecidableEq α] (_r : α) : FifoState α := by sorry

def fifoPush [DecidableEq α] (_s : FifoState α) (_owner _v : α) (_depth : Nat) :
    FifoState α := by sorry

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

theorem initialization_fifo_space [DecidableEq α] (E : α → α → Bool) (r : α)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup)
    (succ : α → List α) (rows : ∀ u v, v ∈ succ u ↔ E u v = true) (distinct : ∀ u, (succ u).Nodup) :
    FifoSpace vertices succ vertices.length 0 (fifoSeed r) := by sorry

/-! During a tree-edge deletion the prescan's candidate table is a
sparse index of occupied (predecessor,vertex) keys. -/
def deletionCandidateCover [DecidableEq α] (_r : α) (_x _y : α) (_s _t : Snapshot α)
    (_keys : List (α × α)) : Prop := by sorry

theorem deletion_candidate_space [DecidableEq α] (r x y : α) (vertices : List α)
    (E : α → α → Bool) (s t : Snapshot α) (counts : Work) (cost : Nat)
    (good : ready r vertices E s) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup)
    (executed : step r vertices E (false,x,y) s t counts cost)
    (treeEdge : (viewOf s).parent y = some x) :
    ∃ keys, deletionCandidateCover r x y s t keys ∧ keys.length ≤ arcCount vertices t := by sorry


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
  by sorry

def firstInsertionBoundary [DecidableEq α] (_r _x _y : α) (_s : Snapshot α) (_layout : RepairLayout) : Prop :=
  by sorry

theorem insertion_first_boundary_space [DecidableEq α] (r x y : α) (vertices : List α)
    (E : α → α → Bool) (s t : Snapshot α) (counts : Work) (cost : Nat)
    (executed : step r vertices E (true,x,y) s t counts cost) :
    insertionUnchanged r x y vertices s ∨
    ∃ layout, firstInsertionBoundary r x y s layout ∧
      layout.slots+7*vertices.length ≤ 38*vertices.length+4*arcCount vertices t+1 := by sorry

def deletionDetachment [DecidableEq α] (_r _x _y : α) (_s _t : Snapshot α) (_layout : RepairLayout) : Prop :=
  by sorry

theorem deletion_detachment_space [DecidableEq α] (r x y : α) (vertices : List α)
    (E : α → α → Bool) (s t : Snapshot α) (counts : Work) (cost : Nat)
    (executed : step r vertices E (false,x,y) s t counts cost)
    (treeEdge : (viewOf s).parent y = some x) :
    ∃ layout, deletionDetachment r x y s t layout ∧
      layout.slots+12*vertices.length ≤ 35*vertices.length+6*arcCount vertices t+1 := by sorry

/-! Distinct source roots share a directed chain. The sum of the sizes
of their individual numberings is quadratic in a sparse graph. -/
def BFSOrder (E : α → α → Bool) (r : α) (order : List α) : Prop :=
  order.head? = some r ∧ order.Nodup ∧
    (∀ v, Reachable E r v ↔ v ∈ order) ∧ ThreePoint E r order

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
      ((List.finRange k).map (fun s => (orders s).length)).sum = k*(k+2) := by sorry

def virtualEdge (k : Nat) : Option (SourceVertex k) → Option (SourceVertex k) → Bool
  | none, some (.inl _) => true
  | some u, some v => sourceEdge k u v
  | _, _ => false

theorem virtual_root_domain (k : Nat) (s q : Fin k) (other : s ≠ q)
    (old : List (SourceVertex k)) (augmented : List (Option (SourceVertex k)))
    (oldOrder : BFSOrder (sourceEdge k) (.inl s) old)
    (newOrder : BFSOrder (virtualEdge k) none augmented) :
    .inl q ∉ old ∧ some (.inl q) ∈ augmented ∧ augmented.head? = some none := by sorry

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
      ∀ j, new.getD (positions j).val .root ≠ old.getD (positions j).val .root := by sorry

end DynamicBFS
