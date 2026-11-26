module
public import PaperReplayCharacterization
public import Writes
public import PaperTimeClausesBounds
public import PalomarSeededSpace
public import PaperWholeSpaceMean

@[expose] public section

set_option autoImplicit false

/-! The selected order starts with the designated root and contains
exactly the reachable vertices. A replay removes the selected vertex
and performs an ordered hit-before-miss split in each live cell. -/
namespace DynamicLexSearch

variable {α : Type}

inductive Reachable (E : α → α → Bool) (r : α) : α → Prop where
  | root : Reachable E r r
  | step {u v : α} : Reachable E r u → E u v = true → Reachable E r v

def Closed (E : α → α → Bool) (V : List α) : Prop :=
  ∀ u ∈ V, ∀ v, E u v = true → v ∈ V

def cell (members : List α) : List (List α) :=
  if members = [] then [] else [members]

def initialCells [DecidableEq α] (r : α) (V : List α) : List (List α) :=
  [r] :: cell (V.erase r)

def atFront (v : α) (Q : List (List α)) : Prop :=
  ∃ C tail, Q = C :: tail ∧ v ∈ C

def advance [DecidableEq α] (E : α → α → Bool) (v : α) (Q : List (List α)) :
    List (List α) :=
  let remaining := Q.flatMap (fun C => cell (C.filter (fun w => w != v)))
  remaining.flatMap fun C => cell (C.filter (E v)) ++ cell (C.filter (fun w => !E v w))

def replay [DecidableEq α] (E : α → α → Bool) (r : α) : List α → List α → List (List α) → Prop
  | _, [], _ => True
  | seen, v :: pending, Q =>
    atFront v Q ∧ (v = r ∨ ∃ u, u ∈ seen ∧ E u v = true) ∧
      replay E r (seen ++ [v]) pending (advance E v Q)

def RootedOrder [DecidableEq α] (E : α → α → Bool) (r : α) (V order : List α) : Prop :=
  order.head? = some r ∧ order.Nodup ∧
    (∀ v, Reachable E r v ↔ v ∈ order) ∧ replay E r [] order (initialCells r V)

def atPosition (E : α → α → Bool) (r : α) (order : List α) (i j : Nat) : Bool :=
  decide (i < order.length ∧ j < order.length) && E (order.getD i r) (order.getD j r)

def FourPoint (E : Nat → Nat → Bool) (n : Nat) : Prop :=
  ∀ a b c, c < b → b < a → a < n → E c a = true → E c b = false →
    ∃ d, d < c ∧ E d b = true ∧ E d a = false

private theorem reaches_iff {E : α → α → Bool} {r v : α} :
    Reachable E r v ↔ DynamicLexBFS.Completion.Reachable E r v := by
  constructor
  · intro reach
    induction reach with
    | root => exact .root
    | step _ arc ih => exact .step ih arc
  · intro reach
    induction reach with
    | root => exact .root
    | step _ arc ih => exact .step ih arc

private theorem initial_fringe [DecidableEq α] (r : α) (V : List α) :
    DynamicLexBFS.History.fringe (DynamicLexBFS.Size.initial r V) = initialCells r V := by
  by_cases empty : V.erase r = []
  · simp [DynamicLexBFS.Size.initial, DynamicLexBFS.History.fringe, initialCells, cell, empty]
  · simp [DynamicLexBFS.Size.initial, DynamicLexBFS.History.fringe, initialCells, cell, empty]

private theorem rooted_iff [DecidableEq α] {E : α → α → Bool} {r : α} {V order : List α}
    (root : r ∈ V) (unique : V.Nodup) :
    RootedOrder E r V order ↔ DynamicLexBFS.Completion.RootedOrder E r V order := by
  have steps (todo seen : List α) (t : Nat) (h : DynamicLexBFS.History.Tree α)
      (noDup : (DynamicLexBFS.History.vertices h).Nodup) :
      replay E r seen todo (DynamicLexBFS.History.fringe h) ↔
        DynamicLexBFS.Execution.Valid E r seen t todo h := by
    induction todo generalizing seen t h with
    | nil => rfl
    | cons v rest ih =>
      have moved := DynamicLexBFS.Partition.step_fringe E v t h noDup
      change DynamicLexBFS.History.fringe (DynamicLexBFS.History.step E v t h) =
        advance E v (DynamicLexBFS.History.fringe h) at moved
      simp only [replay, DynamicLexBFS.Execution.Valid]
      rw [← moved, ih _ _ _ ((DynamicLexBFS.History.step_vertices E v t h).symm.nodup noDup)]
      rfl
  have runEq := steps order [] 1 (DynamicLexBFS.Size.initial r V)
    (DynamicLexBFS.Size.initial_sound r V root unique).2
  rw [initial_fringe] at runEq
  constructor
  · rintro ⟨head, distinct, covers, ran⟩
    exact ⟨head, distinct, fun v => reaches_iff.symm.trans (covers v), runEq.mp ran⟩
  · rintro ⟨head, distinct, covers, ran⟩
    exact ⟨head, distinct, fun v => reaches_iff.trans (covers v), runEq.mpr ran⟩

theorem replay_iff_four_point [DecidableEq α] (E : α → α → Bool) (r : α) (V order : List α)
    (root : r ∈ V) (vertices : V.Nodup) (closed : Closed E V)
    (head : order.head? = some r) (unique : order.Nodup)
    (coverage : ∀ v, Reachable E r v ↔ v ∈ order) :
    RootedOrder E r V order ↔ FourPoint (atPosition E r order) order.length := by
  exact (rooted_iff root vertices).trans
    (DynamicLexBFS.PaperReplayCharacterization.rooted_replay_iff_four_point E r V order
      root vertices closed head unique (fun v => reaches_iff.symm.trans (coverage v)))

def path (n u v : Nat) : Bool := decide (u+1 = v ∧ v < n)

def shortcut (n u v : Nat) : Bool :=
  if u = 1 then (if v = n-1 then true else path n 1 v) else path n u v

def hamming (old new : List Nat) : Nat :=
  (List.range old.length).countP (fun i => old.getD i 0 != new.getD i 0)

theorem directed_instability (n : Nat) (large : 5 ≤ n) :
    (∃ old, RootedOrder (path n) 0 (List.range n) old) ∧
    (∃ new, RootedOrder (shortcut n) 0 (List.range n) new) ∧
    ∀ old new, RootedOrder (path n) 0 (List.range n) old →
      RootedOrder (shortcut n) 0 (List.range n) new →
      n-3 ≤ hamming old new ∧ n-3 ≤ hamming new old := by
  have root : 0 ∈ List.range n := by simp; omega
  have unique : (List.range n).Nodup := List.nodup_range
  obtain ⟨⟨source, sourceValid⟩, ⟨target, targetValid⟩, gap⟩ :=
    DynamicLexBFS.Instability.general_instability n large
  refine ⟨⟨source, (rooted_iff root unique).mpr sourceValid⟩,
    ⟨target, (rooted_iff root unique).mpr targetValid⟩, ?_⟩
  intro old new hold hnew
  exact gap old new ((rooted_iff root unique).mp hold) ((rooted_iff root unique).mp hnew)

def write (A : Nat → Nat) (i value : Nat) : Nat → Nat := fun j => if j = i then value else A j

def applyWrites : (Nat → Nat) → List (Nat × Nat) → Nat → Nat
  | A, [] => A
  | A, (i,value) :: rest => applyWrites (write A i value) rest

theorem materialized_writes (n : Nat) (large : 5 ≤ n) (old new : List Nat)
    (oldValid : RootedOrder (path n) 0 (List.range n) old)
    (newValid : RootedOrder (shortcut n) 0 (List.range n) new)
    (forward reverse : List (Nat × Nat))
    (f : ∀ i, i < old.length → applyWrites (fun j => old.getD j 0) forward i = new.getD i 0)
    (b : ∀ i, i < new.length → applyWrites (fun j => new.getD j 0) reverse i = old.getD i 0) :
    n-3 ≤ forward.length ∧ n-3 ≤ reverse.length := by
  have root : 0 ∈ List.range n := by simp; omega
  have h₁ := (rooted_iff root List.nodup_range).mp oldValid
  have h₂ := (rooted_iff root List.nodup_range).mp newValid
  have eq (A : Nat → Nat) (trace : List (Nat × Nat)) :
      applyWrites A trace = DynamicLexBFS.Writes.applyWrites A trace := by
    induction trace generalizing A with
    | nil => rfl
    | cons p tail ih =>
      obtain ⟨i,value⟩ := p
      exact ih (write A i value)
  simp only [eq] at f b
  exact ⟨DynamicLexBFS.Writes.instability_writes n large old new h₁ h₂ forward f,
    DynamicLexBFS.Writes.reverse_instability_writes n large old new h₁ h₂ reverse b⟩

/-! Public edit and cost model. Positions are one-based in the
maintained certificate. The retained seed ranges over the odd multiplier
indices and all offsets; the numerator is summed before dividing. -/
inductive Edit where
  | register (vertex : Nat)
  | arc (insert : Bool) (tail head : Nat)

def nextGraph (E : Nat → Nat → Bool) : Edit → Nat → Nat → Bool
  | .register _ => E
  | .arc insert x y => fun u v =>
    if u = x then (if v = y then insert else E x v) else E u v

def includeVertex (V : List Nat) (v : Nat) : List Nat :=
  if v ∈ V then V else V ++ [v]

def nextUniverse (V : List Nat) : Edit → List Nat
  | .register v => includeVertex V v
  | .arc insert x y => if insert then includeVertex (includeVertex V x) y else V

def selectedPosition (order : List Nat) (v : Nat) : Option Nat :=
  if v ∈ order then some (order.idxOf v+1) else none

def idleArc (insert old : Bool) (pos : Nat → Option Nat) (x y : Nat) : Bool :=
  if old = insert then true else
    match pos x, pos y with
    | none, _ => true
    | some _, none => false
    | some T, some S => decide (S ≤ T)

def degree (E : Nat → Nat → Bool) (V : List Nat) (v : Nat) : Nat :=
  (V.filter (E v)).length

def arcCount (E : Nat → Nat → Bool) (V : List Nat) : Nat :=
  (V.map (degree E V)).sum

def graphSize (E : Nat → Nat → Bool) (V : List Nat) : Nat :=
  V.length + arcCount E V

def affected (e : Edit) (V order : List Nat) (position : Nat) : List Nat :=
  (nextUniverse V e).filter (fun v => !(order.take position).contains v)

def callWork (e : Edit) (E : Nat → Nat → Bool) (V order : List Nat) : Nat :=
  match e with
  | .register _ => 1
  | .arc insert x y =>
    if idleArc insert (E x y) (selectedPosition order) x y then 1 else
      let W := nextUniverse V e
      let G := nextGraph E e
      let U := affected e V order ((selectedPosition order x).getD 0)
      U.length + (U.map (degree G W)).sum + (U.map (degree (fun v u => G u v) W)).sum

def seedCount (width : Nat) : Nat := 2^(width-1)*2^width

def uniformNumerator (width : Nat) (cost : Nat → Nat → Nat) : Nat :=
  ((List.range (2^(width-1))).map fun a =>
    ((List.range (2^width)).map fun b => cost a b).sum).sum

open DynamicLexBFS

def internalEdit : Edit → PaperGrowingStored.Action Nat
  | .register v => .register v
  | .arc add x y => .arc add x y

private theorem nextGraph_eq (E : Nat → Nat → Bool) (e : Edit) :
    nextGraph E e = PaperGrowingStored.nextGraph E (internalEdit e) := by
  cases e <;> rfl

private theorem nextUniverse_eq (V : List Nat) (e : Edit) :
    nextUniverse V e = PaperGrowingStored.nextUniverse V (internalEdit e) := by
  cases e <;> rfl

private theorem numerator_is_seed_mean (width : Nat) (cost : PaperAffineHash.Seed width → Nat) :
    uniformNumerator width (fun a b => cost (PaperAffineHash.sample width a b)) =
      PaperAffineHash.mean cost := rfl

private theorem graphSize_agrees (E : Nat → Nat → Bool) (V : List Nat) :
    graphSize E V = PaperTimeClausesModel.graphSize E V := rfl

private theorem idle_agrees (ins old : Bool) (pos : Nat → Option Nat) (x y : Nat) :
    (PaperFrontend.probe ins old pos x y).idle = idleArc ins old pos x y := by
  by_cases he : old = ins
  · simp [PaperFrontend.probe,idleArc,he]
  · cases hx : pos x <;> cases hy : pos y <;> simp [PaperFrontend.probe,idleArc,he,hx,hy]

private theorem row_degree (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (model : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (unique : V.Nodup) :
    ∀ v, (PaperFirstHitPass.neighbors graph.outgoing v).length = degree E V v := by
  intro v
  have rows := PaperGraphRead.row_inputs graph E model
  change (PaperGraphRead.row graph.outgoing v).value.length = (V.filter (E v)).length
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (rows.2.1 v) (unique.filter (E v))).mpr
  intro w
  constructor
  · intro member
    have arc := (rows.1 v w).mp member
    exact List.mem_filter.mpr ⟨(support v w arc).2,arc⟩
  · intro member
    exact (rows.1 v w).mpr (List.mem_filter.mp member).2

private theorem volume_agrees (E : Nat → Nat → Bool) (V U : List Nat)
    (graph : PaperGraphIndex.State Nat) (model : PaperGraphIndex.Model E graph)
    (support : PaperGraphSupport.Support E V) (unique : V.Nodup) :
    PaperTimeClausesModel.volume graph U =
      U.length + (U.map (degree E V)).sum + (U.map (degree (fun v u => E u v) V)).sum := by
  have reversed : PaperGraphIndex.Model (fun v u => E u v) ⟨graph.incoming,graph.outgoing⟩ :=
    ⟨model.2,model.1⟩
  have out := row_degree E V graph model support unique
  have inc := row_degree (fun v u => E u v) V ⟨graph.incoming,graph.outgoing⟩ reversed
    (fun u v arc => ⟨(support v u arc).2,(support v u arc).1⟩) unique
  have outSum : IndexedCost.mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) U =
      (U.map (degree E V)).sum := by
    rw [← PaperTimeClausesDegrees.weight_mass]
    exact congrArg (fun f => (U.map f).sum) (funext out)
  have inSum : IndexedCost.mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) U =
      (U.map (degree (fun v u => E u v) V)).sum := by
    rw [← PaperTimeClausesDegrees.weight_mass]
    exact congrArg (fun f => (U.map f).sum) (funext inc)
  simp only [PaperTimeClausesModel.volume,outSum,inSum]

private theorem callWork_agrees (e : Edit) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (source : PaperGrowingStored.State Nat)
    (model : PaperGrowingStored.Model E r V order source)
    (root : r ∈ V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V) :
    PaperTimeClausesModel.measure (internalEdit e) E V order source = callWork e E V order := by
  cases e with
  | register v => rfl
  | arc insert x y =>
    have prep := PaperEndpointRegistration.prepare_correct insert E r x y V order source.bfs model.2 root unique support
    have edited := (PaperGraphIndex.edit_correct_bound insert source.graph E x y model.1).1
    have next := PaperGraphSupport.support_after insert E x y _ _ prep.2.2.2.1 (fun _ h => h) prep.2.2.2.2.1
    let pos := source.bfs.base.base.base.core.globalOrder.position
    have position : pos = selectedPosition order := funext model.2.1.core.core.core.core.globalOrder.2.1
    simp only [internalEdit,PaperTimeClausesModel.measure,PaperTimeClausesModel.idle,idle_agrees,callWork]
    change (if idleArc insert (E x y) pos x y then 1 else _) = _
    rw [position]
    split
    · rfl
    · rw [volume_agrees _ _ _ _ edited next prep.2.2.1]
      have touches : PaperTimeClausesModel.touched insert x y V order source =
          affected (.arc insert x y) V order ((selectedPosition order x).getD 0) := by
        unfold PaperTimeClausesModel.touched
        change Completion.remaining _ (order.take ((pos x).getD 0)) = _
        rw [position] <;> rfl
      rw [touches] <;> rfl

/-! The public per-call charges are indexed by the same retained seed.
The graph and universe advance by exactly the reported edit. -/
structure CallObservation where
  edit : Edit
  orderBefore : List Nat
  units : Nat → Nat → Nat

def totalWork : (Nat → Nat → Bool) → List Nat → List CallObservation → Nat
  | _, _, [] => 0
  | E,V,c::tail => callWork c.edit E V c.orderBefore +
      totalWork (nextGraph E c.edit) (nextUniverse V c.edit) tail

def ExpectedCalls (width : Nat) : (Nat → Nat → Bool) → List Nat → List CallObservation → Prop
  | _, _, [] => True
  | E,V,c::tail =>
    let nextE := nextGraph E c.edit
    let nextV := nextUniverse V c.edit
    uniformNumerator width c.units ≤ 6917529027641081856*callWork c.edit E V c.orderBefore*seedCount width ∧
      uniformNumerator width c.units ≤ 13835058055282163712*graphSize nextE nextV*seedCount width ∧
      ExpectedCalls width nextE nextV tail

open PaperGrowingStored (Action State)
open PaperRawHistoryModel (Schedule)

def publicEdit : Action Nat → Edit
  | .register v => .register v
  | .arc add x y => .arc add x y

private theorem restoreEdit (action : Action Nat) : internalEdit (publicEdit action) = action := by
  cases action <;> rfl

inductive ActualCalls {width : Nat} (bits r : Nat) :
    (PaperAffineHash.Seed width → PaperRawEntryProgram.State) →
      List (Action Nat) → List CallObservation → Prop where
  | nil (stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State) : ActualCalls bits r stores [] []
  | cons {stores action rest order reports}
      (tail : ActualCalls bits r
        (fun seed => (PaperWholeSpaceDispatch.step bits r action seed (stores seed)).value) rest reports) :
      ActualCalls bits r stores (action::rest) (⟨publicEdit action,order,fun a b =>
        let seed := PaperAffineHash.sample width a b
        PaperVerifierMeter.units (PaperWholeSpaceDispatch.step bits r action seed (stores seed))⟩ :: reports)

private theorem observeActualCalls {width bits r : Nat} {bounds : Nat → Option Nat}
    {E : Nat → Nat → Bool} {V order : List Nat} {state : State Nat}
    {data : PaperRawHistoryModel.Witness}
    {stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State}
    {actions : List (Action Nat)} {work : Nat}
    (trace : PaperWholeSpaceHistoryCalls.Trace bits r bounds E V order state data stores actions work) :
    ∃ reports, ActualCalls bits r stores actions reports ∧
      reports.map CallObservation.edit = actions.map publicEdit ∧
      work ≤ 3*totalWork E V reports ∧ ExpectedCalls width E V reports := by
  induction trace with
  | nil current => exact ⟨[],.nil _,rfl,Nat.le_refl _,True.intro⟩
  | @cons E V order state data stores action rest work selected next returned current register mean later ih =>
    let run := fun seed => PaperWholeSpaceDispatch.step bits r action seed (stores seed)
    let head : CallObservation := ⟨publicEdit action,order,
      fun a b => PaperVerifierMeter.units (run (PaperAffineHash.sample width a b))⟩
    obtain ⟨tail,observed,actionsMatch,spaceWork,expected⟩ := ih
    have graphStep : nextGraph E head.edit = PaperGrowingStored.nextGraph E action := by
      change nextGraph E (publicEdit action) = _
      rw [nextGraph_eq,restoreEdit]
    have universeStep : nextUniverse V head.edit = PaperGrowingStored.nextUniverse V action := by
      change nextUniverse V (publicEdit action) = _
      rw [nextUniverse_eq,restoreEdit]
    have measured : callWork head.edit E V head.orderBefore = PaperTimeClausesModel.measure action E V order state := by
      have h := callWork_agrees (publicEdit action) E r V order state current.invariant.logical
        current.root current.nodup current.support
      rw [restoreEdit] at h
      exact h.symm
    have sum : uniformNumerator width head.units =
        PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed)) :=
      numerator_is_seed_mean width (fun seed => PaperVerifierMeter.units (run seed))
    have scalar := PaperTimeClausesBounds.scalar_bounds action E r V order state current.invariant.logical
      current.root current.nodup current.support
    have units := PaperTimeClausesBounds.step_bound action E r V order state current.invariant.logical
      current.root current.nodup current.support
    refine ⟨head::tail,.cons observed,by simp only [List.map_cons,actionsMatch,head],?_,?_⟩
    · simp only [totalWork,graphStep,universeStep,measured]
      omega
    · simp only [ExpectedCalls,graphStep,universeStep,measured,sum,graphSize_agrees]
      exact ⟨Nat.le_trans mean (Nat.mul_le_mul_right _ scalar.1),
        Nat.le_trans mean (Nat.mul_le_mul_right _ scalar.2),expected⟩

/-! Each observation reports dictionary words, heap nodes and scratch
words while those resources are live. Taking the product of the three
observation sets gives a conservative simultaneous bound. -/
structure MemoryFrame where
  bankWords : Nat → Nat → List Nat
  heapNodes : List Nat
  scratchWords : List Nat

def MemoryFrame.fits (p : MemoryFrame) (verticesArcs : Nat) : Prop :=
  ∀ a b used, used ∈ p.bankWords a b →
  ∀ nodes, nodes ∈ p.heapNodes →
  ∀ temp, temp ∈ p.scratchWords →
    used + 8*nodes + temp + 16 ≤ 1048576*(verticesArcs+1)

structure EditMemory where
  edit : Edit
  memory : MemoryFrame

def SimultaneousSpace : (Nat → Nat → Bool) → List Nat → List EditMemory → Prop
  | _, _, [] => True
  | E,V,c::tail =>
    let G := nextGraph E c.edit
    let W := nextUniverse V c.edit
    c.memory.fits (graphSize G W) ∧ SimultaneousSpace G W tail

open PaperBankProgram (Stores)

def initialFrame {width : Nat} (bits r : Nat) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (fresh : PaperHashChain.Table)
    (stores : PaperAffineHash.Seed width → Stores) : MemoryFrame :=
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  ⟨fun a b =>
    let seed := PaperAffineHash.sample width a b
    PaperWholeSpaceInitialSearch.initializerBankPoints bits r V
      (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming) fresh seed (stores seed),
    (PaperWholeSpaceInitialNative.heapPoints succ pred r V).map PaperCertificatePeakProgram.nodes,
    [PaperWholeSpaceInitialNative.scratchWords succ pred r V]⟩

private theorem initialFrame_fits {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (fresh : PaperHashChain.Table)
    (stores : PaperAffineHash.Seed width → Stores)
    (fits : PaperWholeSpaceHistory.InitializeSpace bits r E V graph fresh stores) :
    (initialFrame bits r V graph fresh stores).fits (graphSize E V) := by
  intro a b used live nodes seen temp scratch
  change nodes ∈ (PaperWholeSpaceInitialNative.heapPoints (PaperFirstHitPass.neighbors graph.outgoing)
    (PaperFirstHitPass.neighbors graph.incoming) r V).map PaperCertificatePeakProgram.nodes at seen
  obtain ⟨h,present,rfl⟩ := List.mem_map.mp seen
  have same := List.mem_singleton.mp scratch
  subst temp
  exact (fits (PaperAffineHash.sample width a b) used live h present).2

def editFrame {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V order : List Nat)
    (source : State Nat) (action : Action Nat) (model : PaperGrowingStored.Model E r V order source)
    (root : r ∈ V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V)
    (stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State) : EditMemory :=
  ⟨publicEdit action,⟨fun a b =>
      let seed := PaperAffineHash.sample width a b
      PaperWholeSpaceDispatch.stepBankPoints bits r action seed (stores seed),
    (PaperWholeSpaceEntryHeap.points action E r V order source model root unique support).map
      PaperCertificatePeakProgram.nodes,
    PaperWholeSpaceEntryScratch.points action E r V order source model root unique support⟩⟩

def memoryCalls {width : Nat} (bits r : Nat)
    (stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State) :
    {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → List EditMemory
  | _,_,_,_,_,_,_,.nil _ => []
  | _,_,_,_,_,_,_,@Schedule.cons _ E V order source action _ _ _ _ _ model root unique support _ tail =>
    editFrame bits r E V order source action model root unique support stores ::
      memoryCalls bits r (fun seed => (PaperWholeSpaceDispatch.step bits r action seed (stores seed)).value) tail

private theorem memoryCalls_fits {width : Nat} (bits r : Nat)
    {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat} {actions : List (Action Nat)}
    {final : State Nat} {cost work : Nat}
    (schedule : Schedule r E V source actions final cost work)
    (stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (fits : PaperWholeSpaceHistory.UpdateSpaceTree (bits:=bits) stores schedule) :
    let frames := memoryCalls bits r stores schedule
    frames.map EditMemory.edit = actions.map publicEdit ∧ SimultaneousSpace E V frames := by
  induction schedule generalizing stores with
  | nil model => exact ⟨rfl,True.intro⟩
  | @cons E V order source action rest final cost work nextOrder model root unique support nextModel tail ih =>
    let head := editFrame bits r E V order source action model root unique support stores
    let later := fun seed => (PaperWholeSpaceDispatch.step bits r action seed (stores seed)).value
    obtain ⟨same,safe⟩ := ih later fits.2
    let frames := memoryCalls bits r later tail
    have graphStep : nextGraph E head.edit = PaperGrowingStored.nextGraph E action := by
      change nextGraph E (publicEdit action) = _
      rw [nextGraph_eq,restoreEdit]
    have universeStep : nextUniverse V head.edit = PaperGrowingStored.nextUniverse V action := by
      change nextUniverse V (publicEdit action) = _
      rw [nextUniverse_eq,restoreEdit]
    change (head::frames).map EditMemory.edit = _ ∧ SimultaneousSpace E V (head::frames)
    refine ⟨?_,?_⟩
    · simp only [List.map_cons,head,editFrame]
      exact congrArg (List.cons (publicEdit action)) same
    rw [SimultaneousSpace,graphStep,universeStep]
    refine ⟨?_,safe⟩
    intro a b used live nodes seen temp scratch
    change nodes ∈ (PaperWholeSpaceEntryHeap.points action E r V order source model root unique support).map
      PaperCertificatePeakProgram.nodes at seen
    obtain ⟨h,present,rfl⟩ := List.mem_map.mp seen
    exact (fits.1 (PaperAffineHash.sample width a b) used live h present temp scratch).2

def finalGraph (E : Nat → Nat → Bool) : List Edit → Nat → Nat → Bool
  | [] => E
  | e::tail => finalGraph (nextGraph E e) tail

def finalUniverse (V : List Nat) : List Edit → List Nat
  | [] => V
  | e::tail => finalUniverse (nextUniverse V e) tail

def editVertices : Edit → List Nat
  | .register v => [v]
  | .arc _ x y => [x,y]

def labelsFit (bits : Nat) (v : Nat) : Prop := 2*v+1 < 2^bits

/-! The prepared rows and the table entries are part of the input
representation. A word-domain test places arithmetic, record keys and
counters within the chosen machine word. -/
structure WordRows (width : Nat) where
  graph : PaperGraphIndex.State Nat
  records : PaperBankProgram.Records
  cursors : PaperBankProgram.Cursors
  fresh : PaperHashChain.Table
  old : PaperAffineHash.Seed width → Stores

def PreparedInput (_width : Nat) : Type := WordRows _width

def admittedRows (_width _bits : Nat) (_E : Nat → Nat → Bool) (_V : List Nat)
    (_edits : List Edit) (_rows : PreparedInput _width) : Prop := by
  let data := _rows
  exact PaperGraphIndex.Model _E data.graph ∧
      (∀ seed bank, bank = .outgoing ∨ bank = .incoming →
        PaperLinearDictionary.Model seed (data.old seed bank) (data.records bank) ∧
        (data.old seed bank).cursor = data.cursors bank) ∧
      PaperRowWordModel.Rep _bits (data.records .outgoing) data.graph.outgoing ∧
      PaperRowWordModel.Closed _bits data.graph.outgoing ∧
      PaperRowWordModel.Rep _bits (data.records .incoming) data.graph.incoming ∧
      PaperRowWordModel.Closed _bits data.graph.incoming ∧
      PaperGlobalDomainModel.need (PaperInitializedDomainModel.envelope data.graph _V data.records)
        _V.length _edits.length < 2^_bits

structure InitializedRun where
  order : List Nat
  calls : List CallObservation
  initMemory : MemoryFrame
  updateMemory : List EditMemory
  elapsed : Nat → Nat → Nat

def executes (_width _bits : Nat) (_E : Nat → Nat → Bool) (_r : Nat)
    (_V : List Nat) (_edits : List Edit) (_input : PreparedInput _width)
    (_out : InitializedRun) : Prop := by
  let data := _input
  let actions := _edits.map internalEdit
  let reference := PaperCachedInitialize.create (PaperFirstHitPass.neighbors data.graph.outgoing)
    (PaperFirstHitPass.neighbors data.graph.incoming) _r _V
  let tables := fun seed : PaperAffineHash.Seed _width => fun bank =>
    PaperWholeSpaceGraphInventory.bucketsFor seed
      (PaperWholeSpaceGraphInventory.ownedRecords _bits _V data.records bank)
  let initial := fun seed => PaperWholeSpaceInitialSearch.initialize_all _bits _r _V
    (PaperRowWordModel.native data.graph.outgoing) (PaperRowWordModel.native data.graph.incoming)
    data.fresh seed (tables seed)
  let stores := fun seed => PaperRawEntryProgram.fromInitializer (initial seed).value
  exact ∃ final cost work,
    ∃ schedule : Schedule _r _E _V ⟨data.graph,reference.state⟩ actions final cost work,
    ∃ published proofData,
      PaperWholeSpaceHistoryCalls.Entry _bits (PaperStoredHistory.finalGraph _E actions) _r
        (PaperStoredHistory.finalUniverse _V actions) _out.order published proofData (fun _ => none)
        (fun seed => (PaperWholeSpaceHistoryCalls.run _bits _r seed actions (stores seed)).value) ∧
      PaperWholeSpaceHistory.AlignedTree (bits:=_bits) stores schedule ∧
      ActualCalls _bits _r stores actions _out.calls ∧
      _out.initMemory = initialFrame _bits _r _V data.graph data.fresh tables ∧
      _out.updateMemory = memoryCalls _bits _r stores schedule ∧
      _out.elapsed = (fun a b => PaperVerifierMeter.units
        (PaperWholeSpaceHistoryCalls.initialized _bits _r _V data.graph data.records data.fresh
          (PaperAffineHash.sample _width a b) actions))

private theorem graph_sequence_eq (E : Nat → Nat → Bool) (actions : List Edit) :
    finalGraph E actions = PaperStoredHistory.finalGraph E (actions.map internalEdit) := by
  induction actions generalizing E with
  | nil => rfl
  | cons action tail ih =>
    simp only [finalGraph,List.map_cons,PaperStoredHistory.finalGraph,nextGraph_eq]
    exact ih _

private theorem universe_sequence_eq (V : List Nat) (actions : List Edit) :
    finalUniverse V actions = PaperStoredHistory.finalUniverse V (actions.map internalEdit) := by
  induction actions generalizing V with
  | nil => rfl
  | cons action tail ih =>
    simp only [finalUniverse,List.map_cons,PaperStoredHistory.finalUniverse,nextUniverse_eq]
    exact ih _

private theorem releaseEdit (action : Edit) : publicEdit (internalEdit action) = action := by
  cases action <;> rfl

theorem initialized_updates (width bits : Nat) (E : Nat → Nat → Bool) (r : Nat)
    (V : List Nat) (edits : List Edit) (input : PreparedInput width)
    (root : r ∈ V) (unique : V.Nodup)
    (supported : ∀ u v, E u v = true → u ∈ V ∧ v ∈ V)
    (wordWidth : 2*bits+4 ≤ width) (minBits : 3 ≤ bits)
    (labels : ∀ v ∈ V, labelsFit bits v)
    (newLabels : ∀ e ∈ edits, ∀ v ∈ editVertices e, labelsFit bits v)
    (encoded : admittedRows width bits E V edits input) :
    ∃ out,
      executes width bits E r V edits input out ∧
      RootedOrder (finalGraph E edits) r (finalUniverse V edits) out.order ∧
      out.calls.map CallObservation.edit = edits ∧
      ExpectedCalls width E V out.calls ∧
      uniformNumerator width out.elapsed ≤
        13835058055282163712*(graphSize E V+totalWork E V out.calls+1)*seedCount width ∧
      out.initMemory.fits (graphSize E V) ∧
      out.updateMemory.map EditMemory.edit = edits ∧
      SimultaneousSpace E V out.updateMemory := by
  let actions := edits.map internalEdit
  obtain ⟨hg,rowModels,out,outClosed,inc,inClosed,room⟩ := encoded
  have labelOK : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v := labels
  have editsOK : ∀ act ∈ actions, ∀ v ∈ PaperRawEntryModel.vertices act,
      PaperMemberWordModel.Vertex bits v := by
    intro act included v member
    obtain ⟨ed,valid,rfl⟩ := List.mem_map.mp included
    have hit : v ∈ editVertices ed := by cases ed <;> exact member
    exact newLabels ed valid v hit
  have roomOK : PaperGlobalDomainModel.need
      (PaperInitializedDomainModel.envelope input.graph V input.records) V.length actions.length < 2^bits := by
    simpa only [actions,List.length_map] using room
  have initialized := PaperWholeSpaceMean.initialized_correct_mean (width:=width) bits E r V input.graph actions
    hg supported root unique input.records input.cursors input.fresh input.old rowModels out outClosed inc inClosed
    wordWidth minBits labelOK editsOK roomOK
  obtain ⟨_,final,cost,work,_,_,_,_,_,_,_,schedule,_,_,_,_,_,_,_⟩ := initialized
  have ownedInput := fun seed bank h => (rowModels seed bank h).1
  obtain ⟨started,aligned,spaces⟩ := PaperWholeSpaceHistoryCalls.initialize_space_for_input
    bits r E V input.graph input.records input.fresh hg supported root unique input.old ownedInput
    out inc outClosed inClosed wordWidth minBits labelOK actions editsOK roomOK final cost work schedule
  obtain ⟨⟨_,_,_,rawTrace⟩,time⟩ := PaperWholeSpaceHistoryCalls.initialize_trace
    bits r E V input.graph input.records input.fresh hg supported root unique input.old ownedInput
    out inc outClosed inClosed wordWidth minBits labelOK actions editsOK roomOK final cost work schedule
  obtain ⟨⟨selected,published,data,returns⟩,_⟩ := PaperWholeSpaceHistoryCalls.run_correct_mean rawTrace
  obtain ⟨calls,genuine,recorded,workBound,expected⟩ := observeActualCalls rawTrace
  let tables := fun seed : PaperAffineHash.Seed width => fun bank =>
    PaperWholeSpaceGraphInventory.bucketsFor seed (PaperWholeSpaceGraphInventory.ownedRecords bits V input.records bank)
  let rawInitial := fun seed => PaperWholeSpaceInitialSearch.initialize_all bits r V
    (PaperRowWordModel.native input.graph.outgoing) (PaperRowWordModel.native input.graph.incoming)
    input.fresh seed (tables seed)
  let stores := fun seed => PaperRawEntryProgram.fromInitializer (rawInitial seed).value
  let mem := memoryCalls bits r stores schedule
  let init := initialFrame bits r V input.graph input.fresh tables
  let runtime := fun a b => PaperVerifierMeter.units
    (PaperWholeSpaceHistoryCalls.initialized bits r V input.graph input.records input.fresh
       (PaperAffineHash.sample width a b) actions)
  let answer : InitializedRun := ⟨selected,calls,init,mem,runtime⟩
  obtain ⟨sameEdits,memory⟩ := memoryCalls_fits bits r schedule stores spaces
  refine ⟨answer,⟨final,cost,work,schedule,published,data,returns,aligned,genuine,rfl,rfl,rfl⟩,
    ?_,?_,expected,?_,initialFrame_fits _ _ _ _ _ _ _ started,?_,memory⟩
  · rw [graph_sequence_eq,universe_sequence_eq]
    exact (rooted_iff returns.root returns.nodup).mpr returns.invariant.logical.2.1.core.core.core.core.rooted
  · simpa only [answer,actions,List.map_map,Function.comp_def,releaseEdit,List.map_id_fun',id_eq] using recorded
  · change PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
      (PaperWholeSpaceHistoryCalls.initialized bits r V input.graph input.records input.fresh seed actions)) ≤ _
    apply Nat.le_trans time
    apply Nat.mul_le_mul_right
    have startWork := PaperTimeClausesDegrees.initial_volume E V input.graph r hg supported unique root
    rw [← graphSize_agrees] at startWork
    change 4611686018427387904*(PaperInitialSearchFacts.volume input.graph V+work+1) ≤
      13835058055282163712*(graphSize E V+totalWork E V calls+1)
    omega
  · simpa only [answer,actions,List.map_map,Function.comp_def,releaseEdit,List.map_id_fun',id_eq] using sameEdits

end DynamicLexSearch
