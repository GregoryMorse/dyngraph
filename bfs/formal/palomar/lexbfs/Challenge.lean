module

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

theorem replay_iff_four_point [DecidableEq α] (E : α → α → Bool) (r : α) (V order : List α)
    (root : r ∈ V) (vertices : V.Nodup) (closed : Closed E V)
    (head : order.head? = some r) (unique : order.Nodup)
    (coverage : ∀ v, Reachable E r v ↔ v ∈ order) :
    RootedOrder E r V order ↔ FourPoint (atPosition E r order) order.length := by sorry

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
      n-3 ≤ hamming old new ∧ n-3 ≤ hamming new old := by sorry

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
    n-3 ≤ forward.length ∧ n-3 ≤ reverse.length := by sorry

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
def PreparedInput (_width : Nat) : Type := by sorry

def admittedRows (_width _bits : Nat) (_E : Nat → Nat → Bool) (_V : List Nat)
    (_edits : List Edit) (_rows : PreparedInput _width) : Prop := by sorry

structure InitializedRun where
  order : List Nat
  calls : List CallObservation
  initMemory : MemoryFrame
  updateMemory : List EditMemory
  elapsed : Nat → Nat → Nat

def executes (_width _bits : Nat) (_E : Nat → Nat → Bool) (_r : Nat)
    (_V : List Nat) (_edits : List Edit) (_input : PreparedInput _width)
    (_out : InitializedRun) : Prop := by sorry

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
      SimultaneousSpace E V out.updateMemory := by sorry

end DynamicLexSearch
