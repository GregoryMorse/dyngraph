import CircularRawUpdate
import Lean

/-! Test adapter: create all order/history stores by the proved initializer,
then execute the update with maintained positions and input enumeration.
Serialization and campaign selection remain outside the operation charge. -/
open Lean DynamicLexBFS

structure StoredRowOrder where
  x : Nat
  y : Nat
  succRow : List Nat
  predRow : List Nat
  deriving FromJson

structure StoredRequest where
  n : Nat
  arcs : List (Nat × Nat)
  succRows : List (List Nat)
  predRows : List (List Nat)
  changes : List StoredRowOrder
  deriving FromJson

def orderedVertices (row V : List Nat) : List Nat :=
  if (row ++ V).eraseDups.Nodup then (row ++ V).eraseDups else V

def readMembers (state : IndexedCells.State Nat) (slot : Nat) : Nat → IndexedCells.Address Nat → Except String (List Nat)
  | 0, _ => .error "member traversal exhausted its test bound"
  | fuel+1, address =>
    match address with
    | .inl c => if c = slot then .ok [] else .error "wrong member sentinel"
    | .inr v => do
      let tail ← readMembers state slot fuel (state.links.next address)
      return v :: tail

def readOuter (state : IndexedRefinement.State Nat) : Nat → Nat → Except String (List Nat)
  | 0, _ => .error "outer traversal exhausted its test bound"
  | fuel+1, c => if c = 0 then .ok [] else do
    let tail ← readOuter state fuel (state.outer.next c)
    return c :: tail

def nodeJson (node : CertificateHeap.Node Nat) : Json :=
  let payload := match node.data with
    | .cell c => toJson (#[toJson "cell",toJson c] : Array Json)
    | .done v t => toJson (#[toJson "done",toJson v,toJson t] : Array Json)
    | .branch k t l r =>
      let (kind,p) := match k with
        | .root => ("root",0)
        | .hit p => ("hit",p)
        | .pop p => ("pop",p)
      toJson (#[toJson kind,toJson p,toJson t,toJson l,toJson r] : Array Json)
  Json.mkObj [("parent",toJson node.parent),("born",toJson node.born),("data",payload)]

def stateJson (state : LeafMachine.State Nat) (n : Nat) : Except String Json := do
  let nodes := (List.range state.base.certificate.next).filterMap (fun i =>
    (state.base.certificate.heap i).map (fun node => toJson (#[toJson i,nodeJson node] : Array Json)))
  let slots ← (List.range' 1 (state.base.nextSlot-1)).mapM (fun c => do
    let members ← readMembers state.base.partition.members c (n+2)
      (state.base.partition.members.links.next (.inl c))
    return toJson (#[toJson c,toJson members,toJson (state.base.cellNode c)] : Array Json))
  let outer ← readOuter state.base.partition (n+2) (state.base.partition.outer.next 0)
  return Json.mkObj [("nodes",toJson nodes),("slots",toJson slots),("outer",toJson outer),
    ("nextNode",toJson state.base.certificate.next),("nextSlot",toJson state.base.nextSlot),
    ("vertices",toJson ((List.range' 1 n).map (fun v =>
      toJson (#[toJson v,toJson (state.base.partition.members.owner v),toJson (state.done v),
        toJson (state.visited v)] : Array Json))))]

def orderJson (state : GlobalOrder.State Nat) (rank : RankStore.Store Nat) (n : Nat) : Json :=
  Json.mkObj [("head",toJson (state.links.next none)),("last",toJson (state.links.prev none)),
    ("count",toJson state.count),("ranks",toJson ((List.range (n+3)).map rank)),("vertices",toJson ((List.range' 1 n).map (fun v =>
      toJson (#[toJson v,toJson (state.position v),toJson (state.links.next (some v)),
        toJson (state.links.prev (some v))] : Array Json))))]

def valuesJson (state : AuxFields.State Nat) (n : Nat) : Json :=
  toJson ((List.range (n+2)).map (fun v =>
    toJson (#[toJson v,toJson (state.parent v),toJson (state.level v)] : Array Json)))

def treeFamilySnapshot (state : CircularIndex.State Nat Nat) (limit : Nat) : Json :=
  Json.mkObj [
    ("heads",toJson ((List.range (limit+2)).map state.nodes.heads)),
    ("links",toJson ((List.range (state.nextId+2)).map fun h =>
      toJson (#[toJson (state.nodes.heap.next h),toJson (state.nodes.heap.prev h)] : Array Json))),
    ("payload",toJson ((List.range (state.nextId+2)).map state.payload)),
    ("index",toJson ((List.range (limit+2)).map fun p => (List.range (limit+2)).map (state.index p))),
    ("counts",toJson ((List.range (limit+2)).map state.counts)),
    ("nextId",toJson state.nextId)]

def treeJson (state : CircularTree.State Nat) (n : Nat) : Json :=
  Json.mkObj [("fields",toJson ((List.range (n+2)).map (fun v =>
      toJson (#[toJson v,toJson (state.parent v),toJson (state.level v),
        toJson (state.present v),toJson (CircularTree.rootEdge 1 state v)] : Array Json)))),
    ("children",treeFamilySnapshot state.children n),("roots",treeFamilySnapshot state.roots n)]

def boundsJson (state : BoundaryArray.State) (n : Nat) : Json :=
  Json.mkObj [("count",toJson state.count),("values",toJson ((List.range (n+2)).map state.values))]

def storedAnswer (q : StoredRequest) : Except String Json := do
  let V := List.range' 1 q.n
  if hr : 1 ∈ V then
    let E := fun u v => decide (u ∈ V) && decide (v ∈ V) && q.arcs.contains (u,v)
    let succ := fun v => (orderedVertices ((q.succRows[v-1]?).getD []) V).filter (E v)
    let pred := fun v => (orderedVertices ((q.predRows[v-1]?).getD []) V).filter (fun p => E p v)
    have hsucc : ∀ v w, w ∈ succ v ↔ E v w = true := by
      intro v w
      constructor
      · intro h
        exact (List.mem_filter.mp h).2
      · intro h
        have hw : w ∈ V := by
          have he := h
          simp only [E,Bool.and_eq_true,decide_eq_true_eq] at he
          exact he.1.2
        apply List.mem_filter.mpr
        refine ⟨?_,h⟩
        unfold orderedVertices
        split
        next =>
          simp only [List.mem_eraseDups,List.mem_append]
          exact Or.inr hw
        next => exact hw
    have hpred : ∀ v p, p ∈ pred v ↔ E p v = true := by
      intro v p
      constructor
      · intro h
        exact (List.mem_filter.mp h).2
      · intro h
        have hp : p ∈ V := by
          have he := h
          simp only [E,Bool.and_eq_true,decide_eq_true_eq] at he
          exact he.1.1
        apply List.mem_filter.mpr
        refine ⟨?_,h⟩
        unfold orderedVertices
        split
        next =>
          simp only [List.mem_eraseDups,List.mem_append]
          exact Or.inr hp
        next => exact hp
    have hn : V.Nodup := List.nodup_range' _
    have hsn : ∀ v, (succ v).Nodup := by
      intro v
      have hrow : (orderedVertices ((q.succRows[v-1]?).getD []) V).Nodup := by
        unfold orderedVertices
        split
        next h => exact h
        next => exact hn
      exact hrow.filter (E v)
    have hc : Completion.Closed E V := by
      intro u _ v he
      simp only [E,Bool.and_eq_true,decide_eq_true_eq] at he
      exact he.1.2
    let old := CircularLevelCore.create succ pred 1 V
    have hm : CircularLevelCore.Model E 1 V old.suffix old.state :=
      (CircularLevelCore.create_correct_cost E succ pred 1 V hsucc hsn hpred hc hr hn).1
    have hs : StoredExecutable.Supported old.state.base.base.core.machine.base := CircularCore.supported E 1 V old.suffix old.state.base hm.core
    let oldJson ← stateJson old.state.base.base.core.machine q.n
    let pairs := V.flatMap (fun x => V.filterMap (fun y => if x = y then none else some (x,y)))
    let changes ← pairs.filterMapM (fun (x,y) => do
      if !old.suffix.contains x then return none
      let T := (old.state.base.base.core.globalOrder.position x).getD 0
      if (old.suffix.take T).contains y then return none
      let ins := !(E x y)
      let Enew := Dynamic.update ins E x y
      let gathered := StoredEnumeration.build old.state.base.base.core.globalOrder old.state.base.base.core.machine x (old.state.base.base.core.registered+1)
      let rowOrder := (q.changes.find? (fun c => c.x == x && c.y == y)).getD
        {x := x, y := y, succRow := [], predRow := []}
      let succNew := fun v => (orderedVertices
        (if v = x then rowOrder.succRow else (q.succRows[v-1]?).getD []) V).filter (Enew v)
      let predNew := fun v => (orderedVertices
        (if v = y then rowOrder.predRow else (q.predRows[v-1]?).getD []) V).filter (fun p => Enew p v)
      let out := CircularRawUpdate.update old.state hs ins x y 1 succNew predNew
      let snapshot ← stateJson out.state.base.base.core.machine q.n
      return some (Json.mkObj [("x",toJson x),("y",toJson y),("insertion",toJson ins),
        ("cut",toJson T),("input",toJson gathered.input),("order",toJson (old.suffix.take T ++ out.suffix)),
        ("deleted",toJson out.deleted),("charge",toJson out.charge),("state",snapshot),("global",orderJson out.state.base.base.core.globalOrder out.state.base.base.rank q.n),
        ("succRows",toJson (V.map succNew)),("predRows",toJson (V.map predNew)),("registered",toJson out.state.base.base.core.registered),("values",valuesJson (CircularTree.fields 1 out.state.base.tree) q.n),("tree",treeJson out.state.base.tree q.n),("bounds",boundsJson out.state.bounds q.n)]))
    return Json.mkObj [("order",toJson old.suffix),("charge",toJson old.charge),
      ("succRows",toJson (V.map succ)),("predRows",toJson (V.map pred)),
      ("state",oldJson),("global",orderJson old.state.base.base.core.globalOrder old.state.base.base.rank q.n),
      ("registered",toJson old.state.base.base.core.registered),("values",valuesJson (CircularTree.fields 1 old.state.base.tree) q.n),("tree",treeJson old.state.base.tree q.n),("bounds",boundsJson old.state.bounds q.n),("changes",toJson changes)]
  else throw "the registered root is required"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parsed ← IO.ofExcept (Json.parse line)
    let request ← IO.ofExcept (fromJson? parsed : Except String StoredRequest)
    let result ← IO.ofExcept (storedAnswer request)
    output.putStrLn result.compress
    output.flush
