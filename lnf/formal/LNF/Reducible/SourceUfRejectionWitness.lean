module

import Std

@[expose] public section

/-! Finite value semantics of the frozen UF caller's tree/fallback and plain
forward/cross paths. Dictionary writes retain insertion order. Lists chosen
for native set enumeration are ascending, one permitted finite source order.
None from a fuelled loop means no normal run, never acceptance or rejection.
This computes the constructor, registrations and all six accepted operations;
no old/after DFS certificate or recorded rejection result is an input.
Physical heap/alias refinement and unrestricted caller totality are separate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
namespace LNF.Reducible.UfRejection

abbrev Dict (α : Type) := List (Nat × α)

def get {α : Type} (fallback : α) (key : Nat) : Dict α → α
  | [] => fallback
  | (k,v)::xs => if k == key then v else get fallback key xs

def put {α : Type} (key : Nat) (value : α) : Dict α → Dict α
  | [] => [(key,value)]
  | (k,v)::xs => if k == key then (k,value)::xs else (k,v)::put key value xs

def orderedInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x == y then y::ys else if x < y then x::y::ys else y::orderedInsert x ys

def nativeSet : List Nat → List Nat
  | [] => []
  | x::xs => orderedInsert x (nativeSet xs)

structure Dfs where
  children : Dict (List Nat) := [(0,[])]
  parents : Dict (Option Nat) := [(0,none)]
  roots : List Nat := []
  intervals : Dict (Nat × Nat) := []
  reverse : Dict Nat := []
  deriving DecidableEq, Repr

def interval (d : Dfs) (x : Nat) : Nat × Nat := get (0,0) x d.intervals
def parent (d : Dfs) (x : Nat) : Option Nat := get none x d.parents

def treeNode (d : Dfs) (n : Nat) : Dfs :=
  let c := put n [] d.children
  { d with children := put 0 (get [] 0 c ++ [n]) c,
           parents := put n (some 0) d.parents }

def treeAdd (d : Dfs) (x y : Nat) : Option Dfs :=
  if parent d y != some 0 then none
  else if x == 0 then some {d with roots := d.roots ++ [y]}
  else some {d with
    children := put x (get [] x d.children ++ [y]) (put 0 ((get [] 0 d.children).erase y) d.children)
    parents := put y (some x) d.parents}

def treeRemove (d : Dfs) (x y : Nat) : Option Dfs :=
  if !(get [] x d.children).contains y then none
  else if x == 0 then some {d with roots := d.roots.erase y}
  else some {d with
    children := put x ((get [] x d.children).erase y) (put 0 (get [] 0 d.children ++ [y]) d.children)
    parents := put y (some 0) d.parents}

def enter (d : Dfs) (x t : Nat) : Dfs :=
  {d with intervals := put x (t,(interval d x).2) d.intervals,
          reverse := put t x d.reverse}

def exit (d : Dfs) (x t : Nat) : Dfs :=
  {d with intervals := put x ((interval d x).1,t) d.intervals,
          reverse := put t x d.reverse}

structure RebuildState where
  d : Dfs := {}
  stack : List (Nat × Option (List Nat)) := [(0,none)]
  visited : List Nat := []
  time : Nat := 1
  deriving DecidableEq

def rebuildLoop : Nat → Dict (List Nat) → List Nat → RebuildState → Option Dfs
  | 0, _, _, _ => none
  | fuel+1, graph, allsources, s => match s.stack with
    | [] => some s.d
    | (x,pre)::rest =>
      let (d,time,visited,children) := match pre with
        | none => (enter s.d x s.time, s.time+1, x::s.visited,
            if x == 0 then allsources else get [] x graph)
        | some children => (s.d,s.time,s.visited,children)
      let remaining := children.dropWhile (fun y => visited.contains y)
      match remaining with
      | [] => rebuildLoop fuel graph allsources
          ⟨exit d x time,rest,visited,time+1⟩
      | y::ys => do
        let d ← treeAdd (treeNode d y) x y
        rebuildLoop fuel graph allsources ⟨d,(y,none)::(x,some ys)::rest,visited,time⟩

def rebuild (graph : Dict (List Nat)) : Option Dfs :=
  rebuildLoop 80 graph (1 :: (graph.map Prod.fst).filter (· != 1)) {}

-- Tree.isAncestor walks FROM its first argument, unlike do_isAncestor.
def treeAncestors : Nat → Dfs → Option Nat → Option (List Nat)
  | 0, _, _ => none
  | _+1, _, none => some []
  | fuel+1, d, some x => do
    let xs ← treeAncestors fuel d (parent d x)
    pure (x::xs)

def lca (d : Dfs) (x y : Nat) : Option Nat := do
  let ys ← treeAncestors 16 d (some y)
  let xs ← treeAncestors 16 d (some x)
  xs.find? (fun z => ys.contains z || z == 0)

structure InsFrame where
  node : Nat
  children : Option (List Nat) := none
  graphSearch : Bool := false
  deriving DecidableEq

structure InsState where
  d : Dfs
  stack : List InsFrame
  visited : List Nat := []
  time : Nat
  upper : Nat
  deriving DecidableEq

def overlap (a b : Nat × Nat) : Bool := a.1 ≤ b.2 && b.1 ≤ a.2
def subset (a b : Nat × Nat) : Bool := b.1 ≤ a.1 && a.2 ≤ b.2

def insLoop : Nat → Dict (List Nat) → Nat → Nat → InsState → Option Dfs
  | 0, _, _, _, _ => none
  | fuel+1, graph, target, lower, s => match s.stack with
    | [] => some s.d
    | f::rest => do
      let (d,time,visited,children,inGraph) ← match f.children with
        | some cs => pure (s.d,s.time,s.visited,cs,f.graphSearch)
        | none => do
          let d := if (interval s.d f.node).1 ≥ (interval s.d target).1
            then enter s.d f.node s.time else s.d
          let time := if (interval s.d f.node).1 ≥ (interval s.d target).1
            then s.time+1 else s.time
          let path ← treeAncestors 16 d (some f.node)
          let inGraph := path.contains target
          -- Every graph-search clear in this witness has an empty row.
          -- Nonempty mutable-list iteration needs its own source semantics.
          let d ← if inGraph && get [] f.node d.children != [] then none else some d
          let cs := if inGraph then
            if f.node != 0 then get [] f.node graph else
              (d.reverse.filter (fun kv => kv.1 == (interval d kv.2).1)).map Prod.snd
            else get [] f.node d.children
          pure (d,time,f.node::s.visited,cs,inGraph)
      match children with
      | [] =>
        let write := (interval d f.node).2 ≤ s.upper
        insLoop fuel graph target lower
          ⟨if write then exit d f.node time else d,rest,visited,
           if write then time+1 else time,s.upper⟩
      | v::vs =>
        let frame : InsFrame := ⟨f.node,some vs,inGraph⟩
        let select := overlap (interval d v) (lower,s.upper) &&
          (!inGraph || !subset (lower,s.upper) (interval d v)) && !visited.contains v
        if select then
          let d ← if inGraph then do
            let p ← parent d v
            let d ← treeRemove d p v
            treeAdd d f.node v
            else pure d
          let upper := if inGraph then max s.upper (interval d v).2 else s.upper
          insLoop fuel graph target lower ⟨d,⟨v,none,false⟩::frame::rest,visited,time,upper⟩
        else insLoop fuel graph target lower ⟨d,frame::rest,visited,time,s.upper⟩

def incremental (graph : Dict (List Nat)) (d : Dfs) (x y : Nat) : Option Dfs :=
  if (interval d x).2 > (interval d y).1 then some d
  else do
    let r ← lca d x y
    let lower := (interval d x).2
    let upper := (interval d y).2
    let p ← parent d y
    let d ← treeRemove d p y
    let d ← treeAdd d x y
    insLoop 80 graph y lower ⟨d,[⟨r,none,false⟩],[],lower,upper⟩

structure Uf where
  links : Dict Nat
  ranks : Dict Nat
  loopParents : Dict Nat
  types : Dict Nat
  deriving DecidableEq

-- Exact find on the singleton-root domain used by this witness: BOTH native
-- compression loops skip. Nonroot find needs further source transitions.
def find (u : Uf) (x : Nat) : Option Nat :=
  if (u.links.map Prod.fst).contains x && get x x u.links == x then some x else none

def unite (u : Uf) (x y : Nat) : Option Uf := do
  let a ← find u x
  let b ← find u y
  if a == b then pure u
  else pure {u with
    links := put b a u.links
    ranks := if get 0 a u.ranks == get 0 b u.ranks then put a (get 0 a u.ranks+1) u.ranks else u.ranks}

def ancestor (d : Dfs) (x y : Nat) : Bool := subset (interval d y) (interval d x)
def back (d : Dfs) (x y : Nat) : Bool := parent d y != some x && ancestor d y x

def predecessors (graph : Dict (List Nat)) (x : Nat) : List Nat :=
  nativeSet ((graph.filter (fun kv => kv.2.contains x)).map Prod.fst)

inductive SweepResult where
  | accepted (u : Uf)
  | irreducible
  deriving DecidableEq

def reachUnder : Nat → Dict (List Nat) → Dfs → Uf → Nat → List Nat → List Nat →
    Option (Except Unit (List Nat))
  | 0, _, _, _, _, _, _ => none
  | _+1, _, _, _, _, [], body => some (.ok body)
  | fuel+1, graph, d, u, head, x::work, body => do
    let body := x::body
    let next ← (predecessors graph x).foldlM (fun acc z => do
      match acc with
      | .error e => pure (.error e)
      | .ok work =>
        if z == x || back d z x then pure (Except.ok work)
        else do
          let zp ← find u z
          if !ancestor d head zp then pure (Except.error ())
          else pure (Except.ok (if body.contains zp || zp == head || work.contains zp
            then work else nativeSet (zp::work)))) (Except.ok work : Except Unit (List Nat))
    match next with
    | .error e => pure (.error e)
    | .ok work => reachUnder fuel graph d u head work body

def sweepHeaders : Nat → Dict (List Nat) → Dfs → Uf → List (Nat × Nat) → Option SweepResult
  | 0, _, _, _, _ => none
  | _+1, _, _, u, [] => some (.accepted u)
  | fuel+1, graph, d, u, (idx,w)::rest => do
    if w == 0 || (interval d w).2 == idx then sweepHeaders fuel graph d u rest
    else
      let work ← ((predecessors graph w).filter (fun y => back d y w)).mapM (find u)
      let work := nativeSet work
      let u := if work.contains w then {u with types := put w 1 u.types} else u
      let work := work.erase w
      let u := if work != [] then {u with types := put w 2 u.types} else u
      let body ← reachUnder 32 graph d u w work []
      match body with
      | .error _ => pure .irreducible
      | .ok body =>
        let u ← body.foldlM (fun u z => do
          let u ← unite u w z
          pure {u with loopParents := put z w u.loopParents}) u
        sweepHeaders fuel graph d u rest

def sweep (graph : Dict (List Nat)) (d : Dfs) : Option SweepResult :=
  let keys := graph.map Prod.fst
  let u : Uf := ⟨keys.map (fun x => (x,x)),keys.map (fun x => (x,0)),
    put 0 0 (keys.map (fun x => (x,0))),put 0 0 (keys.map (fun x => (x,0)))⟩
  sweepHeaders 32 graph d u d.reverse.reverse

structure State where
  graph : Dict (List Nat)
  d : Dfs
  u : Uf
  work : Nat
  lastSize : Nat
  deriving DecidableEq

def graphSize (g : Dict (List Nat)) : Nat := max 1 (g.length + (g.map (fun kv => kv.2.length)).foldl (· + ·) 0)

-- Value suffix for actual fallback(): compute candidate rebuild/sweep, then
-- withdraw and rebuild/sweep on ValueError. No supplied after-state or oracle.
def fallback (old : State) (candidate : Dict (List Nat)) : Option (Bool × State) := do
  let d ← rebuild candidate
  match ← sweep candidate d with
  | .accepted u =>
    let size := graphSize candidate
    if old.lastSize > 1000000 * size then none
    else pure (true,⟨candidate,d,u,old.lastSize,size⟩)
  | .irreducible =>
    let d ← rebuild old.graph
    match ← sweep old.graph d with
    | .irreducible => none -- second rebuild raises; no False return
    | .accepted u => pure (false,⟨old.graph,d,u,0,graphSize old.graph⟩)

def insert (old : State) (x y : Nat) : Option (Bool × State) := do
  let g := put x (nativeSet (y::get [] x old.graph)) old.graph
  let d ← incremental g old.d x y
  if parent d y == some x then fallback old g
  else if !back d x y && get 0 y old.u.loopParents == 0 then
    if old.work+1 > 1000000 * old.lastSize then none
    else pure (true,{old with graph := g,d := d,work := old.work+1})
  else none -- remaining UF dispatch branches intentionally outside this finite model

def initial : Option State := do
  let graph := [(1,[])]
  let d ← rebuild graph
  match ← sweep graph d with
  | .irreducible => none
  | .accepted u => pure ⟨graph,d,u,0,graphSize graph⟩

def register (s : State) (n : Nat) : Option State := do
  let d ← treeAdd (treeNode s.d n) 0 n
  let t := (interval d 0).2
  let d := exit (exit (enter d n t) n (t+1)) 0 (t+2)
  let u := {s.u with links := put n n s.u.links, ranks := put n 0 s.u.ranks,
                       loopParents := put n 0 s.u.loopParents, types := put n 0 s.u.types}
  pure {s with graph := put n [] s.graph,d := d,u := u,work := s.work+1}

def registered : Option State := do
  let s ← initial
  [4,2,3,5].foldlM register s

def acceptedPrefix : Option State := do
  let s ← registered
  [(1,4),(4,2),(2,3),(1,5),(5,2),(1,2)].foldlM (fun s e => do
    let (accepted,s) ← insert s e.1 e.2
    if accepted then pure s else none) s

def replay : Option (Bool × State) := do
  let s ← acceptedPrefix
  insert s 3 5

def prefixParent2 : Option (Option Nat) := (acceptedPrefix.map (fun s => parent s.d 2))
def resultParent2 : Option (Option Nat) := replay.map (fun r => parent r.2.d 2)


theorem prefix_parent_two : prefixParent2 = some (some 4) := by decide +kernel
theorem rejected_parent_two : resultParent2 = some (some 1) := by decide +kernel
theorem actual_false_return : replay.map Prod.fst = some false := by decide +kernel
theorem restored_graph_values : replay.map (fun r => r.2.graph) = acceptedPrefix.map State.graph := by decide +kernel
theorem changed_intervals : replay.map (fun r => r.2.d.intervals) ≠ acceptedPrefix.map (fun s => s.d.intervals) := by decide +kernel
theorem changed_reverse : replay.map (fun r => r.2.d.reverse) ≠ acceptedPrefix.map (fun s => s.d.reverse) := by decide +kernel

theorem changed_children : replay.map (fun r => r.2.d.children) ≠ acceptedPrefix.map (fun s => s.d.children) := by decide +kernel

theorem root_list_preserved : replay.map (fun r => r.2.d.roots) = acceptedPrefix.map (fun s => s.d.roots) := by decide +kernel

theorem prefix_graph : acceptedPrefix.map State.graph =
    some [(1,[2,4,5]),(4,[2]),(2,[3]),(3,[]),(5,[2])] := by decide +kernel

theorem candidate_sweep_rejects : (do
    let s ← acceptedPrefix
    let g := put 3 [5] s.graph
    let d ← rebuild g
    sweep g d) = some SweepResult.irreducible := by decide +kernel

theorem prefix_budget_below_threshold : acceptedPrefix.map (fun s => decide (s.work ≤ 1000000 * s.lastSize)) = some true := by decide +kernel

-- Universal rejection rollback is false in these literal source value paths,
-- including a constructed reachable acceptedPrefix. This is a counterexample theorem,
-- not a proof of the corrected caller or a physical interpreter refinement.
def RollbackClaim : Prop := ∀ s x y after,
  insert s x y = some (false,after) → after.d = s.d

def beforeWitness : State := acceptedPrefix.getD ⟨[],{},⟨[],[],[],[]⟩,0,1⟩
def afterWitness : State := (replay.map Prod.snd).getD ⟨[],{},⟨[],[],[],[]⟩,0,1⟩

theorem rejection_rollback_claim_false : ¬ RollbackClaim := by
  intro h
  have constructed : ∃ s after, acceptedPrefix = some s ∧ replay = some (false,after) ∧
      insert s 3 5 = some (false,after) ∧ parent s.d 2 = some 4 ∧ parent after.d 2 = some 1 := by
    refine ⟨beforeWitness, afterWitness, ?_⟩
    decide +kernel
  obtain ⟨s,after,_,_,run,old,new⟩ := constructed
  have eq := congrArg (fun d => parent d 2) (h s 3 5 after run)
  rw [old,new] at eq
  cases eq

end LNF.Reducible.UfRejection
