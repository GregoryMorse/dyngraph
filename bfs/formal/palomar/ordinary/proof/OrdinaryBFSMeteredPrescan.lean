module
public import OrdinaryBFSIndexedPrescan
public import OrdinaryBFSIndexedDispatch
public import OrdinaryBFSListCharge

@[expose] public section

set_option autoImplicit false

/-! BFS:27 and BFS:revised:accounting. The prescan builds each next
layer by following the linked rows. Every generated pair is a visit
of the next recursive call. The proof charges these reads and copies
with multiplicity in the successful execution. -/
namespace DynamicLexBFS.OrdinaryBFSMeteredPrescan
open OrdinaryBFSState OrdinaryBFSFirstLayerTree
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionTraversal
open OrdinaryBFSIndexedPrescan OrdinaryBFSIndexedIncoming OrdinaryBFSIndexedDispatch
open OrdinaryBFSListCharge
variable {α : Type} [DecidableEq α]

structure NextRows (α : Type) where
  pairs : List (α × α)
  visits : Nat
  units : Nat

def nextMetered (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) :
    List (α × α) → Option (NextRows α)
  | [] => some ⟨[],0,1⟩
  | p::tail => do
    let row ← OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r tree p.2) p.2 (sizes p.2)
      (OwnedChildLists.sentinel p.2)
    let rest ← nextMetered r tree sizes tail
    let tagged := mapOnto (fun child => (p.2,child)) row.1 rest.pairs
    return ⟨tagged.1,rest.visits+1,8*(row.2+1)+tagged.2+rest.units+8⟩

theorem next_metered (r : α) (old : State α) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (sized : ∀ p, sizes p = (old.children p).length) (layer : List (α × α)) :
    ∃ out, nextMetered r tree sizes layer = some out ∧ out.pairs = next old.children layer ∧
      out.visits = layer.length ∧ out.units = 1+25*layer.length+13*out.pairs.length := by
  induction layer with
  | nil => exact ⟨⟨[],0,1⟩,rfl,rfl,rfl,rfl⟩
  | cons p tail ih =>
    obtain ⟨rest,ran,values,number,cost⟩ := ih
    let row := old.children p.2
    have read := read_row r tree p.2 sizes row (linked.rows p.2) (sized p.2)
    have exactReads := read_links_refines (childHeap r tree p.2) p.2 (sizes p.2) (OwnedChildLists.sentinel p.2)
    change _ = (readRow r tree sizes p.2).map _ at exactReads
    rw [read,Option.map_some] at exactReads
    have retrieved : OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r tree p.2) p.2 (sizes p.2)
        (OwnedChildLists.sentinel p.2) = some (row,row.length+1) :=
      exactReads.trans (congrArg (fun n => some (row,n+1)) (sized p.2))
    let items := (row.map (fun child => (p.2,child))) ++ rest.pairs
    let out : NextRows α := ⟨items,rest.visits+1,8*((row.length+1)+1)+(5*row.length+1)+rest.units+8⟩
    refine ⟨out,?_,?_,?_,?_⟩
    · simp [nextMetered,retrieved,ran,out,items,mapped_onto,row]
    · simp [out,items,next,List.flatMap_cons,values,row]
    · simp [out,number]
    · change 8*((row.length+1)+1)+(5*row.length+1)+rest.units+8 = 1+25*(tail.length+1)+13*items.length
      have itemLength : items.length = row.length+rest.pairs.length := by simp [items]
      omega

structure MeteredScan (α : Type) where
  data : Buffer α × Counts
  visits : Nat
  layers : Nat
  linksAndLayers : Nat

def scanMetered (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (bound : Nat) (top : α) (pred : α → List α) : Nat → Buffer α → List (α × α) → Option (MeteredScan α)
  | _, s, [] => some ⟨(s,⟨0,0,0⟩),0,0,1⟩
  | 0, _, _::_ => none
  | fuel+1, s, p::ps => do
    let first := runIndexed old bound top pred s (p::ps)
    let rows ← nextMetered r tree sizes (p::ps)
    let tail ← scanMetered old r tree sizes bound top pred fuel first.1 rows.pairs
    return ⟨(tail.data.1,plus first.2 tail.data.2),rows.visits+tail.visits,tail.layers+1,
      rows.units+tail.linksAndLayers+8⟩

theorem scan_from_walk (old : State α) (r : α) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (sized : ∀ p, sizes p = (old.children p).length)
    (bound : Nat) (top : α) (pred : α → List α) (fuel : Nat) (seed : Buffer α)
    (layer visited : List (α × α)) (ran : walk old.children fuel layer = some visited) :
    ∃ out, scanMetered old r tree sizes bound top pred fuel seed layer = some out ∧
      out.data = runIndexed old bound top pred seed visited ∧ out.visits = visited.length ∧
      out.linksAndLayers+13*layer.length = 1+38*visited.length+9*out.layers := by
  induction fuel generalizing seed layer visited with
  | zero =>
    cases layer with
    | nil =>
      have same : [] = visited := Option.some.inj ran
      subst visited
      exact ⟨_,rfl,rfl,rfl,rfl⟩
    | cons p ps => simp [walk] at ran
  | succ fuel ih =>
    cases layer with
    | nil =>
      have same : [] = visited := Option.some.inj ran
      subst visited
      exact ⟨_,rfl,rfl,rfl,rfl⟩
    | cons p ps =>
      let here := p::ps
      let first := runIndexed old bound top pred seed here
      obtain ⟨rows,readRows,values,number,cost⟩ := next_metered r old tree linked sizes sized here
      cases forward : walk old.children fuel rows.pairs with
      | none =>
        change (walk old.children fuel (next old.children here)).map (here ++ ·) = some visited at ran
        rw [←values,forward] at ran
        cases ran
      | some rest =>
        have same : here ++ rest = visited := by
          change (walk old.children fuel (next old.children here)).map (here ++ ·) = some visited at ran
          simpa [←values,forward] using ran
        obtain ⟨tail,tailRun,data,count,tailCost⟩ := ih first.1 rows.pairs rest forward
        let out : MeteredScan α := ⟨(tail.data.1,plus first.2 tail.data.2),rows.visits+tail.visits,tail.layers+1,
          rows.units+tail.linksAndLayers+8⟩
        refine ⟨out,?_,?_,?_,?_⟩
        · have swap : here = p::ps := rfl
          simp [scanMetered,←swap,readRows,←show first = runIndexed old bound top pred seed here from rfl,tailRun,out]
        · rw [←same,run_append]
          change (tail.data.1,plus first.2 tail.data.2) =
            ((runIndexed old bound top pred first.1 rest).1,plus first.2 (runIndexed old bound top pred first.1 rest).2)
          rw [←data]
        · simp [out,number,count,←same]
        · rw [←same,List.length_append]
          change rows.units+tail.linksAndLayers+8+13*here.length = 1+38*(here.length+rest.length)+9*(tail.layers+1)
          omega

def linkedMetered (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (bound : Nat) (x y : α) (pred : α → List α) : Option (MeteredScan α) :=
  let seed : Buffer α := ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩
  scanMetered old r tree sizes bound y pred bound seed [(x,y)]

theorem linked_meter_of_walk (old : State α) (r : α) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (sized : ∀ p, sizes p = (old.children p).length)
    (x y : α) (pred : α → List α) (visited : List (α × α))
    (ran : linkedWalk r tree sizes x y old.order.length = some visited) :
    ∃ out, linkedMetered old r tree sizes old.order.length x y pred = some out ∧
      linkedIndexed old r tree sizes old.order.length x y pred = some out.data ∧
      out.visits = visited.length ∧ out.linksAndLayers ≤ 1+38*out.visits+9*out.layers := by
  have walked := (linked_walk_eq r old tree linked sizes sized x y old.order.length).symm.trans ran
  let seed : Buffer α := ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩
  obtain ⟨out,metered,data,count,units⟩ :=
    scan_from_walk old r tree linked sizes sized old.order.length y pred old.order.length seed _ visited walked
  refine ⟨out,metered,?_,count,?_⟩
  · rw [linkedIndexed,run_layers_trace]
    change (linkedWalk r tree sizes x y old.order.length).map _ = _
    rw [ran]
    change some (runIndexed old old.order.length y pred seed visited) = some out.data
    rw [←data]
  · rw [count]
    omega

end DynamicLexBFS.OrdinaryBFSMeteredPrescan
