module
public import OrdinaryBFSPrescanEntrySpace

@[expose] public section

set_option autoImplicit false

/-! BFS:14. The metered deletion prescan has an arc-bounded candidate
table at every predecessor visit. The next-frontier builder counts the
row lists retained on the way down and the tagged pairs built on return. -/
namespace DynamicLexBFS.OrdinaryBFSPrescanPhaseSpace
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionLinkedScan
open OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionVisitOrder OrdinaryBFSDeletionScan
open OrdinaryBFSAdjacencyStorage OrdinaryBFSGraphEdit
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedPrescan OrdinaryBFSIndexedIncoming
open OrdinaryBFSMeteredPrescan OrdinaryBFSPrescanEntrySpace OrdinaryBFSListCharge
open OrdinaryBFSDeletionPrescan OrdinaryBFSOwnedLinkFrame OrdinaryBFSMixedStep
open OrdinaryBFSGraphStep OrdinaryBFSAdjacencyEdit
variable {α : Type} [DecidableEq α]

inductive FrontierLists (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) (n : Nat) :
    Nat → List (α × α) → Prop where
  | stop {saved} : saved ≤ n → FrontierLists r tree sizes n saved []
  | next {saved p rest row units tail}
      (read : OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r tree p.2) p.2 (sizes p.2)
        (OwnedChildLists.sentinel p.2) = some (row,units))
      (ran : nextMetered r tree sizes rest = some tail)
      (peak : saved+row.length+tail.pairs.length+row.length ≤ 2*n)
      (later : FrontierLists r tree sizes n (saved+row.length) rest) :
      FrontierLists r tree sizes n saved (p::rest)

theorem frontier_lists (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) (n saved : Nat)
    (layer : List (α × α)) (out : NextRows α) (ran : nextMetered r tree sizes layer = some out)
    (within : saved+out.pairs.length ≤ n) :
    FrontierLists r tree sizes n saved layer := by
  induction layer generalizing saved out with
  | nil =>
    cases ran
    exact .stop (by omega)
  | cons p rest ih =>
    cases retrieved : OrdinaryBFSIndexedCandidateRows.readLinks (childHeap r tree p.2) p.2 (sizes p.2)
        (OwnedChildLists.sentinel p.2) with
    | none => simp [nextMetered,retrieved] at ran
    | some entry =>
      obtain ⟨row,units⟩ := entry
      cases remaining : nextMetered r tree sizes rest with
      | none => simp [nextMetered,retrieved,remaining] at ran
      | some tail =>
        have result : ((row.map (fun v => (p.2,v))) ++ tail.pairs) = out.pairs := by
          have same : (⟨(row.map (fun v => (p.2,v))) ++ tail.pairs,
              tail.visits+1,8*(units+1)+(5*row.length+1)+tail.units+8⟩ : NextRows α) = out := by
            simpa [nextMetered,retrieved,remaining,mapped_onto] using ran
          exact congrArg NextRows.pairs same
        rw [←result,List.length_append,List.length_map] at within
        exact .next retrieved remaining (by omega) (ih (saved+row.length) tail remaining (by omega))

inductive PrescanPhases (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (top : α) (pred : α → List α) (n m : Nat) : Nat → Buffer α → List (α × α) → Prop where
  | stop {fuel seed} : TableFits seed.table n m → seed.reverseLog.length ≤ n →
      PrescanPhases old r tree sizes top pred n m fuel seed []
  | next {fuel seed p rest next}
      (entries : VisitFits old top pred n m seed (p::rest))
      (queued : nextMetered r tree sizes (p::rest) = some next)
      (buffers : FrontierLists r tree sizes n 0 (p::rest))
      (current : (p::rest).length ≤ n)
      (tail : PrescanPhases old r tree sizes top pred n m fuel
        (runIndexed old old.order.length top pred seed (p::rest)).1 next.pairs) :
      PrescanPhases old r tree sizes top pred n m (fuel+1) seed (p::rest)

theorem prescan_phases (E G : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (sized : ∀ p, sizes p = (old.children p).length)
    (top : α) (pred : α → List α) (edges : ∀ q p, p ∈ pred q → G p q = true) (nodup : ∀ q, (pred q).Nodup)
    (succ : α → List α) (exactRows : ∀ p v, v ∈ succ p ↔ G p v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup)
    (fuel : Nat) (seed : Buffer α) (rows : α → List α) (supported : CandidateState G seed rows)
    (layer visited : List (α × α)) (unique : (layer.map Prod.snd).Nodup)
    (walked : walk old.children fuel layer = some visited)
    (budget : seed.reverseLog.length+visited.length ≤ vertices.length) :
    PrescanPhases old r tree sizes top pred vertices.length (outgoing vertices succ).length fuel seed layer := by
  induction fuel generalizing seed rows layer visited with
  | zero =>
    cases layer with
    | nil => exact .stop (candidate_fits G seed rows supported succ exactRows vertices allVertices distinct) (by omega)
    | cons p rest => simp [walk] at walked
  | succ fuel ih =>
    cases layer with
    | nil => exact .stop (candidate_fits G seed rows supported succ exactRows vertices allVertices distinct) (by omega)
    | cons p rest =>
      let layer := p::rest
      let first := (runIndexed old old.order.length top pred seed layer).1
      obtain ⟨next,ran,values,_,_⟩ := next_metered r old tree linked sizes sized layer
      have nextUnique : (next.pairs.map Prod.snd).Nodup := by
        rw [values]
        exact next_unique E r old valid layer unique
      have nextCount := nextUnique.length_le_of_subset (fun v _ => allVertices v)
      simp only [List.length_map] at nextCount
      change (walk old.children fuel (OrdinaryBFSDeletionTraversal.next old.children layer)).map
        (layer ++ ·) = some visited at walked
      rw [←values] at walked
      cases deeper : walk old.children fuel next.pairs with
      | none => simp [deeper] at walked
      | some later =>
        have walkedAll : layer ++ later = visited := by simpa only [deeper,Option.map_some,Option.some.injEq] using walked
        rw [←walkedAll,List.length_append] at budget
        obtain ⟨entries,nextTable,log⟩ := visits_fit old top G seed pred edges nodup layer rows supported
          succ exactRows vertices allVertices distinct (by omega)
        have logBound : first.reverseLog.length ≤ seed.reverseLog.length+layer.length := log
        have current : (p::rest).length ≤ vertices.length := by
          change layer.length ≤ vertices.length
          omega
        exact .next entries ran (frontier_lists r tree sizes vertices.length 0 layer next ran (by omega)) current
          (ih first _ nextTable next.pairs later nextUnique deeper (by omega))

theorem graph_prescan_phases (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (cut : c.view.parent y = some x)
    (graph : GraphIndex α) (succ pred : α → List α) (stored : Stores graph E succ pred)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let edited := (edit false graph x y).1
    let S := rowsOf edited.successor
    let P := rowsOf edited.predecessor
    ∃ seed : Buffer α,
      seed = ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩ ∧
      PrescanPhases c.view r c.tree c.sizes y P vertices.length (outgoing vertices S).length
        c.view.order.length seed [(x,y)] := by
  let G := Dynamic.update false E x y
  let edited := (edit false graph x y).1
  let S := rowsOf edited.successor
  let P := rowsOf edited.predecessor
  let seed : Buffer α := ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩
  have revised := (edit_correct false E graph succ pred stored x y).1
  have current : Stores edited G S P := by
    obtain ⟨forward,reverse⟩ := rows_exact G edited _ _ revised
    change Stores edited G (rowsOf edited.successor) (rowsOf edited.predecessor)
    rw [forward,reverse]
    exact revised
  obtain ⟨pairs,_,_,walked,_⟩ := tree_prescan_touches E r x y c.view valid.view c.tree valid.linked c.sizes
    valid.cached cut P
  have walk := (linked_walk_eq r c.view c.tree valid.linked c.sizes valid.cached x y c.view.order.length).symm.trans walked
  have nodup := linked_visits_unique E r c.view valid.view c.tree valid.linked c.sizes valid.cached x y pairs walked
  have room := nodup.length_le_of_subset (fun v _ => allVertices v)
  have blank : CandidateState G seed (fun _ => []) :=
    ⟨OrdinaryBFSIndexedCandidateRows.empty_represents,empty_support,by simp⟩
  refine ⟨seed,rfl,prescan_phases E G r c.view valid.view c.tree valid.linked c.sizes valid.cached y P
    (fun q p mem => (current.predecessor p q).mp mem) (OwnedChildMove.row_nodup _ P current.reverse.rows_linked)
    S current.successor vertices allVertices distinct c.view.order.length seed (fun _ => []) blank
    [(x,y)] pairs (by simp) walk (by simpa [seed] using room)⟩

end DynamicLexBFS.OrdinaryBFSPrescanPhaseSpace
