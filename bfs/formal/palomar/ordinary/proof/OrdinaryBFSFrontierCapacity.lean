module
public import OrdinaryBFSPrescanStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Follow every frontier transition of
the metered deletion prescan. Count the current and newly materialized
frontiers while they are both live in the same iteration. -/
namespace DynamicLexBFS.OrdinaryBFSFrontierCapacity
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionVisitOrder
open OrdinaryBFSMeteredPrescan OrdinaryBFSIndexedPrescan OrdinaryBFSIndexedIncoming
variable {α : Type} [DecidableEq α]

inductive BoundedFrontiers (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) (n : Nat) :
    Nat → List (α × α) → Prop
  | empty (fuel : Nat) : BoundedFrontiers r tree sizes n fuel []
  | step {fuel : Nat} {p : α × α} {rest : List (α × α)} {next : NextRows α}
      (executed : nextMetered r tree sizes (p::rest) = some next)
      (capacity : (p::rest).length+next.pairs.length ≤ 2*n)
      (tail : BoundedFrontiers r tree sizes n fuel next.pairs) :
      BoundedFrontiers r tree sizes n (fuel+1) (p::rest)

theorem prescan_frontiers (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (top : α) (pred : α → List α) (fuel : Nat) (seed : Buffer α) (layer : List (α × α))
    (unique : (layer.map Prod.snd).Nodup) (out : MeteredScan α)
    (executed : scanMetered old r tree sizes old.order.length top pred fuel seed layer = some out) :
    BoundedFrontiers r tree sizes vertices.length fuel layer := by
  induction fuel generalizing seed layer out with
  | zero =>
    cases layer with
    | nil => exact .empty _
    | cons p rest => simp [scanMetered] at executed
  | succ fuel ih =>
    cases layer with
    | nil => exact .empty _
    | cons p rest =>
      let here := p::rest
      let first := runIndexed old old.order.length top pred seed here
      obtain ⟨next,ran,values,_,_⟩ := next_metered r old tree linked sizes counts here
      have nextUnique : (next.pairs.map Prod.snd).Nodup := by
        rw [values]
        exact next_unique E r old valid here unique
      have currentCount := unique.length_le_of_subset (fun v _ => allVertices v)
      have nextCount := nextUnique.length_le_of_subset (fun v _ => allVertices v)
      simp only [List.length_map] at currentCount nextCount
      cases recurred : scanMetered old r tree sizes old.order.length top pred fuel first.1 next.pairs with
      | none =>
        have impossible : scanMetered old r tree sizes old.order.length top pred fuel first.1 next.pairs = none :=
          recurred
        simp [scanMetered,←show here = p::rest from rfl,ran,
          ←show first = runIndexed old old.order.length top pred seed here from rfl,impossible] at executed
      | some tail =>
        exact .step ran (by omega) (ih first.1 next.pairs nextUnique tail recurred)

theorem deletion_frontier_capacity (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (pred : α → List α) (out : MeteredScan α)
    (executed : linkedMetered old r tree sizes old.order.length x y pred = some out) :
    BoundedFrontiers r tree sizes vertices.length old.order.length [(x,y)] :=
  prescan_frontiers E r old valid tree linked sizes counts vertices allVertices y pred old.order.length
    ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩ [(x,y)] (by simp) out executed

end DynamicLexBFS.OrdinaryBFSFrontierCapacity
