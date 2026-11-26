module
public import IndexedReach
public import HistoryLinear

@[expose] public section


/-! The indexed continuation state has no history tree, ghost cell list
or retained-prefix list as executable fields. Model relates its stores to
those specifications. Seeding and an advancing pivot establish/preserve
that relation by their computed operations. -/
namespace DynamicLexBFS.IndexedMachine
open History IndexedRefinement
variable {α : Type} [DecidableEq α]

structure Machine (α : Type) where
  partition : IndexedRefinement.State α
  visited : α → Bool
  next : Nat

def Model (machine : Machine α) (seen : List α) (h : Tree α) : Prop :=
  ∃ cells order, Valid machine.partition cells order ∧
    IndexedSplit.Cellwise (order.map cells) (fringe h) ∧
    IndexedReach.Seen machine.visited seen ∧ 0 < machine.next ∧
    ∀ c ∈ order, c < machine.next

def start (Q : List (List α)) (visited : α → Bool) : Machine α × Nat :=
  let seeded := IndexedSeed.seed Q
  (⟨seeded.1,visited,seeded.2.1⟩,seeded.2.2)

theorem start_correct_cost (Q : List (List α)) (visited : α → Bool) (seen : List α) (h : Tree α)
    (hQ : Q = fringe h) (hn : (vertices h).Nodup) (hs : IndexedReach.Seen visited seen) :
    Model (start Q visited).1 seen h ∧ (start Q visited).2 ≤ 15 * Q.flatten.length := by
  have hqn : Q.flatten.Nodup := by
    rw [hQ]
    exact (HistoryLinear.fringe_sublist h).nodup hn
  have hne : ∀ C ∈ Q, C ≠ [] := by
    rw [hQ]
    exact Completion.fringe_cells_nonempty h
  have hp := IndexedSeed.seed_correct_cost Q hqn hne
  obtain ⟨order,hvalid,himage,hbound⟩ := hp.1
  refine ⟨⟨IndexedSeed.seedCells Q 1 (fun _ => []),order,hvalid,?_,hs,hp.2.1,hbound⟩,hp.2.2⟩
  rw [himage,hQ]
  exact cellwise_refl _

def advance (succ : α → List α) (machine : Machine α) (v : α) : Machine α × Nat :=
  let popped := IndexedFront.pop machine.partition
  let refined := NeighborSweep.refine popped.2.1 (succ v) machine.next
  (⟨refined.1,IndexedReach.mark machine.visited v,refined.2.1⟩,
    popped.2.2 + refined.2.2 + 2)

theorem advance_correct_cost (E : α → α → Bool) (succ : α → List α)
    (machine : Machine α) (seen : List α) (h : Tree α) (c : Nat) (v : α) (t : Nat)
    (hm : Model machine seen h) (hn : (vertices h).Nodup)
    (hp : (IndexedFront.peek machine.partition).1 = some (c,v))
    (he : ∀ w, w ∈ succ v ↔ E v w = true) (hs : (succ v).Nodup) :
    Model (advance succ machine v).1 (seen ++ [v]) (History.step E v t h) ∧
      Partition.Front v (fringe h) ∧ (advance succ machine v).2 ≤ 40 * (succ v).length + 19 := by
  obtain ⟨cells,order,hvalid,hcells,hseen,hpositive,hbound⟩ := hm
  obtain ⟨cs,vs,horder,hcell⟩ := IndexedFront.peek_some machine.partition cells order c v hvalid hp
  have hfront : Partition.Front v (order.map cells) := by
    rw [horder]
    exact ⟨cells c,cs.map cells,rfl,by simp [hcell]⟩
  have hfront' := (IndexedSplit.cellwise_front _ _ v hcells).mp hfront
  have hpop := IndexedFront.pop_front_correct_cost machine.partition cells c cs v vs
    (horder ▸ hvalid) hcell
  let removed := IndexedOwners.eraseMembers cells c v
  let restOrder := IndexedFront.afterOrder c cs vs
  let gone := (IndexedFront.pop machine.partition).2.1
  have hgone : Valid gone removed restOrder := hpop.2.1
  have hrest : ∀ d ∈ restOrder, d < machine.next := by
    intro d hd
    apply hbound
    rw [horder]
    exact IndexedFront.after_order_subset c cs vs d hd
  let groups := NeighborGroups.groups gone.members.owner (succ v)
  let resultCells := NeighborSweep.loopCells groups machine.next removed
  obtain ⟨out,hout,himage,houtbound⟩ := NeighborOrder.loop_order_correct gone removed restOrder groups
    machine.next hgone
    (NeighborSweep.computed_contract gone removed restOrder (succ v) (E v) hgone he hs)
    (NeighborGroups.touched_keys_unique gone.members.owner (succ v)) hpositive hrest
  have href : IndexedSplit.Cellwise (out.map resultCells)
      (Partition.refine (E v) (restOrder.map removed)) := by
    rw [himage]
    apply NeighborOrder.expanded_cellwise
    intro d hd
    exact NeighborOrder.computed_cell_image gone.members.owner removed (succ v) (E v) d
      hgone.members.1 he hs (IndexedCells.cells_nodup gone.members removed hgone.members d)
      ((hgone.live d).mpr hd)
  have htrim : restOrder.map removed = Partition.trim (fun w => w != v) (order.map cells) := by
    rw [horder]
    exact IndexedFront.pop_partition machine.partition cells c cs v vs (horder ▸ hvalid) hcell
  rw [htrim] at href
  have hnextfringe := CellwiseReplay.trans href (CellwiseReplay.step E v t (order.map cells) h hcells hn)
  have hnew : Valid (advance succ machine v).1.partition resultCells out := by
    simpa only [advance,NeighborSweep.refine,NeighborGroups.groups,NeighborGroups.labels,
      groups,resultCells,gone,removed,restOrder] using hout
  have hnewbound : ∀ d ∈ out, d < (advance succ machine v).1.next := by
    simpa only [advance,NeighborSweep.refine,NeighborGroups.groups,NeighborGroups.labels,
      groups,gone] using houtbound
  have hpos : 0 < (advance succ machine v).1.next := by
    change 0 < (NeighborSweep.loop groups machine.next gone).2.1
    rw [NeighborSweep.loop_next]
    omega
  have hcost := (NeighborSweep.refine_preserves_cost gone removed restOrder (succ v) (E v)
    machine.next hgone he hs hpositive hrest).2
  refine ⟨⟨resultCells,out,hnew,hnextfringe,
    IndexedReach.mark_seen machine.visited seen v hseen,hpos,hnewbound⟩,hfront',?_⟩
  change (IndexedFront.pop machine.partition).2.2 +
    (NeighborSweep.refine gone (succ v) machine.next).2.2 + 2 ≤ _
  have hpcost := hpop.2.2
  omega

end DynamicLexBFS.IndexedMachine
