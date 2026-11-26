module
public import CertificateLeafMap

@[expose] public section


/-! Preserve completed-vertex leaf handles through the actual grouped
recording pass, and compute their update at a pop. Store uniqueness joins
these invariants to the existing correctness witnesses. -/
namespace DynamicLexBFS.LeafMaintenance
open CertificateHeap CertificateContext CertificateMachine
variable {α : Type} [DecidableEq α]

theorem loop_preserves (state : State α) (cells : Nat → List α) (order : List Nat)
    (shape : Shape α) (done : CertificateLeafMap.Map α)
    (groups : List (Nat × List α)) (pivot : α) (time : Nat) (A : α → Bool)
    (hm : Model state cells order shape) (hd : CertificateLeafMap.Rep done shape)
    (hg : CertificateSweep.Matches cells groups A) (hk : (groups.map Prod.fst).Nodup)
    (newOrder : List Nat) (newShape : Shape α)
    (hout : Model (CertificateSweep.loop groups pivot time state).1
      (NeighborSweep.loopCells groups state.nextSlot cells) newOrder newShape) :
    CertificateLeafMap.Rep done newShape := by
  induction groups generalizing state cells order shape with
  | nil =>
    have he := CertificateIdentity.model_shape_unique state cells cells order newOrder shape newShape hm hout
    exact he ▸ hd
  | cons g groups ih =>
    rcases g with ⟨source,hits⟩
    have hh := hg (source,hits) (by simp)
    have hlive := NeighborSweep.contract_head_live state.partition cells order ((source,hits)::groups)
      (source,hits) hm.partition (CertificateSweep.as_contract cells _ A hg) (by simp)
    obtain ⟨pre,post,horder⟩ := IndexedSplit.member_split source order hlive
    obtain ⟨target,ctx,_,hshape,hmodel,_,_⟩ :=
      CertificateMachine.split_correct_cost state cells pre post source shape hits pivot time A
        (horder ▸ hm) hh.1 hh.2.1 hh.2.2
    have hdone := CertificateLeafMap.hit_rep done ctx target source state.nextSlot state.certificate.next
      pivot time (hshape ▸ hd)
    exact ih (CertificateMachine.split state source hits pivot time).1
      (IndexedCells.batchMembers cells source state.nextSlot hits)
      (IndexedRefinement.orderSpec pre post source state.nextSlot (IndexedSplit.removeHits (cells source) hits))
      _ hmodel hdone (CertificateSweep.tail_matches state cells order shape source hits groups A hm hg hk)
      (List.nodup_cons.mp hk).2 hout

theorem refine_preserves (state : State α) (cells : Nat → List α) (order : List Nat)
    (shape : Shape α) (done : CertificateLeafMap.Map α) (neighbors : List α) (pivot : α)
    (time : Nat) (A : α → Bool) (hm : Model state cells order shape)
    (hd : CertificateLeafMap.Rep done shape) (ha : ∀ v, v ∈ neighbors ↔ A v = true)
    (hn : neighbors.Nodup) (newCells : Nat → List α) (newOrder : List Nat) (newShape : Shape α)
    (hout : Model (CertificateSweep.refine state neighbors pivot time).1 newCells newOrder newShape) :
    CertificateLeafMap.Rep done newShape := by
  obtain ⟨canonicalOrder,canonicalShape,hcanonical,_,_⟩ := CertificateSweep.refine_correct_cost
    state cells order shape neighbors pivot time A hm ha hn
  have hdone := loop_preserves state cells order shape done
    (NeighborGroups.groups state.partition.members.owner neighbors) pivot time A hm hd
    (CertificateSweep.computed_matches state cells order shape neighbors A hm ha hn)
    (NeighborGroups.touched_keys_unique state.partition.members.owner neighbors)
    canonicalOrder canonicalShape hcanonical
  have he := CertificateIdentity.model_shape_unique (CertificateSweep.refine state neighbors pivot time).1
    _ newCells canonicalOrder newOrder canonicalShape newShape hcanonical hout
  exact he ▸ hdone

/-- The pop has already run. Only two indexed reads, the empty test,
handle choice and one map write are performed here. -/
def recordDone (old popped : State α) (done : CertificateLeafMap.Map α) (source : Nat) (v : α) :
    CertificateLeafMap.Map α × Nat :=
  let empty := IndexedCells.emptyCell popped.partition.members source
  let target := (old.cellNode source).getD 0
  (CertificateLeafMap.put done v (CertificateLeafMap.poppedHandle target old.certificate.next empty),5)

theorem record_done_correct_cost (state : State α) (cells : Nat → List α) (source : Nat)
    (cs : List Nat) (shape : Shape α) (done : CertificateLeafMap.Map α) (v : α) (vs : List α)
    (time : Nat) (hm : Model state cells (source :: cs) shape)
    (hd : CertificateLeafMap.Rep done shape) (hc : cells source = v :: vs)
    (newCells : Nat → List α) (newOrder : List Nat) (newShape : Shape α)
    (hout : Model (CertificateMachinePop.pop state source v time).1 newCells newOrder newShape) :
    CertificateLeafMap.Rep (recordDone state (CertificateMachinePop.pop state source v time).1 done source v).1
      newShape ∧ (recordDone state (CertificateMachinePop.pop state source v time).1 done source v).2 = 5 := by
  obtain ⟨target,ctx,hlookup,hshape,hcanonical,_,_⟩ :=
    CertificateMachinePop.pop_correct_cost state cells source cs shape v vs time hm hc
  have hflag := CertificateMachinePop.pop_flag state.partition cells source cs v vs hm.partition hc
  have hdone := CertificateLeafMap.pop_rep done cells ctx target source state.certificate.next v time vs.isEmpty
    (hshape ▸ hd) (hshape ▸ hm.verticesUnique) (by simp [hc])
  have he := CertificateIdentity.model_shape_unique (CertificateMachinePop.pop state source v time).1
    _ newCells _ newOrder _ newShape hcanonical hout
  refine ⟨?_,rfl⟩
  rw [← he]
  simpa only [recordDone,(CertificateMachinePop.pop_projection state source v time).1,
    hlookup,Option.getD_some,hflag] using hdone

end DynamicLexBFS.LeafMaintenance
