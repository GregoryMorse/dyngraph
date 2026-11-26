module
public import PaperWholeSpaceHistoryAlignment
public import PaperRegistrationBatchSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2500000

/-! LEX:extra:registration and LEX:thm:correct. The reference endpoint
registration and the release-aware history retain the same live partition,
certificate, cache tip and selected order after every registration. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryAlignment
open History CertificateHeap PaperGrowingStored PaperGraphSupport

private theorem common_of_partition (l r : LeafMachine.State Nat) (seen : List Nat) (history : Tree Nat)
    (lm : LeafMachine.Model l seen history) (rm : LeafMachine.Model r seen history)
    (fields : PaperWholeSpaceSweep.SameFields l.base r.base)
    (visited : l.visited = r.visited) (done : l.done = r.done)
    (cells : Nat → List Nat) (order : List Nat)
    (left : IndexedRefinement.Valid l.base.partition cells order)
    (right : IndexedRefinement.Valid r.base.partition cells order) : PaperWholeSpaceStoredFinish.Common l r := by
  obtain ⟨lc,lo,ls,lv,_,_⟩ := lm.2
  obtain ⟨rc,ro,rs,rv,_,_⟩ := rm.2
  obtain ⟨leftCells,leftOrder⟩ := PartitionIdentity.valid_unique l.base.partition lc cells lo order lv.partition left
  obtain ⟨rightCells,rightOrder⟩ := PartitionIdentity.valid_unique r.base.partition rc cells ro order rv.partition right
  have exactLeft : CertificateFootprint.Exact r.base.certificate ls := fields.certificate ▸ lv.footprint
  have validLeft : CertificateRecord.Valid r.base.certificate ls := fields.certificate ▸ lv.certificate
  have shape := CertificateIdentity.valid_exact_unique r.base.certificate ls rs validLeft rv.certificate exactLeft
  rw [leftCells,leftOrder,shape] at lv
  rw [rightCells,rightOrder] at rv
  exact ⟨fields,visited,done,⟨cells,order,rs,lv,rv⟩⟩

private theorem append_members (left right : IndexedRefinement.State Nat) (slot v : Nat)
    (same : left.members = right.members) :
    (PaperRegistrationPartition.append left slot v).1.members =
      (PaperRegistrationPartition.append right slot v).1.members := by
  simp only [PaperRegistrationPartition.append, same]
  split <;> rfl

theorem register_agrees (left right : LeafMachine.State Nat) (tip v : Nat) (seen : List Nat) (h : Tree Nat)
    (same : PaperWholeSpaceStoredFinish.Common left right)
    (lm : LeafMachine.Model left seen h) (rm : LeafMachine.Model right seen h)
    (lc : PaperStoredRegistration.Cache left tip) (rc : PaperStoredRegistration.Cache right tip)
    (fresh : v ∉ vertices h) :
    let l := PaperStoredRegistration.register left tip v
    let r := PaperStoredRegistration.register right tip v
    l.tip = r.tip ∧ PaperWholeSpaceStoredFinish.Common l.state r.state := by
  let l := PaperStoredRegistration.register left tip v
  let r := PaperStoredRegistration.register right tip v
  have leftModel := (PaperStoredRegistration.register_correct left seen h tip v lm lc fresh).1
  have rightModel := (PaperStoredRegistration.register_correct right seen h tip v rm rc fresh).1
  obtain ⟨cells,order,shape,oldLeft,oldRight⟩ := same.cells
  obtain ⟨cached,known,allocated,atTip⟩ := lc
  rw [CertificateIdentity.valid_exact_unique left.base.certificate cached shape known oldLeft.certificate allocated] at atTip
  have ownersLeft := PaperStoredRegistration.owner_absent left seen h v lm fresh
  have ownersRight := PaperStoredRegistration.owner_absent right seen h v rm fresh
  have partition (slot : Nat) (positive : 0 < slot) :
      let nc := IndexedOwners.appendMembers cells slot v
      let no := PaperRegistrationPartition.orderAfter order slot (cells slot)
      IndexedRefinement.Valid (PaperRegistrationPartition.append left.base.partition slot v).1 nc no ∧
        IndexedRefinement.Valid (PaperRegistrationPartition.append right.base.partition slot v).1 nc no :=
    ⟨(PaperRegistrationPartition.append_correct left.base.partition cells order slot v oldLeft.partition ownersLeft positive).1,
     (PaperRegistrationPartition.append_correct right.base.partition cells order slot v oldRight.partition ownersRight positive).1⟩
  have sameHeap : left.base.certificate.heap = right.base.certificate.heap := congrArg (·.heap) same.fields.certificate
  cases atTip with
  | cell tail positive =>
    rename_i slot
    obtain ⟨parent,born,readLeft⟩ := PaperRegistrationTail.read_cell left.base.certificate.heap shape 0 0 tip slot
      oldLeft.certificate.stored tail
    have readRight := (congrArg (fun heap => heap tip) sameHeap).symm.trans readLeft
    have stepsLeft : l = PaperStoredRegistration.atCell left tip slot v := by simp only [l,PaperStoredRegistration.register,readLeft]
    have stepsRight : r = PaperStoredRegistration.atCell right tip slot v := by simp only [r,PaperStoredRegistration.register,readRight]
    change l.tip = r.tip ∧ PaperWholeSpaceStoredFinish.Common l.state r.state
    change LeafMachine.Model l.state seen _ at leftModel
    change LeafMachine.Model r.state seen _ at rightModel
    rw [stepsLeft] at leftModel
    rw [stepsRight] at rightModel
    rw [stepsLeft,stepsRight]
    refine ⟨rfl,common_of_partition _ _ seen _ leftModel rightModel ?_ same.visited same.done _ _
      (partition slot positive).1 (partition slot positive).2⟩
    exact ⟨append_members _ _ _ _ same.fields.members,same.fields.certificate,same.fields.map,same.fields.slot⟩
  | done _ w time =>
    have readLeft : left.base.certificate.heap tip = some ⟨0,0,.done w time⟩ := oldLeft.certificate.stored
    have readRight : right.base.certificate.heap tip = some ⟨0,0,.done w time⟩ := by rw [←sameHeap]; exact readLeft
    have stepsLeft : l = PaperStoredRegistration.atRoot left tip w time v := by simp only [l,PaperStoredRegistration.register,readLeft]
    have stepsRight : r = PaperStoredRegistration.atRoot right tip w time v := by simp only [r,PaperStoredRegistration.register,readRight]
    change l.tip = r.tip ∧ PaperWholeSpaceStoredFinish.Common l.state r.state
    change LeafMachine.Model l.state seen _ at leftModel
    change LeafMachine.Model r.state seen _ at rightModel
    rw [stepsLeft] at leftModel
    rw [stepsRight] at rightModel
    rw [stepsLeft,stepsRight]
    let slot := left.base.nextSlot
    have owners := partition slot oldLeft.positive
    have rightPartition : IndexedRefinement.Valid (PaperStoredRegistration.atRoot right tip w time v).state.base.partition
        (IndexedOwners.appendMembers cells slot v) (PaperRegistrationPartition.orderAfter order slot (cells slot)) := by
      change IndexedRefinement.Valid (PaperRegistrationPartition.append right.base.partition right.base.nextSlot v).1 _ _
      rw [← same.fields.slot]
      exact owners.2
    have tipEq : (PaperStoredRegistration.atRoot left tip w time v).tip = (PaperStoredRegistration.atRoot right tip w time v).tip := by
      simp only [PaperStoredRegistration.atRoot,same.fields.certificate]
    refine ⟨tipEq,common_of_partition _ _ seen _ leftModel rightModel ?_ same.visited ?_ _ _ owners.1 rightPartition⟩
    · constructor
      · simp only [PaperStoredRegistration.atRoot,same.fields.slot]
        exact append_members _ _ _ _ same.fields.members
      · simp only [PaperStoredRegistration.atRoot,same.fields.certificate,same.fields.slot]
      · simp only [PaperStoredRegistration.atRoot,same.fields.certificate,same.fields.slot,same.fields.map]
      · simp only [PaperStoredRegistration.atRoot,same.fields.slot]
    · simp only [PaperStoredRegistration.atRoot,same.fields.certificate,same.done]

theorem ensure_agrees (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (actual reference : State Nat) (modelA : Model E r V order actual) (modelR : Model E r V order reference)
    (same : Aligned actual reference) (root : r ∈ V) (v : Nat) :
    Aligned ⟨actual.graph,(PaperEndpointRegistration.ensure actual.bfs v).1⟩
      ⟨reference.graph,(PaperEndpointRegistration.ensure reference.bfs v).1⟩ := by
  let a := actual.bfs.base.base.base.core.machine
  let b := reference.bfs.base.base.base.core.machine
  have trackedA := PaperEndpointRegistration.tracked_correct E r V order actual.bfs v modelA.2 root
  have trackedR := PaperEndpointRegistration.tracked_correct E r V order reference.bfs v modelR.2 root
  by_cases hv : v ∈ V
  · simpa only [PaperEndpointRegistration.ensure,ite_eq_left (trackedA.mpr hv),ite_eq_left (trackedR.mpr hv)] using same
  · have aAbsent : ¬PaperEndpointRegistration.tracked actual.bfs.base.base.base.core.machine v = true :=
      fun yes => hv (trackedA.mp yes)
    have bAbsent : ¬PaperEndpointRegistration.tracked reference.bfs.base.base.base.core.machine v = true :=
      fun yes => hv (trackedR.mp yes)
    have fresh : v ∉ vertices (run E 1 order (Size.initial r V)) := by
      intro member
      exact hv ((Size.initial_vertices r V root).mem_iff.mp ((run_vertices E 1 order (Size.initial r V)).mem_iff.mp member))
    have lCache := modelA.2.2
    have rCache : PaperStoredRegistration.Cache b actual.bfs.tip := by rw [same.tip]; exact modelR.2.2
    have grown := register_agrees a b actual.bfs.tip v order (run E 1 order (Size.initial r V)) same.search
      modelA.2.1.core.core.core.core.machine modelR.2.1.core.core.core.core.machine lCache rCache fresh
    simp only [PaperEndpointRegistration.ensure,ite_eq_right aAbsent,ite_eq_right bAbsent,PaperStoredRegistration.grow]
    refine ⟨same.graph,same.order,same.rank,same.tree,same.bounds,congrArg (·+1) same.registered,?_,?_⟩
    · change (PaperStoredRegistration.register a actual.bfs.tip v).tip = (PaperStoredRegistration.register b reference.bfs.tip v).tip
      rw [← same.tip]
      exact grown.1
    · change PaperWholeSpaceStoredFinish.Common (PaperStoredRegistration.register a actual.bfs.tip v).state
        (PaperStoredRegistration.register b reference.bfs.tip v).state
      rw [← same.tip]
      exact grown.2

theorem registrations_agree (E : Nat → Nat → Bool) (r : Nat) (V order vertices : List Nat)
    (actual reference : State Nat) (modelA : Model E r V order actual) (modelR : Model E r V order reference)
    (same : Aligned actual reference) (root : r ∈ V) (unique : V.Nodup) (support : Support E V) :
    Aligned ⟨actual.graph,PaperRegistrationBatchSource.apply actual.bfs vertices⟩
      ⟨reference.graph,PaperRegistrationBatchSource.apply reference.bfs vertices⟩ := by
  induction vertices generalizing actual reference V with
  | nil => exact same
  | cons v rest ih =>
    have a := (PaperEndpointRegistration.ensure_correct E r V order actual.bfs v modelA.2 root unique support).1
    have b := (PaperEndpointRegistration.ensure_correct E r V order reference.bfs v modelR.2 root unique support).1
    have grown := ensure_agrees E r V order actual reference modelA modelR same root v
    have contains := include_subset V v
    exact ih (includeVertex V v) ⟨actual.graph,(PaperEndpointRegistration.ensure actual.bfs v).1⟩
      ⟨reference.graph,(PaperEndpointRegistration.ensure reference.bfs v).1⟩ ⟨modelA.1,a⟩ ⟨modelR.1,b⟩ grown (contains root)
      (include_unique V v unique) (support_mono E V _ support contains)

end DynamicLexBFS.PaperWholeSpaceHistoryAlignment
