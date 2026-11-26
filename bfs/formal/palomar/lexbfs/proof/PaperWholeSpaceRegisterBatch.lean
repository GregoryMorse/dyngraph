module
public import PaperWholeSpaceRegisterEntry
public import PaperWholeSpaceRegisterDomain
public import PaperRegistrationBatch
public import PaperWholeSpaceStoredInventory

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1600000

/-! D4 / LEX:extra:registration and LEX:complexity:certificate_space.
Preserve the full entry invariant over the actual registration fold.
Every step re-counts its returned certificate by the live representation;
the occupancy bound does not accumulate costs from earlier calls. -/
namespace DynamicLexBFS.PaperWholeSpaceRegister
open History Completion CertificateHeap PaperBankProgram PaperGraphSupport
open PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceGraphInventory

theorem row_mono (bits : Nat) (V W : List Nat) (records : List PaperHashBuckets.Entry)
    (included : V ⊆ W) (h : OnlyRows bits V records) : OnlyRows bits W records := by
  intro q mem
  rcases h q mem with arc | ⟨p,member,bound,key⟩
  · exact Or.inl arc
  · exact Or.inr ⟨p,included member,bound,key⟩

theorem register_one {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r v : Nat) (V order : List Nat)
    (state : PaperGrowingStored.State Nat) (records : Records) (cursors : Cursors)
    (positions : List PaperHashBuckets.Entry) (bounds : Nat → Option Nat)
    (old : PaperWholeSpaceEntry.Invariant bits E r V order state records positions bounds)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V) (wf : ∀ bank,PaperHashHistory.WellFormed width (records bank))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v)
    (nodeRoom : (machine state.bfs).base.certificate.next+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits ((machine state.bfs).base.nextSlot+1))
    (countRoom : state.bfs.base.base.base.core.registered+1<2^bits) :
    let regs := PaperRegistrationEntry.payload state.bfs
    let p := PaperRegistrationEntry.program width bits regs.1.1 regs.1.2.1 regs.1.2.2 regs.2 v
    let view := meaning p records cursors
    let next := (PaperEndpointRegistration.ensure state.bfs v).1
    let final : PaperGrowingStored.State Nat := ⟨state.graph,next⟩
    PaperWholeSpaceEntry.Invariant bits E r (includeVertex V v) order final view.records positions bounds ∧
      view.answer = PaperRegistrationEntry.payload next := by
  let W := includeVertex V v
  let regs := PaperRegistrationEntry.payload state.bfs
  let p := PaperRegistrationEntry.program width bits regs.1.1 regs.1.2.1 regs.1.2.2 regs.2 v
  let view := meaning p records cursors
  let next := (PaperEndpointRegistration.ensure state.bfs v).1
  let final : PaperGrowingStored.State Nat := ⟨state.graph,next⟩
  have model := (PaperEndpointRegistration.ensure_correct E r V order state.bfs v old.logical.2 hr hn hs).1
  have frames := PaperRawEntryFacts.outside state.bfs [v]
  have rooted : r∈W := include_subset V v hr
  have unique : W.Nodup := include_unique V v hn
  obtain ⟨_,stored⟩ := old.stored
  have checked := PaperRegistrationEntry.program_correct (width:=width) bits E r v V order state.bfs old.logical.2
    hr hn hs records cursors stored.word.certificate stored.word.closed stored.word.done stored.word.done_closed
    old.scratch.1 hw size hv nodeRoom slotRoom countRoom
  obtain ⟨⟨live,foot⟩,keys⟩ := entry_footprint (width:=width) bits E r v V order state records cursors positions
    bounds old hw size hv nodeRoom slotRoom
  have outBank : view.records .outgoing=records .outgoing := checked.other .outgoing (by decide) (by decide)
  have inBank : view.records .incoming=records .incoming := checked.other .incoming (by decide) (by decide)
  have nextStored : StoredRep bits view.records (machine next) state.graph live := by
    refine ⟨⟨checked.represented,checked.closed,checked.done,checked.done_closed,
      PaperRawEntryFacts.model_visited E r W order next model rooted unique,?_,?_⟩,
      foot.ownership.live,foot.ownership.supported,foot.fields⟩
    · rw [outBank]
      exact stored.word.outgoing
    · rw [inBank]
      exact stored.word.incoming
  obtain ⟨cells,slots,shape,semantic,replay,_⟩ := model.1.core.core.core.core.machine.2
  have same := PartitionIdentity.rep_unique (machine next).base.partition.outer 0 live slots
    foot.ownership.live semantic.partition.outer
  have owned : PaperWholeSpaceListRelease.Owned bits 0 (0 :: slots) (view.records .certificate) :=
    same ▸ foot.ownership.supported
  have registered : History.vertices (interpret cells shape) ⊆ W := by
    have vertices : (History.vertices (interpret cells shape)).Perm W :=
      replay.vertices.trans ((History.run_vertices E 1 order (Size.initial r W)).trans (Size.initial_vertices r W rooted))
    intro w mem
    exact vertices.mem_iff.mp mem
  have inventory : CertificateInventory bits W view.records (machine next) :=
    ⟨foot.members,PaperWholeSpaceSweep.union_inventory bits W (view.records .certificate) (machine next).base
      cells slots shape semantic checked.represented (banks_wellFormed p records cursors wf .certificate)
      foot.fields owned registered foot.members⟩
  change PaperWholeSpaceEntry.Invariant bits E r W order final view.records positions bounds ∧
    view.answer=PaperRegistrationEntry.payload next
  refine ⟨⟨⟨old.logical.1,model⟩,⟨live,nextStored⟩,inventory,foot.scratch,keys,?_,old.positionKeys,old.positionCount,
    ?_,old.outgoing,old.incoming,?_,?_,?_⟩,checked.answer⟩
  · change PaperPositionWordModel.Rep bits positions next.base.base.base.core.globalOrder.position
    rw [show next.base.base.base.core.globalOrder=state.bfs.base.base.base.core.globalOrder from frames.1]
    exact old.position
  · change PaperTreeWordState.Closed bits next.base.base.tree _ _ _
    rw [show next.base.base.tree=state.bfs.base.base.tree from frames.2.2.1]
    exact old.tree
  · rw [outBank]
    exact row_mono bits V W _ (include_subset V v) old.outgoingKeys
  · rw [inBank]
    exact row_mono bits V W _ (include_subset V v) old.incomingKeys
  · exact PaperRawEntryFacts.universe_labels V [v] bits old.labels (by
      intro w member
      have eq : w=v := List.mem_singleton.mp member
      subst w
      exact hv)

theorem batch_with_domain {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order vertices : List Nat)
    (state : PaperGrowingStored.State Nat) (records : Records) (cursors : Cursors)
    (positions : List PaperHashBuckets.Entry) (bounds : Nat → Option Nat)
    (old : PaperWholeSpaceEntry.Invariant bits E r V order state records positions bounds)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V) (wf : ∀ bank,PaperHashHistory.WellFormed width (records bank))
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ v ∈ vertices,PaperMemberWordModel.Vertex bits v)
    (nodeRoom : (machine state.bfs).base.certificate.next+2*vertices.length+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits ((machine state.bfs).base.nextSlot+vertices.length+1))
    (countRoom : state.bfs.base.base.base.core.registered+vertices.length+1<2^bits) :
    let W := PaperRegistrationBatchSource.universe V vertices
    let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload state.bfs) vertices
    let next : PaperGrowingStored.State Nat := ⟨state.graph,PaperRegistrationBatchSource.apply state.bfs vertices⟩
    PaperWholeSpaceEntry.Invariant bits E r W order next (meaning p records cursors).records positions bounds
    ∧ PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) ((meaning p records cursors).records .certificate) := by
  induction vertices generalizing V state records cursors with
  | nil =>
    cases state
    exact ⟨old,PaperIndexedWordFrame.keeps_refl _ _⟩
  | cons v rest ih =>
    let W := includeVertex V v
    let next : PaperGrowingStored.State Nat := ⟨state.graph,(PaperEndpointRegistration.ensure state.bfs v).1⟩
    let regs := PaperRegistrationEntry.payload state.bfs
    let p := PaperRegistrationEntry.program width bits regs.1.1 regs.1.2.1 regs.1.2.2 regs.2 v
    let first := meaning p records cursors
    have oneNode : (machine state.bfs).base.certificate.next+2<2^bits := by omega
    have oneSlot : PaperMemberWordModel.Cell bits ((machine state.bfs).base.nextSlot+1) :=
      PaperMachineWordLoop.cell_mono bits _ _ (by omega) slotRoom
    have oneCount : state.bfs.base.base.base.core.registered+1<2^bits := by omega
    have step := register_one (width:=width) bits E r v V order state records cursors positions bounds old hr hn hs wf
      hw size (labels v List.mem_cons_self) oneNode oneSlot oneCount
    obtain ⟨_,stored⟩ := old.stored
    have frame := entry_certificate_frame (width:=width) bits E r v V order state.bfs records cursors old.logical.2
      stored.word.certificate stored.word.closed stored.word.done hw size (labels v List.mem_cons_self) oneNode
    have growth := PaperRegistrationBatchSource.ensure_growth state.bfs v
    have nextNode : (machine next.bfs).base.certificate.next+2*rest.length+2<2^bits := by
      have moved : (machine next.bfs).base.certificate.next≤(machine state.bfs).base.certificate.next+2 := growth.1
      simp only [List.length_cons,Nat.mul_succ] at nodeRoom
      omega
    have nextSlot : PaperMemberWordModel.Cell bits ((machine next.bfs).base.nextSlot+rest.length+1) :=
      PaperMachineWordLoop.cell_mono bits _ _ (by
        have moved : (machine next.bfs).base.nextSlot≤(machine state.bfs).base.nextSlot+1 := growth.2.1
        simp only [List.length_cons]
        omega) slotRoom
    have nextCount : next.bfs.base.base.base.core.registered+rest.length+1<2^bits := by
      have moved : next.bfs.base.base.base.core.registered≤state.bfs.base.base.base.core.registered+1 := growth.2.2
      simp only [List.length_cons] at countRoom
      omega
    have later := ih W next first.records first.cursors step.1 (include_subset V v hr) (include_unique V v hn)
      (support_mono E V W hs (include_subset V v)) (banks_wellFormed p records cursors wf)
      (fun w h => labels w (List.mem_cons_of_mem _ h)) nextNode nextSlot nextCount
    have answer : first.answer=PaperRegistrationEntry.payload next.bfs := step.2
    simp only [PaperRegistrationBatchSource.universe,PaperRegistrationBatchSource.apply,PaperRegistrationBatch.program,
      meaning_charge,meaning_bind]
    change PaperWholeSpaceEntry.Invariant bits E r (PaperRegistrationBatchSource.universe W rest) order
      ⟨next.graph,PaperRegistrationBatchSource.apply next.bfs rest⟩
      (meaning (PaperRegistrationBatch.program width bits first.answer rest) first.records first.cursors).records positions bounds ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate)
        ((meaning (PaperRegistrationBatch.program width bits first.answer rest) first.records first.cursors).records .certificate)
    rw [answer]
    exact ⟨later.1,PaperIndexedWordFrame.keeps_trans _ (records .certificate) (first.records .certificate) _ frame later.2⟩
theorem batch_invariant {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order vertices : List Nat)
    (state : PaperGrowingStored.State Nat) (records : Records) (cursors : Cursors)
    (positions : List PaperHashBuckets.Entry) (bounds : Nat → Option Nat)
    (old : PaperWholeSpaceEntry.Invariant bits E r V order state records positions bounds)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V) (wf : ∀ bank,PaperHashHistory.WellFormed width (records bank))
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ v ∈ vertices,PaperMemberWordModel.Vertex bits v)
    (nodeRoom : (machine state.bfs).base.certificate.next+2*vertices.length+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits ((machine state.bfs).base.nextSlot+vertices.length+1))
    (countRoom : state.bfs.base.base.base.core.registered+vertices.length+1<2^bits) :
    let W := PaperRegistrationBatchSource.universe V vertices
    let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload state.bfs) vertices
    let next : PaperGrowingStored.State Nat := ⟨state.graph,PaperRegistrationBatchSource.apply state.bfs vertices⟩
    PaperWholeSpaceEntry.Invariant bits E r W order next (meaning p records cursors).records positions bounds := by
  exact (batch_with_domain (width:=width) bits E r V order vertices state records cursors positions bounds
    old hr hn hs wf hw size labels nodeRoom slotRoom countRoom).1


end DynamicLexBFS.PaperWholeSpaceRegister
