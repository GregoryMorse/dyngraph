module
public import PaperWholeSpaceSweepStep
public import PaperWholeSpaceInstalledDomain

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceSweep
open History CertificateHeap CertificateContext PaperHashBuckets PaperLinearCursor
open PaperRequestProgram PaperRequestBind PaperMachineWord PaperWholeSpaceFieldSupport

theorem loop_correct_with_domains {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (hgroups : CertificateSweep.Matches cells groups A) (unique : (groups.map Prod.fst).Nodup)
    (hm : Rep bits records state) (hc : Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hg : ∀ g ∈ groups, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*groups.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+groups.length+1)) :
    let view := meaning (loop width bits groups pivot time state.certificate.next state.nextSlot) c records
    let final := result groups pivot time state
    let newCells := NeighborSweep.loopCells groups state.nextSlot cells
    ∃ finalOrder finalShape,
      Correct bits view final ∧ CertificateMachine.Model final newCells finalOrder finalShape ∧
      PaperWholeSpaceListRelease.Owned bits 0 (0 :: finalOrder) view.records ∧ NoUnused bits view.records ∧
      Equiv (interpret newCells finalShape) (CertificatePending.pending cells (groups.map Prod.fst) pivot time A shape) ∧
      view.words ≤ 8192*(groups.length+PaperRecordingStep.rowMass groups+1) ∧
      view.calls ≤ 66*(groups.length+PaperRecordingStep.rowMass groups) ∧
      PaperWholeSpaceScratch.Frame bits records view.records ∧ PaperWholeSpaceEntry.CertificateFrame bits records view.records := by
  induction groups generalizing records state c cells order shape with
  | nil =>
    refine ⟨order,shape,⟨hm,hc,rfl⟩,model,ho,hu,?_,?_,?_,PaperIndexedWordFrame.keeps_refl _ _,PaperIndexedWordFrame.keeps_refl _ _⟩
    · simpa only [NeighborSweep.loopCells,List.map_nil,CertificatePending.pending_nil] using Equiv.refl (interpret cells shape)
    · change 64≤8192; decide
    · change 0≤0; decide
  | cons group rest ih =>
    rcases group with ⟨source,hits⟩
    have hh := hgroups (source,hits) List.mem_cons_self
    have sourceLive := NeighborSweep.contract_head_live state.partition cells order ((source,hits)::rest)
      (source,hits) model.partition (CertificateSweep.as_contract cells _ A hgroups) List.mem_cons_self
    obtain ⟨pre,post,horder⟩ := IndexedSplit.member_split source order sourceLive
    subst order
    let nextOrder := IndexedRefinement.orderSpec pre post source state.nextSlot (IndexedSplit.removeHits (cells source) hits)
    let nextCells := IndexedCells.batchMembers cells source state.nextSlot hits
    let next := step state source hits pivot time
    let raw := PaperRecordingStep.machineSplit state source hits pivot time
    let drop := PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits
    let slot := if drop then some source else none
    let first := meaning (PaperWholeSpaceInstalled.split width bits state.certificate.next state.nextSlot source hits pivot time) c records
    have hgroup := hg (source,hits) List.mem_cons_self
    have hsnext : state.certificate.next+2<2^bits := by simp only [List.length_cons] at hnext; omega
    have hsslot : PaperMemberWordModel.Cell bits (state.nextSlot+1) :=
      PaperMachineWordLoop.cell_mono bits _ _ (by simp only [List.length_cons]; omega) hslot
    have hnew := fresh_not_live state cells (pre++source::post) shape model
    have supported := PaperWholeSpaceInstalled.split_correct (width:=width) bits source hits pre post pivot time
      records state c hm hc model.partition.outer ho hu hw hsize hgroup.1 hgroup.2 hpivot htime hsnext hsslot hnew
    have dropEq := drop_guard state cells (pre++source::post) shape source hits model sourceLive
      hh.1 (fun v hv => ((hh.2.2 v).mp hv).1)
    have nextOrderEq : (pre ++ state.nextSlot :: (if drop then post else source :: post)) = nextOrder := by
      change drop = decide (IndexedSplit.removeHits (cells source) hits = []) at dropEq
      rw [dropEq] <;> simp [nextOrder, IndexedRefinement.orderSpec]
    have own : PaperWholeSpaceOuterCallers.Owns bits first.records next.partition nextOrder := by
      rw [← nextOrderEq]
      exact supported.2.1
    have checked : Correct bits first next := supported.1
    have legal : NoUnused bits first.records := supported.2.2.1
    obtain ⟨target,ctx,_,hshape,hmodel,_,_⟩ :=
      CertificateMachine.split_correct_cost state cells pre post source shape hits pivot time A model hh.1 hh.2.1 hh.2.2
    let nextShape := plug ctx (CertificateRecord.forkShape target state.certificate.next (.hit pivot) time
      (.cell state.nextSlot) (.cell source))
    have rawModel : CertificateMachine.Model raw.value nextCells nextOrder nextShape := by
      change CertificateMachine.Model (PaperRecordingStep.machineSplit state source hits pivot time).value nextCells nextOrder nextShape
      rw [(PaperRecordingStep.machineSplit_refines state source hits pivot time).1]
      exact hmodel
    have nextModel : CertificateMachine.Model next nextCells nextOrder nextShape :=
      PaperWholeSpaceCoreInventory.released_model raw.value slot nextCells nextOrder nextShape rawModel own.live
    have tailMatches := CertificateSweep.tail_matches state cells (pre++source::post) shape source hits rest A model hgroups unique
    have sourceNot : source ∉ rest.map Prod.fst := (List.nodup_cons.mp unique).1
    have keys := CertificateSweep.keys_bound state cells (pre++source::post) shape ((source,hits)::rest) A model hgroups
    have freshNot : state.nextSlot ∉ rest.map Prod.fst := by
      intro h
      have lt := keys state.nextSlot (List.mem_cons_of_mem _ h)
      omega
    have freshShape : state.nextSlot ∉ slots shape := fun hx => Nat.lt_irrefl _ (model.slotBound state.nextSlot hx)
    have freshEmpty : cells state.nextSlot = [] := Classical.byContradiction
      (fun hne => freshShape (model.active state.nextSlot ((model.partition.live state.nextSlot).mp hne)))
    have historyStep := CertificatePending.one_hit cells ctx target source state.nextSlot state.certificate.next
      pivot time hits A (rest.map Prod.fst) (hshape ▸ model.slotsUnique) (hshape ▸ freshShape)
      sourceNot freshNot freshEmpty (IndexedCells.cells_nodup state.partition.members cells model.partition.members source)
      hh.1 hh.2.1 hh.2.2
    rw [← hshape] at historyStep
    have counts := step_counters state source hits pivot time
    have hn : next.certificate.next+2*rest.length+2<2^bits := by
      have bound : next.certificate.next≤state.certificate.next+2 := counts.1
      simp only [List.length_cons] at hnext
      omega
    have slotEq : next.nextSlot=state.nextSlot+1 := counts.2
    have hsl : PaperMemberWordModel.Cell bits (next.nextSlot+rest.length+1) := by
      rw [slotEq]
      have eq : state.nextSlot+1+rest.length+1=state.nextSlot+((source,hits)::rest).length+1 := by
        simp only [List.length_cons]; omega
      rw [eq]
      exact hslot
    have bounds := step_bounds (width:=width) bits source hits pivot time records state c hm hc hw hsize
      hgroup.1 hgroup.2 hpivot htime hsnext hsslot supported.2.2.2.1 supported.2.2.2.2
    have scratchHead := PaperWholeSpaceScratch.installed_split bits source hits pivot time records state c
      hm hc hw hsize hgroup.1 hgroup.2 hpivot htime hsnext
    have domainHead := PaperWholeSpaceEntry.installed_split_domain (width:=width) bits source hits pivot time
      records state c hm hc hw hsize hgroup.1 hgroup.2 hpivot htime hsnext
    let last := meaning (loop width bits rest pivot time next.certificate.next next.nextSlot) first.cursor first.records
    obtain ⟨outOrder,outShape,ok,semantic,keysOut,legalOut,history,words,calls,scratchTail,domainTail⟩ :=
      ih first.records next first.cursor nextCells nextOrder nextShape nextModel tailMatches
        (List.nodup_cons.mp unique).2 checked.represented checked.closed own.supported legal
        (fun g hx => hg g (List.mem_cons_of_mem _ hx)) hn hsl
    have finalCells :
        NeighborSweep.loopCells ((source,hits)::rest) state.nextSlot cells =
          NeighborSweep.loopCells rest next.nextSlot nextCells := by
      rw [slotEq]
      rfl
    have firstAnswer : first.answer=(next.certificate.next,next.nextSlot) := checked.answer
    simp only [loop, result, meaning_charge, meaning_bind]
    rw [firstAnswer, finalCells]
    refine ⟨outOrder,outShape,⟨ok.represented,ok.closed,ok.answer⟩,semantic,keysOut,legalOut,
      history.trans historyStep,?_,?_,PaperIndexedWordFrame.keeps_trans _ _ _ _ scratchHead scratchTail,
      PaperIndexedWordFrame.keeps_trans _ _ _ _ domainHead domainTail⟩
    · change first.words+last.words+64 ≤ 8192*((rest.length+1)+(hits.length+PaperRecordingStep.rowMass rest)+1)
      have hfw : first.words≤4224*(hits.length+1) := bounds.1
      have hlw : last.words≤8192*(rest.length+PaperRecordingStep.rowMass rest+1) := words
      omega
    · change first.calls+last.calls ≤ 66*((rest.length+1)+(hits.length+PaperRecordingStep.rowMass rest))
      have hfc : first.calls≤66*(hits.length+1) := bounds.2
      have hlc : last.calls≤66*(rest.length+PaperRecordingStep.rowMass rest) := calls
      omega

theorem loop_correct_with_frame {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (hgroups : CertificateSweep.Matches cells groups A) (unique : (groups.map Prod.fst).Nodup)
    (hm : Rep bits records state) (hc : Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hg : ∀ g ∈ groups, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*groups.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+groups.length+1)) :
    let view := meaning (loop width bits groups pivot time state.certificate.next state.nextSlot) c records
    let final := result groups pivot time state
    let newCells := NeighborSweep.loopCells groups state.nextSlot cells
    ∃ finalOrder finalShape,
      Correct bits view final ∧ CertificateMachine.Model final newCells finalOrder finalShape ∧
      PaperWholeSpaceListRelease.Owned bits 0 (0 :: finalOrder) view.records ∧ NoUnused bits view.records ∧
      Equiv (interpret newCells finalShape) (CertificatePending.pending cells (groups.map Prod.fst) pivot time A shape) ∧
      view.words ≤ 8192*(groups.length+PaperRecordingStep.rowMass groups+1) ∧
      view.calls ≤ 66*(groups.length+PaperRecordingStep.rowMass groups) ∧
      PaperWholeSpaceScratch.Frame bits records view.records := by
  obtain ⟨outOrder,outShape,correct,modelOut,owned,legal,history,words,calls,scratch,_⟩ :=
    loop_correct_with_domains bits groups pivot time records state c cells order shape A model hgroups unique
      hm hc ho hu hw hsize hg hpivot htime hnext hslot
  exact ⟨outOrder,outShape,correct,modelOut,owned,legal,history,words,calls,scratch⟩

theorem loop_correct {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat) (A : Nat → Bool)
    (model : CertificateMachine.Model state cells order shape)
    (hgroups : CertificateSweep.Matches cells groups A) (unique : (groups.map Prod.fst).Nodup)
    (hm : Rep bits records state) (hc : Closed bits state)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records) (hu : NoUnused bits records)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hg : ∀ g ∈ groups, PaperMemberWordModel.Cell bits g.1 ∧ ∀ v ∈ g.2, PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*groups.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+groups.length+1)) :
    let view := meaning (loop width bits groups pivot time state.certificate.next state.nextSlot) c records
    let final := result groups pivot time state
    let newCells := NeighborSweep.loopCells groups state.nextSlot cells
    ∃ finalOrder finalShape,
      Correct bits view final ∧ CertificateMachine.Model final newCells finalOrder finalShape ∧
      PaperWholeSpaceListRelease.Owned bits 0 (0 :: finalOrder) view.records ∧ NoUnused bits view.records ∧
      Equiv (interpret newCells finalShape) (CertificatePending.pending cells (groups.map Prod.fst) pivot time A shape) ∧
      view.words ≤ 8192*(groups.length+PaperRecordingStep.rowMass groups+1) ∧
      view.calls ≤ 66*(groups.length+PaperRecordingStep.rowMass groups) := by
  obtain ⟨outOrder,outShape,correct,modelOut,owned,legal,history,words,calls,_⟩ :=
    loop_correct_with_frame bits groups pivot time records state c cells order shape A model hgroups unique
      hm hc ho hu hw hsize hg hpivot htime hnext hslot
  exact ⟨outOrder,outShape,correct,modelOut,owned,legal,history,words,calls⟩

end DynamicLexBFS.PaperWholeSpaceSweep
