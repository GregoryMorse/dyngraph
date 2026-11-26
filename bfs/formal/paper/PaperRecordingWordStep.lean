module
public import PaperRecordingWordFrame

@[expose] public section

namespace DynamicLexBFS.PaperRecordingWordStep
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperMachineWord

def Model (bits : Nat) (view : View (Option (Nat × Nat))) : Option (CertificateMachine.State Nat) → Prop
  | none => view.answer=none
  | some state => Rep bits view.records state ∧ Closed bits state ∧ view.answer=some (state.certificate.next,state.nextSlot)

def advance (width bits : Nat) (graph : PaperRecordingWordGraph.Graph) (next slot v time : Nat) : Program width (Option (Nat × Nat)) :=
  charge 192 (bind (PaperFrontWordFocus.program width bits v) (fun found =>
    match found with
    | none => .halt none 64
    | some source => bind (PaperRecordingWordGraph.read width graph v) (fun neighbors =>
        bind (PaperRefineWord.advance width bits next slot source v time neighbors) (fun regs => .halt (some regs) 64))))

theorem advance_correct {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph) (succ : Nat → List Nat)
    (v time : Nat) (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : PaperMemberWordModel.Vertex bits v) (htime : time<2^bits)
    (hnext : state.certificate.next+2*(succ v).length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+(succ v).length+1)) :
    let view := meaning (advance width bits graph state.certificate.next state.nextSlot v time) c records
    Model bits view (PaperRecordingWordSource.advanceBase succ state v time) ∧
    view.words≤262144*((succ v).length+1) ∧ view.calls≤1024*((succ v).length+1) := by
  let prepared := PaperRecordingFront.focus state.partition v
  let focused := PaperMachineWord.withPart state prepared.value.2
  let first := meaning (PaperFrontWordFocus.program width bits v) c records
  have hp := PaperFrontWordFocus.program_correct (width:=width) bits v records state.partition c hm.partition hc.partition hc.cells (by omega) (by omega) hv
  have hf := PaperRecordingWordFrame.focus_frame (width:=width) bits v records state.partition c hm.partition hc.partition (by omega) (by omega) hv
  have hpm := part_model bits records state first prepared.value.2 hm hc hsize hp.represented hp.closed hp.cells hf
  have hpc := PaperFrontWordFocus.source_bounds state.partition v
  simp only [advance,meaning_charge,meaning_bind]
  rw [hp.answer,PaperRecordingWordSource.advanceBase,PaperRecordingWordSource.focusBase]
  cases he : (PaperRecordingFront.focus state.partition v).value.1 with
  | none =>
    simp only [Model,meaning]
    refine ⟨True.intro,?_,?_⟩
    · change first.words+64+192≤262144*((succ v).length+1)
      have hfw : first.words≤1024 := by rw [hp.words];exact hpc.1
      omega
    · change first.calls+0≤1024*((succ v).length+1)
      have hfc : first.calls≤32 := by rw [hp.calls];exact hpc.2
      omega
  | some source =>
    have hs := PaperRecordingWordFrame.focus_bound bits v source state.partition hc.partition hv he
    have hr := PaperRecordingWordGraph.read_meaning width bits graph succ v first.cursor first.records hg (PaperMemberWordModel.vertex_bound bits v hv)
    let last := meaning (PaperRefineWord.advance width bits focused.certificate.next focused.nextSlot source v time (succ v)) first.cursor first.records
    have ha := PaperRefineWord.advance_correct bits source v time (succ v) first.records focused first.cursor hpm.1 hpm.2 hw hsize hs
      (PaperMemberWordModel.vertex_bound bits v hv)
      (fun u hu => hg.vertices v u (PaperMemberWordModel.vertex_bound bits v hv) hu) htime hnext hslot
    simp only [meaning_bind]
    rw [hr]
    simp only [meaning,Model]
    refine ⟨⟨ha.1.represented,ha.1.closed,?_⟩,?_,?_⟩
    · exact congrArg some ha.1.answer
    · change first.words+(64*((succ v).length+1)+128+(last.words+64))+192≤262144*((succ v).length+1)
      have hfw : first.words≤1024 := by rw [hp.words];exact hpc.1
      have hlw : last.words≤131072*((succ v).length+1) := ha.2.1
      omega
    · change first.calls+(0+(last.calls+0))≤1024*((succ v).length+1)
      have hfc : first.calls≤32 := by rw [hp.calls];exact hpc.2
      have hlc : last.calls≤512*((succ v).length+1) := ha.2.2
      omega

theorem refine_counters (state : CertificateMachine.State Nat) (neighbors : List Nat) (v time : Nat) :
    (PaperRecordingStep.refine state neighbors v time).value.certificate.next≤state.certificate.next+2*neighbors.length ∧
    (PaperRecordingStep.refine state neighbors v time).value.nextSlot≤state.nextSlot+neighbors.length := by
  let input := PaperRecordingGroups.collect state.partition.members.owner neighbors
  let groups := PaperRecordingGroups.group input.value
  have hi : input.value.length≤neighbors.length := (PaperRecordingGroups.collect_refines state.partition.members.owner neighbors).2.2
  have hl : groups.value.length≤input.value.length := by
    rw [(PaperRecordingGroups.group_refines input.value).1]
    exact FringeGrouping.groups_length_le input.value
  have hc := PaperMachineWordLoop.loop_counters groups.value v time state
  rw [PaperGroupingSource.refine_value]
  change (PaperRecordingStep.loop groups.value v time state).value.certificate.next≤state.certificate.next+2*neighbors.length ∧
    (PaperRecordingStep.loop groups.value v time state).value.nextSlot≤state.nextSlot+neighbors.length
  omega

theorem advance_counters (succ : Nat → List Nat) (state next : CertificateMachine.State Nat) (v time : Nat)
    (he : PaperRecordingWordSource.advanceBase succ state v time=some next) :
    next.certificate.next≤state.certificate.next+2*((succ v).length+1) ∧ next.nextSlot≤state.nextSlot+(succ v).length := by
  let focused := PaperRecordingWordSource.focusBase state v
  change (match focused.1 with | none => none | some source => some (PaperRecordingStep.advance focused.2 source v time (succ v)).value)=some next at he
  cases hf : focused.1 with
  | none => rw [hf] at he;cases he
  | some source =>
    rw [hf] at he
    have hn : (PaperRecordingStep.advance focused.2 source v time (succ v)).value=next := Option.some.inj he
    rw [←hn,PaperGroupingSource.advance_value]
    have hp := PaperRefineWord.pop_counters focused.2 source v time
    have hr := refine_counters (PaperRecordingStep.machinePop focused.2 source v time).value (succ v) v time
    change (PaperRecordingStep.machinePop focused.2 source v time).value.certificate.next≤state.certificate.next+2 ∧
      (PaperRecordingStep.machinePop focused.2 source v time).value.nextSlot=state.nextSlot at hp
    omega

end DynamicLexBFS.PaperRecordingWordStep
