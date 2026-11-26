module
public import PaperInitializerMemoMachine
public import PaperRefineWord

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! The actual grouped-refinement loop preserves the initializer's unused
memo scratch. Intermediate machine models and bounds come from each executed
split, not a supplied family of successor states. -/
namespace DynamicLexBFS.PaperInitializerMemoRefine
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord PaperIndexedWordFrame PaperInitializerMemoCells

theorem loop {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hg : ∀ g,g∈groups → PaperMemberWordModel.Cell bits g.1 ∧ ∀ v,v∈g.2 → PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*groups.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+groups.length+1)) :
    Frame bits records (meaning
      (PaperMachineWordLoop.loop width bits groups pivot time state.certificate.next state.nextSlot) c records).records := by
  induction groups generalizing records state c with
  | nil => exact keeps_refl _ _
  | cons group rest ih =>
    rcases group with ⟨source,hits⟩
    have hgroup := hg (source,hits) List.mem_cons_self
    have hsnext : state.certificate.next+2<2^bits := by simp only [List.length_cons] at hnext;omega
    have hsslot : PaperMemberWordModel.Cell bits (state.nextSlot+1) :=
      PaperMachineWordLoop.cell_mono bits _ _ (by simp only [List.length_cons];omega) hslot
    let firstSource := PaperRecordingStep.machineSplit state source hits pivot time
    let first := meaning (PaperMachineWord.split width bits state.certificate.next state.nextSlot source hits pivot time) c records
    have hp := split_correct bits source hits pivot time records state c hm hc hw hsize hgroup.1 hgroup.2 hpivot htime hsnext hsslot
    have frame := PaperInitializerMemoMachine.split bits source hits pivot time records state c hm hc hw hsize
      hgroup.1 hgroup.2 hpivot htime hsnext
    have hcounts := split_counters state source hits pivot time
    have hn : firstSource.value.certificate.next+2*rest.length+2<2^bits := by
      simp only [List.length_cons] at hnext
      change firstSource.value.certificate.next≤state.certificate.next+2 ∧ _ at hcounts
      omega
    have hsl : PaperMemberWordModel.Cell bits (firstSource.value.nextSlot+rest.length+1) := by
      have he : firstSource.value.nextSlot=state.nextSlot+1 := hcounts.2
      rw [he]
      have heq : state.nextSlot+1+rest.length+1=state.nextSlot+((source,hits)::rest).length+1 := by
        simp only [List.length_cons];omega
      rw [heq];exact hslot
    have tail := ih first.records firstSource.value first.cursor hp.1.represented hp.1.closed
      (fun g hmem => hg g (List.mem_cons_of_mem _ hmem)) hn hsl
    simp only [PaperMachineWordLoop.loop,meaning_charge,meaning_bind]
    rw [hp.1.answer]
    exact keeps_trans _ records first.records _ frame tail

theorem refine {width : Nat} (bits : Nat) (neighbors : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hv : ∀ v,v∈neighbors → PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2*neighbors.length+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+neighbors.length+1)) :
    Frame bits records (meaning
      (PaperRefineWord.refine width bits state.certificate.next state.nextSlot neighbors pivot time) c records).records := by
  let input := PaperRecordingGroups.collect state.partition.members.owner neighbors
  let groups := PaperRecordingGroups.group input.value
  let a := meaning (PaperGroupingCollect.collect width bits neighbors) c records
  have ha := PaperGroupingCollect.collect_correct bits neighbors records state.partition.members c hm.partition.members hw hv
  have hx := PaperGroupingCollect.collected_bounds bits neighbors state.partition.members hc.partition.members hv
  have hi := (PaperRecordingGroups.collect_refines state.partition.members.owner neighbors).2.2
  have hl : groups.value.length≤input.value.length := by
    rw [(PaperRecordingGroups.group_refines input.value).1]
    exact FringeGrouping.groups_length_le input.value
  let b := meaning (PaperGroupingWord.group width bits input.value) a.cursor a.records
  have hb := PaperGroupingWord.group_correct bits input.value a.records a.cursor hw
    (fun z hz => ⟨PaperMemberWordModel.cell_bound bits z.2 (hx z hz).1,PaperMemberWordModel.vertex_bound bits z.1 (hx z hz).2⟩)
    (by change input.value.length≤neighbors.length at hi;omega)
  have hma : Rep bits a.records state := by rw [ha.2.1];exact hm
  have hmb := PaperGroupingWordModel.machine_frame bits a.records b.records state hma hb.2.1 hsize
  have groupFrame : Frame bits a.records b.records := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := hq
    exact hb.2.1 _ ⟨3,0,v,by decide,Nat.two_pow_pos bits,hv,rfl⟩
  have tail := loop (width:=width) bits groups.value pivot time b.records state b.cursor hmb hc (by omega) hsize
    (PaperGroupingCollect.grouped_bounds bits input.value hx) hpivot htime
    (by change input.value.length≤neighbors.length at hi;omega)
    (PaperMachineWordLoop.cell_mono bits _ _ (by change input.value.length≤neighbors.length at hi;omega) hslot)
  simp only [PaperRefineWord.refine,meaning_charge,meaning_bind]
  rw [ha.1,hb.1]
  apply keeps_trans _ records a.records _
  · rw [ha.2.1];exact keeps_refl _ _
  · exact keeps_trans _ a.records b.records _ groupFrame tail

end DynamicLexBFS.PaperInitializerMemoRefine
