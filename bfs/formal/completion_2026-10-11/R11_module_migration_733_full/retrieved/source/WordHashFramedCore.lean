module
public import WordHashBackendControl

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFramedCore
open WordHashLookupPacket WordHashWordProgram WordHashArenaMode WordHashSeedMetadata
open WordHashResizeMode (Edit)
open WordHashMeasuredController (Outcome)
open WordHashFlatControl (encode)
open WordHashWordBankCalls (flatten)

def lane {width : Nat} (state : State width) (destination : Bool) : Bool :=
  match state.layout with
  | .single _ _ slot => slot
  | .active _ _ _ _ os ns => if destination then ns else os

theorem encoded_start {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (destination : Bool) :
    WordHashFramedBank.start limit (encode state fixed) destination=WordHashArena.base limit.val (lane state destination) := by
  cases hl : state.layout <;> cases destination <;>
    simp [WordHashFramedBank.start,WordHashControlFrames.slot,WordHashFlatControl.encode,hl,lane,WordHashFlatControl.unflag_flag width hw]

-- The actual frame is shared across bank calls; each audited wrapper refreshes
-- counters from its incoming bank. This selected counter excludes lowering the
-- logical encode/materialization and the remaining context/output moves.
def core {width : Nat} (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (scratch : Packet width) (edit : Edit width) : Outcome width :=
  let current:=(WordHashWordArenaCore.normalize state).1
  let template:=encode current fixed
  let program:=WordHashBankBackend.framed width
  let overhead:=(WordHashWordArenaCore.normalize state).2+4
  match current.layout,edit with
  | .single _ _ _,.put key value =>
    let placed:=WordHashBackendControl.put program limit template false (singleState current) scratch key value
    let work:=overhead+30+placed.work+4+4+8
    match WordHashWordPut.value placed with
    | none => ⟨singleResult current (WordHashWordInsert.result placed.machine),false,work,1,0⟩
    | some stored => ⟨singleResult current stored,true,work,1,0⟩
  | .single _ _ _,.erase key =>
    let removed:=WordHashBackendControl.erase program limit template false (singleState current) scratch key
    ⟨singleResult current removed.1.bank,true,overhead+30+removed.1.work+4+8,removed.2,0⟩
  | .active _ _ _ _ _ _,.put key value =>
    let changed:=WordHashBackendControl.scheduledPut program limit template (dualState current) scratch key value
    let retired:=WordHashWordArenaCore.normalize (dualResult current changed.state)
    ⟨retired.1,changed.accepted,overhead+24+changed.work+retired.2+8,changed.hashes,changed.transfers⟩
  | .active _ _ _ _ _ _,.erase key =>
    let changed:=WordHashBackendControl.scheduledErase program limit template (dualState current) scratch key
    let retired:=WordHashWordArenaCore.normalize (dualResult current changed.state)
    ⟨retired.1,true,overhead+24+changed.work+retired.2+8,changed.hashes,changed.transfers⟩

def Refines {width : Nat} (out : Outcome width) (old : WordHashWordArenaCore.Outcome width) (sites : Nat) : Prop :=
  out.state=old.state ∧ out.accepted=old.accepted ∧ out.transfers=old.transfers ∧
    out.hashes=sites ∧ out.work≤old.work+152*sites

theorem core_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : Edit width)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) (hm : Rep state (WordHashSeedFixed.read fixed)) :
    Refines (core limit state fixed scratch edit) (WordHashWordArenaCore.execute limit.val state edit)
      (flatten (WordHashWordCoreCalls.calls limit.val state edit)).length := by
  have hr:=normalize_rep state (WordHashSeedFixed.read fixed) hm
  rw [←(WordHashWordArenaCore.normalize_refinement state).1] at hr
  unfold core WordHashWordArenaCore.execute WordHashWordCoreCalls.calls WordHashWordCoreCalls.normalizedCalls
  dsimp only
  generalize he : (WordHashWordArenaCore.normalize state).1=current at hr ⊢
  cases hl : current.layout with
  | single cap bucketHash slot =>
    have hc:=WordHashFramedBank.encoded_descriptor hw current fixed false (⟨cap,bucketHash⟩ : WordHashArenaEpoch.Descriptor width) hr
      (by simp only [WordHashFramedBank.descriptorAt,hl])
    have hs:=encoded_start hw limit current fixed false
    simp only [lane,hl] at hs
    cases edit with
    | put key value =>
      dsimp only
      have hp:=WordHashBackendControl.put_refinement _ (WordHashBankBackend.framed_law width) limit (encode current fixed)
        false (singleState current) scratch key value cap bucketHash hwidth hbase hc.1 hc.2
      rw [hs] at hp
      generalize hplaced : WordHashBackendControl.put (WordHashBankBackend.framed width) limit (encode current fixed)
        false (singleState current) scratch key value=placed at hp ⊢
      have hv:=WordHashBackendControl.value_machine _ _ hp.1
      rw [hv]
      cases ha : WordHashWordPut.value (WordHashWordSlotPut.execute (WordHashArena.base limit.val slot) cap
          (singleState current) bucketHash key value) with
      | none =>
        dsimp only [WordHashWordSlotPut.execute,singleState] at ha hp ⊢
        simp only [ha,Refines,flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,
          List.length_cons,List.length_nil,List.append_nil]
        have hresult:=congrArg (fun machine=>singleResult current (WordHashWordInsert.result machine)) hp.1
        refine ⟨hresult,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | (have h:=hp.2.2.2;omega)
      | some stored =>
        dsimp only [WordHashWordSlotPut.execute,singleState] at ha hp ⊢
        simp only [ha,Refines,flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,
          List.length_cons,List.length_nil,List.append_nil]
        refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | (have h:=hp.2.2.2;omega)
    | erase key =>
      dsimp only
      have hp:=WordHashBackendControl.erase_refinement _ (WordHashBankBackend.framed_law width) limit (encode current fixed)
        false (singleState current) scratch key cap bucketHash hwidth hbase hc.1 hc.2
      rw [hs] at hp
      dsimp only at hp
      rw [hp.1,hp.2.2.2.2]
      simp only [Refines,flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,
        WordHashWordBankCalls.input,List.append_nil,WordHashWordSlotTrace.erase]
      dsimp only [singleState,WordHashWordSlotTrace.erase] at hp ⊢
      refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | (have h:=hp.2.2.2.1;omega)
  | active oc nc oh nh os ns =>
    have ho:=WordHashFramedBank.encoded_descriptor hw current fixed false (⟨oc,oh⟩ : WordHashArenaEpoch.Descriptor width) hr
      (by simp only [WordHashFramedBank.descriptorAt,hl])
    have hn:=WordHashFramedBank.encoded_descriptor hw current fixed true (⟨nc,nh⟩ : WordHashArenaEpoch.Descriptor width) hr
      (by simp only [WordHashFramedBank.descriptorAt,hl])
    have hos:=encoded_start hw limit current fixed false
    have hns:=encoded_start hw limit current fixed true
    simp [lane,hl] at hos hns
    cases edit with
    | put key value =>
      dsimp only
      have hp:=WordHashBackendControl.scheduled_put_refinement _ (WordHashBankBackend.framed_law width) limit (encode current fixed)
        (dualState current) scratch key value oc nc oh nh hwidth hbase ho.1 hn.1 ho.2 hn.2
      rw [hos,hns] at hp
      dsimp only [WordHashBackendControl.Refines,Refines] at hp ⊢
      rw [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1]
      simp only [WordHashWordScheduleCalls.put_expansion] at hp ⊢
      refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | (have h:=hp.2.2.2.2;omega)
    | erase key =>
      dsimp only
      have hp:=WordHashBackendControl.scheduled_erase_refinement _ (WordHashBankBackend.framed_law width) limit (encode current fixed)
        (dualState current) scratch key oc nc oh nh hwidth hbase ho.1 hn.1 ho.2 hn.2
      rw [hos,hns] at hp
      dsimp only [WordHashBackendControl.Refines,Refines] at hp ⊢
      rw [hp.1,hp.2.2.1,hp.2.2.2.1]
      simp only [WordHashWordScheduleCalls.scheduled_erase_expansion] at hp ⊢
      refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | (have h:=hp.2.2.2.2;omega)

theorem measured_refinement {width : Nat} (hw : 0<width) (limit : Word width) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (scratch : Packet width) (edit : Edit width)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) (hm : Rep state (WordHashSeedFixed.read fixed)) :
    let actual:=core limit state fixed scratch edit
    let old:=WordHashMeasuredController.core limit.val state (WordHashSeedFixed.read fixed) edit
    actual.state=old.state ∧ actual.accepted=old.accepted ∧ actual.transfers=old.transfers ∧
      actual.hashes=old.hashes ∧ actual.work≤old.work+140*old.hashes := by
  have h:=core_refinement hw limit state fixed scratch edit hwidth hbase hm
  have old:=WordHashMeasuredController.core_refinement limit.val state (WordHashSeedFixed.read fixed) edit hm
  dsimp only [Refines,WordHashMeasuredController.Refines] at h old ⊢
  exact ⟨h.1.trans old.1.symm,h.2.1.trans old.2.1.symm,h.2.2.1.trans old.2.2.1.symm,
    h.2.2.2.1.trans old.2.2.2.1.symm,by have hc:=h.2.2.2.2;have ho:=old.2.2.2.2;rw [old.2.2.2.1];omega⟩

end DynamicLexBFS.WordHashFramedCore
