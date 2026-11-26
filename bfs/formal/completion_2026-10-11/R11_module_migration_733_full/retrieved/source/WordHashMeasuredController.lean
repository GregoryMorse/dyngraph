module
public import WordHashMeasuredMigration

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMeasuredController
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashArenaMode WordHashSeedMetadata
open WordHashResizeMode (Edit)
open WordHashWordBankCalls (flatten)

structure Outcome (width : Nat) where
  state : State width
  accepted : Bool
  work : Nat
  hashes : Nat
  transfers : Nat

def Refines {width : Nat} (out : Outcome width) (old : WordHashWordArenaCore.Outcome width) (sites : Nat) : Prop :=
  out.state=old.state ∧ out.accepted=old.accepted ∧ out.transfers=old.transfers ∧
    out.hashes=sites ∧ out.work=old.work+12*sites

def core {width : Nat} (limit : Nat) (state : State width) (metadata : Metadata width) (edit : Edit width) : Outcome width :=
  let current:=(WordHashWordArenaCore.normalize state).1
  let overhead:=(WordHashWordArenaCore.normalize state).2+4
  match current.layout,edit with
  | .single cap _ slot,.put key value =>
    let placed:=WordHashBankHashWork.put (WordHashArena.base limit slot) cap (metadata slot) (singleState current) key value
    let work:=overhead+30+placed.work+4+4+8
    match WordHashWordPut.value placed with
    | none => ⟨singleResult current (WordHashWordInsert.result placed.machine),false,work,1,0⟩
    | some stored => ⟨singleResult current stored,true,work,1,0⟩
  | .single cap _ slot,.erase key =>
    let removed:=WordHashBankHashWork.erase (WordHashArena.base limit slot) cap (metadata slot) (singleState current) key
    ⟨singleResult current removed.1.bank,true,overhead+30+removed.1.work+4+8,removed.2,0⟩
  | .active oc nc _ _ os ns,.put key value =>
    let changed:=WordHashMeasuredMigration.scheduledPut (WordHashArena.base limit os) oc
      (WordHashArena.base limit ns) nc (dualState current) (metadata os) (metadata ns) key value
    let retired:=WordHashWordArenaCore.normalize (dualResult current changed.state)
    ⟨retired.1,changed.accepted,overhead+24+changed.work+retired.2+8,changed.hashes,changed.transfers⟩
  | .active oc nc _ _ os ns,.erase key =>
    let changed:=WordHashMeasuredMigration.scheduledErase (WordHashArena.base limit os) oc
      (WordHashArena.base limit ns) nc (dualState current) (metadata os) (metadata ns) key
    let retired:=WordHashWordArenaCore.normalize (dualResult current changed.state)
    ⟨retired.1,true,overhead+24+changed.work+retired.2+8,changed.hashes,changed.transfers⟩

theorem core_refinement {width : Nat} (limit : Nat) (state : State width) (metadata : Metadata width) (edit : Edit width)
    (hm : Rep state metadata) :
    Refines (core limit state metadata edit) (WordHashWordArenaCore.execute limit state edit)
      (flatten (WordHashWordCoreCalls.calls limit state edit)).length := by
  have hr:=normalize_rep state metadata hm
  rw [←(WordHashWordArenaCore.normalize_refinement state).1] at hr
  unfold core WordHashWordArenaCore.execute WordHashWordCoreCalls.calls WordHashWordCoreCalls.normalizedCalls
  dsimp only
  generalize he : (WordHashWordArenaCore.normalize state).1=current at hr ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap bucketHash slot =>
    let current : State width:=⟨arena,.single cap bucketHash slot,head,count,otherHead,otherCount⟩
    change DescriptorRep (metadata slot) cap bucketHash at hr
    cases edit with
    | put key value =>
      dsimp only
      have hp:=WordHashBankHashWork.put_refinement (WordHashArena.base limit slot) cap (metadata slot)
        (singleState current) bucketHash key value hr
      rw [hp]
      simp only [WordHashMeasuredMigration.put_value_work]
      cases ha : WordHashWordPut.value (WordHashWordSlotPut.execute (WordHashArena.base limit slot) cap
          (singleState current) bucketHash key value) with
      | none =>
        dsimp only [WordHashWordSlotPut.execute,singleState,current] at ha
        simp only [singleState,ha,Refines,flatten,List.flatMap_cons,List.flatMap_nil,
          WordHashWordBankCalls.expand,List.length_cons,List.length_nil,List.append_nil]
        dsimp only [current,singleState]
        refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
      | some stored =>
        dsimp only [WordHashWordSlotPut.execute,singleState,current] at ha
        simp only [singleState,ha,Refines,flatten,List.flatMap_cons,List.flatMap_nil,
          WordHashWordBankCalls.expand,List.length_cons,List.length_nil,List.append_nil]
        dsimp only [current,singleState]
        refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
    | erase key =>
      dsimp only
      have hp:=WordHashBankHashWork.erase_refinement (WordHashArena.base limit slot) cap (metadata slot)
        (singleState current) bucketHash key hr
      dsimp only at hp
      rw [hp.1,hp.2.2.2.1,hp.2.2.2.2]
      simp only [Refines,flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,
        WordHashWordBankCalls.input,List.append_nil,WordHashWordSlotTrace.erase]
      dsimp only [current,singleState]
      refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
  | active oc nc oh nh os ns =>
    let current : State width:=⟨arena,.active oc nc oh nh os ns,head,count,otherHead,otherCount⟩
    change DescriptorRep (metadata os) oc oh ∧ DescriptorRep (metadata ns) nc nh at hr
    cases edit with
    | put key value =>
      dsimp only
      have hp:=WordHashMeasuredMigration.scheduled_put_refinement os ns (WordHashArena.base limit os) oc
        (WordHashArena.base limit ns) nc (dualState current) (metadata os) (metadata ns) oh nh key value hr.1 hr.2
      dsimp only [current,WordHashMeasuredMigration.Refines] at hp
      dsimp only [Refines]
      rw [hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2]
      refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega
    | erase key =>
      dsimp only
      have hp:=WordHashMeasuredMigration.scheduled_erase_refinement os ns (WordHashArena.base limit os) oc
        (WordHashArena.base limit ns) nc (dualState current) (metadata os) (metadata ns) oh nh key hr.1 hr.2
      dsimp only [current,WordHashMeasuredMigration.Refines] at hp
      dsimp only [Refines]
      rw [hp.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2]
      refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | omega

end DynamicLexBFS.WordHashMeasuredController
