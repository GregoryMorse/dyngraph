module
public import WordHashWordScheduleCalls

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordCallContext
open WordHashLookupPacket WordHashWordBankCalls WordHashWordMigrationCalls
open WordHashWordProgram WordHashWordFields
open WordHashHeapMigration (State oldState newState installNew view)

def Related {width : Nat} (left right : Call width) : Prop :=
  left.lane=right.lane ∧ left.start=right.start ∧ left.cap=right.cap ∧
    left.key=right.key ∧ left.operation=right.operation ∧
    ∃ ln rn,WordHashLazyAPI.Rep left.hash left.cap ln (WordHashHeapPut.view left.start left.cap left.bank) ∧
      WordHashLazyAPI.Rep right.hash right.cap rn (WordHashHeapPut.view right.start right.cap right.bank) ∧
      WordHashSlotPayload.Coupled
        (WordHashLazyBank.project left.cap (WordHashHeapPut.view left.start left.cap left.bank))
        (WordHashLazyBank.project right.cap (WordHashHeapPut.view right.start right.cap right.bank))

inductive Corresponding {width : Nat} : List (Call width) → List (Call width) → Prop where
  | nil : Corresponding [] []
  | cons {left right : Call width} {ls rs : List (Call width)}
      (head : Related left right) (tail : Corresponding ls rs) : Corresponding (left::ls) (right::rs)

theorem represented_pair {width : Nat} (lane : Bool) (start cap : Nat)
    (lh rh : Word width → Fin cap) (left right : WordHashHeapPut.State width)
    (ln rn : List (WordHashGlobalBuild.Entry width)) (key : Word width) (operation : Operation width)
    (hl : WordHashLazyAPI.Rep lh cap ln (WordHashHeapPut.view start cap left))
    (hr : WordHashLazyAPI.Rep rh cap rn (WordHashHeapPut.view start cap right))
    (hc : WordHashSlotPayload.Coupled
      (WordHashLazyBank.project cap (WordHashHeapPut.view start cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view start cap right))) :
    Related ⟨lane,start,cap,lh,left,key,operation⟩ ⟨lane,start,cap,rh,right,key,operation⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,ln,rn,hl,hr,hc⟩

theorem source_after_put {width : Nat} (lane : Bool) (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol orr : List (WordHashGlobalBuild.Entry width)) (left right : State width)
    (lb rb : WordHashHeapPut.State width) (key value : Word width)
    (hl : WordHashLazyAPI.Rep lo oldCap ol (WordHashHeapPut.view oldStart oldCap (oldState left)))
    (hr : WordHashLazyAPI.Rep ro oldCap orr (WordHashHeapPut.view oldStart oldCap (oldState right)))
    (hc : WordHashSlotPayload.Coupled
      (WordHashLazyBank.project oldCap (WordHashHeapPut.view oldStart oldCap (oldState left)))
      (WordHashLazyBank.project oldCap (WordHashHeapPut.view oldStart oldCap (oldState right))))
    (pl : WordHashHeapPut.put newStart newCap (newState left) ln key value=some lb)
    (pr : WordHashHeapPut.put newStart newCap (newState right) rn key value=some rb)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Related ⟨lane,oldStart,oldCap,lo,oldState (installNew left lb),key,.erase⟩
      ⟨lane,oldStart,oldCap,ro,oldState (installNew right rb),key,.erase⟩ := by
  have lf:=WordHashHeapFrame.put_frame newStart newCap (newState left) lb ln key value (by omega) pl
  have rf:=WordHashHeapFrame.put_frame newStart newCap (newState right) rb rn key value (by omega) pr
  have lv:=congrArg WordHashLazyMigration.Banks.old
    (WordHashHeapMigration.install_new_view oldStart oldCap newStart newCap left lb lf (by omega) hs)
  have rv:=congrArg WordHashLazyMigration.Banks.old
    (WordHashHeapMigration.install_new_view oldStart oldCap newStart newCap right rb rf (by omega) hs)
  change WordHashHeapPut.view oldStart oldCap (oldState (installNew left lb))=
    WordHashHeapPut.view oldStart oldCap (oldState left) at lv
  change WordHashHeapPut.view oldStart oldCap (oldState (installNew right rb))=
    WordHashHeapPut.view oldStart oldCap (oldState right) at rv
  apply represented_pair lane oldStart oldCap lo ro _ _ ol orr key .erase
  · rw [lv];exact hl
  · rw [rv];exact hr
  · rw [lv,rv];exact hc

theorem dual_contexts {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width) (key value : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Corresponding (dual oldLane newLane oldStart oldCap newStart newCap left lo ln key value)
      (dual oldLane newLane oldStart oldCap newStart newCap right ro rn key value) := by
  have first:=represented_pair newLane newStart newCap ln rn (newState left) (newState right) nl nr key (.put value) hl.2.1 hr.2.1 hc.2
  have hp:=(WordHashWordSlotPut.word_put_coupled newStart newStart newCap (newState left) (newState right) ln rn nl nr key value hl.2.1 hr.2.1 hc.2 hn hn).1
  have wl:=WordHashWordPut.refinement newStart newCap left.newHead left.newCount value
    (WordHashWordErase.entry (newState left) (word width (ln key).val) left.newCount key (word width 0)) ln nl hl.2.1 rfl hn
  have wr:=WordHashWordPut.refinement newStart newCap right.newHead right.newCount value
    (WordHashWordErase.entry (newState right) (word width (rn key).val) right.newCount key (word width 0)) rn nr hr.2.1 rfl hn
  have le : WordHashWordPut.value (WordHashWordSlotPut.execute newStart newCap (newState left) ln key value)=
      WordHashHeapPut.put newStart newCap (newState left) ln key value:=wl.1
  have re : WordHashWordPut.value (WordHashWordSlotPut.execute newStart newCap (newState right) rn key value)=
      WordHashHeapPut.put newStart newCap (newState right) rn key value:=wr.1
  unfold dual
  dsimp only
  cases ls : WordHashWordPut.value (WordHashWordSlotPut.execute newStart newCap (newState left) ln key value) with
  | none =>
    cases rs : WordHashWordPut.value (WordHashWordSlotPut.execute newStart newCap (newState right) rn key value) with
    | none => exact .cons first .nil
    | some rb => simp only [ls,rs,Option.isSome_none,Option.isSome_some,Bool.false_eq_true] at hp
  | some lb =>
    cases rs : WordHashWordPut.value (WordHashWordSlotPut.execute newStart newCap (newState right) rn key value) with
    | none => simp only [ls,rs,Option.isSome_none,Option.isSome_some,Bool.true_eq_false] at hp
    | some rb =>
      have second:=source_after_put oldLane oldStart oldCap newStart newCap lo ro ln rn ol orr left right lb rb key value
        hl.1 hr.1 hc.1 (le.symm.trans ls) (re.symm.trans rs) ho hn hs
      exact .cons first (.cons second .nil)

theorem transfer_observed {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (state : State width) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
    (ho : oldStart+7*oldCap<2^width) (hw : 7<2^width) :
    transfer oldLane newLane oldStart oldCap newStart newCap state oldHash newHash=
      match WordHashHeapBank.load state.memory oldStart oldCap state.oldCount state.oldCount with
      | none => []
      | some node => dual oldLane newLane oldStart oldCap newStart newCap state oldHash newHash node.key node.value := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have hload:=WordHashWordRecordLoad.load_refinement oldStart oldCap state.oldHead state.oldCount (WordHashWordTransfer.tailInput state) ho hw
  dsimp only [WordHashWordRecordLoad.expected] at hload
  have hm : (WordHashWordTransfer.tailInput state).memory=state.memory:=rfl
  have hc : (WordHashWordTransfer.tailInput state).packet.cursor=state.oldCount:=rfl
  rw [hm,hc] at hload
  unfold transfer
  cases hl : WordHashHeapBank.load state.memory oldStart oldCap state.oldCount state.oldCount with
  | none =>
    rw [hl] at hload
    dsimp only at hload
    simp only [hload,WordHashWordTransfer.missing,test,evaluate,WordHashScalarLanguage.get,h0,decide_true,ite_true]
  | some node =>
    rw [hl] at hload
    dsimp only at hload
    simp only [hload,WordHashWordTransfer.missing,test,evaluate,WordHashScalarLanguage.get,h0,h1,Nat.one_ne_zero,decide_false,Bool.false_eq_true,ite_false]

theorem transfer_contexts {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Corresponding (transfer oldLane newLane oldStart oldCap newStart newCap left lo ln)
      (transfer oldLane newLane oldStart oldCap newStart newCap right ro rn) := by
  have hw:=hl.1.width_bound
  rw [transfer_observed oldLane newLane oldStart oldCap newStart newCap left lo ln ho (by omega),
    transfer_observed oldLane newLane oldStart oldCap newStart newCap right ro rn ho (by omega)]
  have ht:=WordHashWordSlotTrace.heap_tail_equal oldStart oldStart oldCap (oldState left) (oldState right) lo ro ol orr hl.1 hr.1 hc.1
  cases ll : WordHashHeapBank.load left.memory oldStart oldCap left.oldCount left.oldCount with
  | none =>
    cases rr : WordHashHeapBank.load right.memory oldStart oldCap right.oldCount right.oldCount with
    | none => exact .nil
    | some node => simp only [oldState,ll,rr,Option.map_none,Option.map_some] at ht;cases ht
  | some node =>
    cases rr : WordHashHeapBank.load right.memory oldStart oldCap right.oldCount right.oldCount with
    | none => simp only [oldState,ll,rr,Option.map_none,Option.map_some] at ht;cases ht
    | some other =>
      simp only [oldState,ll,rr,Option.map_some] at ht
      have hp:=Option.some.inj ht
      have hk:=congrArg Prod.fst hp
      have hv:=congrArg Prod.snd hp
      change node.key=other.key at hk
      change node.value=other.value at hv
      simp only [hk,hv]
      exact dual_contexts oldLane newLane oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right other.key other.value hl hr hc ho hn hs

theorem corresponding_append {width : Nat} {ls rs lt rt : List (Call width)}
    (hh : Corresponding ls rs) (ht : Corresponding lt rt) : Corresponding (ls++lt) (rs++rt) := by
  induction hh with
  | nil => exact ht
  | cons head tail ih => exact .cons head ih

theorem batch_contexts {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (remaining : Word width) (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Corresponding (batch oldLane newLane oldStart oldCap newStart newCap lo ln remaining left)
      (batch oldLane newLane oldStart oldCap newStart newCap ro rn remaining right) := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining left right ol nl orr nr with
  | ind n ih =>
    subst n
    have hncount : left.oldCount.val=right.oldCount.val:=hc.1.1
    by_cases hz : remaining.val=0
    · rw [batch,dite_eq_left hz,batch,dite_eq_left hz]
      exact .nil
    · have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
      conv =>
        lhs
        rw [batch,dite_eq_right hz]
      conv =>
        rhs
        rw [batch,dite_eq_right hz]
      by_cases he : left.oldCount.val=0
      · have he' : right.oldCount.val=0:=hncount.symm.trans he
        simp only [he,he',ite_true]
        exact .nil
      · have he' : ¬right.oldCount.val=0:=by omega
        simp only [he,he',ite_false]
        have hh:=transfer_contexts oldLane newLane oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right hl hr hc ho hn hs
        have hp:=WordHashWordPairedSlots.transfer_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right hl hr hc ho hn hs
        obtain ⟨cl,dl,hl',_⟩:=WordHashWordTransfer.preserves oldStart oldCap newStart newCap left lo ln ol nl hl ho hn hs
        obtain ⟨cr,dr,hr',_⟩:=WordHashWordTransfer.preserves oldStart oldCap newStart newCap right ro rn orr nr hr ho hn hs
        have ht:=ih (remaining.val-1) (by omega) (word width (remaining.val-1)) cl dl cr dr
          (WordHashWordTransfer.execute oldStart oldCap newStart newCap left lo ln).state
          (WordHashWordTransfer.execute oldStart oldCap newStart newCap right ro rn).state hl' hr' hp hv
        exact corresponding_append hh ht

theorem erase_contexts {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width) (key : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Corresponding (WordHashWordScheduleCalls.erase oldLane newLane oldStart oldCap newStart newCap left lo ln key)
      (WordHashWordScheduleCalls.erase oldLane newLane oldStart oldCap newStart newCap right ro rn key) := by
  let firstl:=WordHashWordSlotTrace.erase oldStart oldCap (oldState left) lo key
  let firstr:=WordHashWordSlotTrace.erase oldStart oldCap (oldState right) ro key
  have le:=WordHashWordErase.refinement oldStart oldCap left.oldHead left.oldCount
    (WordHashWordErase.entry (oldState left) (word width (lo key).val) left.oldCount key (word width 0)) lo ol hl.1 rfl ho
  have re:=WordHashWordErase.refinement oldStart oldCap right.oldHead right.oldCount
    (WordHashWordErase.entry (oldState right) (word width (ro key).val) right.oldCount key (word width 0)) ro orr hr.1 rfl ho
  have lf : WordHashHeapFrame.Keeps oldStart oldCap left.memory firstl.bank.memory:=by
    have he : firstl.bank=WordHashHeapErase.erase oldStart oldCap (oldState left) lo key:=le.1
    rw [he]
    exact WordHashHeapFrame.erase_frame oldStart oldCap (oldState left) lo key (by omega)
  have rf : WordHashHeapFrame.Keeps oldStart oldCap right.memory firstr.bank.memory:=by
    have he : firstr.bank=WordHashHeapErase.erase oldStart oldCap (oldState right) ro key:=re.1
    rw [he]
    exact WordHashHeapFrame.erase_frame oldStart oldCap (oldState right) ro key (by omega)
  have lv:=congrArg WordHashLazyMigration.Banks.new
    (WordHashHeapMigration.install_old_view oldStart oldCap newStart newCap left firstl.bank lf (by omega) hs)
  have rv:=congrArg WordHashLazyMigration.Banks.new
    (WordHashHeapMigration.install_old_view oldStart oldCap newStart newCap right firstr.bank rf (by omega) hs)
  change WordHashHeapPut.view newStart newCap (newState (WordHashHeapMigration.installOld left firstl.bank))=
    WordHashHeapPut.view newStart newCap (newState left) at lv
  change WordHashHeapPut.view newStart newCap (newState (WordHashHeapMigration.installOld right firstr.bank))=
    WordHashHeapPut.view newStart newCap (newState right) at rv
  have first:=represented_pair oldLane oldStart oldCap lo ro (oldState left) (oldState right) ol orr key .erase hl.1 hr.1 hc.1
  have second : Related
      ⟨newLane,newStart,newCap,ln,newState (WordHashHeapMigration.installOld left firstl.bank),key,.erase⟩
      ⟨newLane,newStart,newCap,rn,newState (WordHashHeapMigration.installOld right firstr.bank),key,.erase⟩:=by
    apply represented_pair newLane newStart newCap ln rn _ _ nl nr key .erase
    · rw [lv];exact hl.2.1
    · rw [rv];exact hr.2.1
    · rw [lv,rv];exact hc.2
  exact .cons first (.cons second .nil)

theorem put_contexts {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width) (key value : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (room : nl.length<newCap)
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Corresponding (WordHashWordScheduleCalls.put oldLane newLane oldStart oldCap newStart newCap left lo ln key value)
      (WordHashWordScheduleCalls.put oldLane newLane oldStart oldCap newStart newCap right ro rn key value) := by
  have lc : left.newCount.val=nl.length:=(WordHashLazyAPI.layout newCap ln nl (view oldStart oldCap newStart newCap left).new hl.2.1).1
  have rc : right.newCount.val=nr.length:=(WordHashLazyAPI.layout newCap rn nr (view oldStart oldCap newStart newCap right).new hr.2.1).1
  have heq : left.newCount.val=right.newCount.val:=hc.2.1
  have room' : nr.length<newCap:=by omega
  obtain ⟨cl,dl,hl',ha,_,_,_⟩:=WordHashWordDual.put_correct oldStart oldCap newStart newCap left lo ln ol nl key value hl room ho hn hs
  obtain ⟨cr,dr,hr',hb,_,_,_⟩:=WordHashWordDual.put_correct oldStart oldCap newStart newCap right ro rn orr nr key value hr room' ho hn hs
  have hp:=(WordHashWordPairedSlots.put_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key value hl hr hc ho hn hs).2
  have hh:=dual_contexts oldLane newLane oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key value hl hr hc ho hn hs
  have ht:=batch_contexts oldLane newLane oldStart oldCap newStart newCap (word width 4) lo ro ln rn cl dl cr dr
    (WordHashWordDual.put oldStart oldCap newStart newCap left lo ln key value).state
    (WordHashWordDual.put oldStart oldCap newStart newCap right ro rn key value).state hl' hr' hp ho hn hs
  simp only [WordHashWordScheduleCalls.put,ha,hb,ite_true]
  exact corresponding_append hh ht

theorem scheduled_erase_contexts {width : Nat} (oldLane newLane : Bool) (oldStart oldCap newStart newCap : Nat)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap)
    (ol nl orr nr : List (WordHashGlobalBuild.Entry width)) (left right : State width) (key : Word width)
    (hl : WordHashLazyMigration.Rep lo ln oldCap newCap ol nl (view oldStart oldCap newStart newCap left))
    (hr : WordHashLazyMigration.Rep ro rn oldCap newCap orr nr (view oldStart oldCap newStart newCap right))
    (hc : WordHashPairedSlots.Paired oldCap newCap (view oldStart oldCap newStart newCap left) (view oldStart oldCap newStart newCap right))
    (ho : oldStart+7*oldCap<2^width) (hn : newStart+7*newCap<2^width)
    (hs : oldStart+7*oldCap≤newStart ∨ newStart+7*newCap≤oldStart) :
    Corresponding (WordHashWordScheduleCalls.scheduledErase oldLane newLane oldStart oldCap newStart newCap left lo ln key)
      (WordHashWordScheduleCalls.scheduledErase oldLane newLane oldStart oldCap newStart newCap right ro rn key) := by
  obtain ⟨cl,dl,hl',_,_,_⟩:=WordHashWordEraseSchedule.correct oldStart oldCap newStart newCap left lo ln ol nl key hl ho hn hs
  obtain ⟨cr,dr,hr',_,_,_⟩:=WordHashWordEraseSchedule.correct oldStart oldCap newStart newCap right ro rn orr nr key hr ho hn hs
  have hp:=WordHashWordPairedSlots.erase_coupled oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key hl hr hc ho hn hs
  have hh:=erase_contexts oldLane newLane oldStart oldCap newStart newCap lo ro ln rn ol nl orr nr left right key hl hr hc ho hn hs
  have ht:=batch_contexts oldLane newLane oldStart oldCap newStart newCap (word width 4) lo ro ln rn cl dl cr dr
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap left lo ln key).state
    (WordHashWordEraseSchedule.erase oldStart oldCap newStart newCap right ro rn key).state hl' hr' hp ho hn hs
  exact corresponding_append hh ht

end DynamicLexBFS.WordHashWordCallContext
