module
public import WordHashArenaCore

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaEntry
open WordHashLookupPacket WordHashArenaMode

structure Request (width : Nat) where
  cap : Nat
  hash : Word width → Fin cap

def enter {width : Nat} (state : State width) (cap : Nat) (hash : Word width → Fin cap) (slot : Bool)
    (request : Request width) (arena : WordHashArena.State width) (newSlot : Bool) : State width :=
  {state with arena:=arena,layout:=.active cap request.cap hash request.hash slot newSlot,otherHead:=word width 0,otherCount:=word width 0}

theorem enter_owned {width : Nat} (limit : Nat) (state : State width) (cap : Nat) (hash : Word width → Fin cap)
    (slot : Bool) (hl : state.layout=.single cap hash slot) (ho : Owned limit state)
    (request : Request width) (arena : WordHashArena.State width) (newSlot : Bool)
    (hr : WordHashArena.reserve limit request.cap state.arena=some (arena,newSlot)) :
    Owned limit (enter state cap hash slot request arena newSlot) := by
  have hc:=ho.2.2
  rw [hl] at hc
  change 0<cap ∧ (WordHashArena.get state.arena slot).val=cap ∧ _ at hc
  have ha:=WordHashArena.reserve_correct limit request.cap state.arena arena newSlot ho.1 hr
  have hne : slot≠newSlot := by
    intro he;subst newSlot
    have hz:=ha.2.2.2.2.1
    omega
  refine ⟨ha.2.2.2.1,ho.2.1,hc.1,ha.1,hne,?_,ha.2.2.2.2.2.1⟩
  change (WordHashArena.get arena slot).val=cap
  rw [ha.2.2.2.2.2.2.1 slot hne]
  exact hc.2.1

theorem enter_view {width : Nat} (limit : Nat) (state : State width) (cap : Nat) (hash : Word width → Fin cap)
    (slot : Bool) (request : Request width) (arena : WordHashArena.State width) (newSlot : Bool)
    (hm : arena.memory=state.arena.memory) :
    view limit (enter state cap hash slot request arena newSlot)=.active cap request.cap hash request.hash
      (WordHashLazyMigration.start (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState state))
        (WordHashArenaSupply.raw limit state.arena.memory newSlot request.cap request.hash).values
        (WordHashArenaSupply.raw limit state.arena.memory newSlot request.cap request.hash).owners
        (WordHashArenaSupply.raw limit state.arena.memory newSlot request.cap request.hash).directory
        (WordHashArenaSupply.raw limit state.arena.memory newSlot request.cap request.hash).data) := by
  unfold enter view dualState WordHashHeapMigration.view WordHashHeapMigration.oldState WordHashHeapMigration.newState
  rw [hm]
  rfl

theorem single_capacity {width : Nat} (limit : Nat) (state : State width) (cap : Nat) (slot : Bool) :
    (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState state)).data.size/4=cap := by
  simp only [WordHashHeapPut.view,WordHashHeapBank.project,WordHashHeapFields.window,WordHashArenaSupply.slice,
    Array.size_ofFn,WordHashHeapFields.span,Nat.mul_div_cancel_left _ (by decide : 0<4)]

theorem selected_prepare_view {width : Nat} (limit : Nat) (state : State width) (cap : Nat) (hash : Word width → Fin cap)
    (slot : Bool) (hl : state.layout=.single cap hash slot) (ho : Owned limit state)
    (request : Request width) (arena : WordHashArena.State width) (newSlot : Bool)
    (hr : WordHashArena.reserve limit request.cap state.arena=some (arena,newSlot))
    (ht : WordHashLazySchedule.target state.count.val cap=some request.cap) :
    WordHashResizeController.prepare (view limit state)
      (some (WordHashArenaSupply.raw limit state.arena.memory newSlot request.cap request.hash))=
        some (view limit (normalize (enter state cap hash slot request arena newSlot))) := by
  have ha:=WordHashArena.reserve_correct limit request.cap state.arena arena newSlot ho.1 hr
  let raw:=WordHashArenaSupply.raw limit state.arena.memory newSlot request.cap request.hash
  have hs:=WordHashArenaSupply.raw_sizes limit state.arena.memory newSlot request.cap request.hash
  have hw : 5*(request.cap+1)+1<2^width := by omega
  have hsize:=single_capacity limit state cap slot
  have hcount : (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState state)).count=state.count :=rfl
  have hb : WordHashLazySchedule.begin (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState state))
      raw.values raw.owners raw.directory raw.data=some (WordHashLazyMigration.start
        (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState state)) raw.values raw.owners raw.directory raw.data) := by
    unfold WordHashLazySchedule.begin
    rw [hsize,hcount,ht]
    simp only []
    rw [ite_eq_left ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hw⟩]
  have hv : view limit state=.single cap hash (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState state)) := by
    simp only [view,hl]
  have hn:=normalize_view limit (enter state cap hash slot request arena newSlot)
  rw [enter_view limit state cap hash slot request arena newSlot ha.2.2.2.2.2.2.2.1] at hn
  have hraw : raw.buckets=request.cap :=rfl
  calc
    WordHashResizeController.prepare (view limit state) (some raw)=
        some (WordHashResizeMode.normalize (.active cap request.cap hash request.hash
          (WordHashLazyMigration.start (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState state))
            raw.values raw.owners raw.directory raw.data))) := by
      simp only [WordHashResizeController.prepare,hv,WordHashResizeMode.normalize,hsize,hcount,ht,hraw,ite_true,hb]
      rfl
    _ =some (view limit (normalize (enter state cap hash slot request arena newSlot))) :=congrArg some hn.symm

end DynamicLexBFS.WordHashArenaEntry
