module
public import WordHashArenaMode

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaCore
open WordHashLookupPacket WordHashArenaMode
open WordHashResizeMode (Edit)

theorem single_result_view {width : Nat} (limit : Nat) (state : State width) (cap : Nat)
    (hash : Word width → Fin cap) (slot : Bool) (hl : state.layout=.single cap hash slot) (stored : WordHashHeapPut.State width) :
    view limit (singleResult state stored)=.single cap hash (WordHashHeapPut.view (WordHashArena.base limit slot) cap stored) := by
  rcases stored with ⟨memory,head,count⟩
  simp only [view,singleResult,hl,singleState]

theorem dual_result_view {width : Nat} (limit : Nat) (state : State width) (oldCap newCap : Nat)
    (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap) (oldSlot newSlot : Bool)
    (hl : state.layout=.active oldCap newCap oldHash newHash oldSlot newSlot) (stored : WordHashHeapMigration.State width) :
    view limit (dualResult state stored)=.active oldCap newCap oldHash newHash
      (WordHashHeapMigration.view (WordHashArena.base limit oldSlot) oldCap (WordHashArena.base limit newSlot) newCap stored) := by
  rcases stored with ⟨memory,oldHead,oldCount,newHead,newCount⟩
  simp only [view,dualResult,hl,dualState]

def core {width : Nat} (limit : Nat) (state : State width) (edit : Edit width) : Bool × State width × Nat :=
  let current:=normalize state
  match current.layout,edit with
  | .single cap hash slot,.put key value =>
    match WordHashHeapPut.put (WordHashArena.base limit slot) cap (singleState current) hash key value with
    | none => (false,current,0)
    | some stored => (true,singleResult current stored,0)
  | .single cap hash slot,.erase key =>
    (true,singleResult current (WordHashHeapErase.erase (WordHashArena.base limit slot) cap (singleState current) hash key),0)
  | .active oldCap newCap oldHash newHash oldSlot newSlot,.put key value =>
    let changed:=WordHashHeapSchedule.scheduledPut (WordHashArena.base limit oldSlot) oldCap
      (WordHashArena.base limit newSlot) newCap (dualState current) oldHash newHash key value
    (changed.1,normalize (dualResult current changed.2.1),changed.2.2)
  | .active oldCap newCap oldHash newHash oldSlot newSlot,.erase key =>
    let changed:=WordHashHeapSchedule.scheduledErase (WordHashArena.base limit oldSlot) oldCap
      (WordHashArena.base limit newSlot) newCap (dualState current) oldHash newHash key
    (true,normalize (dualResult current changed.1),changed.2)

theorem core_view {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state) (edit : Edit width) :
    ((core limit state edit).1,view limit (core limit state edit).2.1,(core limit state edit).2.2)=
      WordHashResizeMode.applyCore (view limit state) edit := by
  unfold core WordHashResizeMode.applyCore
  rw [←normalize_view limit state]
  generalize he : normalize state=current
  have hown : Owned limit current :=by rw [←he];exact normalize_owned limit state ho
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot =>
    let s : State width:=⟨arena,.single cap hash slot,head,count,otherHead,otherCount⟩
    have hc:=hown.2.2
    change 0<cap ∧ (WordHashArena.get arena slot).val=cap ∧ _ at hc
    have hb : cap≤limit :=by have h:=claimed_bound limit arena slot hown.1;rw [hc.2.1] at h;exact h
    have hw:=WordHashHeapFields.configured_end limit cap slot hb hown.2.1
    have hv : view limit s=.single cap hash (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState s)) :=rfl
    rw [hv]
    cases edit with
    | put key value =>
      have hp:=WordHashHeapPut.put_refinement (WordHashArena.base limit slot) cap (singleState s) hash key value hw
      cases hr : WordHashHeapPut.put (WordHashArena.base limit slot) cap (singleState s) hash key value with
      | none =>
        rw [hr] at hp
        have hf : WordHashLazyAPI.put (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState s)) hash key value=none :=hp.symm
        dsimp only [s] at hr
        simp only [hr,hf]
        rfl
      | some stored =>
        rw [hr] at hp
        have hf : WordHashLazyAPI.put (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState s)) hash key value=
            some (WordHashHeapPut.view (WordHashArena.base limit slot) cap stored) :=hp.symm
        dsimp only [s] at hr
        simpa only [hr,hf] using congrArg (fun mode=>(true,mode,(0:Nat))) (single_result_view limit s cap hash slot rfl stored)
    | erase key =>
      rw [single_result_view limit s cap hash slot rfl _,WordHashHeapErase.erase_refinement _ cap (singleState s) hash key hw]
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    let s : State width:=⟨arena,.active oldCap newCap oldHash newHash oldSlot newSlot,head,count,otherHead,otherCount⟩
    have hc:=hown.2.2
    change 0<oldCap ∧ 0<newCap ∧ oldSlot≠newSlot ∧ (WordHashArena.get arena oldSlot).val=oldCap ∧ (WordHashArena.get arena newSlot).val=newCap at hc
    have hob : oldCap≤limit :=by have h:=claimed_bound limit arena oldSlot hown.1;rw [hc.2.2.2.1] at h;exact h
    have hnb : newCap≤limit :=by have h:=claimed_bound limit arena newSlot hown.1;rw [hc.2.2.2.2] at h;exact h
    have how:=WordHashHeapFields.configured_end limit oldCap oldSlot hob hown.2.1
    have hnw:=WordHashHeapFields.configured_end limit newCap newSlot hnb hown.2.1
    have hsep:=lane_separation limit oldCap newCap oldSlot newSlot hob hnb hc.2.2.1
    have hv : view limit s=.active oldCap newCap oldHash newHash
        (WordHashHeapMigration.view (WordHashArena.base limit oldSlot) oldCap (WordHashArena.base limit newSlot) newCap (dualState s)) :=rfl
    rw [hv]
    cases edit with
    | put key value =>
      have hp:=WordHashHeapSchedule.scheduled_put_refinement (WordHashArena.base limit oldSlot) oldCap
        (WordHashArena.base limit newSlot) newCap (dualState s) oldHash newHash key value how hnw hsep
      have hr:=congrArg Prod.fst hp
      have hs:=congrArg (fun result=>result.2.1) hp
      have hn:=congrArg (fun result=>result.2.2) hp
      dsimp only at hr hs hn
      simp only []
      rw [normalize_view,dual_result_view limit s oldCap newCap oldHash newHash oldSlot newSlot rfl _,hr,hs,hn]
    | erase key =>
      have hp:=WordHashHeapSchedule.scheduled_erase_refinement (WordHashArena.base limit oldSlot) oldCap
        (WordHashArena.base limit newSlot) newCap (dualState s) oldHash newHash key how hnw hsep
      have hs:=congrArg Prod.fst hp
      have hn:=congrArg Prod.snd hp
      dsimp only at hs hn
      simp only []
      rw [normalize_view,dual_result_view limit s oldCap newCap oldHash newHash oldSlot newSlot rfl _,hs,hn]

theorem core_owned {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state) (edit : Edit width) :
    Owned limit (core limit state edit).2.1 := by
  unfold core
  generalize he : normalize state=current
  have hown : Owned limit current :=by rw [←he];exact normalize_owned limit state ho
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot =>
    cases edit with
    | put key value =>
      simp only []
      split
      · exact hown
      · exact single_result_owned limit _ _ hown
    | erase key => exact single_result_owned limit _ _ hown
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    cases edit <;> exact normalize_owned limit _ (dual_result_owned limit _ _ hown)

theorem core_correct {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit state) contents) (edit : Edit width) :
    Owned limit (core limit state edit).2.1 ∧
      WordHashResizeMode.Valid (view limit (core limit state edit).2.1)
        (if (core limit state edit).1 then WordHashResizeMode.effect contents edit else contents) ∧ (core limit state edit).2.2≤4 := by
  have he:=core_view limit state ho edit
  have hr:=congrArg Prod.fst he
  have hs:=congrArg (fun result=>result.2.1) he
  have hn:=congrArg (fun result=>result.2.2) he
  have hc:=WordHashResizeMode.core_correct (view limit state) contents hv edit
  rw [←hs,←hr] at hc
  rw [←hn] at hc
  exact ⟨core_owned limit state ho edit,hc⟩

end DynamicLexBFS.WordHashArenaCore
