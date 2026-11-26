module
public import WordHashSlotSchedule

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaSlots
open WordHashLookupPacket WordHashArenaMode

def Shape {width : Nat} (limit : Nat) (left right : State width) : Prop :=
  match left.layout,right.layout with
  | .single lc _ ls,.single rc _ rs =>
    lc=rc ∧ ls=rs ∧ WordHashSlotPayload.Coupled
      (WordHashLazyBank.project lc (WordHashHeapPut.view (WordHashArena.base limit ls) lc (singleState left)))
      (WordHashLazyBank.project rc (WordHashHeapPut.view (WordHashArena.base limit rs) rc (singleState right)))
  | .active loc lnc _ _ los lns,.active roc rnc _ _ ros rns =>
    loc=roc ∧ lnc=rnc ∧ los=ros ∧ lns=rns ∧ WordHashPairedSlots.Paired loc lnc
      (WordHashHeapMigration.view (WordHashArena.base limit los) loc (WordHashArena.base limit lns) lnc (dualState left))
      (WordHashHeapMigration.view (WordHashArena.base limit ros) roc (WordHashArena.base limit rns) rnc (dualState right))
  | _,_ => False

def Aligned {width : Nat} (limit : Nat) (left right : State width) : Prop :=
  left.arena.first=right.arena.first ∧ left.arena.second=right.arena.second ∧ Shape limit left right

theorem release_registers {width : Nat} (left right : WordHashArena.State width) (slot : Bool)
    (hf : left.first=right.first) (hs : left.second=right.second) :
    (WordHashArena.release left slot).first=(WordHashArena.release right slot).first ∧
      (WordHashArena.release left slot).second=(WordHashArena.release right slot).second := by
  cases slot <;> simp [WordHashArena.release,WordHashArena.assign,hf,hs]

theorem normalize_aligned {width : Nat} (limit : Nat) (left right : State width)
    (hc : Aligned limit left right) : Aligned limit (normalize left) (normalize right) := by
  have hshape:=hc.2.2
  cases hl : left.layout with
  | single lc lh ls =>
    cases hr : right.layout with
    | single rc rh rs => simpa only [normalize,hl,hr] using hc
    | active roc rnc roh rnh ros rns => simp only [Shape,hl,hr] at hshape
  | active loc lnc lo ln los lns =>
    cases hr : right.layout with
    | single rc rh rs => simp only [Shape,hl,hr] at hshape
    | active roc rnc ro rn ros rns =>
      simp only [Shape,hl,hr] at hshape
      obtain ⟨hcap,hnew,hslot,hnewslot,hpair⟩:=hshape
      subst roc;subst rnc;subst ros;subst rns
      have hcount : left.count.val=right.count.val:=hpair.1.1
      by_cases hz : left.count.val=0
      · have hrz : right.count.val=0 :=by omega
        have hregs:=release_registers left.arena right.arena los hc.1 hc.2.1
        simp only [normalize,hl,hr,hz,hrz,ite_true,Aligned,Shape]
        refine ⟨hregs.1,hregs.2,True.intro,True.intro,?_⟩
        simpa only [singleState,dualState,WordHashHeapMigration.view,WordHashHeapMigration.newState,
          WordHashHeapPut.view,release_memory] using hpair.2
      · have hrz : right.count.val≠0 :=by omega
        simpa only [normalize,hl,hr,hz,hrz,ite_false] using hc

theorem reservation_registers {width : Nat} (limit requested : Nat)
    (left right : WordHashArena.State width) (hf : left.first=right.first) (hs : left.second=right.second) :
    (WordHashArena.reserve limit requested left).map (fun pair=>(pair.1.first,pair.1.second,pair.2))=
      (WordHashArena.reserve limit requested right).map (fun pair=>(pair.1.first,pair.1.second,pair.2)) := by
  by_cases hg : 0<requested ∧ requested≤limit ∧ 14*limit+7<2^width
  · by_cases hfirst : left.first.val=0
    · have hrfirst : right.first.val=0 :=by rw [←hf];exact hfirst
      simp [WordHashArena.reserve,hg,WordHashArena.vacant,hfirst,hrfirst,WordHashArena.assign,hs]
    · have hrfirst : right.first.val≠0 :=by rw [←hf];exact hfirst
      by_cases hsecond : left.second.val=0
      · have hrsecond : right.second.val=0 :=by rw [←hs];exact hsecond
        simp [WordHashArena.reserve,hg,WordHashArena.vacant,hrfirst,hsecond,hrsecond,WordHashArena.assign,hf]
      · have hrsecond : right.second.val≠0 :=by rw [←hs];exact hsecond
        simp [WordHashArena.reserve,hg,WordHashArena.vacant,hfirst,hrfirst,hsecond,hrsecond]
  · simp [WordHashArena.reserve,hg]

theorem initial_aligned {width : Nat} (limit : Nat) (lm rm : Word width → Word width)
    (lh rh : Word width → Fin 4) (hl : 4≤limit) (hw : 14*limit+7<2^width) :
    ∃ left right,WordHashArenaInitialized.initial limit lm lh=some left ∧
      WordHashArenaInitialized.initial limit rm rh=some right ∧ Aligned limit left right ∧
      Owned limit left ∧ Owned limit right ∧
      WordHashResizeMode.Valid (view limit left) (fun _=>none) ∧ WordHashResizeMode.Valid (view limit right) (fun _=>none) ∧
      WordHashCapacity.Budget (view limit left) ∧ WordHashCapacity.Budget (view limit right) := by
  let left : State width:=⟨⟨word width 4,word width 0,lm⟩,.single 4 lh false,word width 0,word width 0,word width 0,word width 0⟩
  let right : State width:=⟨⟨word width 4,word width 0,rm⟩,.single 4 rh false,word width 0,word width 0,word width 0,word width 0⟩
  have hz:=word_value width 0 (Nat.two_pow_pos width)
  have li : WordHashArenaInitialized.initial limit lm lh=some left :=by
    simp [WordHashArenaInitialized.initial,WordHashArenaInitialized.blank,WordHashArena.reserve,
      WordHashArena.vacant,WordHashArena.assign,hz,hl,hw,left]
  have ri : WordHashArenaInitialized.initial limit rm rh=some right :=by
    simp [WordHashArenaInitialized.initial,WordHashArenaInitialized.blank,WordHashArena.reserve,
      WordHashArena.vacant,WordHashArena.assign,hz,hl,hw,right]
  obtain ⟨l,hi,lo,lv,lb⟩:=WordHashArenaInitialized.initial_correct limit lm lh hl hw
  obtain ⟨r,hj,ro,rv,rb⟩:=WordHashArenaInitialized.initial_correct limit rm rh hl hw
  have he : l=left:=Option.some.inj (hi.symm.trans li)
  have hf : r=right:=Option.some.inj (hj.symm.trans ri)
  subst l;subst r
  refine ⟨left,right,li,ri,?_,lo,ro,lv,rv,lb,rb⟩
  refine ⟨rfl,rfl,?_⟩
  change 4=4 ∧ false=false ∧ _
  refine ⟨rfl,rfl,?_⟩
  apply WordHashWordSlotTrace.empty_coupled
  · exact hz
  · exact hz
  · simp only [WordHashHeapPut.view,WordHashHeapBank.project,WordHashHeapFields.window,
      WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]

theorem enter_aligned {width : Nat} (limit cap destination : Nat) (left right : State width)
    (lh rh : Word width → Fin cap) (ln rn : Word width → Fin destination) (slot newSlot : Bool)
    (la ra : WordHashArena.State width)
    (ll : left.layout=.single cap lh slot) (rl : right.layout=.single cap rh slot)
    (ho : Owned limit left) (hr : Owned limit right) (hc : Aligned limit left right)
    (lp : WordHashArena.reserve limit destination left.arena=some (la,newSlot))
    (rp : WordHashArena.reserve limit destination right.arena=some (ra,newSlot)) :
    Aligned limit (WordHashArenaEntry.enter left cap lh slot ⟨destination,ln⟩ la newSlot)
      (WordHashArenaEntry.enter right cap rh slot ⟨destination,rn⟩ ra newSlot) := by
  have hregs:=reservation_registers limit destination left.arena right.arena hc.1 hc.2.1
  rw [lp,rp] at hregs
  have he:=Option.some.inj hregs
  have hf:=congrArg Prod.fst he
  have hs:=congrArg (fun pair=>pair.2.1) he
  have hp:=hc.2.2
  simp only [Shape,ll,rl] at hp
  obtain ⟨_,_,_,_,_,_,_,lm,_⟩:=WordHashArena.reserve_correct limit destination left.arena la newSlot ho.1 lp
  obtain ⟨_,_,_,_,_,_,_,rm,_⟩:=WordHashArena.reserve_correct limit destination right.arena ra newSlot hr.1 rp
  refine ⟨hf,hs,?_⟩
  simp only [Shape,WordHashArenaEntry.enter]
  refine ⟨True.intro,True.intro,True.intro,True.intro,?_,?_⟩
  · simpa only [WordHashArenaEntry.enter,dualState,WordHashHeapMigration.view,WordHashHeapMigration.oldState,
      singleState,WordHashHeapPut.view,lm,rm] using hp.2.2
  · apply WordHashWordSlotTrace.empty_coupled
    · exact word_value width 0 (Nat.two_pow_pos width)
    · exact word_value width 0 (Nat.two_pow_pos width)
    · simp only [WordHashHeapMigration.view,WordHashHeapMigration.newState,dualState,
        WordHashHeapPut.view,WordHashHeapBank.project,WordHashHeapFields.window,
        WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]

theorem single_results_aligned {width : Nat} (limit cap : Nat) (left right : State width)
    (lh rh : Word width → Fin cap) (slot : Bool) (ls rs : WordHashHeapPut.State width)
    (ll : left.layout=.single cap lh slot) (rl : right.layout=.single cap rh slot)
    (hf : left.arena.first=right.arena.first) (hs : left.arena.second=right.arena.second)
    (hp : WordHashSlotPayload.Coupled
      (WordHashLazyBank.project cap (WordHashHeapPut.view (WordHashArena.base limit slot) cap ls))
      (WordHashLazyBank.project cap (WordHashHeapPut.view (WordHashArena.base limit slot) cap rs))) :
    Aligned limit (singleResult left ls) (singleResult right rs) := by
  refine ⟨hf,hs,?_⟩
  simp only [Shape,singleResult,ll,rl]
  exact ⟨True.intro,True.intro,hp⟩

theorem dual_results_aligned {width : Nat} (limit oldCap newCap : Nat) (left right : State width)
    (lo ro : Word width → Fin oldCap) (ln rn : Word width → Fin newCap) (oldSlot newSlot : Bool)
    (ls rs : WordHashHeapMigration.State width)
    (ll : left.layout=.active oldCap newCap lo ln oldSlot newSlot)
    (rl : right.layout=.active oldCap newCap ro rn oldSlot newSlot)
    (hf : left.arena.first=right.arena.first) (hs : left.arena.second=right.arena.second)
    (hp : WordHashPairedSlots.Paired oldCap newCap
      (WordHashHeapMigration.view (WordHashArena.base limit oldSlot) oldCap (WordHashArena.base limit newSlot) newCap ls)
      (WordHashHeapMigration.view (WordHashArena.base limit oldSlot) oldCap (WordHashArena.base limit newSlot) newCap rs)) :
    Aligned limit (dualResult left ls) (dualResult right rs) := by
  refine ⟨hf,hs,?_⟩
  simp only [Shape,dualResult,ll,rl]
  exact ⟨True.intro,True.intro,True.intro,True.intro,hp⟩

end DynamicLexBFS.WordHashArenaSlots
