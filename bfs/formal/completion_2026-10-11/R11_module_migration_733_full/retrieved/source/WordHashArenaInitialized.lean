module
public import WordHashArenaController

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaInitialized
open WordHashLookupPacket WordHashArenaMode
open WordHashArenaController (drive replay)

theorem owned_words {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state) :
    WordHashArena.words state.arena=WordHashBufferFootprint.words (view limit state)+2 := by
  rcases state with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot =>
    have hc:=ho.2.2
    change 0<cap ∧ (WordHashArena.get arena slot).val=cap ∧ (WordHashArena.get arena (!slot)).val=0 at hc
    have hsum : (WordHashArena.get arena slot).val+(WordHashArena.get arena (!slot)).val=arena.first.val+arena.second.val := by
      cases slot <;> simp [WordHashArena.get] <;> omega
    simp only [WordHashArena.words,view,WordHashBufferFootprint.words,WordHashBufferFootprint.bankWords,
      WordHashHeapPut.view,singleState,WordHashHeapBank.project,WordHashHeapHeads.heads,WordHashHeapFields.window,
      WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
    omega
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    have hc:=ho.2.2
    change 0<oldCap ∧ 0<newCap ∧ oldSlot≠newSlot ∧ (WordHashArena.get arena oldSlot).val=oldCap ∧ (WordHashArena.get arena newSlot).val=newCap at hc
    have hsum : (WordHashArena.get arena oldSlot).val+(WordHashArena.get arena newSlot).val=arena.first.val+arena.second.val := by
      have hne:=hc.2.2.1
      cases oldSlot <;> cases newSlot <;>
        first | exact False.elim (hne rfl) | (simp [WordHashArena.get] <;> omega)
    simp only [WordHashArena.words,view,WordHashBufferFootprint.words,WordHashBufferFootprint.bankWords,
      WordHashHeapMigration.view,dualState,WordHashHeapMigration.oldState,WordHashHeapMigration.newState,
      WordHashHeapPut.view,WordHashHeapBank.project,WordHashHeapHeads.heads,WordHashHeapFields.window,
      WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
    omega

theorem claimed_buffer_counter_bound {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state)
    (contents : Nat → Option Nat) (hv : WordHashResizeMode.Valid (view limit state) contents)
    (hb : WordHashCapacity.Budget (view limit state)) :
    WordHashArena.words state.arena+4≤64*(WordHashCapacity.live (view limit state)+2)+6 := by
  have he:=owned_words limit state ho
  have hw:=WordHashBufferFootprint.represented_bound (view limit state) contents hv hb
  omega

def blank {width : Nat} (memory : Word width → Word width) : WordHashArena.State width :=
  ⟨word width 0,word width 0,memory⟩

def initial {width : Nat} (limit : Nat) (memory : Word width → Word width) (hash : Word width → Fin 4) : Option (State width) :=
  match WordHashArena.reserve limit 4 (blank memory) with
  | none => none
  | some (arena,slot) => some ⟨arena,.single 4 hash slot,word width 0,word width 0,word width 0,word width 0⟩

theorem initial_correct {width : Nat} (limit : Nat) (memory : Word width → Word width) (hash : Word width → Fin 4)
    (hl : 4≤limit) (hw : 14*limit+7<2^width) :
    ∃ state,initial limit memory hash=some state ∧ Owned limit state ∧
      WordHashResizeMode.Valid (view limit state) (fun _=>none) ∧ WordHashCapacity.Budget (view limit state) := by
  have hz:=word_value width 0 (Nat.two_pow_pos width)
  have hblank : WordHashArena.Valid limit (blank memory) :=by simp only [WordHashArena.Valid,blank,hz];omega
  have hfree : (blank memory).first.val=0 ∨ (blank memory).second.val=0 :=Or.inl hz
  obtain ⟨arena,slot,hr⟩:=WordHashArena.reserve_available limit 4 (blank memory) ⟨by decide,hl,hw⟩ hfree
  have ha:=WordHashArena.reserve_correct limit 4 (blank memory) arena slot hblank hr
  let state : State width:=⟨arena,.single 4 hash slot,word width 0,word width 0,word width 0,word width 0⟩
  have hother : (!slot)≠slot :=by cases slot <;> decide
  have hclaim : (WordHashArena.get arena (!slot)).val=0 :=by
    rw [ha.2.2.2.2.2.2.1 (!slot) hother]
    cases slot <;> exact hz
  have ho : Owned limit state :=⟨ha.2.2.2.1,hw,by decide,ha.2.2.2.2.2.1,hclaim⟩
  have hrep:=WordHashArenaSupply.reserved_initial limit 4 (blank memory) arena slot hblank hr hash
  have hv : WordHashResizeMode.Valid (view limit state) (fun _=>none) :=by
    refine ⟨4,[],?_,rfl⟩
    change WordHashLazyAPI.Rep hash 4 [] (WordHashHeapBank.project arena.memory (WordHashArena.base limit slot) 4 (word width 0) (word width 0))
    rw [WordHashHeapBank.arena_image]
    exact hrep
  let raw:=WordHashArenaSupply.raw limit arena.memory slot 4 hash
  have hs:=WordHashArenaSupply.raw_sizes limit arena.memory slot 4 hash
  have hb : WordHashCapacity.Budget (view limit state) :=
    WordHashBufferFootprint.initial_budget hash raw.values raw.owners raw.directory raw.data hs.2.2.2
  exact ⟨state,by simp only [initial,hr,state],ho,hv,hb⟩

theorem initialized_history {width : Nat} (limit : Nat) (memory : Word width → Word width) (hash : Word width → Fin 4)
    (hl : 4≤limit) (hw : 14*limit+7<2^width)
    (edits : List (WordHashResizeMode.Edit width × Option (WordHashArenaEntry.Request width))) :
    ∃ state,initial limit memory hash=some state ∧
      let result:=drive limit state edits
      Owned limit result.1 ∧ WordHashResizeMode.Valid (view limit result.1) (replay (fun _=>none) edits result.2) ∧
        WordHashCapacity.Budget (view limit result.1) ∧
        WordHashArena.words result.1.arena+4≤64*(WordHashCapacity.live (view limit result.1)+2)+6 ∧
        result.2.length=edits.length ∧ ∀ reply∈result.2,reply.2≤4 := by
  obtain ⟨state,hi,ho,hv,hb⟩:=initial_correct limit memory hash hl hw
  have hh:=WordHashArenaController.history limit state ho (fun _=>none) hv hb edits
  have hs:=claimed_buffer_counter_bound limit (drive limit state edits).1 hh.1 _ hh.2.1 hh.2.2.1
  exact ⟨state,hi,hh.1,hh.2.1,hh.2.2.1,hs,hh.2.2.2⟩

end DynamicLexBFS.WordHashArenaInitialized
