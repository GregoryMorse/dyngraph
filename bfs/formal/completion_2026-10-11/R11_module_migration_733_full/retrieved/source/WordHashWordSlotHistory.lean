module
public import WordHashWordSlotPut

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordSlotHistory
open WordHashLookupPacket WordHashGlobalBuild WordHashSlotPayload
open WordHashResizeMode (Edit)

def step {width : Nat} (start cap : Nat) (state : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) : Edit width → Bool × WordHashHeapPut.State width
  | .put key value =>
    let out:=WordHashWordSlotPut.execute start cap state hash key value
    ((WordHashWordPut.value out).isSome,WordHashWordSlotPut.returned out)
  | .erase key => (true,(WordHashWordSlotTrace.erase start cap state hash key).bank)

theorem step_refinement {width : Nat} (start cap : Nat) (state : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (records : List (Entry width)) (edit : Edit width)
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapPut.view start cap state))
    (hw : start+7*cap<2^width) :
    ((step start cap state hash edit).1,WordHashResizeMode.Mode.single cap hash
        (WordHashHeapPut.view start cap (step start cap state hash edit).2),(0:Nat))=
      WordHashResizeMode.applyCore (.single cap hash (WordHashHeapPut.view start cap state)) edit := by
  cases edit with
  | put key value =>
    have he:=WordHashWordSlotPut.returned_refinement start cap state hash records key value hr hw
    simp only [step,WordHashResizeMode.applyCore,WordHashResizeMode.normalize]
    rw [he.1,he.2]
    cases hp : WordHashLazyAPI.put (WordHashHeapPut.view start cap state) hash key value <;> simp only [Option.isSome_none,Option.isSome_some,Option.getD_none,Option.getD_some]
  | erase key =>
    have he : (WordHashWordSlotTrace.erase start cap state hash key).bank=WordHashHeapErase.erase start cap state hash key :=
      (WordHashWordErase.refinement start cap state.headCount state.liveCount
        (WordHashWordErase.entry state (word width (hash key).val) state.liveCount key (word width 0)) hash records hr rfl hw).1
    simp only [step,WordHashResizeMode.applyCore,WordHashResizeMode.normalize]
    rw [he,WordHashHeapErase.erase_refinement start cap state hash key (by omega)]

theorem step_domain {width : Nat} (start cap : Nat) (state : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (records : List (Entry width)) (edit : Edit width)
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapPut.view start cap state))
    (hw : start+7*cap<2^width) :
    ∃ changed,WordHashLazyAPI.Rep hash cap changed (WordHashHeapPut.view start cap (step start cap state hash edit).2) := by
  have he:=step_refinement start cap state hash records edit hr hw
  have hv : WordHashResizeMode.Valid (.single cap hash (WordHashHeapPut.view start cap state)) (WordHashBoundedMap.view records) :=⟨cap,records,hr,rfl⟩
  have hc:=WordHashResizeMode.core_correct (.single cap hash (WordHashHeapPut.view start cap state)) (WordHashBoundedMap.view records) hv edit
  have hs:=congrArg (fun result=>result.2.1) he
  rw [←hs] at hc
  obtain ⟨capacity,changed,hrep,_⟩:=hc.1
  have hcap:=WordHashWordArenaCore.capacity_eq start cap capacity (step start cap state hash edit).2 hash changed hrep
  subst capacity
  exact ⟨changed,hrep⟩

theorem step_coupled {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (Entry width)) (edit : Edit width)
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right)))
    (hleft : leftStart+7*cap<2^width) (hright : rightStart+7*cap<2^width) :
    (step leftStart cap left leftHash edit).1=(step rightStart cap right rightHash edit).1 ∧
    Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap (step leftStart cap left leftHash edit).2))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap (step rightStart cap right rightHash edit).2)) := by
  cases edit with
  | put key value => exact WordHashWordSlotPut.word_put_coupled leftStart rightStart cap left right leftHash rightHash leftNames rightNames key value hl hr hc hleft hright
  | erase key => exact ⟨rfl,WordHashWordSlotTrace.word_erase_coupled leftStart rightStart cap left right leftHash rightHash leftNames rightNames key hl hr hc hleft hright⟩

def run {width : Nat} (start cap : Nat) (state : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) : List (Edit width) → List Bool × WordHashHeapPut.State width
  | [] => ([],state)
  | edit::rest =>
    let first:=step start cap state hash edit
    let tail:=run start cap first.2 hash rest
    (first.1::tail.1,tail.2)

theorem history {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (Entry width)) (edits : List (Edit width))
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right)))
    (hleft : leftStart+7*cap<2^width) (hright : rightStart+7*cap<2^width) :
    ∃ leftNames' rightNames',
      WordHashLazyAPI.Rep leftHash cap leftNames' (WordHashHeapPut.view leftStart cap (run leftStart cap left leftHash edits).2) ∧
      WordHashLazyAPI.Rep rightHash cap rightNames' (WordHashHeapPut.view rightStart cap (run rightStart cap right rightHash edits).2) ∧
      Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap (run leftStart cap left leftHash edits).2))
        (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap (run rightStart cap right rightHash edits).2)) ∧
      (run leftStart cap left leftHash edits).1=(run rightStart cap right rightHash edits).1 := by
  induction edits generalizing left right leftNames rightNames with
  | nil => exact ⟨leftNames,rightNames,hl,hr,hc,rfl⟩
  | cons edit rest ih =>
    obtain ⟨leftNext,hln⟩:=step_domain leftStart cap left leftHash leftNames edit hl hleft
    obtain ⟨rightNext,hrn⟩:=step_domain rightStart cap right rightHash rightNames edit hr hright
    have hs:=step_coupled leftStart rightStart cap left right leftHash rightHash leftNames rightNames edit hl hr hc hleft hright
    obtain ⟨leftFinal,rightFinal,hlf,hrf,hcf,hreplies⟩:=ih _ _ leftNext rightNext hln hrn hs.2
    refine ⟨leftFinal,rightFinal,hlf,hrf,hcf,?_⟩
    simp only [run,hs.1,hreplies]

theorem history_tail_equal {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (Entry width)) (edits : List (Edit width))
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right)))
    (hleft : leftStart+7*cap<2^width) (hright : rightStart+7*cap<2^width) :
    let l:=(run leftStart cap left leftHash edits).2
    let r:=(run rightStart cap right rightHash edits).2
    (WordHashHeapBank.load l.memory leftStart cap l.liveCount l.liveCount).map payload=
      (WordHashHeapBank.load r.memory rightStart cap r.liveCount r.liveCount).map payload := by
  obtain ⟨leftFinal,rightFinal,hlf,hrf,hcf,_⟩:=history leftStart rightStart cap left right leftHash rightHash leftNames rightNames edits hl hr hc hleft hright
  exact WordHashWordSlotTrace.heap_tail_equal leftStart rightStart cap _ _ leftHash rightHash leftFinal rightFinal hlf hrf hcf

theorem empty_bank_rep {width : Nat} (start cap : Nat) (memory : Word width → Word width)
    (hash : Word width → Fin cap) (hw : 18<2^width) (hp : 5*(cap+1)+1<2^width) :
    WordHashLazyAPI.Rep hash cap [] (WordHashHeapPut.view start cap ⟨memory,word width 0,word width 0⟩) := by
  change WordHashLazyAPI.Rep hash cap [] (WordHashLazyBank.start
    (WordHashHeapFields.window memory start cap .values) (WordHashHeapFields.window memory start cap .owners)
    (WordHashHeapFields.window memory start cap .directory) (WordHashHeapFields.window memory start cap .data))
  apply WordHashLazyAPI.initial cap cap hash
  · simp only [WordHashHeapFields.window,WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
  · simp only [WordHashHeapFields.window,WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
  · simp only [WordHashHeapFields.window,WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
  · simp only [WordHashHeapFields.window,WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
  · omega
  · exact hw
  · exact hp

theorem empty_history_tail_equal {width : Nat} (leftStart rightStart cap : Nat)
    (leftMemory rightMemory : Word width → Word width) (leftHash rightHash : Word width → Fin cap)
    (edits : List (Edit width)) (hw : 18<2^width) (hp : 5*(cap+1)+1<2^width)
    (hleft : leftStart+7*cap<2^width) (hright : rightStart+7*cap<2^width) :
    let l:=(run leftStart cap ⟨leftMemory,word width 0,word width 0⟩ leftHash edits).2
    let r:=(run rightStart cap ⟨rightMemory,word width 0,word width 0⟩ rightHash edits).2
    (WordHashHeapBank.load l.memory leftStart cap l.liveCount l.liveCount).map payload=
      (WordHashHeapBank.load r.memory rightStart cap r.liveCount r.liveCount).map payload := by
  have hl:=empty_bank_rep leftStart cap leftMemory leftHash hw hp
  have hr:=empty_bank_rep rightStart cap rightMemory rightHash hw hp
  have hz:=word_value width 0 (Nat.two_pow_pos width)
  have hc : Coupled
      (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap ⟨leftMemory,word width 0,word width 0⟩))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap ⟨rightMemory,word width 0,word width 0⟩)) :=by
    apply WordHashWordSlotTrace.empty_coupled
    · exact hz
    · exact hz
    · simp only [WordHashHeapPut.view,WordHashHeapBank.project,WordHashHeapFields.window,
        WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]
  exact history_tail_equal leftStart rightStart cap _ _ leftHash rightHash [] [] edits hl hr hc hleft hright

end DynamicLexBFS.WordHashWordSlotHistory
