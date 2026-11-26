module
public import WordHashSlotOverwrite

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordSlotPut
open WordHashLookupPacket WordHashGlobalBuild WordHashSlotPayload

theorem lazy_put_coupled {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width) (key value : Word width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left)
    (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right)) :
    (WordHashLazyAPI.put left leftHash key value).isSome=(WordHashLazyAPI.put right rightHash key value).isSome ∧
    Coupled (WordHashLazyBank.project leftBuckets ((WordHashLazyAPI.put left leftHash key value).getD left))
      (WordHashLazyBank.project rightBuckets ((WordHashLazyAPI.put right rightHash key value).getD right)) := by
  have hziff:=WordHashSlotOverwrite.tag_zero_iff capacity leftHash rightHash leftNames rightNames left right key hl hr hc
  by_cases hz : (WordHashLazyBank.lookup left leftHash key).answerTag.val=0
  · have hrz:=hziff.mp hz
    simp only [WordHashLazyAPI.put,WordHashLazyAPI.answer,decode,hz,hrz,ite_true]
    have ls:=(WordHashLazyAPI.layout capacity leftHash leftNames left hl).2.2
    have rs:=(WordHashLazyAPI.layout capacity rightHash rightNames right hr).2.2
    have hcount : left.count.val=right.count.val:=hc.1
    rw [ls,rs]
    by_cases room : left.count.val<capacity
    · have rr : right.count.val<capacity :=by omega
      simp only [room,rr,ite_true,Option.isSome_some,Option.getD_some]
      refine ⟨?_,WordHashWordSlotTrace.lazy_add_coupled capacity leftHash rightHash leftNames rightNames left right (key,value) hl hr hc room⟩
      first | rfl | exact True.intro
    · have rr : ¬right.count.val<capacity :=by omega
      simp only [room,rr,ite_false,Option.isSome_none,Option.getD_none]
      refine ⟨?_,hc⟩
      first | rfl | exact True.intro
  · have hrz : (WordHashLazyBank.lookup right rightHash key).answerTag.val≠0 :=by intro h;exact hz (hziff.mpr h)
    simp only [WordHashLazyAPI.put,WordHashLazyAPI.answer,decode,hz,hrz,ite_false,Option.isSome_some,Option.getD_some]
    refine ⟨?_,WordHashSlotOverwrite.overwrite_coupled capacity leftHash rightHash leftNames rightNames left right key value hl hr hc⟩
    first | rfl | exact True.intro

def execute {width : Nat} (start cap : Nat) (state : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (key value : Word width) : WordHashWordLookupLoop.Outcome width :=
  WordHashWordPut.execute (WordHashWordFields.environment width start cap state.headCount state.liveCount) value
    (WordHashWordErase.entry state (word width (hash key).val) state.liveCount key (word width 0))

def returned {width : Nat} (out : WordHashWordLookupLoop.Outcome width) : WordHashHeapPut.State width :=
  WordHashWordInsert.result out.machine

theorem returned_refinement {width : Nat} (start cap : Nat) (state : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (records : List (Entry width)) (key value : Word width)
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapPut.view start cap state))
    (hw : start+7*cap<2^width) :
    (WordHashWordPut.value (execute start cap state hash key value)).isSome=
        (WordHashLazyAPI.put (WordHashHeapPut.view start cap state) hash key value).isSome ∧
      WordHashHeapPut.view start cap (returned (execute start cap state hash key value))=
        (WordHashLazyAPI.put (WordHashHeapPut.view start cap state) hash key value).getD (WordHashHeapPut.view start cap state) := by
  have he : WordHashWordPut.value (execute start cap state hash key value)=WordHashHeapPut.put start cap state hash key value :=
    (WordHashWordPut.refinement start cap state.headCount state.liveCount value
      (WordHashWordErase.entry state (word width (hash key).val) state.liveCount key (word width 0)) hash records hr rfl hw).1
  have hp : (WordHashWordPut.value (execute start cap state hash key value)).map (WordHashHeapPut.view start cap)=
      WordHashLazyAPI.put (WordHashHeapPut.view start cap state) hash key value :=by
    rw [he]
    exact WordHashHeapPut.put_refinement start cap state hash key value (by omega)
  cases ha : WordHashWordPut.value (execute start cap state hash key value) with
  | none =>
    have hn : WordHashLazyAPI.put (WordHashHeapPut.view start cap state) hash key value=none :=hp.symm.trans (by rw [ha];rfl)
    have hk : returned (execute start cap state hash key value)=state :=WordHashWordPut.reject_preserves start cap state.headCount state.liveCount value
      (WordHashWordErase.entry state (word width (hash key).val) state.liveCount key (word width 0)) hash records hr rfl hw ha
    rw [hn,hk]
    exact ⟨rfl,rfl⟩
  | some stored =>
    have hn : WordHashLazyAPI.put (WordHashHeapPut.view start cap state) hash key value=some (WordHashHeapPut.view start cap stored) :=hp.symm.trans (by rw [ha];rfl)
    have hk : returned (execute start cap state hash key value)=stored :=WordHashWordDual.accepted_state _ stored ha
    rw [hn,hk]
    exact ⟨rfl,rfl⟩

theorem word_put_coupled {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (Entry width)) (key value : Word width)
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right)))
    (hleft : leftStart+7*cap<2^width) (hright : rightStart+7*cap<2^width) :
    (WordHashWordPut.value (execute leftStart cap left leftHash key value)).isSome=
        (WordHashWordPut.value (execute rightStart cap right rightHash key value)).isSome ∧
      Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap (returned (execute leftStart cap left leftHash key value))))
        (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap (returned (execute rightStart cap right rightHash key value)))) := by
  have le:=returned_refinement leftStart cap left leftHash leftNames key value hl hleft
  have re:=returned_refinement rightStart cap right rightHash rightNames key value hr hright
  have hc':=lazy_put_coupled cap leftHash rightHash leftNames rightNames _ _ key value hl hr hc
  refine ⟨le.1.trans (hc'.1.trans re.1.symm),?_⟩
  rw [le.2,re.2]
  exact hc'.2

end DynamicLexBFS.WordHashWordSlotPut
