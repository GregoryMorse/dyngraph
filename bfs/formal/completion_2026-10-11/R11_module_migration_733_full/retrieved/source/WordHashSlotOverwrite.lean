module
public import WordHashWordSlotTrace

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSlotOverwrite
open WordHashLookupPacket WordHashGlobalBuild WordHashSlotPayload

theorem store_coupled {width : Nat} (left right : State width) (slot : Nat)
    (leftRecord rightRecord : WordHashLookupPacketExec.Record width) (hc : Coupled left right)
    (hp : payload leftRecord=payload rightRecord) :
    Coupled {left with data:=left.data.setIfInBounds slot (some leftRecord)}
      {right with data:=right.data.setIfInBounds slot (some rightRecord)} := by
  refine ⟨hc.1,?_,?_⟩
  · simpa only [Array.size_setIfInBounds] using hc.2.1
  · intro row
    by_cases he : row=slot
    · subst row
      by_cases hi : slot<left.data.size
      · have hr : slot<right.data.size :=by rw [←hc.2.1];exact hi
        simp only [observe,Array.getElem?_setIfInBounds_self_of_lt hi,
          Array.getElem?_setIfInBounds_self_of_lt hr,Option.getD_some,Option.map_some]
        exact congrArg some hp
      · have hl : (left.data.setIfInBounds slot (some leftRecord)).size≤slot :=by rw [Array.size_setIfInBounds];omega
        have hr : (right.data.setIfInBounds slot (some rightRecord)).size≤slot :=by rw [Array.size_setIfInBounds,←hc.2.1];omega
        simp only [observe,Array.getElem?_eq_none hl,Array.getElem?_eq_none hr,Option.getD_none,Option.map_none]
    · simpa only [observe,Array.getElem?_setIfInBounds_ne (Ne.symm he)] using hc.2.2 row

theorem tag_zero_iff {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width) (key : Word width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left)
    (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right)) :
    (WordHashLazyBank.lookup left leftHash key).answerTag.val=0 ↔
      (WordHashLazyBank.lookup right rightHash key).answerTag.val=0 := by
  have hh:=WordHashWordSlotTrace.lazy_hit_equal capacity leftHash rightHash leftNames rightNames left right key hl hr hc
  constructor
  · intro hz
    by_cases hn : (WordHashLazyBank.lookup right rightHash key).answerTag.val=0
    · exact hn
    · simp only [WordHashLazyErase.hit,hz,hn,ite_true,ite_false] at hh
      cases hh
  · intro hz
    by_cases hn : (WordHashLazyBank.lookup left leftHash key).answerTag.val=0
    · exact hn
    · simp only [WordHashLazyErase.hit,hz,hn,ite_true,ite_false] at hh
      cases hh

theorem overwrite_coupled {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width) (key value : Word width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left)
    (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right)) :
    Coupled (WordHashLazyBank.project leftBuckets (WordHashLazyOverwrite.overwrite left leftHash key value))
      (WordHashLazyBank.project rightBuckets (WordHashLazyOverwrite.overwrite right rightHash key value)) := by
  have hziff:=tag_zero_iff capacity leftHash rightHash leftNames rightNames left right key hl hr hc
  by_cases hz : (WordHashLazyBank.lookup left leftHash key).answerTag.val=0
  · have hrz:=hziff.mp hz
    simp only [WordHashLazyOverwrite.overwrite,hz,hrz,ite_true]
    exact hc
  · have hrz : (WordHashLazyBank.lookup right rightHash key).answerTag.val≠0 :=by
      intro h;exact hz (hziff.mpr h)
    have hits:=WordHashWordSlotTrace.lazy_hit_equal capacity leftHash rightHash leftNames rightNames left right key hl hr hc
    simp only [WordHashLazyErase.hit,hz,hrz,ite_false] at hits
    have hs:=Option.some.inj hits
    have la : (decode (WordHashLazyBank.lookup left leftHash key)).answer=
        some (WordHashLazyBank.lookup left leftHash key).answer.val :=by simp only [decode,hz,ite_false]
    have ra : (decode (WordHashLazyBank.lookup right rightHash key)).answer=
        some (WordHashLazyBank.lookup right rightHash key).answer.val :=by simp only [decode,hrz,ite_false]
    obtain ⟨lrec,lload,lkey,_,lindex⟩:=WordHashLazyOverwrite.hit_record capacity leftBuckets left leftHash leftNames hl.model hl.data_size
      key value _ la hl.width_bound hl.capacity_bound
    obtain ⟨rrec,rload,rkey,_,rindex⟩:=WordHashLazyOverwrite.hit_record capacity rightBuckets right rightHash rightNames hr.model hr.data_size
      key value _ ra hr.width_bound hr.capacity_bound
    have li:=word_value width ((WordHashLazyBank.lookup left leftHash key).cursor.val-1)
      (by have h:=(WordHashLazyBank.lookup left leftHash key).cursor.isLt;omega)
    have ri:=word_value width ((WordHashLazyBank.lookup right rightHash key).cursor.val-1)
      (by have h:=(WordHashLazyBank.lookup right rightHash key).cursor.isLt;omega)
    simp only [WordHashLazyOverwrite.overwrite,hz,hrz,ite_false,lload,rload]
    rw [WordHashLazyOverwrite.store_project capacity leftBuckets left _ _ hl.data_size hl.model.count_le
        (by rw [li];exact lindex) (by have h:=hl.capacity_bound;omega) (by have h:=hl.width_bound;omega),
      WordHashLazyOverwrite.store_project capacity rightBuckets right _ _ hr.data_size hr.model.count_le
        (by rw [ri];exact rindex) (by have h:=hr.capacity_bound;omega) (by have h:=hr.width_bound;omega),li,ri,hs]
    exact store_coupled _ _ _ {lrec with value:=value} {rrec with value:=value} hc (by simp only [payload,lkey,rkey])

end DynamicLexBFS.WordHashSlotOverwrite
