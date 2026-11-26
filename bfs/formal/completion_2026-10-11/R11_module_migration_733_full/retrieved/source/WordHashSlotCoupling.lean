module
public import WordHashSlotPayload

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSlotCoupling
open WordHashLookupPacket WordHashGlobalBuild WordHashSlotPayload

theorem transfer_record {width : Nat} (left right : State width) (hc : Coupled left right)
    (row : Nat) (record : WordHashLookupPacketExec.Record width)
    (hr : (left.data[row]?).getD none=some record) :
    ∃ other,(right.data[row]?).getD none=some other ∧ payload record=payload other := by
  have h:=hc.2.2 row
  simp only [observe,hr,Option.map_some] at h
  cases hs : (right.data[row]?).getD none with
  | none => simp only [hs,Option.map_none] at h;cases h
  | some other =>
    simp only [hs,Option.map_some] at h
    exact ⟨other,rfl,Option.some.inj h⟩

theorem hit_equal {width : Nat} (left right : State width) (leftNames rightNames : List (Entry width))
    (key : Word width) (leftHit rightHit : Option Nat) (hc : Coupled left right)
    (hl : WordHashDenseCompact.ValidHit leftNames left key leftHit)
    (hr : WordHashDenseCompact.ValidHit rightNames right key rightHit)
    (hlk : WordHashArrayKeys.Model left (WordHashArrayKeys.keys leftNames))
    (hrk : WordHashArrayKeys.Model right (WordHashArrayKeys.keys rightNames)) : leftHit=rightHit := by
  cases leftHit with
  | none =>
    cases rightHit with
    | none => rfl
    | some slot =>
      obtain ⟨record,hrecord,hkey⟩:=hr
      have hs : Coupled right left:=⟨hc.1.symm,hc.2.1.symm,fun row=>(hc.2.2 row).symm⟩
      obtain ⟨other,hother,hpayload⟩:=transfer_record right left hs slot record hrecord
      have hk : other.key.val=key.val :=(congrArg (fun entry : Entry width=>entry.1.val) hpayload).symm.trans hkey
      exact False.elim (hl (hk ▸ hlk.present slot other hother))
  | some slot =>
    obtain ⟨record,hrecord,hkey⟩:=hl
    obtain ⟨other,hother,hpayload⟩:=transfer_record left right hc slot record hrecord
    have hk : other.key.val=key.val :=(congrArg (fun entry : Entry width=>entry.1.val) hpayload).symm.trans hkey
    cases rightHit with
    | none => exact False.elim (hr (hk ▸ hrk.present slot other hother))
    | some otherSlot =>
      obtain ⟨last,hlast,hlastkey⟩:=hr
      exact congrArg some (hrk.unique slot otherSlot other last hother hlast (hk.trans hlastkey.symm))

theorem tail_equal {width : Nat} (left right : State width) (hc : Coupled left right) :
    observe left (left.count-1)=observe right (right.count-1) := by
  rw [←hc.1]
  exact hc.2.2 _

theorem plant_coupled {width leftBuckets rightBuckets : Nat}
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (left right : State width) (slot : Nat) (entry : Entry width) (hc : Coupled left right) :
    Coupled (WordHashDenseCompact.plant leftHash left slot entry) (WordHashDenseCompact.plant rightHash right slot entry) := by
  refine ⟨hc.1,?_,?_⟩
  · simpa only [WordHashDenseCompact.plant,Array.size_setIfInBounds] using hc.2.1
  · intro row
    by_cases he : row=slot
    · subst row
      by_cases hi : slot<left.data.size
      · have hr : slot<right.data.size :=by rw [←hc.2.1];exact hi
        simp only [observe,WordHashDenseCompact.plant,Array.getElem?_setIfInBounds_self_of_lt hi,
          Array.getElem?_setIfInBounds_self_of_lt hr,Option.getD_some,Option.map_some,payload]
      · have hl : (WordHashDenseCompact.plant leftHash left slot entry).data.size≤slot :=by
          simp only [WordHashDenseCompact.plant,Array.size_setIfInBounds];omega
        have hr : (WordHashDenseCompact.plant rightHash right slot entry).data.size≤slot :=by
          simp only [WordHashDenseCompact.plant,Array.size_setIfInBounds];rw [←hc.2.1];omega
        simp only [observe,Array.getElem?_eq_none hl,Array.getElem?_eq_none hr,Option.getD_none,Option.map_none]
    · simpa only [observe,WordHashDenseCompact.plant,Array.getElem?_setIfInBounds_ne (Ne.symm he)] using hc.2.2 row

theorem erase_at_coupled {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : State width) (key : Word width)
    (leftHit rightHit : Option Nat) (hc : Coupled left right)
    (hl : Model leftHash capacity leftNames left) (hr : Model rightHash capacity rightNames right)
    (hln : (WordHashArrayKeys.keys leftNames).Nodup) (hrn : (WordHashArrayKeys.keys rightNames).Nodup)
    (hlk : WordHashArrayKeys.Model left (WordHashArrayKeys.keys leftNames))
    (hrk : WordHashArrayKeys.Model right (WordHashArrayKeys.keys rightNames))
    (hlh : WordHashDenseCompact.ValidHit leftNames left key leftHit)
    (hrh : WordHashDenseCompact.ValidHit rightNames right key rightHit) :
    Coupled (WordHashDenseCompact.eraseAt leftHash left key leftHit)
      (WordHashDenseCompact.eraseAt rightHash right key rightHit) := by
  have hhit:=hit_equal left right leftNames rightNames key leftHit rightHit hc hlh hrh hlk hrk
  rw [←hhit] at hrh ⊢
  cases leftHit with
  | none => exact hc
  | some slot =>
    obtain ⟨victim,hvictim,_⟩:=hlh
    have hslot:=WordHashValueInvariant.slot_lt_count width capacity leftBuckets leftHash leftNames left hl slot victim hvictim
    obtain ⟨last,hlast⟩:=WordHashDenseOccupancy.last width capacity leftBuckets leftHash leftNames left hl hln (by omega)
    obtain ⟨other,hother,hpayload⟩:=transfer_record left right hc (left.count-1) last hlast
    rw [hc.1] at hother
    have hkey : last.key=other.key:=congrArg Prod.fst hpayload
    have hvalue : last.value=other.value:=congrArg Prod.snd hpayload
    have leftShape:=WordHashEraseState.initial_shape width capacity leftBuckets leftHash leftNames left hl
    have rightShape:=WordHashEraseState.initial_shape width capacity rightBuckets rightHash rightNames right hr
    have hfirst:=unlink_coupled capacity leftHash rightHash leftNames rightNames left right key hc leftShape rightShape hln hrn hlk hrk
    simp only [WordHashDenseCompact.eraseAt,hlast,hother]
    by_cases hs : slot=left.count-1
    · have hs' : slot=right.count-1 :=by rw [←hc.1];exact hs
      rw [ite_eq_left hs,ite_eq_left hs']
      exact ⟨congrArg (fun n=>n-1) hc.1,hfirst.2⟩
    · have hs' : ¬slot=right.count-1 :=by rw [←hc.1];exact hs
      rw [ite_eq_right hs,ite_eq_right hs']
      have ls:=WordHashEraseState.unlink_shape width capacity leftBuckets leftHash leftNames left key leftShape hln
      have rs:=WordHashEraseState.unlink_shape width capacity rightBuckets rightHash rightNames right key rightShape hrn
      have lk:=WordHashEraseState.unlink_keys width capacity leftBuckets leftHash leftNames left key leftShape hlk
      have rk:=WordHashEraseState.unlink_keys width capacity rightBuckets rightHash rightNames right key rightShape hrk
      have ln:=WordHashDenseCompact.erase_nodup width leftNames key hln
      have rn:=WordHashDenseCompact.erase_nodup width rightNames key hrn
      have hsecond:=unlink_coupled capacity leftHash rightHash (WordHashEraseState.eraseRecords key leftNames)
        (WordHashEraseState.eraseRecords key rightNames) (WordHashEraseState.unlink leftHash left key)
        (WordHashEraseState.unlink rightHash right key) other.key hfirst ls rs ln rn lk rk
      have hplant:=plant_coupled leftHash rightHash _ _ slot (other.key,other.value) hsecond
      have hout : Coupled (WordHashDenseCompact.closeCount (WordHashDenseCompact.plant leftHash
          (WordHashEraseState.unlink leftHash (WordHashEraseState.unlink leftHash left key) other.key) slot (other.key,other.value)) (left.count-1))
        (WordHashDenseCompact.closeCount (WordHashDenseCompact.plant rightHash
          (WordHashEraseState.unlink rightHash (WordHashEraseState.unlink rightHash right key) other.key) slot (other.key,other.value)) (right.count-1)) :=
        ⟨congrArg (fun n=>n-1) hc.1,hplant.2⟩
      simpa only [WordHashDenseCompact.relocate,hkey,hvalue] using hout

theorem add_coupled {width leftBuckets rightBuckets : Nat}
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (left right : State width) (entry : Entry width) (hc : Coupled left right) :
    Coupled (add leftHash left entry) (add rightHash right entry) := by
  have hp:=plant_coupled leftHash rightHash left right left.count entry hc
  have hout : Coupled (WordHashDenseCompact.closeCount (WordHashDenseCompact.plant leftHash left left.count entry) (left.count+1))
      (WordHashDenseCompact.closeCount (WordHashDenseCompact.plant rightHash right left.count entry) (left.count+1)) :=⟨rfl,hp.2⟩
  simpa only [add,WordHashDenseCompact.plant,WordHashDenseCompact.closeCount,hc.1] using hout

end DynamicLexBFS.WordHashSlotCoupling
