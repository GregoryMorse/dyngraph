module
public import WordHashGlobalMetrics

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashPackedWrite
open WordHashLookupPacket WordHashPackedArray

def rawWrite (width : Nat) (data : Array (Word width)) (index : Nat)
    (stored : Option (WordHashLookupPacketExec.Record width)) : Array (Word width) :=
  let tagged := data.setIfInBounds (4*index) (field width stored 0)
  let keyed := tagged.setIfInBounds (4*index+1) (field width stored 1)
  let valued := keyed.setIfInBounds (4*index+2) (field width stored 2)
  valued.setIfInBounds (4*index+3) (field width stored 3)

theorem size (width : Nat) (data : Array (Word width)) (index : Nat)
    (stored : Option (WordHashLookupPacketExec.Record width)) :
    (rawWrite width data index stored).size=data.size := by
  simp only [rawWrite,Array.size_setIfInBounds]

theorem cell (width : Nat) (data : Array (Word width)) (index row offset : Nat)
    (stored : Option (WordHashLookupPacketExec.Record width))
    (hi : 4*index+3<data.size) (ho : offset<4) :
    ((rawWrite width data index stored)[4*row+offset]?).getD (word width 0)=
      if row=index then field width stored offset else (data[4*row+offset]?).getD (word width 0) := by
  by_cases he : row=index
  · subst row
    have hx : offset=0 ∨ offset=1 ∨ offset=2 ∨ offset=3 := by omega
    rcases hx with hx | hx | hx | hx <;> subst offset <;>
      simp only [rawWrite,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,
        Nat.add_zero,ite_true] <;> (repeat' first | split | omega | rfl)
  · have h0 : 4*index≠4*row+offset := by omega
    have h1 : 4*index+1≠4*row+offset := by omega
    have h2 : 4*index+2≠4*row+offset := by omega
    have h3 : 4*index+3≠4*row+offset := by omega
    simp only [rawWrite,Array.getElem?_setIfInBounds_ne h3,Array.getElem?_setIfInBounds_ne h2,
      Array.getElem?_setIfInBounds_ne h1,Array.getElem?_setIfInBounds_ne h0,he,ite_false]

theorem refinement (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (index : Nat) (stored : Option (WordHashLookupPacketExec.Record width)) (hi : index<data.size) :
    rawWrite width (pack width data) index stored=pack width (data.setIfInBounds index stored) := by
  apply Array.ext
  · rw [size,WordHashPackedArray.size,WordHashPackedArray.size,Array.size_setIfInBounds]
  · intro position hp hq
    have he : position=4*(position/4)+position%4 := by omega
    have ho : position%4<4 := by omega
    have hb : 4*index+3<(pack width data).size := by rw [WordHashPackedArray.size];omega
    have hc := cell width (pack width data) index (position/4) (position%4) stored hb ho
    have hr := pack_cell width (data.setIfInBounds index stored) (position/4) (position%4) ho
    rw [←he] at hc hr
    have hleft : ((rawWrite width (pack width data) index stored)[position]?).getD (word width 0)=
        ((pack width (data.setIfInBounds index stored))[position]?).getD (word width 0) := by
      rw [hc,hr]
      by_cases hx : position/4=index
      · simp only [hx,ite_true,Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some]
      · rw [ite_eq_right hx,Array.getElem?_setIfInBounds_ne (Ne.symm hx)]
        have ht := pack_cell width data (position/4) (position%4) ho
        rw [←he] at ht
        exact ht
    simpa only [Array.getElem?_eq_getElem hp,Array.getElem?_eq_getElem hq,Option.getD_some] using hleft

def write (width : Nat) (data : Array (Word width)) (index : Word width)
    (stored : Option (WordHashLookupPacketExec.Record width)) : Array (Word width) :=
  let base := (word width (4*index.val)).val
  let tagged := data.setIfInBounds base (field width stored 0)
  let keyed := tagged.setIfInBounds (word width (base+1)).val (field width stored 1)
  let valued := keyed.setIfInBounds (word width (base+2)).val (field width stored 2)
  valued.setIfInBounds (word width (base+3)).val (field width stored 3)

theorem word_refinement (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (index : Word width) (stored : Option (WordHashLookupPacketExec.Record width))
    (hi : index.val<data.size) (hw : 4*data.size<2^width) :
    write width (pack width data) index stored=pack width (data.setIfInBounds index.val stored) := by
  have h0 : 4*index.val<2^width := by omega
  have h1 : 4*index.val+1<2^width := by omega
  have h2 : 4*index.val+2<2^width := by omega
  have h3 : 4*index.val+3<2^width := by omega
  simp only [write,word_value width _ h0,word_value width _ h1,word_value width _ h2,word_value width _ h3]
  exact refinement width data index.val stored hi

end DynamicLexBFS.WordHashPackedWrite
