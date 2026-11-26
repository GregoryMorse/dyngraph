module
public import WordHashArenaSupply

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapSlices
open WordHashLookupPacket WordHashArenaSupply

def write {width : Nat} (memory : Word width → Word width) (pointer value : Word width) : Word width → Word width :=
  fun address=>if address=pointer then value else memory address

theorem cell_slice {width : Nat} (memory : Word width → Word width) (start offset size index : Nat) :
    WordHashLazyHeads.cell (slice memory start offset size) index=
      if index<size then memory (word width (start+offset+index)) else word width 0 := by
  by_cases hi : index<size
  · have hb : index<(slice memory start offset size).size := by simpa only [slice,Array.size_ofFn] using hi
    unfold WordHashLazyHeads.cell
    rw [Array.getElem?_eq_getElem hb]
    simp only [Option.getD_some,slice,Array.getElem_ofFn,ite_eq_left hi]
  · have hb : (slice memory start offset size).size≤index := by simp only [slice,Array.size_ofFn];omega
    simp only [WordHashLazyHeads.cell,Array.getElem?_eq_none hb,Option.getD_none,ite_eq_right hi]

theorem cells_ext {width : Nat} (left right : Array (Word width)) (hs : left.size=right.size)
    (hc : ∀ index,WordHashLazyHeads.cell left index=WordHashLazyHeads.cell right index) : left=right := by
  apply Array.ext hs
  intro index hl hr
  have he:=hc index
  simpa only [WordHashLazyHeads.cell,Array.getElem?_eq_getElem hl,Array.getElem?_eq_getElem hr,Option.getD_some] using he

theorem slice_write {width : Nat} (memory : Word width → Word width) (start offset size index : Nat)
    (value : Word width) (hi : index<size) (hw : start+offset+size≤2^width) :
    slice (write memory (word width (start+offset+index)) value) start offset size=
      (slice memory start offset size).setIfInBounds index value := by
  apply cells_ext
  · simp only [slice,Array.size_ofFn,Array.size_setIfInBounds]
  · intro query
    have hb : index<(slice memory start offset size).size := by simpa only [slice,Array.size_ofFn] using hi
    rw [WordHashLazyHeads.cell_write _ index query value hb,cell_slice,cell_slice]
    by_cases hq : query<size
    · rw [ite_eq_left hq]
      have he : word width (start+offset+query)=word width (start+offset+index) ↔ query=index := by
        constructor
        · intro hp
          have hv:=congrArg Fin.val hp
          rw [word_value width _ (by omega),word_value width _ (by omega)] at hv
          omega
        · intro hp;subst query;rfl
      simp only [write,he,ite_eq_left hq]
    · have hne : query≠index := by omega
      simp only [ite_eq_right hq,ite_eq_right hne]

theorem slice_frame {width : Nat} (memory : Word width → Word width) (start offset size address : Nat)
    (value : Word width) (hw : start+offset+size≤2^width) (ha : address<2^width)
    (haway : address<start+offset ∨ start+offset+size≤address) :
    slice (write memory (word width address) value) start offset size=slice memory start offset size := by
  apply cells_ext
  · simp only [slice,Array.size_ofFn]
  · intro query
    rw [cell_slice,cell_slice]
    by_cases hq : query<size
    · rw [ite_eq_left hq,ite_eq_left hq]
      have hne : word width (start+offset+query)≠word width address := by
        intro he
        have hv:=congrArg Fin.val he
        rw [word_value width _ (by omega),word_value width address ha] at hv
        omega
      exact ite_eq_right hne
    · rw [ite_eq_right hq,ite_eq_right hq]

end DynamicLexBFS.WordHashHeapSlices
