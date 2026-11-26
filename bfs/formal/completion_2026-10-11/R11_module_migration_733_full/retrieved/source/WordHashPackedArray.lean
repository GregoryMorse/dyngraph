module
public import WordHashStoredLookup

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashPackedArray
open WordHashLookupPacket WordHashBucketLookup

def field (width : Nat) : Option (WordHashLookupPacketExec.Record width) → Nat → Word width
  | none,_ => word width 0
  | some _,0 => word width 1
  | some node,1 => node.key
  | some node,2 => node.value
  | some node,3 => node.next
  | some _,_ => word width 0

def cells (width : Nat) : List (Option (WordHashLookupPacketExec.Record width)) → List (Word width)
  | [] => []
  | stored::rest => field width stored 0::field width stored 1::field width stored 2::field width stored 3::cells width rest

def pack (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width))) : Array (Word width) :=
  (cells width data.toList).toArray

theorem length (width : Nat) (slots : List (Option (WordHashLookupPacketExec.Record width))) :
    (cells width slots).length=4*slots.length := by
  induction slots with
  | nil => rfl
  | cons stored rest ih => simp only [cells,List.length_cons,ih];omega

theorem get_cell (width : Nat) (slots : List (Option (WordHashLookupPacketExec.Record width)))
    (index offset : Nat) (ho : offset<4) :
    ((cells width slots)[4*index+offset]?).getD (word width 0)=
      field width (slots[index]?.getD none) offset := by
  induction slots generalizing index with
  | nil => rfl
  | cons stored rest ih =>
    cases index with
    | zero =>
      have hx : offset=0 ∨ offset=1 ∨ offset=2 ∨ offset=3 := by omega
      rcases hx with hx | hx | hx | hx <;> subst offset <;> rfl
    | succ index =>
      have ha : 4*(index+1)+offset=(4*index+offset)+4 := by omega
      simp only [cells,ha,List.getElem?_cons_succ]
      exact ih index

theorem size (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width))) :
    (pack width data).size=4*data.size := by
  simp only [pack,List.size_toArray,length,Array.length_toList]

theorem pack_cell (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (index offset : Nat) (ho : offset<4) :
    ((pack width data)[4*index+offset]?).getD (word width 0)=field width (data[index]?.getD none) offset := by
  simpa only [pack,List.getElem?_toArray,Array.getElem?_toList] using get_cell width data.toList index offset ho

def read (width : Nat) (data : Array (Word width)) (address : Word width) : Option (WordHashLookupPacketExec.Record width) :=
  if address.val=0 ∨ data.size/4<address.val then none else
    let base := (word width (4*(address.val-1))).val
    let tag := (data[base]?).getD (word width 0)
    if tag.val=0 then none else
      some ⟨(data[(word width (base+1)).val]?).getD (word width 0),
        (data[(word width (base+2)).val]?).getD (word width 0),
        (data[(word width (base+3)).val]?).getD (word width 0)⟩

theorem read_pack (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (address : Word width) (hw : 1<2^width) (hc : 4*data.size<2^width) :
    read width (pack width data) address=WordHashLookupArray.read data address := by
  have hzero : (word width 0).val=0 := word_value width 0 (Nat.two_pow_pos width)
  have hone : (word width 1).val=1 := word_value width 1 hw
  by_cases hz : address.val=0
  · simp only [read,hz,true_or,ite_true,WordHashLookupArray.read]
  · by_cases hb : data.size<address.val
    · have hi : data.size≤address.val-1 := by omega
      simp only [read,size,Nat.mul_div_cancel_left _ (by decide : 0<4),hb,or_true,ite_true,
        WordHashLookupArray.read,hz,ite_false,Array.getElem?_eq_none hi,Option.getD_none]
    · have ha : address.val-1<data.size := by omega
      have hi0 : 4*(address.val-1)<2^width := by omega
      have hi1 : 4*(address.val-1)+1<2^width := by omega
      have hi2 : 4*(address.val-1)+2<2^width := by omega
      have hi3 : 4*(address.val-1)+3<2^width := by omega
      simp only [read,size,Nat.mul_div_cancel_left _ (by decide : 0<4),hz,hb,false_or,ite_false,
        word_value width _ hi0,word_value width _ hi1,word_value width _ hi2,word_value width _ hi3,
        WordHashLookupArray.read]
      have h0 := pack_cell width data (address.val-1) 0 (by decide)
      have h1 := pack_cell width data (address.val-1) 1 (by decide)
      have h2 := pack_cell width data (address.val-1) 2 (by decide)
      have h3 := pack_cell width data (address.val-1) 3 (by decide)
      simp only [Nat.add_zero] at h0
      rw [h0,h1,h2,h3]
      cases hs : data[address.val-1]?.getD none with
      | none => simp only [field,hzero,ite_true]
      | some node => simp only [field,hone];rfl

end DynamicLexBFS.WordHashPackedArray
