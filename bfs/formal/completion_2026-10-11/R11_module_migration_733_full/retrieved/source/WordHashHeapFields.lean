module
public import WordHashHeapSlices

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapFields
open WordHashLookupPacket WordHashArenaSupply

inductive Field where
  | values | owners | directory | data
  deriving DecidableEq

def offset (cap : Nat) : Field → Nat
  | .values => 0
  | .owners => cap
  | .directory => 2*cap
  | .data => 3*cap

def span (cap : Nat) : Field → Nat
  | .data => 4*cap
  | _ => cap

def window {width : Nat} (memory : Word width → Word width) (start cap : Nat) (field : Field) : Array (Word width) :=
  slice memory start (offset cap field) (span cap field)

def read {width : Nat} (memory : Word width → Word width) (start cap : Nat) (field : Field) (index : Nat) : Word width :=
  if index<span cap field then memory (word width (start+offset cap field+index)) else word width 0

def store {width : Nat} (memory : Word width → Word width) (start cap : Nat) (field : Field)
    (index : Nat) (value : Word width) : Word width → Word width :=
  if index<span cap field then WordHashHeapSlices.write memory (word width (start+offset cap field+index)) value else memory

theorem field_end (cap : Nat) (field : Field) : offset cap field+span cap field≤7*cap := by
  cases field <;> simp only [offset,span] <;> omega

theorem fields_separate (cap : Nat) (field other : Field) (hne : other≠field) :
    offset cap field+span cap field≤offset cap other ∨ offset cap other+span cap other≤offset cap field := by
  cases field <;> cases other <;>
    first | exact False.elim (hne rfl) | (simp only [offset,span];omega)

theorem configured_end {width : Nat} (limit cap : Nat) (slot : Bool) (hc : cap≤limit)
    (hw : 14*limit+7<2^width) : WordHashArena.base limit slot+7*cap≤2^width := by
  cases slot <;> simp [WordHashArena.base] <;> omega

theorem read_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat) (field : Field) (index : Nat) :
    read memory start cap field index=WordHashLazyHeads.cell (window memory start cap field) index :=
  (WordHashHeapSlices.cell_slice memory start (offset cap field) (span cap field) index).symm

theorem store_window {width : Nat} (memory : Word width → Word width) (start cap : Nat) (field other : Field)
    (index : Nat) (value : Word width) (hw : start+7*cap≤2^width) :
    window (store memory start cap field index value) start cap other=
      if other=field then (window memory start cap other).setIfInBounds index value else window memory start cap other := by
  have hf:=field_end cap field
  have ho:=field_end cap other
  by_cases hi : index<span cap field
  · rw [store,ite_eq_left hi]
    by_cases he : other=field
    · subst other
      rw [ite_eq_left rfl]
      exact WordHashHeapSlices.slice_write memory start _ _ index value hi (by omega)
    · rw [ite_eq_right he]
      have hs:=fields_separate cap field other he
      exact WordHashHeapSlices.slice_frame memory start _ _ _ value (by omega) (by omega) (by omega)
  · rw [store,ite_eq_right hi]
    by_cases he : other=field
    · subst other
      rw [ite_eq_left rfl]
      have hs : (window memory start cap field).size≤index := by simp only [window,slice,Array.size_ofFn];omega
      exact (Array.setIfInBounds_eq_of_size_le hs).symm
    · rw [ite_eq_right he]

end DynamicLexBFS.WordHashHeapFields
