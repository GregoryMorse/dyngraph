module
public import WordHashHeapFields

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapHeads
open WordHashLookupPacket WordHashHeapFields

def heads {width : Nat} (memory : Word width → Word width) (start cap : Nat) (count : Word width) : WordHashLazyHeads.State width :=
  ⟨window memory start cap .values,window memory start cap .owners,window memory start cap .directory,count⟩

def patch {width : Nat} (state : WordHashLazyHeads.State width) (field : Field) (index : Nat)
    (value : Word width) : WordHashLazyHeads.State width :=
  match field with
  | .values => {state with values:=state.values.setIfInBounds index value}
  | .owners => {state with owners:=state.owners.setIfInBounds index value}
  | .directory => {state with directory:=state.directory.setIfInBounds index value}
  | .data => state

theorem store_heads {width : Nat} (memory : Word width → Word width) (start cap : Nat) (count : Word width)
    (field : Field) (index : Nat) (value : Word width) (hw : start+7*cap≤2^width) :
    heads (store memory start cap field index value) start cap count=patch (heads memory start cap count) field index value := by
  unfold heads
  rw [store_window memory start cap field .values index value hw,
    store_window memory start cap field .owners index value hw,
    store_window memory start cap field .directory index value hw]
  cases field <;> rfl

abbrev Marked {width : Nat} (memory : Word width → Word width) (start cap : Nat) (count key : Word width) : Prop :=
  (read memory start cap .directory key.val).val<count.val ∧
    read memory start cap .owners (read memory start cap .directory key.val).val=key

def readHead {width : Nat} (memory : Word width → Word width) (start cap : Nat) (count key : Word width) : Word width :=
  if Marked memory start cap count key then read memory start cap .values key.val else word width 0

theorem marked_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat) (count key : Word width) :
    Marked memory start cap count key ↔ WordHashLazyHeads.Marked (heads memory start cap count) key := by
  simp only [Marked,WordHashLazyHeads.Marked,heads,read_refinement]

theorem read_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat) (count key : Word width) :
    readHead memory start cap count key=WordHashLazyHeads.read (heads memory start cap count) key := by
  by_cases hm : Marked memory start cap count key
  · have hm':=(marked_refinement memory start cap count key).mp hm
    simp only [readHead,WordHashLazyHeads.read,ite_eq_left hm,ite_eq_left hm']
    exact WordHashHeapFields.read_refinement memory start cap .values key.val
  · have hm' : ¬WordHashLazyHeads.Marked (heads memory start cap count) key :=
      fun h=>hm ((marked_refinement memory start cap count key).mpr h)
    simp only [readHead,WordHashLazyHeads.read,ite_eq_right hm,ite_eq_right hm']

def fresh {width : Nat} (memory : Word width → Word width) (start cap : Nat) (count key value : Word width) :
    (Word width → Word width) × Word width :=
  let valued:=store memory start cap .values key.val value
  let owned:=store valued start cap .owners count.val key
  let directed:=store owned start cap .directory key.val count
  (directed,word width (count.val+1))

theorem fresh_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat)
    (count key value : Word width) (hw : start+7*cap≤2^width) :
    heads (fresh memory start cap count key value).1 start cap (fresh memory start cap count key value).2=
      WordHashLazyHeads.fresh (heads memory start cap count) key value := by
  change {heads (store (store (store memory start cap .values key.val value) start cap .owners count.val key)
      start cap .directory key.val count) start cap count with count:=word width (count.val+1)}=_
  rw [store_heads _ start cap count .directory key.val count hw,
    store_heads _ start cap count .owners count.val key hw,
    store_heads memory start cap count .values key.val value hw]
  rfl

def writeHead {width : Nat} (memory : Word width → Word width) (start cap : Nat) (count key value : Word width) :
    (Word width → Word width) × Word width :=
  if key.val<cap then
    if Marked memory start cap count key then (store memory start cap .values key.val value,count)
    else if count.val<cap then fresh memory start cap count key value else (memory,count)
  else (memory,count)

theorem write_refinement {width : Nat} (memory : Word width → Word width) (start cap : Nat)
    (count key value : Word width) (hw : start+7*cap≤2^width) :
    heads (writeHead memory start cap count key value).1 start cap (writeHead memory start cap count key value).2=
      WordHashLazyHeads.write (heads memory start cap count) key value := by
  have hguard : (key.val<(heads memory start cap count).values.size ∧
      key.val<(heads memory start cap count).directory.size) ↔ key.val<cap := by
    simp only [heads,window,WordHashArenaSupply.slice,Array.size_ofFn,span,and_self]
  have hcount : count.val<(heads memory start cap count).owners.size ↔ count.val<cap := by
    simp only [heads,window,WordHashArenaSupply.slice,Array.size_ofFn,span]
  by_cases hk : key.val<cap
  · have hg:=hguard.mpr hk
    by_cases hm : Marked memory start cap count key
    · have hm':=(marked_refinement memory start cap count key).mp hm
      simp only [writeHead,WordHashLazyHeads.write,ite_eq_left hk,ite_eq_left hg,ite_eq_left hm,ite_eq_left hm']
      exact store_heads memory start cap count .values key.val value hw
    · have hm' : ¬WordHashLazyHeads.Marked (heads memory start cap count) key :=
        fun h=>hm ((marked_refinement memory start cap count key).mpr h)
      by_cases hc : count.val<cap
      · have hc' : (heads memory start cap count).count.val<(heads memory start cap count).owners.size :=hcount.mpr hc
        simp only [writeHead,WordHashLazyHeads.write,ite_eq_left hk,ite_eq_left hg,ite_eq_right hm,ite_eq_right hm',
          ite_eq_left hc,ite_eq_left hc']
        exact fresh_refinement memory start cap count key value hw
      · have hc' : ¬(heads memory start cap count).count.val<(heads memory start cap count).owners.size :=
          fun h=>hc (hcount.mp h)
        simp only [writeHead,WordHashLazyHeads.write,ite_eq_left hk,ite_eq_left hg,ite_eq_right hm,ite_eq_right hm',
          ite_eq_right hc,ite_eq_right hc']
  · have hg : ¬(key.val<(heads memory start cap count).values.size ∧ key.val<(heads memory start cap count).directory.size) :=
      fun h=>hk (hguard.mp h)
    simp only [writeHead,WordHashLazyHeads.write,ite_eq_right hk,ite_eq_right hg]

end DynamicLexBFS.WordHashHeapHeads
