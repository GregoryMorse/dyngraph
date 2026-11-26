module
public import WordHashScalarArrayPrefixes

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFixedStack
open WordHashLookupPacket

structure State (width : Nat) where
  data : Vector (Word width) 17
  height : Word width
  bounded : height.val≤17

def empty (width : Nat) : State width :=
  ⟨Vector.replicate 17 (word width 0),word width 0,by
    rw [word_value width 0 (Nat.two_pow_pos width)];omega⟩

def view {width : Nat} (state : State width) : List (Word width) :=
  state.data.toList.drop (17-state.height.val)

def push {width : Nat} (state : State width) (value : Word width) : State width :=
  if hh : state.height.val<17 then
    ⟨state.data.set (17-(state.height.val+1)) value (by omega),word width (state.height.val+1),by
      have h := Nat.mod_le (state.height.val+1) (2^width)
      change (state.height.val+1)%(2^width)≤17
      omega⟩
  else state

def pop {width : Nat} (state : State width) : State width :=
  ⟨state.data,word width (state.height.val-1),by
    have h := Nat.mod_le (state.height.val-1) (2^width)
    have hb := state.bounded
    change (state.height.val-1)%(2^width)≤17
    omega⟩

def top {width : Nat} (state : State width) : Word width :=
  if hh : state.height.val=0 then word width 0 else
    state.data[17-state.height.val]'(by have h := state.bounded;omega)

theorem pop_height (width : Nat) (state : State width) : (pop state).height.val=state.height.val-1 := by
  have hb : state.height.val-1<2^width := by have h := state.height.isLt;omega
  exact word_value width _ hb

theorem empty_view (width : Nat) : view (empty width)=[] := by
  simp only [view,empty,word_value width 0 (Nat.two_pow_pos width)]
  apply List.drop_eq_nil_of_le
  simp only [Vector.length_toList,Nat.le_refl]

theorem view_length (width : Nat) (state : State width) : (view state).length=state.height.val := by
  simp only [view,List.length_drop,Vector.length_toList]
  have h := state.bounded
  omega

theorem push_view (width : Nat) (state : State width) (value : Word width)
    (hw : 18<2^width) (hh : state.height.val<17) : view (push state value)=value::view state := by
  have hb : state.height.val+1<2^width := by omega
  simp only [push,hh,dite_eq_left,view,word_value width _ hb,Vector.toList_set,List.drop_set,
    Nat.lt_irrefl,ite_false,Nat.sub_self]
  have hi : 17-(state.height.val+1)<state.data.toList.length := by
    rw [Vector.length_toList];omega
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.set_cons_zero]
  have he : 17-(state.height.val+1)+1=17-state.height.val := by omega
  rw [he]

theorem pop_view (width : Nat) (state : State width) : view (pop state)=(view state).tail := by
  have hb : state.height.val-1<2^width := by have h := state.height.isLt;omega
  simp only [pop,view,word_value width _ hb,List.tail_drop]
  by_cases hz : state.height.val=0
  · simp only [hz,Nat.zero_sub,Nat.sub_zero]
    rw [List.drop_eq_nil_of_le (by rw [Vector.length_toList];omega),
      List.drop_eq_nil_of_le (by rw [Vector.length_toList];omega)]
  · have hh := state.bounded
    have he : 17-(state.height.val-1)=17-state.height.val+1 := by omega
    rw [he]

theorem top_view (width : Nat) (state : State width) : top state=(view state).head?.getD (word width 0) := by
  by_cases hz : state.height.val=0
  · simp only [top,hz,dite_eq_left,view,Nat.sub_zero]
    rw [List.drop_eq_nil_of_le (by rw [Vector.length_toList];omega)]
    rfl
  · have hi : 17-state.height.val<state.data.toList.length := by
      have hh := state.bounded;rw [Vector.length_toList];omega
    simp only [top,hz,dite_false,view]
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.head?_cons,Option.getD_some,Vector.getElem_toList]

theorem fixed_slots (width : Nat) (state : State width) : state.data.toArray.size+1=18 := by
  simp only [Vector.size_toArray]

end DynamicLexBFS.WordHashFixedStack
