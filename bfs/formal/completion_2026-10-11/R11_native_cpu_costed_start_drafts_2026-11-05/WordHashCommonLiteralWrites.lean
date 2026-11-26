module
public import WordHashCommonBackendCPUStorage

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonLiteralWrites
open WordHashCommonLayout (Layout width)
open WordHashLookupPacket (Word)
open WordHashCommonPrimitive (Machine Program)

def single (cfg : Layout) (location value : Word (width cfg)) : Program cfg :=
  WordHashCommonPrimitive.block [.literal .x location,.literal .y value,.store .x .y]

def program {α : Type} (cfg : Layout) (location value : α→Word (width cfg)) : List α→Program cfg
  | [] => .skip
  | key::rest => .sequence (single cfg (location key) (value key)) (program cfg location value rest)

def run {α : Type} (cfg : Layout) (location value : α→Word (width cfg)) (keys : List α) (state : Machine cfg) :=
  WordHashCommonPrimitive.run (program cfg location value keys) state

def charge {α : Type} (cfg : Layout) (location value : α→Word (width cfg)) (keys : List α) (state : Machine cfg) :=
  (WordHashCommonPrimitive.execute (program cfg location value keys) state).2.length

theorem single_memory (cfg : Layout) (location value : Word (width cfg)) (state : Machine cfg) :
    (WordHashCommonPrimitive.run (single cfg location value) state).memory=WordHashCommonRAM.write state.memory location value := rfl

theorem single_count (cfg : Layout) (location value : Word (width cfg)) (state : Machine cfg) :
    (WordHashCommonPrimitive.execute (single cfg location value) state).2.length=3 := rfl

theorem memory {α : Type} [DecidableEq α] (cfg : Layout) (location value : α→Word (width cfg)) (keys : List α) (state : Machine cfg) :
    (run cfg location value keys state).memory=(WordHashCommonBackendCPUStorage.fill location value keys state.memory).1 := by
  induction keys generalizing state with
  | nil => rfl
  | cons key rest ih =>
    change (run cfg location value rest (WordHashCommonPrimitive.run (single cfg (location key) (value key)) state)).memory=_
    rw [ih,single_memory]
    rfl

theorem charge_exact {α : Type} (cfg : Layout) (location value : α→Word (width cfg)) (keys : List α) (state : Machine cfg) :
    charge cfg location value keys state=3*keys.length := by
  induction keys generalizing state with
  | nil => rfl
  | cons key rest ih =>
    change ((WordHashCommonPrimitive.execute (single cfg (location key) (value key)) state).2++
      (WordHashCommonPrimitive.execute (program cfg location value rest) (WordHashCommonPrimitive.execute (single cfg (location key) (value key)) state).1).2).length=3*(key::rest).length
    rw [List.length_append,single_count]
    change 3+charge cfg location value rest _=3*(key::rest).length
    rw [ih,List.length_cons]
    omega

end DynamicLexBFS.WordHashCommonLiteralWrites
