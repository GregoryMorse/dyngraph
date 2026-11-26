module
public import WordHashWordEraseCollision
public import WordHashWordBatchSites

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordBankCalls
open WordHashLookupPacket WordHashWordFields

inductive Operation (width : Nat) where
  | put (value : Word width)
  | erase

structure Call (width : Nat) where
  lane : Bool
  start : Nat
  cap : Nat
  hash : Word width → Fin cap
  bank : WordHashHeapPut.State width
  key : Word width
  operation : Operation width

def input {width : Nat} (call : Call width) : WordHashWordProgram.Machine width :=
  WordHashWordErase.entry call.bank (word width (call.hash call.key).val)
    call.bank.liveCount call.key (word width 0)

def work {width : Nat} (call : Call width) : Nat :=
  match call.operation with
  | .put value => (WordHashWordSlotPut.execute call.start call.cap call.bank call.hash call.key value).work
  | .erase => (WordHashWordSlotTrace.erase call.start call.cap call.bank call.hash call.key).work

def expand {width : Nat} (call : Call width) : List (WordHashWordEraseSites.Event width) :=
  match call.operation with
  | .put value => [⟨⟨.put,call.key⟩,(WordHashWordSlotPut.execute call.start call.cap call.bank call.hash call.key value).work⟩]
  | .erase => WordHashWordEraseSites.events call.start call.cap call.bank.headCount call.bank.liveCount call.hash (input call)

theorem erase_charge_le {width : Nat} (start cap : Nat) (initialized live : Word width)
    (hash : Word width → Fin cap) (state : WordHashWordProgram.Machine width) :
    WordHashWordEraseSites.charge (WordHashWordEraseSites.events start cap initialized live hash state) ≤
      (WordHashWordErase.execute start cap initialized live hash state).work := by
  unfold WordHashWordEraseSites.events WordHashWordErase.execute
  dsimp only
  split
  · simp_all only [WordHashWordEraseSites.charge,List.map,List.sum_cons,List.sum_nil]
    omega
  · split
    · simp_all only [WordHashWordEraseSites.charge,List.map,List.sum_cons,List.sum_nil]
      omega
    · split <;> simp_all only [WordHashWordEraseSites.charge,List.map,List.sum_cons,List.sum_nil] <;> omega

theorem expand_charge_le {width : Nat} (call : Call width) :
    WordHashWordEraseSites.charge (expand call) ≤ work call := by
  cases ho : call.operation with
  | put value => simp only [expand,work,ho,WordHashWordEraseSites.charge,List.map,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.le_refl]
  | erase =>
    simpa only [expand,work,ho,WordHashWordSlotTrace.erase,input] using
      erase_charge_le call.start call.cap call.bank.headCount call.bank.liveCount call.hash (input call)

theorem expand_nonempty {width : Nat} (call : Call width) : 1 ≤ (expand call).length := by
  cases ho : call.operation with
  | put value => simp only [expand,ho,List.length_cons,List.length_nil,Nat.le_refl]
  | erase =>
    unfold expand
    rw [ho]
    unfold WordHashWordEraseSites.events
    dsimp only
    split
    · change 1≤1;decide
    · split
      · change 1≤1;decide
      · split
        · change 1≤2;decide
        · change 1≤4;decide

def flatten {width : Nat} (calls : List (Call width)) : List (WordHashWordEraseSites.Event width) :=
  calls.flatMap expand

def charge {width : Nat} (calls : List (Call width)) : Nat := (calls.map work).sum

theorem flatten_charge_le {width : Nat} (calls : List (Call width)) :
    WordHashWordEraseSites.charge (flatten calls) ≤ charge calls := by
  induction calls with
  | nil => exact Nat.le_refl 0
  | cons call rest ih =>
    have hc:=expand_charge_le call
    simpa only [flatten,List.flatMap_cons,WordHashWordBatchSites.charge_append,charge,List.map_cons,List.sum_cons] using Nat.add_le_add hc ih

theorem flatten_length {width : Nat} (calls : List (Call width)) : calls.length ≤ (flatten calls).length := by
  induction calls with
  | nil => exact Nat.le_refl 0
  | cons call rest ih =>
    have hc:=expand_nonempty call
    simp only [flatten,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem transport_bounds {width : Nat} (calls : List (Call width))
    (events : List (WordHashWordEraseSites.Event width)) (actual overhead count : Nat)
    (he : flatten calls=events)
    (hw : actual≤overhead+WordHashWordEraseSites.charge events) (hn : events.length≤count) :
    actual≤overhead+charge calls ∧ calls.length≤count := by
  have hc:=flatten_charge_le calls
  have hl:=flatten_length calls
  rw [he] at hc hl
  exact ⟨by omega,by omega⟩

end DynamicLexBFS.WordHashWordBankCalls
