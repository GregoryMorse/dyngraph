module
public import WordHashCommonRAM

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonInputMemory
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width heapEnd registerBase decodeLocation)
open WordHashCommonRAM (Memory Typed data)

def typed (cfg : Layout) (store : WordHashFlatCaller.Store cfg.dataWidth) : Typed cfg :=
  {core:={store:=store,scratch:=fun _=>word cfg.dataWidth 0},pc:=word cfg.addressWidth 0}

-- Pointwise input encoding; no traversal or allocated-space bound is asserted.
def memory (cfg : Layout) (store : WordHashFlatCaller.Store cfg.dataWidth) : Memory cfg :=
  fun target=>if h : target.val<heapEnd cfg then data cfg (store.heap ⟨target.val,h⟩)
    else if registerBase cfg≤target.val ∧ target.val<registerBase cfg+79 then
      data cfg (store.registers (decodeLocation (target.val-registerBase cfg)))
    else word (width cfg) 0

theorem heap_read (cfg : Layout) (store : WordHashFlatCaller.Store cfg.dataWidth) (address : Word cfg.dataWidth) :
    memory cfg store (data cfg address)=data cfg (store.heap address) := by
  have inside : (data cfg address).val<heapEnd cfg := address.isLt
  rw [memory,dite_eq_left inside]
  exact congrArg (fun value : Word cfg.dataWidth=>data cfg (store.heap value)) (Fin.ext rfl)

theorem register_read (cfg : Layout) (store : WordHashFlatCaller.Store cfg.dataWidth) (location : WordHashCallerIR.Location) :
    memory cfg store (WordHashCommonLayout.registerAddress cfg location)=data cfg (store.registers location) := by
  have hi:=WordHashCommonLayout.location_bound location
  have noHeap : ¬ (WordHashCommonLayout.registerAddress cfg location).val<heapEnd cfg := by
    rw [WordHashCommonLayout.register_value]
    unfold registerBase WordHashCommonLayout.codeBase heapEnd
    omega
  have inside : registerBase cfg≤(WordHashCommonLayout.registerAddress cfg location).val ∧
      (WordHashCommonLayout.registerAddress cfg location).val<registerBase cfg+79 := by
    rw [WordHashCommonLayout.register_value]
    omega
  rw [memory,dite_eq_right noHeap,ite_eq_left inside,WordHashCommonLayout.register_value,Nat.add_sub_cancel_left,WordHashCommonLayout.location_roundtrip]

theorem past_registers (cfg : Layout) (store : WordHashFlatCaller.Store cfg.dataWidth) (target : Word (width cfg))
    (past : registerBase cfg+79≤target.val) : memory cfg store target=word (width cfg) 0 := by
  have noHeap : ¬ target.val<heapEnd cfg := by
    unfold registerBase WordHashCommonLayout.codeBase heapEnd at *
    omega
  have noRegister : ¬ (registerBase cfg≤target.val ∧ target.val<registerBase cfg+79) := by omega
  rw [memory,dite_eq_right noHeap,ite_eq_right noRegister]

theorem typed_rep (cfg : Layout) (store : WordHashFlatCaller.Store cfg.dataWidth) :
    WordHashCommonRAM.Rep cfg (memory cfg store) (typed cfg store) := by
  constructor
  · exact heap_read cfg store
  · exact register_read cfg store
  · intro index
    have afterRegisters : registerBase cfg+79≤(WordHashCommonLayout.scratchAddress cfg index).val := by
      rw [WordHashCommonLayout.scratch_value]
      unfold WordHashCommonLayout.scratchBase
      omega
    rw [past_registers cfg store _ afterRegisters]
    apply Fin.ext
    simp only [typed,data,WordHashCommonWord.embed,word,Nat.zero_mod]
  · have afterRegisters : registerBase cfg+79≤(WordHashCommonLayout.controlAddress cfg 0).val := by
      rw [WordHashCommonLayout.control_value cfg 0 (by decide)]
      unfold WordHashCommonLayout.controlBase WordHashCommonLayout.scratchBase
      omega
    rw [past_registers cfg store _ afterRegisters]
    apply Fin.ext
    simp only [typed,WordHashCommonRAM.control,WordHashCommonWord.embed,word,Nat.zero_mod]

end DynamicLexBFS.WordHashCommonInputMemory
