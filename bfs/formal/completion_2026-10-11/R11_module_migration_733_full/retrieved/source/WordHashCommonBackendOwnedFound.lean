module
public import WordHashCommonBackendFoundCounters
public import WordHashCommonBackendOwnedFirstKey

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFound
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)

attribute [local irreducible] WordHashCommonBackendOwnedFirstKey.run
  WordHashCommonBackendOwnedProtectedUnlink.run WordHashCommonBackendOwnedFixed.run
  WordHashCommonBackendOwnedProtectedUnlink.reference WordHashCommonBackendOwnedFixed.reference
  WordHashPhysicalErase.protectedCall WordHashPhysicalErase.plant WordHashPhysicalErase.close

def keySource : Operand := .current (.register (.argument .live))
def firstKey : Operand := .stored (.argument .start)
def secondKey : Operand := .current (.saved .key)
def plantOperation : WordHashCommonBackendOwnedFixed.Operation :=
  .plant (.current (.saved .address)) (.current (.saved .key)) (.current (.saved .value))

def capturedInput {dataWidth : Nat} (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedFirstKey.updated input (physical.core.store.registers (.argument .live))

def firstReference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedProtectedUnlink.reference base false destination firstKey input physical

def tailReference {dataWidth : Nat} (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  if last then WordHashCommonBackendOwnedFixed.reference base destination .close input physical else
    let second:=WordHashCommonBackendOwnedProtectedUnlink.reference base true destination secondKey input physical
    let planted:=WordHashCommonBackendOwnedFixed.reference base destination plantOperation input second
    WordHashCommonBackendOwnedFixed.reference base destination .close input planted

def reference {dataWidth : Nat} (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  let saved:=capturedInput input physical
  tailReference last base destination saved (firstReference base destination saved physical)

theorem reference_core (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference last base destination input physical).core=
      WordHashPhysicalErase.found last base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet physical.core := by
  let saved:=capturedInput input physical
  let first:=firstReference base destination saved physical
  have h1:=WordHashCommonBackendOwnedProtectedUnlink.reference_core dataWidth base false destination firstKey
    (by trivial) saved physical
  have hc1:=WordHashCommonBackendFoundCounters.protected_counters dataWidth base false destination firstKey saved physical
  change first.core=WordHashPhysicalErase.protectedCall false base.val input.limit input.frame destination
    (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
    (physical.core.store.registers (.argument .live)) physical.core at h1
  change value first (headCounter destination)=WordHashPhysicalErase.headCount first.core ∧
    value first (liveCounter destination)=WordHashPhysicalErase.liveCount first.core at hc1
  cases last with
  | true =>
    change (WordHashCommonBackendOwnedFixed.reference base destination .close saved first).core=_
    rw [WordHashCommonBackendOwnedFixed.reference_core dataWidth base destination .close (by trivial) saved first]
    simp only [hc1.1,hc1.2,h1]
    rfl
  | false =>
    let second:=WordHashCommonBackendOwnedProtectedUnlink.reference base true destination secondKey saved first
    let planted:=WordHashCommonBackendOwnedFixed.reference base destination plantOperation saved second
    have h2:=WordHashCommonBackendOwnedProtectedUnlink.reference_core dataWidth base true destination secondKey
      (by trivial) saved first
    have hc2:=WordHashCommonBackendFoundCounters.protected_counters dataWidth base true destination secondKey saved first
    have hp:=WordHashCommonBackendOwnedFixed.reference_core dataWidth base destination plantOperation
      (by exact ⟨True.intro,True.intro,True.intro⟩) saved second
    have hcp:=WordHashCommonBackendFoundCounters.fixed_counters dataWidth base destination plantOperation saved second
    change second.core=WordHashPhysicalErase.protectedCall true base.val input.limit input.frame destination
      (value first (headCounter destination)) (value first (liveCounter destination)) input.packet
      first.core.saved.key first.core at h2
    change value second (headCounter destination)=WordHashPhysicalErase.headCount second.core ∧
      value second (liveCounter destination)=WordHashPhysicalErase.liveCount second.core at hc2
    change planted.core=WordHashPhysicalErase.plant base.val input.limit input.frame destination
      (value second (headCounter destination)) (value second (liveCounter destination)) input.packet
      second.core.saved.address second.core.saved.key second.core.saved.value second.core at hp
    change value planted (headCounter destination)=WordHashPhysicalErase.headCount planted.core ∧
      value planted (liveCounter destination)=WordHashPhysicalErase.liveCount planted.core at hcp
    change (WordHashCommonBackendOwnedFixed.reference base destination .close saved planted).core=_
    rw [WordHashCommonBackendOwnedFixed.reference_core dataWidth base destination .close (by trivial) saved planted]
    simp only [hcp.1,hcp.2,hp,hc2.1,hc2.2,h2,hc1.1,hc1.2,h1]
    rfl

def fixedBound (operation : WordHashCommonBackendOwnedFixed.Operation) : Nat :=
  (174+(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance))+
    (174+WordHashCommonBackendOwnedFixed.bodyBound operation+12)

def tailCharge {dataWidth : Nat} (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  if last then fixedBound .close else
    WordHashCommonBackendOwnedProtectedUnlink.charge base true destination secondKey input physical+
      fixedBound plantOperation+fixedBound .close

def charge {dataWidth : Nat} (last : Bool) (base : Word dataWidth) (destination : Bool)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  let saved:=capturedInput input physical
  6+WordHashCommonBackendOwnedProtectedUnlink.charge base false destination firstKey saved physical+
    tailCharge last base destination saved (firstReference base destination saved physical)+1

def tail (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  if last then WordHashCommonBackendOwnedFixed.run dataWidth destination .close state ready else
    let second:=WordHashCommonBackendOwnedProtectedUnlink.run dataWidth base true destination secondKey state ready hword
    let secondReady:=WordHashCommonBackendOwnedProtectedUnlink.run_ready dataWidth base true destination secondKey state ready hword
    let planted:=WordHashCommonBackendOwnedFixed.run dataWidth destination plantOperation second.1 secondReady
    let plantReady:=WordHashCommonBackendOwnedFixed.run_ready dataWidth destination plantOperation second.1 secondReady
    let closed:=WordHashCommonBackendOwnedFixed.run dataWidth destination .close planted.1 plantReady
    (closed.1,second.2+planted.2+closed.2)

theorem tail_correct_cost (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (tail dataWidth last base destination state ready hword).1.current.control (tailReference last base destination input physical) ∧
    Cache dataWidth (tail dataWidth last base destination state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (tail dataWidth last base destination state ready hword).1 input ∧
    (tail dataWidth last base destination state ready hword).2≤tailCharge last base destination input physical := by
  cases last with
  | true => exact WordHashCommonBackendOwnedFixed.run_correct_cost dataWidth base destination .close state ready input physical h cache owned
  | false =>
    let second:=WordHashCommonBackendOwnedProtectedUnlink.run dataWidth base true destination secondKey state ready hword
    let secondReady:=WordHashCommonBackendOwnedProtectedUnlink.run_ready dataWidth base true destination secondKey state ready hword
    let planted:=WordHashCommonBackendOwnedFixed.run dataWidth destination plantOperation second.1 secondReady
    let plantReady:=WordHashCommonBackendOwnedFixed.run_ready dataWidth destination plantOperation second.1 secondReady
    let secondPhysical:=WordHashCommonBackendOwnedProtectedUnlink.reference base true destination secondKey input physical
    let plantedPhysical:=WordHashCommonBackendOwnedFixed.reference base destination plantOperation input secondPhysical
    have hs:=WordHashCommonBackendOwnedProtectedUnlink.run_correct_cost dataWidth base true destination secondKey
      state ready hword input physical h cache owned
    have hp:=WordHashCommonBackendOwnedFixed.run_correct_cost dataWidth base destination plantOperation second.1 secondReady
      input secondPhysical hs.1 hs.2.1 hs.2.2.1
    have hc:=WordHashCommonBackendOwnedFixed.run_correct_cost dataWidth base destination .close planted.1 plantReady
      input plantedPhysical hp.1 hp.2.1 hp.2.2.1
    exact ⟨hc.1,hc.2.1,hc.2.2.1,Nat.add_le_add (Nat.add_le_add hs.2.2.2.2 hp.2.2.2) hc.2.2.2⟩

theorem tail_ready (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (tail dataWidth last base destination state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=tail_correct_cost dataWidth last base destination state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,input,tailReference last base destination input physical,hp.1,hp.2.2.1⟩

def run (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let captured:=WordHashCommonBackendOwnedFirstKey.run dataWidth keySource state
  let capturedReady:=WordHashCommonBackendOwnedFirstKey.run_ready dataWidth keySource state ready
  let first:=WordHashCommonBackendOwnedProtectedUnlink.run dataWidth base false destination firstKey captured.1 capturedReady hword
  let firstReady:=WordHashCommonBackendOwnedProtectedUnlink.run_ready dataWidth base false destination firstKey captured.1 capturedReady hword
  let finished:=tail dataWidth last base destination first.1 firstReady hword
  (finished.1,captured.2+first.2+finished.2+1)

theorem run_correct_cost (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth last base destination state ready hword).1.current.control (reference last base destination input physical) ∧
    Cache dataWidth (run dataWidth last base destination state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth last base destination state ready hword).1 (capturedInput input physical) ∧
    (run dataWidth last base destination state ready hword).2≤charge last base destination input physical := by
  let captured:=WordHashCommonBackendOwnedFirstKey.run dataWidth keySource state
  let capturedReady:=WordHashCommonBackendOwnedFirstKey.run_ready dataWidth keySource state ready
  let first:=WordHashCommonBackendOwnedProtectedUnlink.run dataWidth base false destination firstKey captured.1 capturedReady hword
  let firstReady:=WordHashCommonBackendOwnedProtectedUnlink.run_ready dataWidth base false destination firstKey captured.1 capturedReady hword
  have hk:=WordHashCommonBackendOwnedFirstKey.run_correct_cost dataWidth keySource state input physical h cache owned
  have hf:=WordHashCommonBackendOwnedProtectedUnlink.run_correct_cost dataWidth base false destination firstKey captured.1 capturedReady hword
    (capturedInput input physical) physical hk.1 hk.2.1 hk.2.2.1
  have ht:=tail_correct_cost dataWidth last base destination first.1 firstReady hword
    (capturedInput input physical) (firstReference base destination (capturedInput input physical) physical) hf.1 hf.2.1 hf.2.2.1
  exact ⟨ht.1,ht.2.1,ht.2.2.1,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hk.2.2.2 hf.2.2.2.2) ht.2.2.2) (Nat.le_refl 1)⟩

theorem run_ready (dataWidth : Nat) (last : Bool) (base : Word dataWidth) (destination : Bool)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth last base destination state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth last base destination state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,capturedInput input physical,reference last base destination input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedFound
