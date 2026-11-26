module
public import WordHashCommonBackendOwnedRefresh
public import WordHashCommonBackendOwnedUnlink
public import WordHashCommonBackendRetainedBinding

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedEraseUnlink
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedRefresh.run WordHashCommonBackendOwnedUnlink.run

def Stable : Operand→Prop
  | .current (.register _) => False
  | _ => True

theorem stable_meaning (dataWidth : Nat) (destination : Bool) (key : Operand) (stable : Stable key)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    meaning key input (WordHashCommonBackendOwnedRefresh.reference destination input physical)=meaning key input physical := by
  cases key with
  | stored source => rfl
  | counter counter => rfl
  | current source =>
    cases source with
    | register location => exact False.elim stable
    | saved field => cases field <;> rfl
    | cursor => rfl
    | literal literal => rfl

theorem selected_after_refresh (dataWidth : Nat) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    selectedFrame destination input (WordHashCommonBackendOwnedRefresh.reference destination input physical)=
      selectedFrame destination input physical := by
  cases destination <;> rfl

theorem refresh_frame (dataWidth : Nat) (destination : Bool) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) :
    (WordHashFlatABI.view (WordHashPhysicalBank.refresh input.frame destination
      (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet physical.core).store).frame=
      selectedFrame destination input physical := by
  rw [WordHashCommonBackendRetainedBinding.refresh_store]
  change WordHashInteriorPorts.refresh input.frame destination
    ⟨physical.core.store.heap,value physical (headCounter destination),value physical (liveCounter destination)⟩ input.packet=_
  rw [WordHashInteriorPorts.refresh_equal,WordHashMaterializedBank.refresh_erasure]
  exact (WordHashABIBank.refresh_refinement input.frame destination _ input.packet).1

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedUnlink.reference base destination key input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical)

theorem reference_core (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference base destination key input physical).core=
      WordHashPhysicalErase.unlink base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination))
        input.packet (meaning key input physical) physical.core := by
  unfold reference WordHashCommonBackendOwnedUnlink.reference
  rw [WordHashCommonBackendCounterResult.reference_core,selected_after_refresh,
    stable_meaning dataWidth destination key stable input physical]
  unfold WordHashPhysicalErase.unlink
  dsimp only
  rw [refresh_frame]
  rfl

def charge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  (174+(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance))+
    WordHashCommonBackendOwnedUnlink.charge base destination key input
      (WordHashCommonBackendOwnedRefresh.reference destination input physical)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let refreshed:=WordHashCommonBackendOwnedRefresh.run dataWidth destination state ready
  let removed:=WordHashCommonBackendOwnedUnlink.run dataWidth base destination key refreshed.1
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth destination state ready) hword
  (removed.1,refreshed.2+removed.2)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth base destination key state ready hword).1.current.control (reference base destination key input physical) ∧
    Cache dataWidth (run dataWidth base destination key state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base destination key state ready hword).1 input ∧
    (run dataWidth base destination key state ready hword).1.current.control.bank.depth=WordHashCommonRAM.data
      (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (run dataWidth base destination key state ready hword).2≤charge base destination key input physical := by
  have hr:=WordHashCommonBackendOwnedRefresh.run_correct_cost dataWidth destination state ready input physical h cache owned
  have hu:=WordHashCommonBackendOwnedUnlink.run_correct_cost dataWidth base destination key
    (WordHashCommonBackendOwnedRefresh.run dataWidth destination state ready).1
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth destination state ready) hword input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical) hr.1 hr.2.1 hr.2.2.1
  exact ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,Nat.add_le_add hr.2.2.2 hu.2.2.2.2⟩

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base destination key state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base destination key state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,input,reference base destination key input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedEraseUnlink
