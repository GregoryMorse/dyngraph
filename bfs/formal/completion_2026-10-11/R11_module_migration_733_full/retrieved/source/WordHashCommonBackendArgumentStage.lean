module
public import WordHashCommonBackendIncomingBuild

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendArgumentStage
open WordHashLookupPacket (Word word)
open WordHashCommonBackendMachine (Program execute)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashInteriorUnlinkCost (Source)
open WordHashCommonBackendIngress (State InputRep)

def frame {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) : WordHashFlatControl.Frame dataWidth :=
  WordHashCallerLayout.frameView physical.store.registers .current
def scratch {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) : WordHashLookupPacket.Packet dataWidth :=
  WordHashCallerLayout.packetView physical.store.registers false
def limit {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) : Word dataWidth :=
  physical.store.registers (.argument .live)
def key {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) : Word dataWidth :=
  physical.store.registers (.packet false .value)

def assignment (dataWidth : Nat) (source : Source) (target : WordHashCallerIR.Location) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.source dataWidth source) (WordHashCommonBackendActions.writeRegister dataWidth target)

def assignmentReference {dataWidth : Nat} (source : Source) (target : WordHashCallerIR.Location)
    (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  WordHashPhysicalCaller.write target (WordHashInteriorUnlinkCost.read source (WordHashPhysicalStack.snapshot physical)) physical

theorem assignment_refines (dataWidth : Nat) (source : Source) (target : WordHashCallerIR.Location)
    (state : WordHashCommonBackendMachine.State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (assignment dataWidth source target) state).1 (assignmentReference source target physical) ∧
    Cache dataWidth (execute (assignment dataWidth source target) state).1 ∧
    (execute (assignment dataWidth source target) state).2≤10 := by
  obtain ⟨address,value,hr⟩:=h
  have hs:=WordHashCommonBackendAtomic.source_refines dataWidth source state ⟨physical,address,value⟩ hr cache
  have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth target _ _ hs.1 hs.2
  refine ⟨?_,?_,?_⟩
  · rw [assignment,WordHashCommonBackendMachine.sequence_state]
    exact WordHashCommonBackendCore.full_core dataWidth _ _ hw.1
  · rw [assignment,WordHashCommonBackendMachine.sequence_state]
    exact hw.2
  · have hc:=WordHashCommonBackendAtomic.source_count dataWidth source state
    have ht:=WordHashCommonBackendActions.write_register_count dataWidth target
      (execute (WordHashCommonBackendActions.source dataWidth source) state).1
    rw [assignment,WordHashCommonBackendMachine.sequence_count]
    omega

theorem assignment_address (dataWidth : Nat) (source : Source) (target : WordHashCallerIR.Location)
    (state : WordHashCommonBackendMachine.State dataWidth) :
    (execute (assignment dataWidth source target) state).1.extra .address=state.extra .address := by
  apply WordHashCommonBackendExtraFrame.execute_preserves dataWidth .address (assignment dataWidth source target) _ state
  change WordHashCommonBackendExtraFrame.PreservesExtra .address (WordHashCommonBackendActions.source dataWidth source) ∧
    WordHashCommonBackendExtraFrame.PreservesExtra .address (WordHashCommonBackendActions.writeRegister dataWidth target)
  exact ⟨WordHashCommonBackendExtraFrame.source_preserves_address dataWidth source,
    WordHashCommonBackendExtraFrame.write_preserves_address dataWidth target⟩

def fuelSource (destination : Bool) : Source := .register (.frame .current (if destination then .otherCount else .count))

def program (dataWidth : Nat) (destination : Bool) : Program dataWidth :=
  .sequence (assignment dataWidth (fuelSource destination) (.argument .start))
    (.sequence (assignment dataWidth (.register (.packet false .value)) (.argument .capacity))
      (assignment dataWidth (.literal 0) (.argument .initialized)))

def reference {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  assignmentReference (.literal 0) (.argument .initialized)
    (assignmentReference (.register (.packet false .value)) (.argument .capacity)
      (assignmentReference (fuelSource destination) (.argument .start) physical))

theorem program_refines (dataWidth : Nat) (destination : Bool)
    (state : WordHashCommonBackendMachine.State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (program dataWidth destination) state).1 (reference destination physical) ∧
    Cache dataWidth (execute (program dataWidth destination) state).1 ∧
    (execute (program dataWidth destination) state).2≤30 := by
  have h1:=assignment_refines dataWidth (fuelSource destination) (.argument .start) state physical h cache
  have h2:=assignment_refines dataWidth (.register (.packet false .value)) (.argument .capacity) _ _ h1.1 h1.2.1
  have h3:=assignment_refines dataWidth (.literal 0) (.argument .initialized) _ _ h2.1 h2.2.1
  refine ⟨h3.1,h3.2.1,?_⟩
  have c1:=h1.2.2
  have c2:=h2.2.2
  have c3:=h3.2.2
  change _+(_+_)≤30
  omega

theorem program_address (dataWidth : Nat) (destination : Bool) (state : WordHashCommonBackendMachine.State dataWidth) :
    (execute (program dataWidth destination) state).1.extra .address=state.extra .address := by
  have h1:=assignment_address dataWidth (fuelSource destination) (.argument .start) state
  have h2:=assignment_address dataWidth (.register (.packet false .value)) (.argument .capacity)
    (execute (assignment dataWidth (fuelSource destination) (.argument .start)) state).1
  have h3:=assignment_address dataWidth (.literal 0) (.argument .initialized)
    (execute (assignment dataWidth (.register (.packet false .value)) (.argument .capacity))
      (execute (assignment dataWidth (fuelSource destination) (.argument .start)) state).1).1
  exact h3.trans (h2.trans h1)

def callInput {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalStack.State dataWidth) : WordHashCallerIngress.Input dataWidth :=
  WordHashMaterializedSetup.source (limit physical) (frame physical) physical.store.heap (scratch physical)
    (WordHashControlFrames.live (frame physical) destination) (key physical) (word dataWidth 0)

theorem input_matches {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendIncomingBuild.input (reference destination physical)=callInput destination physical := by
  cases destination <;> rfl

def stage (dataWidth : Nat) (destination : Bool) (state : State dataWidth) : State dataWidth × Nat :=
  let result:=execute (program dataWidth destination) state.backend
  ({state with backend:=result.1},result.2)

attribute [local irreducible] program

theorem stage_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical) (cache : Cache dataWidth state.backend) :
    CoreRep dataWidth (stage dataWidth destination state).1.backend (reference destination physical) ∧
    Cache dataWidth (stage dataWidth destination state).1.backend ∧ (stage dataWidth destination state).2≤30 :=
  program_refines dataWidth destination state.backend physical h cache

def build (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.backend) : WordHashCommonBackendBankState.Live dataWidth × Nat :=
  let staged:=stage dataWidth destination state
  let stagedReady : WordHashCommonBackendCore.Ready dataWidth staged.1.backend := by
    obtain ⟨cache,physical,h⟩:=ready
    have hp:=stage_refines dataWidth destination state physical h cache
    exact ⟨hp.2.1,reference destination physical,hp.1⟩
  let result:=WordHashCommonBackendIncomingBuild.build dataWidth staged.1 stagedReady
  (result.1,staged.2+result.2)

theorem build_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.backend)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.backend physical) (cache : Cache dataWidth state.backend) :
    CoreRep dataWidth (build dataWidth destination state ready).1.val.backend (reference destination physical) ∧
    InputRep (build dataWidth destination state ready).1.val (callInput destination physical) ∧
    (build dataWidth destination state ready).1.val.backend.extra .address=state.backend.extra .address ∧
    (build dataWidth destination state ready).2≤204 := by
  have hp:=stage_refines dataWidth destination state physical h cache
  have hsReady : WordHashCommonBackendCore.Ready dataWidth (stage dataWidth destination state).1.backend :=
    ⟨hp.2.1,reference destination physical,hp.1⟩
  have hb:=WordHashCommonBackendIncomingBuild.build_refines dataWidth (stage dataWidth destination state).1 hsReady
    (reference destination physical) hp.1 hp.2.1
  have hi:=hb.2.1
  rw [input_matches] at hi
  refine ⟨hb.1,hi,?_,Nat.add_le_add hp.2.2 hb.2.2⟩
  exact (WordHashCommonBackendIncomingBuild.profile_address dataWidth WordHashCommonBackendIngress.sources
    (stage dataWidth destination state).1).trans (program_address dataWidth destination state.backend)

end DynamicLexBFS.WordHashCommonBackendArgumentStage
