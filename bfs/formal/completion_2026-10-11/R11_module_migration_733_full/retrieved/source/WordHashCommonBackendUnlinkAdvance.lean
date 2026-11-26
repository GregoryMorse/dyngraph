module
public import WordHashCommonBackendDepth

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkAdvance
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendLookupControl (tag)

def Matches (dataWidth : Nat) (state : State dataWidth) : WordHashUnlinkMachine.Decision dataWidth → Prop
  | .halt physical => CoreRep dataWidth state physical ∧ state.machine.core.registers .tag=word (width (layout dataWidth budget)) 0
  | .more physical => CoreRep dataWidth state physical ∧ state.machine.core.registers .tag=word (width (layout dataWidth budget)) 1

def advance (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) : State dataWidth × Nat :=
  let fueled:=WordHashCommonBackendGuard.profile dataWidth (.argument .initialized) 0 .equal state
  if fueled.1.2 then
    let done:=tag dataWidth 0 fueled.1.1
    (done.1,fueled.2+done.2)
  else
    let nullable:=WordHashCommonBackendGuard.profile dataWidth (.packet false .cursor) 0 .equal fueled.1.1
    if nullable.1.2 then
      let done:=tag dataWidth 0 nullable.1.1
      (done.1,fueled.2+nullable.2+done.2)
    else
      let loaded:=execute (.callback (.kernel .recordLoad)) nullable.1.1
      let missing:=WordHashCommonBackendGuard.profile dataWidth (.packet false .nodeTag) 0 .equal loaded.1
      if missing.1.2 then
        let done:=tag dataWidth 0 missing.1.1
        (done.1,fueled.2+nullable.2+loaded.2+missing.2+done.2)
      else
        let matched:=WordHashCommonBackendPairGuard.profile dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal missing.1.1
        if matched.1.2 then
          let cleared:=execute (.callback (.kernel .unlinkClear)) matched.1.1
          let done:=tag dataWidth 0 cleared.1
          (done.1,fueled.2+nullable.2+loaded.2+missing.2+matched.2+cleared.2+done.2)
        else
          let continued:=execute (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base) matched.1.1
          let again:=tag dataWidth 1 continued.1
          (again.1,fueled.2+nullable.2+loaded.2+missing.2+matched.2+continued.2+again.2)

theorem zero_guard (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    (WordHashCommonBackendGuard.profile dataWidth location 0 .equal state).1.2=
      decide ((physical.store.registers location).val=0) := by
  have hg:=(WordHashCommonBackendGuard.profile_correct dataWidth location 0 .equal state physical h cache).2.2.1
  have hz : (word dataWidth 0).val=0 := WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _)
  simpa only [WordHashCommonBackendGuard.reference,hz] using hg

theorem match_guard (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    (WordHashCommonBackendPairGuard.profile dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal state).1.2=
      WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch physical.store :=
  (WordHashCommonBackendPairGuard.profile_refines dataWidth (.register (.packet false .key)) (.register (.packet false .query)) .equal state physical h cache).2.2.1

end DynamicLexBFS.WordHashCommonBackendUnlinkAdvance
