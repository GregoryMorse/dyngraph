module
public import WordHashCommonBackendOwnedCoreCall
public import WordHashProtectedStackCode
public import WordHashCommonBackendOwnedCoreStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedProtectedCall
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedMigrating (Edit)

def saveCode := WordHashInteriorStepCost.saveCode WordHashCallerLayout.locations
def restoreCode := WordHashInteriorStepCost.restoreCode WordHashCallerLayout.locations

def save (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedStack.profile dataWidth base saveCode
    (WordHashProtectedStackCode.save_supported WordHashCallerLayout.locations) state

def restore (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedStack.profile dataWidth base restoreCode
    (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations) state

theorem save_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (save dataWidth base state).1 :=
  WordHashCommonBackendOwnedStack.profile_ready dataWidth base saveCode
    (WordHashProtectedStackCode.save_supported WordHashCallerLayout.locations) state ready

def join {S : Type} (saved restored : S×Nat) (called : (S×Bool)×Nat) : (S×Bool)×Nat :=
  ((restored.1,called.1.2),saved.2+called.2+restored.2)

theorem join_fields {S : Type} (saved restored : S×Nat) (called : (S×Bool)×Nat) :
    (join saved restored called).1.1=restored.1 ∧ (join saved restored called).1.2=called.1.2 ∧
    (join saved restored called).2=saved.2+called.2+restored.2 := ⟨rfl,rfl,rfl⟩

def calling (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedCoreCall.run dataWidth base kind args (save dataWidth base state).1
    (save_ready dataWidth base state ready) hword

def restoring (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  restore dataWidth base (calling dataWidth base kind args state ready hword).1.1

def run (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let saved:=save dataWidth base state
  let called:=WordHashCommonBackendOwnedCoreCall.run dataWidth base kind args saved.1
    (save_ready dataWidth base state ready) hword
  let restored:=restore dataWidth base called.1.1
  join saved restored called

theorem run_fields (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    (run dataWidth base kind args state ready hword).1.1=(restoring dataWidth base kind args state ready hword).1 ∧
    (run dataWidth base kind args state ready hword).1.2=(calling dataWidth base kind args state ready hword).1.2 ∧
    (run dataWidth base kind args state ready hword).2=(save dataWidth base state).2+
      (calling dataWidth base kind args state ready hword).2+(restoring dataWidth base kind args state ready hword).2 :=
  join_fields (save dataWidth base state) (restoring dataWidth base kind args state ready hword)
    (calling dataWidth base kind args state ready hword)

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base kind args state ready hword).1.1 := by
  rw [(run_fields dataWidth base kind args state ready hword).1]
  exact WordHashCommonBackendOwnedStack.profile_ready dataWidth base restoreCode
    (WordHashProtectedStackCode.restore_supported WordHashCallerLayout.locations)
    (calling dataWidth base kind args state ready hword).1.1
    (WordHashCommonBackendOwnedCoreCall.run_ready dataWidth base kind args (save dataWidth base state).1
      (save_ready dataWidth base state ready) hword)

end DynamicLexBFS.WordHashCommonBackendOwnedProtectedCall
