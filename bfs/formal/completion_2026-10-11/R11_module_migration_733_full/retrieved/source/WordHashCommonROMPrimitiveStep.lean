module
public import WordHashCommonROMDispatch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMPrimitiveStep
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout)
open WordHashCommonMetadataMachine (State execute)

def program (cfg : WordHashCommonLayout.Layout) : WordHashCommonMetadataMachine.Program cfg :=
  .sequence (WordHashCommonROMFetch.program cfg) (WordHashCommonROMDispatch.program cfg)

def profile (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :=
  execute (program (layout dataWidth reserved)) state

theorem primitive_length (dataWidth reserved : Nat) (state : State (layout dataWidth reserved)) :
    (profile dataWidth reserved state).2.length≤35 := by
  have hf:=WordHashCommonROMFetch.fetch_length (layout dataWidth reserved) state
  have hd:=WordHashCommonROMDispatch.dispatch_length (layout dataWidth reserved)
    (execute (WordHashCommonROMFetch.program (layout dataWidth reserved)) state).1
  change ((execute (WordHashCommonROMFetch.program (layout dataWidth reserved)) state).2++
    (execute (WordHashCommonROMDispatch.program (layout dataWidth reserved))
      (execute (WordHashCommonROMFetch.program (layout dataWidth reserved)) state).1).2).length≤35
  rw [List.length_append]
  omega

theorem primitive_correct (dataWidth reserved pc : Nat) (op : WordHashCommonLoaderPlan.Op)
    (state : State (layout dataWidth reserved))
    (base : state.base=word (width (layout dataWidth reserved)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth reserved)=
      word (width (layout dataWidth reserved)) pc)
    (loaded : WordHashCommonROMInstall.Loaded dataWidth reserved state.core.memory pc op) :
    WordHashCommonROMObservation.view (profile dataWidth reserved state).1=
      WordHashCommonROMObservation.view (WordHashCommonLoaderPlan.step op state) ∧
    (profile dataWidth reserved state).1.core.registers .pc=word (width (layout dataWidth reserved)) pc ∧
    (profile dataWidth reserved state).2.length≤35 := by
  have hf:=WordHashCommonROMFetch.fetch_correct dataWidth reserved pc state base stored
  have h0:=loaded 0 (by decide)
  have h1:=loaded 1 (by decide)
  have h2:=loaded 2 (by decide)
  dsimp only [WordHashCommonInstall.field] at h0 h1 h2
  have hd:=WordHashCommonROMDispatch.dispatch_correct (layout dataWidth reserved) op
    (execute (WordHashCommonROMFetch.program (layout dataWidth reserved)) state).1
    (hf.tag.trans h0) (hf.target.trans h1) (hf.literal.trans h2)
  have hs:=WordHashCommonROMObservation.step_congr op
    (execute (WordHashCommonROMFetch.program (layout dataWidth reserved)) state).1 state hf.visible
  have hp:=WordHashCommonROMDispatch.dispatch_pc (layout dataWidth reserved)
    (execute (WordHashCommonROMFetch.program (layout dataWidth reserved)) state).1
  exact ⟨hd.trans hs,hp.trans hf.storedPC,primitive_length dataWidth reserved state⟩

end DynamicLexBFS.WordHashCommonROMPrimitiveStep
