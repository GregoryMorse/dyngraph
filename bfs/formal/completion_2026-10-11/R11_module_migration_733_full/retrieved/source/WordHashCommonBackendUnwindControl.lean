module
public import WordHashCommonBackendUnlinkDescent

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnwindControl
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendDepth (Rep)
open WordHashCommonBackendUnlinkControl (Live Ready)

def test (dataWidth : Nat) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  let checked:=WordHashCommonBackendDepthTest.profile dataWidth state.val
  let valid : Ready dataWidth checked.1.1 := by
    obtain ⟨cache,physical,depth,hr⟩:=state.property
    have hs:=WordHashCommonBackendDepthTest.profile_refines dataWidth state.val physical depth hr cache
    exact ⟨hs.2.1,physical,depth,hs.1⟩
  ((⟨checked.1.1,valid⟩,checked.1.2),checked.2)

theorem test_refines (dataWidth : Nat) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (test dataWidth state).1.1.val physical depth ∧
    (test dataWidth state).1.2=decide (depth.val=0) := by
  have hs:=WordHashCommonBackendDepthTest.profile_refines dataWidth state.val physical depth h state.property.1
  exact ⟨hs.1,hs.2.2⟩

theorem test_depth (dataWidth : Nat) (state : Live dataWidth) :
    (test dataWidth state).1.1.val.depth=state.val.depth := rfl

theorem test_actual_flag (dataWidth : Nat) (state : Live dataWidth) :
    (test dataWidth state).1.2=decide (state.val.depth.val=0) :=
  WordHashCommonBackendDepthTest.profile_flag dataWidth state.val

theorem test_count (dataWidth : Nat) (state : Live dataWidth) : (test dataWidth state).2=3 := rfl

def down (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Nat :=
  let next:=WordHashCommonBackendDepth.execute (WordHashCommonBackendDepth.bump dataWidth false) state.val
  let valid : Ready dataWidth next.1 := by
    obtain ⟨cache,physical,depth,hr⟩:=state.property
    have hs:=WordHashCommonBackendDepth.bump_refines dataWidth false state.val physical depth hr cache
    exact ⟨hs.2,physical,word dataWidth (depth.val-1),hs.1⟩
  (⟨next.1,valid⟩,next.2)

theorem down_refines (dataWidth : Nat) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (down dataWidth state).1.val physical (word dataWidth (depth.val-1)) :=
  (WordHashCommonBackendDepth.bump_refines dataWidth false state.val physical depth h state.property.1).1

theorem down_actual (dataWidth : Nat) (state : Live dataWidth) :
    (down dataWidth state).1.val.depth.val=state.val.depth.val-1 := by
  obtain ⟨_,physical,depth,hr⟩:=state.property
  have hs:=down_refines dataWidth state physical depth hr
  have before:=WordHashCommonBackendRepresentation.data_value_eq (layout dataWidth budget) state.val.depth depth hr.2
  have after:=WordHashCommonBackendRepresentation.data_value_eq (layout dataWidth budget) (down dataWidth state).1.val.depth
    (word dataWidth (depth.val-1)) hs.2
  have hv : (word dataWidth (depth.val-1)).val=depth.val-1 := WordHashLookupPacket.word_value _ _ (by have hf:=depth.isLt;omega)
  rw [hv] at after
  exact after.trans (congrArg (fun n : Nat=>n-1) before.symm)

theorem down_count (dataWidth : Nat) (state : Live dataWidth) : (down dataWidth state).2=7 :=
  WordHashCommonBackendDepth.bump_count dataWidth false state.val

theorem ready_backend {dataWidth : Nat} (state : Live dataWidth) :
    WordHashCommonBackendCore.Ready dataWidth state.val.backend := by
  obtain ⟨cache,physical,depth,hr⟩ :=state.property
  exact ⟨cache,physical,hr.1⟩

theorem ready_with_backend {dataWidth : Nat} (state : Live dataWidth)
    (after : WordHashCommonBackendMachine.State dataWidth) (valid : WordHashCommonBackendCore.Ready dataWidth after) :
    Ready dataWidth {state.val with backend:=after} := by
  obtain ⟨_,_,depth,hr⟩ :=state.property
  obtain ⟨cache,physical,hp⟩ :=valid
  exact ⟨cache,physical,depth,⟨hp,hr.2⟩⟩

theorem backend_resume_ready (dataWidth : Nat) (base : Word dataWidth)
    (state : WordHashCommonBackendMachine.State dataWidth) (h : WordHashCommonBackendCore.Ready dataWidth state) :
    WordHashCommonBackendCore.Ready dataWidth (WordHashCommonBackendUnlinkLocal.resume dataWidth base state).1 := by
  obtain ⟨cache,physical,hr⟩ :=h
  have hs:=WordHashCommonBackendUnlinkLocal.resume_refines dataWidth base state physical hr cache
  exact WordHashCommonBackendCore.ready_of_core dataWidth _ _ hs.1 hs.2.1

def liftResult (dataWidth : Nat) (state : Live dataWidth)
    (returned : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth returned.1) : Live dataWidth × Nat :=
  (⟨{state.val with backend:=returned.1},ready_with_backend state returned.1 valid⟩,returned.2)

theorem lift_depth (dataWidth : Nat) (state : Live dataWidth)
    (returned : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth returned.1) :
    (liftResult dataWidth state returned valid).1.val.depth=state.val.depth := rfl

theorem lift_count (dataWidth : Nat) (state : Live dataWidth)
    (returned : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth returned.1) :
    (liftResult dataWidth state returned valid).2=returned.2 := rfl

theorem lift_rep (dataWidth : Nat) (state : Live dataWidth)
    (returned : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth returned.1)
    (physical next : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (h : Rep dataWidth state.val physical depth) (hn : WordHashCommonBackendCore.CoreRep dataWidth returned.1 next) :
    Rep dataWidth (liftResult dataWidth state returned valid).1.val next depth := ⟨hn,h.2⟩

theorem physical_resume_eq (dataWidth : Nat) (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalLoops.resume base.val physical=WordHashUnlinkMachine.resume base.val physical := by
  unfold WordHashPhysicalLoops.resume WordHashUnlinkMachine.resume
  dsimp only
  rw [WordHashCommonBackendUnlinkAdvanceProof.kernel_eq dataWidth base]

def resume (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  liftResult dataWidth state (WordHashCommonBackendUnlinkLocal.resume dataWidth base state.val.backend)
    (backend_resume_ready dataWidth base state.val.backend (ready_backend state))

theorem resume_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (resume dataWidth base state).1.val (WordHashUnlinkMachine.resume base.val physical) depth := by
  have hs:=WordHashCommonBackendUnlinkLocal.resume_refines dataWidth base state.val.backend physical h.1 state.property.1
  rw [physical_resume_eq dataWidth base] at hs
  exact lift_rep dataWidth state (WordHashCommonBackendUnlinkLocal.resume dataWidth base state.val.backend)
    (backend_resume_ready dataWidth base state.val.backend (ready_backend state)) physical
    (WordHashUnlinkMachine.resume base.val physical) depth h hs.1

theorem resume_depth (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (resume dataWidth base state).1.val.depth=state.val.depth := by
  unfold resume
  exact lift_depth dataWidth state _ _

theorem resume_count (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (resume dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+855 := by
  rw [resume,lift_count]
  obtain ⟨cache,physical,depth,hr⟩ :=state.property
  exact (WordHashCommonBackendUnlinkLocal.resume_refines dataWidth base state.val.backend physical hr.1 cache).2.2

theorem round_decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(test dataWidth state).1.2=true) :
    (resume dataWidth base (down dataWidth (test dataWidth state).1.1).1).1.val.depth.val<state.val.depth.val := by
  have hn : state.val.depth.val≠0 := by
    intro zero
    apply continuing
    rw [test_actual_flag,zero]
    rfl
  rw [resume_depth,down_actual,test_depth]
  omega

end DynamicLexBFS.WordHashCommonBackendUnwindControl
