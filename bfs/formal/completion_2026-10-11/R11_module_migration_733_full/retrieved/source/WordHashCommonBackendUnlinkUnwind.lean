module
public import WordHashCommonBackendTailLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkUnwind
open WordHashLookupPacket (Word word)
open WordHashCommonBackendUnlinkControl (Live)
open WordHashCommonBackendUnwindControl (test down resume)
open WordHashCommonBackendDepth (Rep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

abbrev Reference (dataWidth : Nat) := WordHashPhysicalStack.State dataWidth × Word dataWidth

def relation (dataWidth : Nat) (state : Live dataWidth) (reference : Reference dataWidth) : Prop :=
  Rep dataWidth state.val reference.1 reference.2

def spec {dataWidth : Nat} (base : Word dataWidth) (reference : Reference dataWidth) : Reference dataWidth :=
  (WordHashUnlinkMachine.unwind base.val reference.2 reference.1,word dataWidth 0)

def body (dataWidth : Nat) (base : Word dataWidth) : Live dataWidth → Live dataWidth × Nat :=
  WordHashCommonBackendTailLoop.sequence (down dataWidth) (resume dataWidth base)

theorem body_state (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (body dataWidth base state).1=(resume dataWidth base (down dataWidth state).1).1 :=
  WordHashCommonBackendTailLoop.sequence_state _ _ _

theorem body_sum_bound (allowance count : Nat) (h : count≤allowance+855) : 7+count≤allowance+862 := by omega

theorem body_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (body dataWidth base state).1.val (WordHashUnlinkMachine.resume base.val physical) (word dataWidth (depth.val-1)) ∧
    (body dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+862 := by
  have hd:=WordHashCommonBackendUnwindControl.down_refines dataWidth state physical depth h
  have hr:=WordHashCommonBackendUnwindControl.resume_refines dataWidth base (down dataWidth state).1 physical (word dataWidth (depth.val-1)) hd
  refine ⟨?_,?_⟩
  · rw [body_state]
    exact hr
  · rw [body,WordHashCommonBackendTailLoop.sequence_count,WordHashCommonBackendUnwindControl.down_count]
    exact body_sum_bound _ _ (WordHashCommonBackendUnwindControl.resume_count dataWidth base (down dataWidth state).1)

theorem progress (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : Not ((test dataWidth state).1.2=true)) :
    (body dataWidth base (test dataWidth state).1.1).1.val.depth.val<state.val.depth.val := by
  rw [body_state]
  exact WordHashCommonBackendUnwindControl.round_decreases dataWidth base state continuing

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendTailLoop.run (test dataWidth) (body dataWidth base) (fun input=>input.val.depth.val) (progress dataWidth base) state

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  WordHashCommonBackendTailLoop.profile (test dataWidth) (body dataWidth base) (fun input=>input.val.depth.val) (progress dataWidth base) state

theorem run_eq_profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state=(profile dataWidth base state).1 :=
  WordHashCommonBackendTailLoop.run_eq_profile _ _ _ _ _

theorem halt_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (reference : Reference dataWidth)
    (h : relation dataWidth state reference) (stopped : (test dataWidth state).1.2=true) :
    relation dataWidth (test dataWidth state).1.1 (spec base reference) := by
  have ht:=WordHashCommonBackendUnwindControl.test_refines dataWidth state reference.1 reference.2 h
  have hz : reference.2.val=0 := of_decide_eq_true (ht.2.symm.trans stopped)
  have zero : word dataWidth 0=reference.2 := by
    apply Fin.ext
    rw [WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _),hz]
  have hu : WordHashUnlinkMachine.unwind base.val reference.2 reference.1=reference.1 := by
    rw [WordHashUnlinkMachine.unwind,dite_eq_left hz]
  change Rep dataWidth (test dataWidth state).1.1.val (WordHashUnlinkMachine.unwind base.val reference.2 reference.1) (word dataWidth 0)
  rw [hu,zero]
  exact ht.1

theorem step_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (reference : Reference dataWidth)
    (h : relation dataWidth state reference) (continuing : Not ((test dataWidth state).1.2=true)) :
    ∃ next,relation dataWidth (body dataWidth base (test dataWidth state).1.1).1 next ∧ spec base next=spec base reference := by
  have ht:=WordHashCommonBackendUnwindControl.test_refines dataWidth state reference.1 reference.2 h
  have hz : reference.2.val≠0 := by
    intro zero
    apply continuing
    rw [ht.2,zero]
    rfl
  have hb:=body_refines dataWidth base (test dataWidth state).1.1 reference.1 reference.2 ht.1
  refine ⟨(WordHashUnlinkMachine.resume base.val reference.1,word dataWidth (reference.2.val-1)),hb.1,?_⟩
  have hu : WordHashUnlinkMachine.unwind base.val reference.2 reference.1=
      WordHashUnlinkMachine.unwind base.val (word dataWidth (reference.2.val-1)) (WordHashUnlinkMachine.resume base.val reference.1) := by
    rw [WordHashUnlinkMachine.unwind,dite_eq_right hz]
  exact Prod.ext hu.symm rfl

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (run dataWidth base state).val (WordHashUnlinkMachine.unwind base.val depth physical) (word dataWidth 0) :=
  WordHashCommonBackendTailLoop.run_refines (test dataWidth) (body dataWidth base) (fun input=>input.val.depth.val)
    (progress dataWidth base) (relation dataWidth) (spec base) (halt_refines dataWidth base) (step_refines dataWidth base) state (physical,depth) h

def factor : Nat := WordHashCommonROMNativeCall.allowance+865

theorem factor_lower : 3≤factor := by unfold factor;omega

theorem budget_step (allowance guardCount bodyCount oldDepth newDepth : Nat)
    (hg : guardCount=3) (hb : bodyCount≤allowance+862) (hd : newDepth+1=oldDepth) :
    guardCount+bodyCount+(allowance+865)*(newDepth+1)≤(allowance+865)*(oldDepth+1) := by
  rw [hd,Nat.mul_add,Nat.mul_one]
  omega

theorem guard_budget (budget depth : Nat) (lower : 3≤budget) : 3≤budget*(depth+1) := by
  have hm:=Nat.mul_le_mul_left budget (Nat.succ_le_succ (Nat.zero_le depth))
  rw [Nat.mul_one] at hm
  exact Nat.le_trans lower hm

theorem halt_budget (dataWidth : Nat) (state : Live dataWidth) (reference : Reference dataWidth)
    (_h : relation dataWidth state reference) (_stopped : (test dataWidth state).1.2=true) :
    (test dataWidth state).2≤factor*(reference.2.val+1) := by
  rw [WordHashCommonBackendUnwindControl.test_count]
  exact guard_budget factor reference.2.val factor_lower

theorem step_budget (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (reference : Reference dataWidth)
    (h : relation dataWidth state reference) (continuing : Not ((test dataWidth state).1.2=true)) :
    ∃ next,relation dataWidth (body dataWidth base (test dataWidth state).1.1).1 next ∧
      (test dataWidth state).2+(body dataWidth base (test dataWidth state).1.1).2+factor*(next.2.val+1)≤factor*(reference.2.val+1) := by
  have ht:=WordHashCommonBackendUnwindControl.test_refines dataWidth state reference.1 reference.2 h
  have hz : reference.2.val≠0 := by
    intro zero
    apply continuing
    rw [ht.2,zero]
    rfl
  have hb:=body_refines dataWidth base (test dataWidth state).1.1 reference.1 reference.2 ht.1
  have hv : (word dataWidth (reference.2.val-1)).val+1=reference.2.val := by
    rw [WordHashLookupPacket.word_value _ _ (by have hf:=reference.2.isLt;omega)]
    omega
  refine ⟨(WordHashUnlinkMachine.resume base.val reference.1,word dataWidth (reference.2.val-1)),hb.1,?_⟩
  exact budget_step _ _ _ _ _ (WordHashCommonBackendUnwindControl.test_count dataWidth state) hb.2 hv

theorem profile_bound (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    (profile dataWidth base state).2≤factor*(depth.val+1) :=
  WordHashCommonBackendTailLoop.profile_bound (test dataWidth) (body dataWidth base) (fun input=>input.val.depth.val)
    (progress dataWidth base) (relation dataWidth) (fun reference=>factor*(reference.2.val+1))
    (halt_budget dataWidth) (step_budget dataWidth base) state (physical,depth) h

end DynamicLexBFS.WordHashCommonBackendUnlinkUnwind
