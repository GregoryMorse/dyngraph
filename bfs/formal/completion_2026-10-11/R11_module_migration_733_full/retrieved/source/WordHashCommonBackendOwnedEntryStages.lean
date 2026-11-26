module
public import WordHashCommonBackendOwnedEntryProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNormalizeEntry
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendControlState (Rep)

attribute [local irreducible] WordHashCommonBackendOwnedCaller.boot
  WordHashCommonBackendOwnedFrame.run WordHashCommonBackendOwnedFrame.bound
  WordHashCommonBackendOwnedFrameCapture.run WordHashCommonBackendControlInit.boot run

theorem entered_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Rep (entered dataWidth state).1.current.control
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical) ∧
    Cache dataWidth (entered dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (entered dataWidth state).1 (WordHashCommonBackendIncomingBuild.input physical) ∧
    (entered dataWidth state).2≤233 := by
  have hp:=WordHashCommonBackendOwnedCaller.boot_correct_cost dataWidth state physical h cache
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.2⟩

theorem normalized_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    CoreRep dataWidth (normalized dataWidth state).1.current.control.bank.bank.backend (reference physical).core ∧
    Cache dataWidth (normalized dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (normalized dataWidth state).1 (WordHashCommonBackendIncomingBuild.input physical) ∧
    (normalized dataWidth state).2≤WordHashCommonBackendOwnedFrame.bound := by
  have he:=entered_correct_cost dataWidth state physical h cache
  have hn:=WordHashCommonBackendOwnedFrame.run_correct_cost dataWidth .normalize (entered dataWidth state).1
    (WordHashCommonBackendIncomingBuild.input physical)
    (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)
    he.1 he.2.1 he.2.2.1
  have core:=hn.1.1
  rw [WordHashCommonBackendOwnedFrame.normalize_exact] at core
  exact ⟨core,hn.2.1,hn.2.2.1,hn.2.2.2⟩

theorem captured_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    CoreRep dataWidth (captured dataWidth state).1.current.control.bank.bank.backend (reference physical).core ∧
    Cache dataWidth (captured dataWidth state).1.current.control.bank.bank.backend ∧
    OwnedRep (captured dataWidth state).1 (outputInput physical) ∧
    (captured dataWidth state).2≤105 := by
  have hn:=normalized_correct_cost dataWidth state physical h cache
  exact WordHashCommonBackendOwnedFrameCapture.run_correct_cost dataWidth (normalized dataWidth state).1
    (WordHashCommonBackendIncomingBuild.input physical) (reference physical).core hn.1 hn.2.1 hn.2.2.1

theorem initialized_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Rep (initialized dataWidth state).1
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (reference physical).core) (reference physical).core) ∧
    Cache dataWidth (initialized dataWidth state).1.bank.bank.backend ∧
    (initialized dataWidth state).2≤24 := by
  have hc:=captured_correct_cost dataWidth state physical h cache
  exact WordHashCommonBackendControlInit.initialize_refines dataWidth (captured dataWidth state).1.current.control
    (reference physical).core hc.1 hc.2.1

theorem state_correct (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Rep (run dataWidth state).1.current.control
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (reference physical).core) (reference physical).core) := by
  rw [run_control]
  exact (initialized_correct_cost dataWidth state physical h cache).1

theorem cache_correct (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Cache dataWidth (run dataWidth state).1.current.control.bank.bank.backend := by
  rw [run_backend]
  exact (initialized_correct_cost dataWidth state physical h cache).2.1

theorem owned_correct (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    OwnedRep (run dataWidth state).1 (outputInput physical) := by
  intro source
  rw [run_owned]
  exact (captured_correct_cost dataWidth state physical h cache).2.2.1 source

theorem frame_bound_value : WordHashCommonBackendOwnedFrame.bound=5173010 := by
  unfold WordHashCommonBackendOwnedFrame.bound
  exact congrArg (fun amount : Nat=>174+114+amount) WordHashCommonROMNativeAllowanceValue.value_eq.symm

theorem bound_value : bound=5173372 := by
  unfold bound
  exact congrArg (fun amount : Nat=>233+amount+105+24) frame_bound_value

theorem count_correct (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    (run dataWidth state).2≤bound := by
  have he:=entered_correct_cost dataWidth state physical h cache
  have hn:=normalized_correct_cost dataWidth state physical h cache
  have hc:=captured_correct_cost dataWidth state physical h cache
  have hi:=initialized_correct_cost dataWidth state physical h cache
  have normalizedCount : (normalized dataWidth state).2≤5173010 :=
    Nat.le_trans hn.2.2.2 (Nat.le_of_eq frame_bound_value)
  have total : (entered dataWidth state).2+(normalized dataWidth state).2+
      (captured dataWidth state).2+(initialized dataWidth state).2≤5173372 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add he.2.2.2 normalizedCount) hc.2.2.2) hi.2.2
  rw [run_count]
  exact Nat.le_trans total (Nat.le_of_eq bound_value.symm)

end DynamicLexBFS.WordHashCommonBackendOwnedNormalizeEntry
