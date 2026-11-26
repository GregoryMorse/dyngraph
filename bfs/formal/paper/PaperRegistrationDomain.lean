module
public import PaperRegistrationRoot

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3: cache query domains and native frames follow from the OLD model.
No supplied leaf/slot, cached shape, new invariant or word-domain contract
is needed for the actual caller beyond its old numeric margins. -/
namespace DynamicLexBFS.PaperRegistrationDomain
open History CertificateHeap PaperRegistrationTail

theorem cache_domains (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (state : PaperStoredRegistration.State Nat) (hm : PaperStoredRegistration.Model E r V order state)
    (closed : PaperMachineWord.Closed bits state.base.base.base.core.machine.base) :
    state.tip<2^bits ∧
      ∀ parent born slot,state.base.base.base.core.machine.base.certificate.heap state.tip=some ⟨parent,born,.cell slot⟩ →
        PaperMemberWordModel.Cell bits slot := by
  have tip := PaperCacheJoinSource.tip_bound state.base.base.base.core.machine state.tip hm.2
  refine ⟨by have bound:=closed.counter;omega,?_⟩
  obtain ⟨cells,cellOrder,shape,model,replay,done⟩ := hm.1.core.core.core.core.machine.2
  obtain ⟨cached,valid,exactFoot,ending⟩ := hm.2
  have same := CertificateIdentity.valid_exact_unique state.base.base.base.core.machine.base.certificate
    cached shape valid model.certificate exactFoot
  subst cached
  cases ending with
  | cell tail positive =>
    obtain ⟨p,b,read⟩ := read_cell _ shape 0 0 state.tip _ valid.stored tail
    intro parent born slot found
    rw [read] at found
    cases found
    have slotBound := model.slotBound _ (slot_member tail)
    change _<state.base.base.base.core.machine.base.nextSlot at slotBound
    exact PaperMachineWordLoop.cell_mono bits _ state.base.base.base.core.machine.base.nextSlot (by omega) closed.slot
  | done target v time =>
    intro parent born slot found
    have read : state.base.base.base.core.machine.base.certificate.heap state.tip=some ⟨0,0,.done v time⟩ := valid.stored
    rw [read] at found
    cases found

def outside (state : PaperStoredRegistration.State Nat) :=
  (state.base.base.base.core.globalOrder,state.base.base.base.rank,state.base.base.tree,state.base.bounds)

theorem ensure_native (state : PaperStoredRegistration.State Nat) (v : Nat) :
    outside (PaperEndpointRegistration.ensure state v).1=outside state := by
  unfold PaperEndpointRegistration.ensure
  split <;> rfl

theorem ensure_payload (state : PaperStoredRegistration.State Nat) (v : Nat) :
    (PaperRegistrationProgram.ensure state v).value=(PaperEndpointRegistration.ensure state v).1 :=
  (PaperRegistrationProgram.ensure_refines state v).1

end DynamicLexBFS.PaperRegistrationDomain
