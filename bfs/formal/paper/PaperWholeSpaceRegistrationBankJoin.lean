module
public import PaperWholeSpaceRegistrationIndex
public import PaperWholeSpaceActiveBankPoints

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2200000

/-! LEX:extra:registration and LEX:complexity:certificate_space. The
registered entry retains the position bank while the actual registration
clients modify the certificate. Charge both to the same enlarged universe
and edited graph as the caller. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open History Completion PaperGrowingStored PaperGraphSupport
open PaperCertificateSpaceModel (dictionaryWords)
open PaperCertificatePeakProgram (Snapshot observe bounded nodes)
open PaperTimeClausesModel (graphSize globalMeasure)

theorem registration_points_at_edit_size {width : Nat} (bits r : Nat) (action : Action Nat)
    (E : Nat → Nat → Bool) (V order : List Nat) (source : State Nat)
    (root : r∈V) (unique : V.Nodup) (support : Support E V)
    (data : PaperRawHistoryModel.Witness) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawHistoryModel.Represented bits seed data (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source data.records data.position bounds)
    (domains : PaperRawEntryModel.Domains width bits action V order source data.records data.tree data.position)
    (space : RegistrationSpace bits E V (registrationsFor action) source data old) :
    ∀ seed bankWords, bankWords∈registrationBankPoints bits (registrationsFor action) seed (old seed) →
      ∀ point : Snapshot, point∈PaperWholeSpaceRegistrationTrace.points source.bfs (registrationsFor action) →
        bounded point ∧ bankWords+8*nodes point+16≤132096*(globalMeasure action E V+1) := by
  let vertices := registrationsFor action
  let W := PaperRegistrationBatchSource.universe V vertices
  have selected := inv.logical.2.1.core.core.core.core.rooted
  have closed := support_closed E V support
  have included : order⊆V := fun v member => reachable_in E r V closed root v ((selected.2.2.1 v).mpr member)
  have len := selected.2.1.length_le_of_subset included
  have extended := (PaperRawEntryFacts.universe_preserves r V vertices root unique).2
  have sizes : V.length≤W.length := unique.length_le_of_subset extended.2
  have verticesSize : W.length≤graphSize E W := by unfold graphSize; omega
  have edited : graphSize E W+1≤2*(globalMeasure action E V+1) := registration_index action E V unique r root
  have pKeys := inv.positionCount
  intro seed bankWords h point native
  unfold registrationBankPoints at h
  obtain ⟨used,member,rfl⟩ := List.mem_map.mp h
  have nativePayload := (hold seed).native
  have payload : PaperRawEntryProgram.payload (old seed)=PaperRegistrationEntry.payload source.bfs := by
    simp only [PaperRawEntryProgram.payload,PaperRegistrationEntry.payload,PaperRegistrationRoot.registers, nativePayload.2.2.2.1,
      nativePayload.2.2.2.2.1,nativePayload.2.2.2.2.2.2.1,nativePayload.2.2.2.2.2.2.2]
  rw [payload] at member
  obtain ⟨valid,peak⟩ := registration_space_at_edit_size bits action E V unique r root source data old space
    seed used member point native
  let position := (old seed).core.fields.position
  have fit : data.position.length<2^(width-2) := by have allowed := domains.position_room; omega
  have hashed := PaperLinearDictionary.room_bits seed position data.position (hold seed).fields.position
    (by have h := domains.width_room; omega) fit
  have pos := (PaperCertificateSpaceDictionary.bound seed position data.position (hold seed).fields.position
    (by have h := domains.width_room; omega)).1
  change dictionaryWords position≤5*(data.position.length+1) at pos
  refine ⟨valid,?_⟩
  change dictionaryWords position+used+8*nodes point+16≤132096*(globalMeasure action E V+1)
  omega

end DynamicLexBFS.PaperWholeSpaceDispatch
