module
public import PaperWholeSpaceExecuteBankJoin
public import PaperWholeSpaceRegistrationBankJoin

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3200000

/-! LEX:complexity:certificate_space. Use the registration prefix's actual
output stores for an edit, or return after registration. The position
bank stays resident across registration. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open History Completion PaperGraphSupport PaperBankProgram PaperVerifierMeter
open PaperGrowingStored PaperRawEntryFacts PaperRawEntryLimits
open PaperWholeSpaceCorrectionPoints (Within within_append)
open PaperTimeClausesModel (globalMeasure)

private theorem registration_visible (source : PaperStoredRegistration.State Nat) (vertices : List Nat) :
    ∃ point, point∈PaperWholeSpaceRegistrationTrace.points source vertices := by
  induction vertices generalizing source with
  | nil => exact ⟨_,List.mem_singleton_self _⟩
  | cons v rest ih =>
    obtain ⟨point,member⟩ := ih (PaperEndpointRegistration.ensure source v).1
    exact ⟨point,List.mem_append.mpr (Or.inr member)⟩

theorem step_bank_peak {width : Nat} (bits : Nat) (action : Action Nat) (E : Nat → Nat → Bool)
    (r : Nat) (V order : List Nat) (source : State Nat)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (data : PaperRawHistoryModel.Witness) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed, PaperRawHistoryModel.Represented bits seed data (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source data.records data.position bounds)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (data.records .certificate))
    (domains : PaperRawEntryModel.Domains width bits action V order source data.records data.tree data.position)
    (registration : RegistrationSpace bits E V (registrationsFor action) source data old) :
    ∀ seed, Within (350000*(globalMeasure action E V+1)) (stepBankPoints bits r action seed (old seed)) := by
  let vertices := registrationsFor action
  let W := PaperRegistrationBatchSource.universe V vertices
  let ready : State Nat := ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs vertices⟩
  let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
  let spec := meaning p data.records data.cursors
  let added := fun seed => PaperRawEntryProgram.registrations bits vertices seed (old seed)
  let mid : PaperRawHistoryModel.Witness :=
    ⟨data.tree,data.treeCursor,data.position,data.positionCursor,spec.records,spec.cursors⟩
  obtain ⟨point,visible⟩ := registration_visible source.bfs vertices
  have first := registration_points_at_edit_size bits r action E V order source hr hn hs data bounds old hold inv domains registration
  have registrationBound (seed) : Within (350000*(globalMeasure action E V+1)) (registrationBankPoints bits vertices seed (old seed)) := by
    intro used member
    have peak := (first seed used member point visible).2
    omega
  cases action with
  | register v => exact registrationBound
  | arc ins x y =>
    obtain ⟨size,nodes,slots,count,room⟩ := registration_rooms (data:=data) domains
    have labels := registration_labels (action:=.arc ins x y) domains.action_labels
    obtain ⟨preserved,represented,growth,_,certificate⟩ :=
      PaperWholeSpaceRegister.registrations_return bits E r V order vertices source hr hn hs
        bounds data.tree data.treeCursor data.position data.positionCursor data.records data.cursors old hold inv
        domains.width_room size labels nodes slots count room
    have hr' := universe_preserves r V vertices hr hn
    have support : Support E W := support_mono E V W hs hr'.2.2
    have known : PaperWholeSpaceEntry.OnlyCertificate bits (mid.records .certificate) :=
      PaperWholeSpaceEntry.keeps_certificate_domain bits _ _ keys certificate
    have limits := after_registration bits ins x y V order source data.records mid.records
      data.tree data.position domains growth
    have endpoints : ins=true → x∈W ∧ y∈W := by
      have h := PaperEndpointRegistration.prepare_correct ins E r x y V order source.bfs inv.logical.2 hr hn hs
      simpa only [W,vertices,registrationsFor,prepared_universe] using h.2.2.2.2.1
    have peak := execute_bank_peak bits ins E r x y W order ready hr'.1 hr'.2.1 support endpoints
      mid bounds (fun seed => (added seed).value) represented preserved known limits
    have same : nextUniverse V (.arc ins x y)=W := (prepared_universe ins V x y).symm
    intro seed
    apply within_append (registrationBound seed)
    change Within (350000*(PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) (nextUniverse V (.arc ins x y))+1))
      (executeBankPoints bits ins r x y seed (added seed).value)
    rw [same]
    exact peak seed

end DynamicLexBFS.PaperWholeSpaceDispatch
