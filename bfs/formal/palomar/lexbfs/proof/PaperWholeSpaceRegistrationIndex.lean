module
public import PaperWholeSpaceStepDomain
public import PaperWholeSpaceGraphBounds

@[expose] public section

/-! LEX:extra:registration and LEX:complexity:certificate_space. Charge
the automatic registration prefix to the edited graph and enlarged
universe, the same size parameter used by the rest of the action. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open PaperGrowingStored PaperBankProgram

theorem registration_index (action : Action Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (unique : V.Nodup) (root : Nat) (present : root∈V) :
    PaperTimeClausesModel.graphSize E (PaperRegistrationBatchSource.universe V (registrationsFor action))+1 ≤
      2*(PaperTimeClausesModel.globalMeasure action E V+1) := by
  cases action with
  | register v =>
    change PaperTimeClausesModel.graphSize E (nextUniverse V (.register v))+1 ≤
      2*(PaperTimeClausesModel.graphSize E (nextUniverse V (.register v))+1)
    omega
  | arc ins x y =>
    let vertices := if ins then [x,y] else []
    let W := PaperRegistrationBatchSource.universe V vertices
    have fitted := (PaperRawEntryFacts.universe_preserves root V vertices present unique).2.1
    have compared := PaperWholeSpaceGraphBounds.old_graph ins E x y W fitted
    change PaperTimeClausesModel.graphSize E W+1 ≤
      2*(PaperTimeClausesModel.graphSize (Dynamic.update ins E x y)
        (PaperEndpointRegistration.preparedVertices ins V x y)+1)
    rw [←PaperRawEntryFacts.prepared_universe ins V x y]
    change _ ≤ 2*(PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) W+1)
    omega

theorem registration_space_at_edit_size {width : Nat} (bits : Nat) (action : Action Nat)
    (E : Nat → Nat → Bool) (V : List Nat) (unique : V.Nodup) (root : Nat) (present : root∈V)
    (source : State Nat) (data : PaperRawHistoryModel.Witness)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (bound : RegistrationSpace bits E V (registrationsFor action) source data old) :
    let vertices := registrationsFor action
    let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
    ∀ seed bankWords, bankWords ∈ PaperWholeSpaceBank.points seed p (old seed).core.fields.banks →
      ∀ point ∈ PaperWholeSpaceRegistrationTrace.points source.bfs vertices,
        PaperCertificatePeakProgram.bounded point ∧
        bankWords + 8*PaperCertificatePeakProgram.nodes point + 16 ≤
          131072*(PaperTimeClausesModel.globalMeasure action E V+1) := by
  have size := registration_index action E V unique root present
  dsimp only
  intro seed bankWords bank point heap
  obtain ⟨valid,words⟩ := bound seed bankWords bank point heap
  exact ⟨valid,by omega⟩

end DynamicLexBFS.PaperWholeSpaceDispatch
