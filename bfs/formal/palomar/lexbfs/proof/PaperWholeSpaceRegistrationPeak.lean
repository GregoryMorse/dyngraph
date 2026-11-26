module
public import PaperWholeSpaceRegistrationTrace

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. All observations of isolated
registration, including both intermediate fork writes, fit inside the
final registration heap. No dense array is indexed by the history counter. -/
namespace DynamicLexBFS.PaperWholeSpaceRegistrationPeak
open History CertificateHeap PaperCertificatePeakProgram PaperCertificatePeakBasic
open PaperWholeSpaceRegistrationTrace PaperGraphSupport

theorem register_below (state : LeafMachine.State Nat) (tip v : Nat)
    (valid : CertificateRecord.StoreBound state.base.certificate) :
    let before := observe state.base.certificate
    let after := observe (PaperStoredRegistration.register state tip v).state.base.certificate
    Growth before after ∧ Below (registerPoints state tip) after := by
  have stays := And.intro (growth_refl (observe state.base.certificate) valid)
    (below_single (observe state.base.certificate) valid)
  cases found : state.base.certificate.heap tip with
  | none =>
    simpa only [registerPoints,PaperStoredRegistration.register,found] using stays
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | cell slot =>
      simpa only [registerPoints,PaperStoredRegistration.register,PaperStoredRegistration.atCell,found] using stays
    | branch kind time left right =>
      simpa only [registerPoints,PaperStoredRegistration.register,found] using stays
    | done w time =>
      have made := PaperCertificatePeakRecord.fork_growth state.base.certificate tip .root 0
        (.done w time) (.cell state.base.nextSlot) valid
      simpa only [registerPoints,PaperStoredRegistration.register,PaperStoredRegistration.atRoot,found] using made

theorem ensure_below (state : PaperStoredRegistration.State Nat) (v : Nat)
    (valid : CertificateRecord.StoreBound (machine state).base.certificate) :
    let before := observe (machine state).base.certificate
    let after := observe (machine (PaperEndpointRegistration.ensure state v).1).base.certificate
    Growth before after ∧ Below (ensurePoints state v) after := by
  dsimp only
  by_cases tracked : PaperEndpointRegistration.tracked state.base.base.base.core.machine v = true
  · have observed : ensurePoints state v = [observe (machine state).base.certificate] := by
      unfold ensurePoints
      split
      · rfl
      · rename_i notTracked
        exact False.elim (notTracked tracked)
    rw [observed,PaperEndpointRegistration.ensure,ite_eq_left tracked]
    exact ⟨growth_refl (observe (machine state).base.certificate) valid,
      below_single (observe (machine state).base.certificate) valid⟩
  · have observed : ensurePoints state v = registerPoints (machine state) state.tip := by
      unfold ensurePoints
      split
      · rename_i isTracked
        exact False.elim (tracked isTracked)
      · rfl
    rw [observed,PaperEndpointRegistration.ensure,ite_eq_right tracked]
    exact register_below (machine state) state.tip v valid

theorem block_below (state : PaperStoredRegistration.State Nat) (vertices : List Nat)
    (valid : CertificateRecord.StoreBound (machine state).base.certificate) :
    let before := observe (machine state).base.certificate
    let after := observe (machine (PaperRegistrationBatchSource.apply state vertices)).base.certificate
    Growth before after ∧ Below (points state vertices) after := by
  induction vertices generalizing state with
  | nil => exact ⟨growth_refl _ valid,below_single _ valid⟩
  | cons v rest ih =>
    let middle := (PaperEndpointRegistration.ensure state v).1
    have first := ensure_below state v valid
    have tail := ih middle first.1.bounded
    exact ⟨growth_trans _ _ _ first.1 tail.1,
      below_append _ _ _ (below_extend _ _ _ first.2 tail.1) tail.2⟩

theorem universe_facts (E : Nat → Nat → Bool) (r : Nat) (V vertices : List Nat)
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V) :
    let grown := PaperRegistrationBatchSource.«universe» V vertices
    r ∈ grown ∧ grown.Nodup ∧ Support E grown := by
  induction vertices generalizing V with
  | nil => exact ⟨root,unique,support⟩
  | cons v rest ih =>
    exact ih (includeVertex V v) (include_subset V v root) (include_unique V v unique)
      (support_mono E V _ support (include_subset V v))

theorem block_bound (E : Nat → Nat → Bool) (r : Nat) (V order vertices : List Nat)
    (state : PaperStoredRegistration.State Nat) (model : PaperStoredRegistration.Model E r V order state)
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V) :
    let grown := PaperRegistrationBatchSource.«universe» V vertices
    ∀ point, point ∈ points state vertices →
      bounded point ∧ nodes point ≤ 2 * PaperTimeClausesModel.graphSize E grown + 3 := by
  let grown := PaperRegistrationBatchSource.«universe» V vertices
  let final := PaperRegistrationBatchSource.apply state vertices
  obtain ⟨_,_,_,machineModel,_,_⟩ := model.1.core.core.core.core.machine.2
  have valid : CertificateRecord.StoreBound (machine state).base.certificate :=
    machineModel.certificate.allocated
  have finalModel := PaperRegistrationBatchSource.correct E r V order vertices state model root unique support
  obtain ⟨newRoot,newUnique,newSupport⟩ := universe_facts E r V vertices root unique support
  have finalCount : nodes (observe (machine final).base.certificate) ≤
      2 * PaperTimeClausesModel.graphSize E grown + 3 :=
    PaperCertificatePeakBound.model_bound E r grown order final.base.base.base.core
      finalModel.1.core.core.core.core newRoot newUnique (support_closed E grown newSupport)
  have snapshots := PaperCertificatePeakSource.below_count _ _ (block_below state vertices valid).2
  dsimp only
  intro point member
  have actual := snapshots point member
  exact ⟨actual.1,Nat.le_trans actual.2 finalCount⟩

theorem endpoints_bound (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order : List Nat)
    (state : PaperStoredRegistration.State Nat) (model : PaperStoredRegistration.Model E r V order state)
    (root : r ∈ V) (unique : V.Nodup) (support : Support E V) :
    let grown := PaperEndpointRegistration.preparedVertices ins V x y
    ∀ point, point ∈ points state (if ins then [x,y] else []) →
      bounded point ∧
        nodes point ≤ 2 * PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) grown + 5 := by
  let grown := PaperEndpointRegistration.preparedVertices ins V x y
  let vertices := if ins then [x,y] else []
  have same : PaperRegistrationBatchSource.«universe» V vertices = grown := by
    cases ins <;> rfl
  have checked := block_bound E r V order vertices state model root unique support
  dsimp only at checked
  rw [same] at checked
  have newUnique : grown.Nodup :=
    (PaperEndpointRegistration.prepare_correct ins E r x y V order state model root unique support).2.2.1
  have comparison := PaperWholeSpaceGraphBounds.old_graph ins E x y grown newUnique
  dsimp only
  intro point member
  have actual := checked point member
  refine ⟨actual.1,?_⟩
  change nodes point ≤ 2 * PaperTimeClausesModel.graphSize (Dynamic.update ins E x y) grown + 5
  have count := actual.2
  omega

end DynamicLexBFS.PaperWholeSpaceRegistrationPeak
