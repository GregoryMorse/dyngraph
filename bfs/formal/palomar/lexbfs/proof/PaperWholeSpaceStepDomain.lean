module
public import PaperWholeSpaceDispatchDomain
public import PaperWholeSpaceHistoryRegister
public import PaperWholeSpaceRegisterCall
public import PaperWholeSpaceRegisterResident
public import PaperRawEntryLimits

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

/-! LEX:extra:registration and LEX:thm:complexity. The action step runs
the registration block, then feeds its returned representation and
certificate domain to the chosen edit branch using the same hash seed. -/
namespace DynamicLexBFS.PaperWholeSpaceDispatch
open History Completion PaperGraphSupport PaperBankProgram PaperVerifierMeter
open PaperRawEntryFacts PaperRawEntryLimits PaperGrowingStored

def registrationsFor : Action Nat → List Nat
  | .register v => [v]
  | .arc ins x y => if ins then [x,y] else []

theorem registration_count (action : Action Nat) : (registrationsFor action).length≤2 := by
  cases action with
  | register v => exact (by decide : 1≤2)
  | arc ins x y =>
    cases ins
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem registration_labels {bits : Nat} {action : Action Nat}
    (given : ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v) :
    ∀ v,v∈registrationsFor action → PaperMemberWordModel.Vertex bits v := by
  intro v hv
  apply given v
  cases action with
  | register w => exact hv
  | arc ins x y =>
    cases ins with
    | false => exact False.elim (List.not_mem_nil hv)
    | true => exact hv

def RegistrationSpace {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (V vertices : List Nat)
    (source : State Nat) (_data : PaperRawHistoryModel.Witness)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State) : Prop :=
  let W := PaperRegistrationBatchSource.universe V vertices
  let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
  ∀ seed bankWords, bankWords ∈ PaperWholeSpaceBank.points seed p (old seed).core.fields.banks →
    ∀ point ∈ PaperWholeSpaceRegistrationTrace.points source.bfs vertices,
      PaperCertificatePeakProgram.bounded point ∧
      bankWords + 8*PaperCertificatePeakProgram.nodes point + 16 ≤ 65536*(PaperTimeClausesModel.graphSize E W+1)

theorem registration_rooms {width bits : Nat} {action : Action Nat}
    {V order : List Nat} {source : State Nat} {data : PaperRawHistoryModel.Witness}
    (domains : PaperRawEntryModel.Domains width bits action V order source data.records data.tree data.position) :
    let count := (registrationsFor action).length
    let core := source.bfs.base.base.base.core
    7<2^bits ∧ core.machine.base.certificate.next+2*count+2<2^bits ∧
      PaperMemberWordModel.Cell bits (core.machine.base.nextSlot+count+1) ∧
      core.registered+count+1<2^bits ∧
      Room width data.records (128*count) := by
  have count := registration_count action
  have budget := positive action V order source
  have eight : 8≤2^bits := Nat.pow_le_pow_right (by decide : 1≤2) domains.bits_room
  dsimp only
  refine ⟨by omega,?_,?_,?_,?_⟩
  · have h := domains.node_room
    omega
  · exact PaperMachineWordLoop.cell_mono bits _ _ (by omega) domains.slot_room
  · have h := domains.registered_room
    omega
  · intro bank
    have h := domains.dictionary_room bank
    change (data.records bank).length+1048576*PaperRawEntryModel.budget action V order source+512<2^(width-2) at h
    change (data.records bank).length+128*(registrationsFor action).length<2^(width-2)
    omega

theorem step_with_agreement {width : Nat} (bits : Nat) (action : Action Nat) (E : Nat → Nat → Bool)
    (r : Nat) (V order : List Nat) (source : State Nat)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (data : PaperRawHistoryModel.Witness) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed, PaperRawHistoryModel.Represented bits seed data (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source data.records data.position bounds)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (data.records .certificate))
    (domains : PaperRawEntryModel.Domains width bits action V order source data.records data.tree data.position) :
    let U := nextUniverse V action
    let F := nextGraph E action
    let call := fun seed => step bits r action seed (old seed)
    RegistrationSpace bits E V (registrationsFor action) source data old ∧
    ∃ (selected : List Nat) (next : State Nat) (returned : PaperRawHistoryModel.Witness),
      PaperWholeSpaceEntry.Invariant bits F r U selected next returned.records returned.position bounds ∧
      r∈U ∧ U.Nodup ∧ Support F U ∧
      (∀ seed, PaperRawHistoryModel.Represented bits seed returned (call seed).value next bounds) ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (returned.records .certificate) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        2305843009213693952*stepBudget action E V order source*PaperAffineHash.samples width ∧
      PaperTreeCallGrowth.Growth data.tree returned.tree (256*PaperRawEntryModel.budget action V order source) ∧
      ∀ (reference : State Nat) (model : Model E r V order reference),
        PaperWholeSpaceHistoryAlignment.Aligned source reference →
        PaperWholeSpaceHistoryAlignment.Aligned next (PaperGrowingStored.step action E r V order reference model hr hn hs).value := by
  let vertices := registrationsFor action
  let W := PaperRegistrationBatchSource.universe V vertices
  let ready : State Nat := ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs vertices⟩
  let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
  let spec := meaning p data.records data.cursors
  let added := fun seed => PaperRawEntryProgram.registrations bits vertices seed (old seed)
  let mid : PaperRawHistoryModel.Witness :=
    ⟨data.tree,data.treeCursor,data.position,data.positionCursor,spec.records,spec.cursors⟩
  obtain ⟨size,nodes,slots,count,room⟩ := registration_rooms (data:=data) domains
  have labels := registration_labels (action:=action) domains.action_labels
  obtain ⟨preserved,represented,growth,registerCost,certificate⟩ :=
    PaperWholeSpaceRegister.registrations_return bits E r V order vertices source hr hn hs
      bounds data.tree data.treeCursor data.position data.positionCursor data.records data.cursors old hold inv
      domains.width_room size labels nodes slots count room
  have hr' := universe_preserves r V vertices hr hn
  have support : Support E W := support_mono E V W hs hr'.2.2
  have known : PaperWholeSpaceEntry.OnlyCertificate bits (spec.records .certificate) :=
    PaperWholeSpaceEntry.keeps_certificate_domain bits _ _ keys certificate
  refine ⟨?_,?_⟩
  · intro seed
    exact PaperWholeSpaceRegistration.block_peak bits E r V order vertices source data.records data.cursors
      data.position bounds inv keys hr hn hs seed (old seed).core.fields.banks (hold seed).fields.banks
      domains.width_room size (registration_count action) labels nodes slots count room
  · cases action with
    | register v =>
      refine ⟨order,ready,mid,preserved,hr'.1,hr'.2.1,support,represented,known,?_,?_,?_⟩
      · have price : PaperAffineHash.mean (fun seed => units (added seed))≤
            134217728*(vertices.length+1)*PaperAffineHash.samples width := registerCost
        change PaperAffineHash.mean (fun seed => units (added seed))≤2305843009213693952*1*PaperAffineHash.samples width
        have singleton : vertices.length=1 := rfl
        rw [singleton] at price
        exact Nat.le_trans price (Nat.mul_le_mul_right _ (by decide))
      · change PaperTreeCallGrowth.Growth data.tree data.tree _
        exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
      · intro reference model same
        have ensured := PaperWholeSpaceHistoryAlignment.ensure_agrees E r V order source reference inv.logical model same hr v
        simpa only [ready,vertices,registrationsFor,PaperRegistrationBatchSource.apply,PaperGrowingStored.step,
          PaperRegistrationDomain.ensure_payload] using ensured
    | arc ins x y =>
      have limits := after_registration bits ins x y V order source data.records mid.records
        data.tree data.position domains growth
      have endpoints : ins=true → x∈W ∧ y∈W := by
        have h := PaperEndpointRegistration.prepare_correct ins E r x y V order source.bfs inv.logical.2 hr hn hs
        simpa only [W,vertices,registrationsFor,prepared_universe] using h.2.2.2.2.1
      obtain ⟨selected,next,final,_,maintained,actual,domain,cost,treeGrowth,compare⟩ :=
        execute_with_agreement bits ins E r x y W order ready hr'.1 hr'.2.1 support endpoints
          mid bounds (fun seed => (added seed).value) represented preserved known limits
      have equal : nextUniverse V (.arc ins x y)=W := (prepared_universe ins V x y).symm
      have stays : Support (Dynamic.update ins E x y) W :=
        support_after ins E x y W W support (fun _ h => h) endpoints
      let edited := (PaperGraphIndex.edit ins source.graph x y).value
      let estimate := PaperEntryProgram.budget ins E x y W order ready.bfs.base.base.base.core.globalOrder.position
        (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)
      have stepPrice : stepBudget (.arc ins x y) E V order source=1+estimate := by
        simp only [stepBudget,arcBudget,PaperAllEntry.arcBudget,estimate,W,vertices,ready,registrationsFor,
          prepared_universe,prepared_apply] <;> rfl
      dsimp only
      rw [equal]
      refine ⟨selected,next,final,maintained,hr'.1,hr'.2.1,stays,actual,domain,?_,?_,?_⟩
      · let rest := fun seed => execute bits ins r x y seed (added seed).value
        have charged : (fun seed => units (step bits r (.arc ins x y) seed (old seed))) =
            (fun seed => units (added seed)+units (rest seed)) := by
          funext seed
          exact Nat.add_zero _
        rw [charged,PaperAffineHash.mean_add,stepPrice]
        have lead : PaperAffineHash.mean (fun seed => units (added seed))≤
            134217728*(vertices.length+1)*PaperAffineHash.samples width := registerCost
        have tail : PaperAffineHash.mean (fun seed => units (rest seed))≤
            1125899906842624*estimate*PaperAffineHash.samples width := cost
        have count := registration_count (.arc ins x y)
        change vertices.length≤2 at count
        apply Nat.le_trans (Nat.add_le_add lead tail)
        rw [←Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      · have native := PaperRegistrationBatchSource.native source.bfs vertices
        have orderStayed : ready.bfs.base.base.base.core.globalOrder=source.bfs.base.base.base.core.globalOrder := congrArg Prod.fst native
        have sameUniverse : W=PaperEndpointRegistration.preparedVertices ins V x y := equal.symm
        have sameRemaining :
            remaining W (order.take ((ready.bfs.base.base.base.core.globalOrder.position x).getD 0)) =
              remaining (PaperEndpointRegistration.preparedVertices ins V x y)
                (order.take ((source.bfs.base.base.base.core.globalOrder.position x).getD 0)) := by
          rw [orderStayed,sameUniverse]
        have sameWork : PaperRawDispatchMean.work ins x y W order ready=PaperRawEntryModel.budget (.arc ins x y) V order source := by
          unfold PaperRawDispatchMean.work PaperRawEntryModel.budget PaperStoredSearchMean.envelope
          dsimp only
          rw [sameRemaining] <;> rfl
        rw [←sameWork]
        exact treeGrowth
      · intro reference model same
        let prepared : State Nat := ⟨reference.graph,PaperRegistrationBatchSource.apply reference.bfs vertices⟩
        have referenceModel : Model E r W order prepared :=
          ⟨model.1,PaperRegistrationBatchSource.correct E r V order vertices reference.bfs model.2 hr hn hs⟩
        have registered : PaperWholeSpaceHistoryAlignment.Aligned ready prepared :=
          PaperWholeSpaceHistoryAlignment.registrations_agree E r V order vertices source reference inv.logical model same hr hn hs
        have published := compare prepared referenceModel registered
        change PaperWholeSpaceHistoryAlignment.Aligned next (arc ins E r x y V order reference model hr hn hs).value
        rw [arc_same]
        simpa only [PaperAllEntry.arcStep, (PaperRegistrationProgram.prepare_refines ins reference.bfs x y).1,
          prepared, vertices, W, registrationsFor, prepared_apply, prepared_universe] using published

theorem step_with_domain {width : Nat} (bits : Nat) (action : Action Nat) (E : Nat → Nat → Bool)
    (r : Nat) (V order : List Nat) (source : State Nat)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (data : PaperRawHistoryModel.Witness) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed, PaperRawHistoryModel.Represented bits seed data (old seed) source bounds)
    (inv : PaperWholeSpaceEntry.Invariant bits E r V order source data.records data.position bounds)
    (keys : PaperWholeSpaceEntry.OnlyCertificate bits (data.records .certificate))
    (domains : PaperRawEntryModel.Domains width bits action V order source data.records data.tree data.position) :
    let U := nextUniverse V action
    let F := nextGraph E action
    let call := fun seed => step bits r action seed (old seed)
    RegistrationSpace bits E V (registrationsFor action) source data old ∧
    ∃ (selected : List Nat) (next : State Nat) (returned : PaperRawHistoryModel.Witness),
      PaperWholeSpaceEntry.Invariant bits F r U selected next returned.records returned.position bounds ∧
      r∈U ∧ U.Nodup ∧ Support F U ∧
      (∀ seed, PaperRawHistoryModel.Represented bits seed returned (call seed).value next bounds) ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (returned.records .certificate) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        2305843009213693952*stepBudget action E V order source*PaperAffineHash.samples width := by
  obtain ⟨registration,selected,next,returned,invariant,root,unique,support,actual,keys,mean,_,_⟩ :=
    step_with_agreement (width:=width) bits action E r V order source hr hn hs data bounds old hold inv keys domains
  exact ⟨registration,selected,next,returned,invariant,root,unique,support,actual,keys,mean⟩

end DynamicLexBFS.PaperWholeSpaceDispatch
