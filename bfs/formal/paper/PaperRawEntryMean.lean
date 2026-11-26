module
public import PaperRawEntryLimits

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Complete target frozen before the supporting proofs in
RAW_ENTRY_TARGETS.json. All registration and guard replies, returned stores,
and the selected inert/active execution are composed on one retained seed.
This theorem does not close initialized histories or global space/domains. -/
namespace DynamicLexBFS.PaperRawEntryMean
open History Completion PaperGraphSupport PaperBankProgram PaperVerifierMeter
open PaperRawEntryModel PaperRawEntryFacts PaperRawEntryLimits

attribute [local irreducible] PaperRawEntryProgram.registrations PaperRawDispatch.execute
attribute [local irreducible] PaperRawEntryProgram.probe PaperRawEntryProgram.edit PaperCacheJoinMean.execute

theorem correct_mean {width : Nat} (bits : Nat) (action : PaperGrowingStored.Action Nat)
    (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (source : PaperGrowingStored.State Nat)
    (hm : PaperGrowingStored.Model E r V order source) (hr : r∈V) (hn : V.Nodup) (hs : PaperGraphSupport.Support E V)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List PaperHashBuckets.Entry) (pc : PaperLinearCursor.Cursor)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (hold : ∀ seed,PaperRawEntryModel.Represented bits seed tr tc pr pc records cursors (old seed) source bounds)
    (invariant : PaperRawEntryModel.Invariant bits V source records pr bounds)
    (domains : PaperRawEntryModel.Domains width bits action V order source records tr pr) :
    let final := (PaperGrowingStored.step action E r V order source hm hr hn hs).value
    let W := PaperGrowingStored.nextUniverse V action
    let F := PaperGrowingStored.nextGraph E action
    let B := PaperRawEntryModel.budget action V order source
    let call := fun seed => PaperRawEntryProgram.step bits r action seed (old seed)
    ∃ nr nc nt nd np npc,
      (∃ selected,PaperGrowingStored.Model F r W selected final ∧
        r∈W ∧ W.Nodup ∧ PaperGraphSupport.Support F W) ∧
      PaperRawEntryModel.Invariant bits W final nr np bounds ∧
      (∀ seed,PaperRawEntryModel.Represented bits seed nt nd np npc nr nc (call seed).value final bounds) ∧
      (∀ bank,(nr bank).length≤(records bank).length+131072*B+512) ∧
      np.length≤pr.length+2*B ∧
      PaperTreeCallGrowth.Growth tr nt (256*B) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (call seed))≤
        2305843009213693952*PaperGrowingStored.stepBudget action E V order source*PaperAffineHash.samples width := by
  have semantic := (PaperGrowingStored.step_correct_bound action E r V order source hm hr hn hs).1
  have size : 7<2^bits := by
    have eight : 8≤2^bits := Nat.pow_le_pow_right (by decide : 1≤2) domains.bits_room
    omega
  cases action with
  | register v =>
    have checked := PaperRawEntryRegistration.correct_mean bits E r V order [v] source hm hr hn hs bounds tr tc pr pc records cursors old hold invariant
      domains.width_room size (fun w hw => domains.action_labels w hw)
      (by
        change source.bfs.base.base.base.core.machine.base.certificate.next+2*1+2<2^bits
        have h:=domains.node_room
        change source.bfs.base.base.base.core.machine.base.certificate.next+2*1+16<2^bits at h
        omega)
      (PaperMachineWordLoop.cell_mono bits _ _ (by
        change source.bfs.base.base.base.core.machine.base.nextSlot+1+1≤source.bfs.base.base.base.core.machine.base.nextSlot+2*1+16
        omega) domains.slot_room)
      (by change source.bfs.base.base.base.core.registered+1+1<2^bits;have h:=domains.registered_room;omega)
      (by
        intro bank
        change (records bank).length+128*1<2^(width-2)
        have h:=domains.dictionary_room bank
        change (records bank).length+1048576*1+512<2^(width-2) at h
        omega)
    obtain ⟨model,nextInvariant,actual,growth,mean⟩ := checked
    have finalEq : (PaperGrowingStored.step (.register v) E r V order source hm hr hn hs).value=
        (⟨source.graph,PaperRegistrationBatchSource.apply source.bfs [v]⟩ : PaperGrowingStored.State Nat) := by
      change (⟨source.graph,(PaperRegistrationProgram.ensure source.bfs v).value⟩ : PaperGrowingStored.State Nat)=_
      rw [(PaperRegistrationProgram.ensure_refines source.bfs v).1]
      rfl
    dsimp only
    rw [finalEq] at semantic ⊢
    refine ⟨_,_,tr,tc,pr,pc,semantic,nextInvariant,actual,?_,?_,?_,?_⟩
    · intro bank
      have h:=growth bank
      change _≤(records bank).length+128*1 at h
      change _≤(records bank).length+131072*1+512
      omega
    · change pr.length≤pr.length+2*1;omega
    · exact ⟨by omega,by omega,by omega⟩
    · change PaperAffineHash.mean (fun seed => units (PaperRawEntryProgram.registrations bits [v] seed (old seed)))≤
        2305843009213693952*1*PaperAffineHash.samples width
      have bound : PaperAffineHash.mean (fun seed => units (PaperRawEntryProgram.registrations bits [v] seed (old seed)))≤
          134217728*(1+1)*PaperAffineHash.samples width := mean
      omega
  | arc ins x y =>
    let vertices := if ins then [x,y] else []
    let W := PaperRegistrationBatchSource.universe V vertices
    let prepared : PaperGrowingStored.State Nat := ⟨source.graph,PaperRegistrationBatchSource.apply source.bfs vertices⟩
    let B := budget (.arc ins x y) V order source
    have positive : 1≤B := positive (.arc ins x y) V order source
    have count : vertices.length≤2 := by
      cases ins with
      | false => exact Nat.zero_le _
      | true => exact Nat.le_refl _
    have labels : ∀ w,w∈vertices → PaperMemberWordModel.Vertex bits w := by
      intro w hw
      apply domains.action_labels w
      cases ins with
      | false => change w∈[] at hw;cases hw
      | true => change w∈[x,y] at hw;exact hw
    have checked := PaperRawEntryRegistration.correct_mean bits E r V order vertices source hm hr hn hs bounds tr tc pr pc records cursors old hold invariant
      domains.width_room size labels
      (by have h:=domains.node_room;change source.bfs.base.base.base.core.machine.base.certificate.next+2*B+16<2^bits at h;omega)
      (PaperMachineWordLoop.cell_mono bits _ _ (by omega) domains.slot_room)
      (by have h:=domains.registered_room;omega)
      (by intro bank;have h:=domains.dictionary_room bank;change (records bank).length+1048576*B+512<2^(width-2) at h;omega)
    obtain ⟨preparedModel,preparedInvariant,preparedActual,registrationGrowth,registrationMean⟩ := checked
    let p := PaperRegistrationBatch.program width bits (PaperRegistrationEntry.payload source.bfs) vertices
    let spec := meaning p records cursors
    let added := fun seed => PaperRawEntryProgram.registrations bits vertices seed (old seed)
    have preparedRoot := universe_preserves r V vertices hr hn
    have preparedSupport : Support E W := support_mono E V W hs preparedRoot.2.2
    have endpoints : ins=true → x∈W ∧ y∈W := by
      have h := PaperEndpointRegistration.prepare_correct ins E r x y V order source.bfs hm.2 hr hn hs
      simpa only [W,vertices,prepared_universe] using h.2.2.2.2.1
    have limits := after_registration bits ins x y V order source records spec.records tr pr domains registrationGrowth
    obtain ⟨nr,nc,nt,nd,np,npc,nextInvariant,actual,growth,positionGrowth,treeGrowth,mean⟩ :=
      PaperRawDispatchMean.correct_mean bits ins E r x y W order prepared preparedModel preparedRoot.1 preparedRoot.2.1 preparedSupport endpoints
        bounds tr tc pr pc spec.records spec.cursors (fun seed => (added seed).value) preparedActual preparedInvariant limits
    let edited := (PaperGraphIndex.edit ins source.graph x y).value
    let final : PaperGrowingStored.State Nat := ⟨edited,(PaperEntryProgram.dispatch ins E r x y W order prepared.bfs preparedModel.2
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).value⟩
    have finalEq : (PaperGrowingStored.step (.arc ins x y) E r V order source hm hr hn hs).value=final := by
      rw [PaperGrowingStored.step,PaperGrowingStored.arc_same]
      simp only [PaperAllEntry.arcStep,(PaperRegistrationProgram.prepare_refines ins source.bfs x y).1]
      cases ins <;> rfl
    have budgetEq : PaperRawDispatchMean.work ins x y W order prepared=B := prepared_work ins x y V order source
    have universeEq : PaperGrowingStored.nextUniverse V (.arc ins x y)=W := by
      exact (prepared_universe ins V x y).symm
    have priceEq : PaperGrowingStored.stepBudget (.arc ins x y) E V order source=
        1+PaperEntryProgram.budget ins E x y W order prepared.bfs.base.base.base.core.globalOrder.position
          (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming) := by
      simp only [PaperGrowingStored.stepBudget,PaperGrowingStored.arcBudget,PaperAllEntry.arcBudget,
        W,vertices,prepared,prepared_universe,prepared_apply] <;> rfl
    dsimp only
    rw [finalEq,universeEq] at semantic ⊢
    refine ⟨nr,nc,nt,nd,np,npc,semantic,nextInvariant,?_,?_,?_,?_,?_⟩
    · intro seed
      change Represented bits seed nt nd np npc nr nc (PaperRawEntryProgram.arc bits ins r x y seed (old seed)).value final bounds
      rw [PaperRawDispatch.arc_decompose]
      exact actual seed
    · intro bank
      have g:=growth bank
      have before:=registrationGrowth bank
      change (spec.records bank).length≤(records bank).length+128*vertices.length at before
      change (nr bank).length≤(spec.records bank).length+65536*PaperRawDispatchMean.work ins x y W order prepared+32 at g
      rw [budgetEq] at g
      change (nr bank).length≤(records bank).length+131072*B+512
      omega
    · rw [budgetEq] at positionGrowth;exact positionGrowth
    · rw [budgetEq] at treeGrowth;exact treeGrowth
    · let rest := fun seed => PaperRawDispatch.execute bits ins r x y seed (added seed).value
      have cost : (fun seed => units (PaperRawEntryProgram.step bits r (.arc ins x y) seed (old seed)))=
          (fun seed => units (added seed)+units (rest seed)) := by
        funext seed
        rw [PaperRawEntryProgram.step,PaperRawDispatch.arc_decompose]
        exact Nat.add_zero _
      rw [cost,PaperAffineHash.mean_add,priceEq]
      have registrationBound : PaperAffineHash.mean (fun seed => units (added seed))≤
          134217728*(vertices.length+1)*PaperAffineHash.samples width := registrationMean
      have restBound : PaperAffineHash.mean (fun seed => units (rest seed))≤
          1152921504606846976*PaperEntryProgram.budget ins E x y W order prepared.bfs.base.base.base.core.globalOrder.position
            (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)*PaperAffineHash.samples width := mean
      have coefficients : 134217728*(vertices.length+1)+1152921504606846976*
          PaperEntryProgram.budget ins E x y W order prepared.bfs.base.base.base.core.globalOrder.position
            (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)≤
          2305843009213693952*(1+PaperEntryProgram.budget ins E x y W order prepared.bfs.base.base.base.core.globalOrder.position
            (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)) := by omega
      have scaled := Nat.mul_le_mul_right (PaperAffineHash.samples width) coefficients
      apply Nat.le_trans (Nat.add_le_add registrationBound restBound)
      rw [←Nat.add_mul]
      exact scaled

end DynamicLexBFS.PaperRawEntryMean
