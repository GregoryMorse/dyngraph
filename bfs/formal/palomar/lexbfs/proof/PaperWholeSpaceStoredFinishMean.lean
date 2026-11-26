module
public import PaperWholeSpaceStoredFinishWord
public import PaperStoredSearchMean
public import PaperWholeSpaceBankBound
public import PaperTimeClausesDegrees

@[expose] public section

/-! The initialized caller can use the usual remaining-set envelope.
The same compiled continuation has a valid terminal suffix and a
retained-seed expected-cost bound under the existing dictionary law. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredFinish
open History Completion IndexedCost PaperBankProgram PaperStoredSearchRead PaperStoredSearchWork
open PaperWholeSpaceStoredStep PaperWholeSpaceDoneInventory
open PaperStoredSearchMean (envelope)
open PaperHashBuckets PaperWordKeys

theorem graph_envelope (E : Nat → Nat → Bool) (V seen : List Nat) (graph : PaperGraphIndex.State Nat)
    (model : PaperGraphIndex.Model E graph) (supported : PaperGraphSupport.Support E V) (unique : V.Nodup) :
    envelope graph V seen≤V.length+2*Size.arcs E V+1 := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let U := remaining V seen
  have rows := PaperTimeClausesDegrees.row_masses E V graph model supported unique
  have outgoing := filter_mass_le (fun v => (succ v).length) (fun v => !seen.contains v) V
  have incoming := filter_mass_le (fun v => (pred v).length) (fun v => !seen.contains v) V
  change mass (fun v => (succ v).length) U≤mass (fun v => (succ v).length) V at outgoing
  change mass (fun v => (pred v).length) U≤mass (fun v => (pred v).length) V at incoming
  have out : mass (fun v => (succ v).length) V=Size.arcs E V := rows.1
  have inc : mass (fun v => (pred v).length) V=Size.arcs E V := rows.2
  have vertices : U.length≤V.length := List.length_filter_le _ _
  change U.length+mass (fun v => (succ v).length) U+mass (fun v => (pred v).length) U+1≤_
  omega

theorem done_seen_bound {width : Nat} (bits : Nat) (records : Records) (state : LeafMachine.State Nat)
    (graph : PaperGraphIndex.State Nat) (seen V : List Nat)
    (word : Post bits records state graph) (visited : IndexedReach.Seen state.visited seen)
    (registered : seen ⊆ V) (only : OnlyDone bits (records .done))
    (wf : PaperHashHistory.WellFormed width (records .done)) : (records .done).length≤V.length := by
  have support : (records .done).map Prod.fst ⊆ V.map (pack bits 3 0) := by
    intro q present
    obtain ⟨v,hv,rfl⟩ := only q present
    have occupies : lookup (records .done) (pack bits 3 0 v) ≠ none :=
      fun h => (PaperRowLookup.none_iff _ _).mp h present
    cases found : state.done v with
    | none => exact (occupies ((word.done v hv).trans found)).elim
    | some _ =>
      have marked : state.visited v=true := by simp only [word.visited,found,Option.isSome_some]
      exact List.mem_map.mpr ⟨v,registered ((visited v).mp marked),rfl⟩
  simpa only [List.length_map] using List.Nodup.length_le_of_subset wf.1 support

theorem finish_expected_with_domains {width : Nat} (bits r fuel time : Nat) (E : Nat → Nat → Bool)
    (V seen order : List Nat) (h : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (ready : Ready E r V seen h) (logical : LeafMachine.Model state seen h) (hg : PaperGraphIndex.Model E graph)
    (closed : Closed E V) (enough : (remaining V seen).length≤fuel)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed, Models seed (old seed) records cursors) (rep : StoredRep bits records state graph order)
    (only : OnlyDone bits (records .done))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+envelope graph V seen<2^bits)
    (hn : state.base.certificate.next+2*envelope graph V seen+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+envelope graph V seen+1))
    (room : Room width records (1152*envelope graph V seen)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let result := source succ pred r fuel time state
    let program := finish width bits r (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fuel time state.base.certificate.next state.base.nextSlot
    let view := meaning program records cursors
    Execution.Valid E r seen time result.suffix h ∧
    Ready E r V (seen++result.suffix) (History.run E time result.suffix h) ∧
    Terminal E r (seen++result.suffix) (History.run E time result.suffix h) ∧
    (∀ v, Reachable E r v ↔ v ∈ seen++result.suffix) ∧
    LeafMachine.Model result.state (seen++result.suffix) (History.run E time result.suffix h) ∧
    (∃ finalOrder, StoredRep bits view.records result.state graph finalOrder) ∧
    OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
    (∀ seed, Models seed (run seed program (old seed)).value.2 view.records view.cursors ∧
      (run seed program (old seed)).value.1=(result.suffix,result.state.base.certificate.next,result.state.base.nextSlot)) ∧
    (∀ bank, (view.records bank).length≤(records bank).length+1152*envelope graph V seen) ∧
    (∀ seed point, point ∈ PaperWholeSpaceBank.points seed program (old seed) →
      point ≤ 148*(max (max (records .certificate).length (records .done).length)
        (max (records .outgoing).length (records .incoming).length)+1152*envelope graph V seen+1)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed program (old seed)))≤
      4294967296*envelope graph V seen*PaperAffineHash.samples width ∧
    (PaperWholeSpaceScratch.Empty bits (records .certificate) →
      PaperWholeSpaceScratch.Empty bits (view.records .certificate)) ∧
    PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (view.records .certificate) := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let result := source succ pred r fuel time state
  let program := finish width bits r (PaperRowWordModel.native graph.outgoing)
    (PaperRowWordModel.native graph.incoming) fuel time state.base.certificate.next state.base.nextSlot
  let view := meaning program records cursors
  have inputs := PaperGraphRead.row_inputs graph E hg
  obtain ⟨valid,readyOut,terminal,covers,logicalOut,work⟩ :=
    source_correct E succ pred r V seen time fuel h state inputs.1 inputs.2.1 inputs.2.2 closed ready logical enough
  have budget : result.work≤envelope graph V seen := by
    rw [PaperStoredSearchWork.mass_formula] at work
    change result.work≤(remaining V seen).length+mass (fun v => (succ v).length) (remaining V seen)+
      mass (fun v => (pred v).length) (remaining V seen)+1
    have cap : result.work≤mass (fun v => (succ v).length) (remaining V seen)+
      mass (fun v => (pred v).length) (remaining V seen)+(remaining V seen).length+1 := work
    omega
  have timeRoom : time+result.work<2^bits := by omega
  have nodeRoom : state.base.certificate.next+2*result.work+4<2^bits := by omega
  have slotRoom : PaperMemberWordModel.Cell bits (state.base.nextSlot+result.work+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by omega) hs
  obtain ⟨finalOrder,repOut,onlyOut,reply,words,calls,keepsScratch,keepsCertificate⟩ := finish_correct_with_domains bits r fuel time records cursors state graph E
    order seen h rep logical only hg hout hin hw size labels timeRoom nodeRoom slotRoom
  have wordBound : view.words≤16777216*result.work := words
  have callBound : view.calls≤1152*result.work := calls
  have margin : Room width records view.calls := by
    intro bank
    have allowed := room bank
    change (records bank).length+view.calls<2^(width-2)
    omega
  have execution := PaperBankProgram.correct_mean (by omega : 2≤width) program old records cursors hold margin
  let seed := PaperAffineHash.sample width 0 0
  have wf : PaperHashHistory.WellFormed width (view.records .done) := ((execution.1 seed).1 .done).1.words
  have visited := IndexedCompletion.model_seen (StoredMachine.project (LeafMachine.project result.state))
    (seen++result.suffix) (History.run E time result.suffix h) logicalOut.1
  have done := done_seen_bound bits view.records result.state graph (seen++result.suffix) V
    repOut.word visited readyOut.subset onlyOut wf
  refine ⟨valid,readyOut,terminal,covers,logicalOut,⟨finalOrder,repOut⟩,onlyOut,done,?_,?_,?_,?_,keepsScratch,keepsCertificate⟩
  · intro s
    exact ⟨(execution.1 s).1,(execution.1 s).2.trans reply⟩
  · intro bank
    have growth : (view.records bank).length≤(records bank).length+view.calls := execution.2.1 bank
    change (view.records bank).length≤(records bank).length+1152*envelope graph V seen
    omega
  · let keys := max (max (records .certificate).length (records .done).length)
      (max (records .outgoing).length (records .incoming).length)
    have occupied (bank : Bank) : (records bank).length≤keys := by
      cases bank <;> dsimp only [keys] <;> omega
    intro s point inside
    have peak := PaperWholeSpaceBankBound.bound (by omega : 2≤width) s program (old s)
      records cursors (hold s) margin keys occupied point inside
    change point≤148*(keys+view.calls+1) at peak
    change point≤148*(keys+1152*envelope graph V seen+1)
    omega
  · have positive : 1≤result.work := work_positive succ pred r fuel time state
    have cap : view.words+262144*(view.calls+1)≤4294967296*envelope graph V seen := by omega
    exact Nat.le_trans execution.2.2 (Nat.mul_le_mul_right _ cap)

theorem finish_expected_with_scratch {width : Nat} (bits r fuel time : Nat) (E : Nat → Nat → Bool)
    (V seen order : List Nat) (h : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (ready : Ready E r V seen h) (logical : LeafMachine.Model state seen h) (hg : PaperGraphIndex.Model E graph)
    (closed : Closed E V) (enough : (remaining V seen).length≤fuel)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed, Models seed (old seed) records cursors) (rep : StoredRep bits records state graph order)
    (only : OnlyDone bits (records .done))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+envelope graph V seen<2^bits)
    (hn : state.base.certificate.next+2*envelope graph V seen+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+envelope graph V seen+1))
    (room : Room width records (1152*envelope graph V seen)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let result := source succ pred r fuel time state
    let program := finish width bits r (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fuel time state.base.certificate.next state.base.nextSlot
    let view := meaning program records cursors
    Execution.Valid E r seen time result.suffix h ∧
    Ready E r V (seen++result.suffix) (History.run E time result.suffix h) ∧
    Terminal E r (seen++result.suffix) (History.run E time result.suffix h) ∧
    (∀ v, Reachable E r v ↔ v ∈ seen++result.suffix) ∧
    LeafMachine.Model result.state (seen++result.suffix) (History.run E time result.suffix h) ∧
    (∃ finalOrder, StoredRep bits view.records result.state graph finalOrder) ∧
    OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
    (∀ seed, Models seed (run seed program (old seed)).value.2 view.records view.cursors ∧
      (run seed program (old seed)).value.1=(result.suffix,result.state.base.certificate.next,result.state.base.nextSlot)) ∧
    (∀ bank, (view.records bank).length≤(records bank).length+1152*envelope graph V seen) ∧
    (∀ seed point, point ∈ PaperWholeSpaceBank.points seed program (old seed) →
      point ≤ 148*(max (max (records .certificate).length (records .done).length)
        (max (records .outgoing).length (records .incoming).length)+1152*envelope graph V seen+1)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed program (old seed)))≤
      4294967296*envelope graph V seen*PaperAffineHash.samples width ∧
    (PaperWholeSpaceScratch.Empty bits (records .certificate) →
      PaperWholeSpaceScratch.Empty bits (view.records .certificate)) := by
  obtain ⟨valid,readyOut,terminal,covers,logicalOut,repOut,onlyOut,done,actual,growth,peak,mean,scratch,_⟩ :=
    finish_expected_with_domains (width:=width) bits r fuel time E V seen order h state graph ready logical hg
      closed enough records cursors old hold rep only hout hin hw size labels ht hn hs room
  exact ⟨valid,readyOut,terminal,covers,logicalOut,repOut,onlyOut,done,actual,growth,peak,mean,scratch⟩

theorem finish_expected {width : Nat} (bits r fuel time : Nat) (E : Nat → Nat → Bool)
    (V seen order : List Nat) (h : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (ready : Ready E r V seen h) (logical : LeafMachine.Model state seen h) (hg : PaperGraphIndex.Model E graph)
    (closed : Closed E V) (enough : (remaining V seen).length≤fuel)
    (records : Records) (cursors : Cursors) (old : PaperAffineHash.Seed width → Stores)
    (hold : ∀ seed, Models seed (old seed) records cursors) (rep : StoredRep bits records state graph order)
    (only : OnlyDone bits (records .done))
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+envelope graph V seen<2^bits)
    (hn : state.base.certificate.next+2*envelope graph V seen+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+envelope graph V seen+1))
    (room : Room width records (1152*envelope graph V seen)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let result := source succ pred r fuel time state
    let program := finish width bits r (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fuel time state.base.certificate.next state.base.nextSlot
    let view := meaning program records cursors
    Execution.Valid E r seen time result.suffix h ∧
    Ready E r V (seen++result.suffix) (History.run E time result.suffix h) ∧
    Terminal E r (seen++result.suffix) (History.run E time result.suffix h) ∧
    (∀ v, Reachable E r v ↔ v ∈ seen++result.suffix) ∧
    LeafMachine.Model result.state (seen++result.suffix) (History.run E time result.suffix h) ∧
    (∃ finalOrder, StoredRep bits view.records result.state graph finalOrder) ∧
    OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
    (∀ seed, Models seed (run seed program (old seed)).value.2 view.records view.cursors ∧
      (run seed program (old seed)).value.1=(result.suffix,result.state.base.certificate.next,result.state.base.nextSlot)) ∧
    (∀ bank, (view.records bank).length≤(records bank).length+1152*envelope graph V seen) ∧
    (∀ seed point, point ∈ PaperWholeSpaceBank.points seed program (old seed) →
      point ≤ 148*(max (max (records .certificate).length (records .done).length)
        (max (records .outgoing).length (records .incoming).length)+1152*envelope graph V seen+1)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed program (old seed)))≤
      4294967296*envelope graph V seen*PaperAffineHash.samples width := by
  obtain ⟨valid,readyOut,terminal,covers,logicalOut,repOut,onlyOut,done,actual,growth,peak,mean,_⟩ :=
    finish_expected_with_scratch (width:=width) bits r fuel time E V seen order h state graph ready logical hg
      closed enough records cursors old hold rep only hout hin hw size labels ht hn hs room
  exact ⟨valid,readyOut,terminal,covers,logicalOut,repOut,onlyOut,done,actual,growth,peak,mean⟩

end DynamicLexBFS.PaperWholeSpaceStoredFinish
