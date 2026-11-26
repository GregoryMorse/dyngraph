module
public import PaperWholeSpaceInitialSearch
public import PaperWholeSpaceInitialSearchMeter
public import PaperWholeSpaceInitialScratch
public import PaperWholeSpaceSeedDomain
public import PaperWholeSpaceCacheHeadroom
public import PaperWholeSpaceStoredFinishMean
public import PaperWholeSpaceSearchAgreement

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! S02.correct, S02.termination and S04.space. This is the complete
initialized certificate search, including the root and rejected final
candidate. It retains the actual post-search certificate inventory. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open History Completion CertificateHeap IndexedCost PaperBankProgram PaperStoredSearchRead
open PaperStoredSearchWork PaperWholeSpaceStoredStep PaperWholeSpaceStoredFinish PaperWholeSpaceDoneInventory

theorem initial_volume_exact (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (unique : V.Nodup) :
    PaperInitialSearchFacts.volume graph V=V.length+2*Size.arcs E V+1 := by
  have rows := PaperTimeClausesDegrees.row_masses E V graph hg support unique
  unfold PaperInitialSearchFacts.volume PaperLexCore.initialWork
  rw [rows.1,rows.2]
  omega

theorem search_entry_slot_with_selected {width : Nat} (bits r : Nat) (V : List Nat)
    (E : Nat → Nat → Bool) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (wf : ∀ b,PaperHashHistory.WellFormed width ((PaperInitialSearchSeed.records input) b)) :
    let view := meaning (program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming))
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
    let order := view.answer.1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot) ∧
        PaperMemberWordModel.Cell bits (state.base.nextSlot+1) ∧
        PaperWholeSpaceStoredFinish.Common state
          (InitialSearch.search (PaperFirstHitPass.neighbors graph.outgoing)
            (PaperFirstHitPass.neighbors graph.incoming) r V).state) ∧
      OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      view.words≤67108864*PaperInitialSearchFacts.volume graph V ∧
      view.calls≤4096*(PaperTimeClausesModel.graphSize E V+1) ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (view.records .certificate) ∧
      order=(InitialSearch.search (PaperFirstHitPass.neighbors graph.outgoing)
        (PaperFirstHitPass.neighbors graph.incoming) r V).suffix := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let B := PaperInitialSearchFacts.volume graph V
  let records := PaperInitialSearchSeed.records input
  let cursors := PaperInitialSearchSeed.cursors control
  let initial := InitialState.start r V
  have numeric : 16*B+64<2^bits := PaperMemberWordModel.cell_bound bits _ wordRoom
  have size : 7<2^bits := by omega
  have vertex := PaperMemberWordModel.vertex_bound bits r (labels r root)
  have countBound : V.length+1≤B := PaperInitialSearchFacts.count_bound graph V
  have degreeBound : (succ r).length+1≤B := PaperInitialSearchFacts.root_degree graph r V root
  have allLabels := PaperInitialSearchFacts.neighbor_labels bits E graph V hg support labels
  have inputs := PaperGraphRead.row_inputs graph E hg
  let aProgram := PaperInitialSearchSeed.program width bits r V
  let a := meaning aProgram records cursors
  have seeded := PaperInitialSearchSeed.correct (width:=width) bits r V graph records cursors rfl rfl
    out inc hw size (labels r root) labels
  obtain ⟨live,repA,invA,onlyA⟩ := seed_inventory (width:=width) bits r V graph input control out inc hw size root unique labels wf
  obtain ⟨cell,start⟩ := InitialSearch.start_peek r V root unique
  have front : (IndexedFront.peek initial.base.partition).1=some (cell,r) := by rw [start]
  let b := meaning (peek width bits) a.records a.cursors
  have peeked := peek_correct (width:=width) bits a.records a.cursors initial graph repA.word (by omega) size
  have found : b.answer=some (cell,r) := peeked.1.trans front
  have domains := peeked.2.2.2.2 cell r found
  have same : b.records=a.records := peeked.2.1
  have repB : StoredRep bits b.records initial graph live := by rw [same]; exact repA
  have wfB : ∀ bank,PaperHashHistory.WellFormed width (b.records bank) := by
    rw [same]
    exact banks_wellFormed aProgram records cursors wf
  have scratchB : PaperWholeSpaceScratch.Empty bits (b.records .certificate) := by
    rw [same]
    exact initialized_seed_scratch (width:=width) bits r V input control hw size (labels r root) labels
  have onlyB : OnlyDone bits (b.records .done) := by rw [same]; exact onlyA
  have canB : PaperWholeSpaceMemberInventory.Canonical bits V (b.records .certificate) := by rw [same]; exact invA.1
  have logical := InitialState.start_model r V root unique
  obtain ⟨cells,order,shape,model,history,_⟩ := logical.2
  have orderEq := PartitionIdentity.rep_unique initial.base.partition.outer 0 order live model.partition.outer repB.live
  rw [orderEq] at model
  have registered : History.vertices (interpret cells shape) ⊆ V :=
    (history.vertices.trans (Size.initial_vertices r V root)).subset
  have startBounds := PaperInitialSearchFacts.seed_counters r V
  have rootNode : initial.base.certificate.next+2*(succ r).length+4<2^bits := by
    have cap : initial.base.certificate.next≤4 := startBounds.1
    omega
  have rootSlot : PaperMemberWordModel.Cell bits (initial.base.nextSlot+(succ r).length+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by have cap : initial.base.nextSlot≤3 := startBounds.2; omega) wordRoom
  let next := advanced succ initial cell r 1
  let cProgram := advance width bits initial.base.certificate.next initial.base.nextSlot cell r 1
    (PaperRowWordModel.native graph.outgoing)
  let c := meaning cProgram b.records b.cursors
  obtain ⟨liveNext,_,repC,_,_,reply,cWords,cCalls,stillEmpty,advanceDomain⟩ := advance_correct_with_domains (width:=width) bits cell r 1
    b.records b.cursors initial graph E cells live shape repB model front hout hg hw size domains.1
    vertex (by omega) (allLabels r) rootNode rootSlot
  have invC : CertificateInventory bits V c.records next := advance_inventory (width:=width)
    bits cell r 1 V b.records b.cursors initial graph E cells live shape repB model front registered canB wfB
    hout hg hw size domains.1 vertex (by omega) (allLabels r) rootNode rootSlot
  have wfC := banks_wellFormed cProgram b.records b.cursors wfB
  have onlyC := stored_advance_only (width:=width) bits initial.base.certificate.next initial.base.nextSlot cell r 1
    b.records b.cursors (PaperRowWordModel.native graph.outgoing) (by omega) vertex onlyB
  let startHistory := Size.initial r V
  let h := History.step E r 1 startHistory
  have logicalNext : LeafMachine.Model next [r] h := by
    exact advanced_model E succ initial [] startHistory cell r 1 logical front (inputs.1 r) (inputs.2.1 r)
  have ready : Ready E r V [r] h := ready_after_root E r V root unique
  have closed := PaperGraphSupport.support_closed E V support
  have enough : (remaining V [r]).length≤V.length := List.length_filter_le _ _
  let final := source succ pred r V.length 2 next
  obtain ⟨valid,readyOut,terminal,covers,logicalOut,work⟩ :=
    source_correct E succ pred r V [r] 2 V.length h next inputs.1 inputs.2.1 inputs.2.2 closed ready logicalNext enough
  have volume := initial_volume_exact E V graph hg support unique
  have envelope := graph_envelope E V [r] graph hg support unique
  have rootDegree : (succ r).length≤Size.arcs E V := by
    have row := (PaperTimeClausesDegrees.row_masses E V graph hg support unique).1
    have bound := member_mass (fun v => (succ v).length) V r root
    rw [←row]
    exact bound
  have workBound : final.work≤B := by
    have charge : final.work≤PaperStoredSearchMean.envelope graph V [r] := by
      rw [PaperStoredSearchWork.mass_formula] at work
      change final.work≤
        mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) (remaining V [r])+
        mass (fun v => (PaperFirstHitPass.neighbors graph.incoming v).length) (remaining V [r])+
        (remaining V [r]).length+1 at work
      unfold PaperStoredSearchMean.envelope
      omega
    change B=V.length+2*Size.arcs E V+1 at volume
    omega
  have growth := advance_counters succ initial cell r 1
  have capNode : next.base.certificate.next≤4+2*((succ r).length+1) := by
    have first : initial.base.certificate.next≤4 := startBounds.1
    have later : next.base.certificate.next≤initial.base.certificate.next+2*((succ r).length+1) := growth.1
    omega
  have capSlot : next.base.nextSlot≤3+(succ r).length := by
    have first : initial.base.nextSlot≤3 := startBounds.2
    have later : next.base.nextSlot≤initial.base.nextSlot+(succ r).length := growth.2
    omega
  have timeRoom : 2+final.work<2^bits := by omega
  have nodeRoom : next.base.certificate.next+2*final.work+4<2^bits := by omega
  have slotRoom : PaperMemberWordModel.Cell bits (next.base.nextSlot+final.work+1) :=
    PaperMachineWordLoop.cell_mono bits _ _ (by omega) wordRoom
  let dProgram := finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
    V.length 2 next.base.certificate.next next.base.nextSlot
  let d := meaning dProgram c.records c.cursors
  obtain ⟨last,repD,onlyD,outReply,dWords,dCalls,finishEmpty,finishDomain⟩ :=
    finish_correct_with_domains (width:=width) bits r V.length 2 c.records c.cursors next graph E liveNext [r] h
      repC logicalNext onlyC hg hout hin hw size allLabels timeRoom nodeRoom slotRoom
  have regNext : History.vertices h ⊆ V :=
    ((History.step_vertices E r 1 startHistory).trans (Size.initial_vertices r V root)).subset
  have invD : CertificateInventory bits V d.records final.state :=
    finish_inventory (width:=width) bits r V.length 2 V c.records c.cursors next graph E liveNext [r] h
      repC logicalNext regNext invC wfC hg hout hin hw size allLabels timeRoom nodeRoom slotRoom
  have visited := IndexedCompletion.model_seen (StoredMachine.project (LeafMachine.project final.state))
    ([r]++final.suffix) (History.run E 2 final.suffix h) logicalOut.1
  have done := done_seen_bound bits d.records final.state graph ([r]++final.suffix) V repD.word
    visited readyOut.subset onlyD (banks_wellFormed dProgram c.records c.cursors wfC .done)
  have rooted : RootedOrder E r V (r::final.suffix) :=
    ⟨rfl,readyOut.unique,covers,initial_front r V,Or.inl rfl,valid⟩
  have stopped : Terminal E r (r::final.suffix) (History.run E 1 (r::final.suffix) startHistory) := terminal
  have lastModel : LeafMachine.Model final.state (r::final.suffix) (History.run E 1 (r::final.suffix) startHistory) := logicalOut
  have count := PaperRecordingRecord.count_refines V
  have countEq : (PaperRecordingRecord.count V).value=V.length :=
    count.1.trans (congrArg Prod.fst (GraphMeasure.count_correct_cost V))
  have counted : (PaperRecordingRecord.count V).words≤128*V.length+64 := by
    have bound := count.2
    unfold PaperVerifierMeter.units at bound
    omega
  have firstReply := seeded.2.1
  have frontReply := found
  have advanceReply : c.answer=(next.base.certificate.next,next.base.nextSlot) := reply
  dsimp only [a,aProgram,b] at frontReply
  dsimp only [a,aProgram,b,c,cProgram] at advanceReply
  have assembled : meaning (program width bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming)) records cursors =
    ⟨(r::d.answer.1,d.answer.2),d.records,d.cursors,
      a.words+(b.words+(c.words+(d.words+128)))+((PaperRecordingRecord.count V).words+128),
      a.calls+(b.calls+(c.calls+d.calls))⟩ := by
    simp only [program,meaning_charge,meaning_bind,countEq]
    try dsimp only
    rw [firstReply]
    try dsimp only
    rw [frontReply]
    simp only [meaning_bind]
    try dsimp only
    rw [advanceReply]
    all_goals rfl
  have answer : d.answer=(final.suffix,final.state.base.certificate.next,final.state.base.nextSlot) := outReply
  have used := source_slots succ pred r V.length 2 next
  have slot : PaperMemberWordModel.Cell bits (final.state.base.nextSlot+1) := by
    have used' : final.state.base.nextSlot≤next.base.nextSlot+final.work := used
    exact PaperMachineWordLoop.cell_mono bits _ _ (by omega) wordRoom
  obtain ⟨referenceCell,referenceFront,selected,common⟩ :=
    PaperWholeSpaceStoredFinish.initial_search_agrees E succ pred r V root unique inputs.1 inputs.2.1
  have chosen : referenceCell=cell := congrArg Prod.fst (Option.some.inj (referenceFront.symm.trans front))
  rw [chosen] at selected common
  have aligned : PaperWholeSpaceStoredFinish.Common final.state (InitialSearch.search succ pred r V).state := common
  dsimp only
  rw [assembled,answer]
  refine ⟨rooted,stopped,⟨final.state,last,lastModel,repD,invD,rfl,slot,aligned⟩,onlyD,done,finishEmpty (stillEmpty scratchB),?_,?_,?_,selected⟩
  · have aw : a.words≤131072*(V.length+1) := seeded.2.2.1
    have bw : b.words=192 := peeked.2.2.1
    have cw : c.words≤4194304*((succ r).length+1) := cWords
    have dw : d.words≤16777216*final.work := dWords
    change a.words+(b.words+(c.words+(d.words+128)))+((PaperRecordingRecord.count V).words+128)≤67108864*B
    omega
  · have ac : a.calls≤128*(V.length+1) := seed_calls (width:=width) bits r V input control hw size root labels
    have bc : b.calls≤3 := peeked.2.2.2.1
    have cc : c.calls≤1024*((succ r).length+1) := cCalls
    have dc : d.calls≤1152*final.work := dCalls
    change a.calls+(b.calls+(c.calls+d.calls))≤4096*(V.length+Size.arcs E V+1)
    change B=V.length+2*Size.arcs E V+1 at volume
    omega
  · have startKeys : PaperWholeSpaceEntry.OnlyCertificate bits (a.records .certificate) :=
      PaperWholeSpaceEntry.initial_bank_domain (width:=width) bits r V input control hw size (labels r root) labels
    have frame : PaperWholeSpaceEntry.CertificateFrame bits (a.records .certificate) (d.records .certificate) := by
      rw [←same]
      exact PaperIndexedWordFrame.keeps_trans _ (b.records .certificate) (c.records .certificate) _
        advanceDomain finishDomain
    exact PaperWholeSpaceEntry.keeps_certificate_domain bits (a.records .certificate) _ startKeys frame

theorem search_entry_slot_with_agreement {width : Nat} (bits r : Nat) (V : List Nat)
    (E : Nat → Nat → Bool) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (wf : ∀ b,PaperHashHistory.WellFormed width ((PaperInitialSearchSeed.records input) b)) :
    let view := meaning (program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming))
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
    let order := view.answer.1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot) ∧
        PaperMemberWordModel.Cell bits (state.base.nextSlot+1) ∧
        PaperWholeSpaceStoredFinish.Common state
          (InitialSearch.search (PaperFirstHitPass.neighbors graph.outgoing)
            (PaperFirstHitPass.neighbors graph.incoming) r V).state) ∧
      OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      view.words≤67108864*PaperInitialSearchFacts.volume graph V ∧
      view.calls≤4096*(PaperTimeClausesModel.graphSize E V+1) ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (view.records .certificate) := by
  obtain ⟨rooted,terminal,represented,doneKeys,doneCount,scratch,words,calls,keys,_⟩ :=
    search_entry_slot_with_selected (width:=width) bits r V E graph hg support root unique input control
      out inc hout hin hw labels wordRoom wf
  exact ⟨rooted,terminal,represented,doneKeys,doneCount,scratch,words,calls,keys⟩

theorem search_entry_slot_with_domain {width : Nat} (bits r : Nat) (V : List Nat)
    (E : Nat → Nat → Bool) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (wf : ∀ b,PaperHashHistory.WellFormed width ((PaperInitialSearchSeed.records input) b)) :
    let view := meaning (program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming))
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
    let order := view.answer.1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot) ∧
        PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) ∧
      OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      view.words≤67108864*PaperInitialSearchFacts.volume graph V ∧
      view.calls≤4096*(PaperTimeClausesModel.graphSize E V+1) ∧
      PaperWholeSpaceEntry.OnlyCertificate bits (view.records .certificate) := by
  obtain ⟨rooted,terminal,⟨state,live,logical,rep,inventory,answer,slot,_⟩,doneKeys,doneCount,scratch,words,calls,keys⟩ :=
    search_entry_slot_with_agreement (width:=width) bits r V E graph hg support root unique input control
      out inc hout hin hw labels wordRoom wf
  exact ⟨rooted,terminal,⟨state,live,logical,rep,inventory,answer,slot⟩,doneKeys,doneCount,scratch,words,calls,keys⟩

theorem search_entry_slot_correct {width : Nat} (bits r : Nat) (V : List Nat)
    (E : Nat → Nat → Bool) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (wf : ∀ b,PaperHashHistory.WellFormed width ((PaperInitialSearchSeed.records input) b)) :
    let view := meaning (program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming))
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
    let order := view.answer.1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot) ∧
        PaperMemberWordModel.Cell bits (state.base.nextSlot+1)) ∧
      OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      view.words≤67108864*PaperInitialSearchFacts.volume graph V ∧
      view.calls≤4096*(PaperTimeClausesModel.graphSize E V+1) := by
  obtain ⟨rooted,terminal,represented,doneKeys,doneCount,scratch,words,calls,_⟩ :=
    search_entry_slot_with_domain (width:=width) bits r V E graph hg support root unique input control
      out inc hout hin hw labels wordRoom wf
  exact ⟨rooted,terminal,represented,doneKeys,doneCount,scratch,words,calls⟩

theorem search_entry_correct {width : Nat} (bits r : Nat) (V : List Nat)
    (E : Nat → Nat → Bool) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (wf : ∀ b,PaperHashHistory.WellFormed width ((PaperInitialSearchSeed.records input) b)) :
    let view := meaning (program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming))
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
    let order := view.answer.1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot)) ∧
      OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
      PaperWholeSpaceScratch.Empty bits (view.records .certificate) ∧
      view.words≤67108864*PaperInitialSearchFacts.volume graph V ∧
      view.calls≤4096*(PaperTimeClausesModel.graphSize E V+1) := by
  obtain ⟨rooted,terminal,⟨state,live,logical,rep,inventory,answer,_⟩,doneKeys,doneCount,scratch,words,calls⟩ :=
    search_entry_slot_correct (width:=width) bits r V E graph hg support root unique input control out inc hout hin hw labels wordRoom wf
  exact ⟨rooted,terminal,⟨state,live,logical,rep,inventory,answer⟩,doneKeys,doneCount,scratch,words,calls⟩

theorem search_correct {width : Nat} (bits r : Nat) (V : List Nat)
    (E : Nat → Nat → Bool) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup)
    (input : Records) (control : Cursors)
    (out : PaperRowWordModel.Rep bits (input .outgoing) graph.outgoing)
    (inc : PaperRowWordModel.Rep bits (input .incoming) graph.incoming)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v)
    (wordRoom : PaperMemberWordModel.Cell bits (16*PaperInitialSearchFacts.volume graph V+64))
    (wf : ∀ b,PaperHashHistory.WellFormed width ((PaperInitialSearchSeed.records input) b)) :
    let view := meaning (program width bits r V (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming))
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
    let order := view.answer.1
    RootedOrder E r V order ∧ Terminal E r order (History.run E 1 order (Size.initial r V)) ∧
      (∃ state live, LeafMachine.Model state order (History.run E 1 order (Size.initial r V)) ∧
        StoredRep bits view.records state graph live ∧ CertificateInventory bits V view.records state ∧
        view.answer.2=(state.base.certificate.next,state.base.nextSlot)) ∧
      OnlyDone bits (view.records .done) ∧ (view.records .done).length≤V.length ∧
      view.words≤67108864*PaperInitialSearchFacts.volume graph V ∧
      view.calls≤4096*(PaperTimeClausesModel.graphSize E V+1) := by
  obtain ⟨rooted,terminal,represented,doneKeys,doneCount,_,words,calls⟩ :=
    search_entry_correct (width:=width) bits r V E graph hg support root unique input control out inc hout hin hw labels wordRoom wf
  exact ⟨rooted,terminal,represented,doneKeys,doneCount,words,calls⟩

end DynamicLexBFS.PaperWholeSpaceInitialSearch
