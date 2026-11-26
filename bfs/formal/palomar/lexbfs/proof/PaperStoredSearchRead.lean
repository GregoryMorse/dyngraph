module
public import PaperStoredSearchWork
public import PaperRowReadWord

@[expose] public section

/-! Actual returned front, incoming-row and done-index replies select the
continuation branches. Complete row materialization and every inspected
done lookup are paid. All dictionary clients and encodings are reused. -/
namespace DynamicLexBFS.PaperStoredSearchRead
open PaperBankProgram PaperHashBuckets PaperLinearCursor

structure Post (bits : Nat) (records : Records) (state : LeafMachine.State Nat)
    (graph : PaperGraphIndex.State Nat) : Prop where
  certificate : PaperMachineWord.Rep bits (records .certificate) state.base
  closed : PaperMachineWord.Closed bits state.base
  done : PaperPositionWordModel.Rep bits (records .done) state.done
  done_closed : PaperFringeMean.Closed bits state.done
  visited : state.visited=(fun v => (state.done v).isSome)
  outgoing : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing
  incoming : PaperRowWordModel.Rep bits (records .incoming) graph.incoming

def read (width bits p : Nat) (bank : Bank) (side : PaperRowWordModel.Native) : Program width (List Nat) :=
  lift bank (PaperRowReadWord.program width bits p side)

theorem read_correct {width : Nat} (bits p : Nat) (bank : Bank) (records : Records) (cursors : Cursors)
    (graph : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (hm : PaperRowWordModel.Rep bits (records bank) graph) (hc : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hw : 2*bits+2≤width) (hp : p<2^bits) :
    let view := meaning (read width bits p bank (PaperRowWordModel.native graph)) records cursors
    view.answer=(PaperGraphRead.row graph p).value ∧ view.records=records ∧
    (∀ v,v∈view.answer → v<2^bits) ∧
    view.words≤2097152*((PaperGraphRead.row graph p).value.length+1) ∧ view.calls=3 := by
  have source := PaperRowReadWord.correct bits p (records bank) graph rows (cursors bank) hm hc hg hw hp
  simp only [read,meaning_lift]
  refine ⟨source.answer,?_,source.values,?_,by rw [source.calls]⟩
  · rw [source.records,put_same]
  · have words := source.words
    omega

def peek (width bits : Nat) : Program width (Option (Nat × Nat)) :=
  lift .certificate (PaperFrontWordRead.peek width bits)

theorem peek_correct {width : Nat} (bits : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (hm : Post bits records state graph)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) :
    let view := meaning (peek width bits) records cursors
    view.answer=(IndexedFront.peek state.base.partition).1 ∧ view.records=records ∧
    view.words=192 ∧ view.calls≤3 ∧
    (∀ source v,view.answer=some (source,v) → PaperMemberWordModel.Cell bits source ∧ PaperMemberWordModel.Vertex bits v) := by
  have source := PaperFrontWordRead.peek_meaning bits (records .certificate) state.base.partition (cursors .certificate)
    hm.certificate.partition hw (by omega) hm.closed.cells
  have value := (PaperRecordingFront.peek_refines state.base.partition).1
  have bounds := PaperFrontWordRead.peek_bounds state.base.partition
  simp only [peek,meaning_lift,source,put_same]
  refine ⟨value,True.intro,by rw [bounds.1],by have h:=bounds.2;omega,?_⟩
  intro cell v he
  exact PaperFrontWordRead.peek_codes bits state.base.partition hm.closed.partition hm.closed.cells cell v he

def scan (width bits : Nat) : List Nat → Program width Bool
  | [] => .halt false 64
  | p::ps => charge 64 (bind (lift .done (PaperPrefixScanWord.read width bits p)) (fun found =>
      if found.isSome then .halt true 64 else scan width bits ps))

theorem scan_correct {width : Nat} (bits : Nat) (xs : List Nat) (done : CertificateLeafMap.Map Nat)
    (records : Records) (cursors : Cursors) (hm : PaperPositionWordModel.Rep bits (records .done) done)
    (hw : 2*bits+2≤width) (hx : ∀ v,v∈xs → v<2^bits) :
    let view := meaning (scan width bits xs) records cursors
    view.answer=(IndexedReach.scan (fun v => (done v).isSome) xs).1 ∧ view.records=records ∧
    view.words≤1024*(xs.length+1) ∧ view.calls≤2*xs.length := by
  induction xs generalizing records cursors with
  | nil => exact ⟨rfl,rfl,by change 64≤1024;decide,Nat.le_refl _⟩
  | cons p ps ih =>
    have first := PaperPrefixScanWord.read_correct bits p (records .done) done (cursors .done) hm hw (hx p List.mem_cons_self)
    let nc := put cursors .done (PaperLinearPolicy.choose (cursors .done) (records .done).length)
    have tail := ih (records:=records) (cursors:=nc) hm (fun v hv => hx v (List.mem_cons_of_mem _ hv))
    simp only [scan,meaning_charge,meaning_bind,meaning_lift,first,put_same]
    cases hp : done p with
    | none =>
      simp only [hp,Option.isSome_none,Bool.false_eq_true,ite_false,IndexedReach.scan]
      refine ⟨?_,tail.2.1,?_,?_⟩
      · simpa only [hp,Option.isSome_none,Bool.false_eq_true,ite_false,IndexedReach.scan] using tail.1
      · have h := tail.2.2.1
        change 192+(meaning (scan width bits ps) records nc).words+64≤1024*((p::ps).length+1)
        simp only [List.length_cons];omega
      · have h := tail.2.2.2
        change 2+(meaning (scan width bits ps) records nc).calls≤2*(p::ps).length
        simp only [List.length_cons];omega
    | some leaf =>
      simp only [hp,Option.isSome_some,ite_true,meaning,IndexedReach.scan]
      refine ⟨True.intro,True.intro,?_,?_⟩ <;> simp only [List.length_cons] <;> omega

def reach (width bits r v : Nat) (incoming : PaperRowWordModel.Native) : Program width Bool :=
  if v=r then .halt true 64 else
    charge 128 (bind (read width bits v .incoming incoming) (fun predecessors => scan width bits predecessors))

theorem reach_correct {width : Nat} (bits r v : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (rows : Nat → List Nat)
    (hm : Post bits records state graph) (hc : PaperRowWordModel.Closed bits graph.incoming)
    (hg : CircularIndex.Model graph.incoming rows) (hw : 2*bits+2≤width) (hv : v<2^bits) :
    let view := meaning (reach width bits r v (PaperRowWordModel.native graph.incoming)) records cursors
    view.answer=(IndexedReach.test (PaperFirstHitPass.neighbors graph.incoming) r state.visited v).1 ∧
    view.records=records ∧ view.words≤4194304*((PaperFirstHitPass.neighbors graph.incoming v).length+1) ∧
    view.calls≤2*(PaperFirstHitPass.neighbors graph.incoming v).length+3 := by
  by_cases he : v=r
  · simp only [reach,ite_eq_left he,meaning,IndexedReach.test]
    exact ⟨True.intro,True.intro,by omega,by omega⟩
  · let a := meaning (read width bits v .incoming (PaperRowWordModel.native graph.incoming)) records cursors
    have row := read_correct bits v .incoming records cursors graph.incoming rows hm.incoming hc hg hw hv
    have hdone : PaperPositionWordModel.Rep bits (a.records .done) state.done := by rw [row.2.1];exact hm.done
    have scanned := scan_correct bits a.answer state.done a.records a.cursors hdone hw row.2.2.1
    have lengthEq : a.answer.length=(PaperGraphRead.row graph.incoming v).value.length := congrArg List.length row.1
    simp only [reach,ite_eq_right he,meaning_charge,meaning_bind]
    refine ⟨?_,scanned.2.1.trans row.2.1,?_,?_⟩
    · rw [scanned.1,row.1,IndexedReach.test,ite_eq_right he,hm.visited]
      rfl
    · have h1 : a.words≤2097152*((PaperGraphRead.row graph.incoming v).value.length+1) := row.2.2.2.1
      have h2 := scanned.2.2.1
      change a.words+(meaning (scan width bits a.answer) a.records a.cursors).words+128≤_
      change a.words+(meaning (scan width bits a.answer) a.records a.cursors).words+128≤4194304*((PaperGraphRead.row graph.incoming v).value.length+1)
      omega
    · have h1 : a.calls=3 := row.2.2.2.2
      have h2 := scanned.2.2.2
      change a.calls+(meaning (scan width bits a.answer) a.records a.cursors).calls≤2*(PaperGraphRead.row graph.incoming v).value.length+3
      omega

end DynamicLexBFS.PaperStoredSearchRead
