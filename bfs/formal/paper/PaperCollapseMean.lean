module
public import PaperReclaimMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2 / S03.maintenance: the saved header is restored after actual
reclamation, and the fresh cell mapping is written by the existing client.
The produced banks, rather than a supplied future family, enter restoration. -/
namespace DynamicLexBFS.PaperCollapseMean
open History CertificateHeap PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperLeafFringeMean PaperReclaimMeanBase

def restored (state : CertificateReclaim.Stores Nat) (i fresh : Nat) (node : Node Nat) :
    CertificateReclaim.Stores Nat :=
  ⟨write state.heap i (some ⟨node.parent,node.born,.cell fresh⟩),
    CertificateCellMap.put state.cell fresh (some i),state.done⟩

def installProgram (width bits i fresh : Nat) (node : Node Nat) : Program width Unit :=
  charge 64 (bind (PaperCertificateWord.writeFrom width bits i (some ⟨node.parent,node.born,.cell fresh⟩) 7)
    (fun _ => PaperCellMapWord.write width bits fresh (some i)))

structure Post (bits : Nat) (before beforeDone records doneRecords : List Entry)
    (state : CertificateReclaim.Stores Nat) : Prop where
  represented : Rep bits records doneRecords state
  heap_closed : PaperCertificateWord.Closed bits state.heap
  frame : Frame bits before records
  certificate_length : records.length≤before.length+8
  done_length : doneRecords.length≤beforeDone.length

theorem rows_growth (width bits i n : Nat) (node : Node Nat) (records : List Entry) :
    (PaperCertificateWord.rowsFrom width bits i (some node) n records).length≤records.length+n := by
  induction n generalizing records with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have ht := ih (after records (PaperCertificateWord.action width bits i n (some node)))
    have hs := after_growth records (PaperCertificateWord.action width bits i n (some node))
    simp only [PaperCertificateWord.rowsFrom]
    omega

theorem install_correct {width : Nat} (bits i fresh : Nat) (node : Node Nat)
    (state : CertificateReclaim.Stores Nat) (records doneRecords : List Entry) (cc : Cursor)
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : i<2^bits) (hfresh : fresh<2^bits)
    (hp : node.parent<2^bits) (hb : node.born<2^bits) :
    Post bits records doneRecords (meaning (installProgram width bits i fresh node) cc records).records doneRecords
      (restored state i fresh node) ∧
      (meaning (installProgram width bits i fresh node) cc records).words=576 ∧
      (meaning (installProgram width bits i fresh node) cc records).calls=8 := by
  let value : Option (Node Nat) := some ⟨node.parent,node.born,.cell fresh⟩
  have hv : ∀ n,value=some n → PaperCertificateWord.Bound bits (PaperCertificateWord.row n) := by
    intro n he
    change some (⟨node.parent,node.born,.cell fresh⟩ : Node Nat)=some n at he
    have heq := Option.some.inj he
    rw [←heq]
    exact PaperCertificateWord.make_bound bits node.parent node.born (.cell fresh) hp hb
      (PaperCertificateWord.child_bound bits (.cell fresh) (by omega) hfresh)
  let a := meaning (PaperCertificateWord.writeFrom width bits i value 7) cc records
  have ha := PaperCertificateWord.write_correct bits i value records state.heap cc hm.heap hc hw (by omega) hi hv
  have hmap := PaperCellMapWord.node_frame bits records a.records state.cell hm.cell hsize ha.2.2.2.2
  have nm := PaperCellMapWord.write_node_frame bits fresh (some i) a.records (write state.heap i value)
    ha.1 hw hsize hfresh (by intro n he;cases he;exact hi)
  have cm := PaperCellMapWord.write_rep bits fresh (some i) a.records state.cell hmap hw hsize hfresh
    (by intro n he;cases he;exact hi)
  have ff : Frame bits a.records (after a.records (PaperCellMapWord.action width bits fresh (some i))) := by
    intro q hq
    exact PaperCellMapWord.write_other bits fresh (some i) a.records hw hsize hfresh
      (by intro n he;cases he;exact hi) q (by intro he;exact hq ⟨fresh,7,hfresh,hsize,he⟩)
  have alen : a.records.length≤records.length+7 := by
    change (meaning (PaperCertificateWord.writeFrom width bits i value 7) cc records).records.length≤records.length+7
    rw [(PaperCertificateWord.write_meaning width bits i 7 value records cc).1]
    exact rows_growth width bits i 7 _ records
  have blen : (after a.records (PaperCellMapWord.action width bits fresh (some i))).length≤a.records.length+1 :=
    after_growth a.records (PaperCellMapWord.action width bits fresh (some i))
  unfold installProgram
  rw [meaning_charge,meaning_bind]
  refine ⟨⟨⟨nm,cm,hm.done⟩,ha.2.1,
    PaperIndexedWordFrame.keeps_trans _ records a.records _ (node_frame bits records a.records hsize ha.2.2.2.2) ff,
    by
      change (after a.records (PaperCellMapWord.action width bits fresh (some i))).length≤records.length+8
      omega,
    Nat.le_refl _⟩,?_,?_⟩
  · change a.words+64+64=576
    have h : a.words=448 := ha.2.2.1
    omega
  · change a.calls+1=8
    have h : a.calls=7 := ha.2.2.2.1
    omega

def install {width : Nat} (bits i fresh : Nat) (node : Node Nat) (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result Banks :=
  let out := run seed (installProgram width bits i fresh node) old.certificate
  ⟨⟨out.value.2,old.done⟩,PaperVerifierMeter.units out+64,0⟩

theorem install_mean {width : Nat} (bits i fresh : Nat) (node : Node Nat) (state : CertificateReclaim.Stores Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : i<2^bits) (hfresh : fresh<2^bits)
    (hp : node.parent<2^bits) (hb : node.born<2^bits) (hroom : records.length+16<2^(width-2)) :
    ∃ nr nc,
      (∀ seed,Models seed nr doneRecords nc dc (install bits i fresh node seed (old seed)).value) ∧
      Post bits records doneRecords nr doneRecords (restored state i fresh node) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (install bits i fresh node seed (old seed)))≤
        4194304*PaperAffineHash.samples width := by
  let p := installProgram width bits i fresh node
  let spec := meaning p cc records
  have facts := install_correct (width:=width) bits i fresh node state records doneRecords cc hm hc hw hsize hi hfresh hp hb
  have calls : (meaning p cc records).calls=8 := by
    change (meaning (installProgram width bits i fresh node) cc records).calls=8
    exact facts.2.2
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate)
    cc records (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor) (by rw [calls];omega)
  refine ⟨spec.records,spec.cursor,?_,facts.1,?_⟩
  · intro seed
    have h := law.1 seed
    change Models seed (meaning p cc records).records doneRecords (meaning p cc records).cursor dc
      ⟨(run seed p (old seed).certificate).value.2,(old seed).done⟩
    generalize _hrun : run seed p (old seed).certificate=out at h ⊢
    exact ⟨h.1,h.2.2,(hold seed).done,(hold seed).done_cursor⟩
  · have execution : ∀ seed,install bits i fresh node seed (old seed)=
        ⟨⟨(run seed p (old seed).certificate).value.2,(old seed).done⟩,
          PaperVerifierMeter.units (run seed p (old seed).certificate)+64,0⟩ := by
      intro seed;rfl
    have cost : (fun seed => PaperVerifierMeter.units (install bits i fresh node seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed p (old seed).certificate)+64) := by
      funext seed
      exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have h:=law.2
    have words : (meaning p cc records).words=576 := by
      change (meaning (installProgram width bits i fresh node) cc records).words=576
      exact facts.2.1
    rw [words,calls] at h
    omega

def collapse {width : Nat} (bits fuel target fresh : Nat) (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result Banks :=
  let found := read bits target seed old
  match found.value.1 with
  | none => ⟨found.value.2,PaperVerifierMeter.units found+64,0⟩
  | some node =>
    let cleared := PaperReclaimMean.clear bits fuel target seed found.value.2
    let out := install bits target fresh node seed cleared.value
    ⟨out.value,PaperVerifierMeter.units found+PaperVerifierMeter.units cleared+PaperVerifierMeter.units out+128,0⟩

set_option maxHeartbeats 1000000 in
theorem collapse_mean {width : Nat} (bits fuel target fresh : Nat) (state : CertificateReclaim.Stores Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : target<2^bits) (hfresh : fresh<2^bits)
    (hroom : records.length+16<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd (collapse bits fuel target fresh seed (old seed)).value) ∧
      Post bits records doneRecords nr dr (CertificateCollapse.collapse fuel target fresh state).1 ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (collapse bits fuel target fresh seed (old seed)))≤
        2147483648*((CertificateCollapse.collapse fuel target fresh state).2+1)*PaperAffineHash.samples width := by
  let a := fun seed => read bits target seed (old seed)
  obtain ⟨ca,postA,meanA⟩ := read_mean bits target state records doneRecords cc dc old hold hm hw hsize hi hroom
  let next := fun seed => (a seed).value.2
  cases hn : state.heap target with
  | none =>
    have execution : ∀ seed,collapse bits fuel target fresh seed (old seed)=
        ⟨next seed,PaperVerifierMeter.units (a seed)+64,0⟩ := by
      intro seed;rw [collapse,(postA seed).2,hn]
    refine ⟨records,doneRecords,ca,dc,?_,?_,?_⟩
    · intro seed;rw [execution seed];exact (postA seed).1
    · rw [CertificateCollapse.collapse,hn]
      exact ⟨hm,hc,PaperIndexedWordFrame.keeps_refl _ _,by omega,Nat.le_refl _⟩
    · have cost : (fun seed => PaperVerifierMeter.units (collapse bits fuel target fresh seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+64) := by
        funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,CertificateCollapse.collapse,hn]
      dsimp only
      have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤4194304*PaperAffineHash.samples width := meanA
      omega
  | some node =>
    have bound := hc target node hi hn
    obtain ⟨br,bd,bc,bdc,postB,stableB,meanB⟩ := PaperReclaimMean.clear_mean bits fuel target state records doneRecords ca dc next
      (fun seed => (postA seed).1) hm hc hw hsize hi hroom droom
    let b := fun seed => PaperReclaimMean.clear bits fuel target seed (next seed)
    let afterB := fun seed => (b seed).value
    let source := (CertificateReclaim.clear fuel target state).1
    obtain ⟨nr,nc,postC,stableC,meanC⟩ := install_mean bits target fresh node source br bd bc bdc afterB postB
      stableB.represented stableB.heap_closed hw hsize hi hfresh bound.2.1 bound.2.2.1
      (by have h:=stableB.certificate_length;omega)
    let c := fun seed => install bits target fresh node seed (afterB seed)
    have execution : ∀ seed,collapse bits fuel target fresh seed (old seed)=
        ⟨(c seed).value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units (c seed)+128,0⟩ := by
      intro seed;rw [collapse,(postA seed).2,hn]
    refine ⟨nr,bd,nc,bdc,?_,?_,?_⟩
    · intro seed;rw [execution seed];exact postC seed
    · rw [CertificateCollapse.collapse,hn]
      exact ⟨stableC.represented,stableC.heap_closed,
        PaperIndexedWordFrame.keeps_trans _ records br nr stableB.frame stableC.frame,
        by have h:=stableB.certificate_length;have h2:=stableC.certificate_length;omega,stableB.done_length⟩
    · have cost : (fun seed => PaperVerifierMeter.units (collapse bits fuel target fresh seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units (c seed)+128) := by
        funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
        PaperAffineHash.mean_constant,CertificateCollapse.collapse,hn]
      dsimp only
      have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤4194304*PaperAffineHash.samples width := meanA
      have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤
          1073741824*((CertificateReclaim.clear fuel target state).2+1)*PaperAffineHash.samples width := meanB
      have mc : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (c seed))≤4194304*PaperAffineHash.samples width := meanC
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at mb ⊢
      omega

theorem supported_collapse_mean {width : Nat} (bits fresh : Nat) (state : CertificateReclaim.Stores Nat)
    (shape : Shape Nat) (parent born : Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hshape : CertificateHeap.Rep state.heap parent born shape) (hn : (handles shape).Nodup)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : root shape<2^bits) (hfresh : fresh<2^bits)
    (hroom : records.length+16<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd
        (collapse bits (CertificateReclaim.depth shape) (root shape) fresh seed (old seed)).value) ∧
      Post bits records doneRecords nr dr
        (CertificateCollapse.collapse (CertificateReclaim.depth shape) (root shape) fresh state).1 ∧
      CertificateHeap.Rep
        (CertificateCollapse.collapse (CertificateReclaim.depth shape) (root shape) fresh state).1.heap
        parent born (.cell (root shape) fresh) ∧
      (∀ i,i∉handles shape →
        (CertificateCollapse.collapse (CertificateReclaim.depth shape) (root shape) fresh state).1.heap i=state.heap i) ∧
      (∀ v,(CertificateCollapse.collapse (CertificateReclaim.depth shape) (root shape) fresh state).1.done v=
        if v∈CertificateReclaim.doneVertices shape then none else state.done v) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (collapse bits (CertificateReclaim.depth shape) (root shape) fresh seed (old seed)))≤
        17179869184*((handles shape).length+1)*PaperAffineHash.samples width := by
  obtain ⟨nr,dr,nc,nd,post,stable,mean⟩ := collapse_mean bits (CertificateReclaim.depth shape) (root shape) fresh
    state records doneRecords cc dc old hold hm hc hw hsize hi hfresh hroom droom
  have source := CertificateCollapse.collapse_correct_cost state shape parent born (CertificateReclaim.depth shape) fresh
    hshape hn (Nat.le_refl _)
  have frame := CertificateCollapse.collapse_rep_frame state shape parent born (CertificateReclaim.depth shape) fresh
    hshape hn (Nat.le_refl _)
  refine ⟨nr,dr,nc,nd,post,stable,frame.1,frame.2,source.2.2.1,?_⟩
  exact Nat.le_trans mean (Nat.mul_le_mul_right (PaperAffineHash.samples width) (by have h:=source.2.2.2;omega))

end DynamicLexBFS.PaperCollapseMean
