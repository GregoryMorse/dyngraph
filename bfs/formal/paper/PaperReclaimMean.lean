module
public import PaperReclaimMeanBase

@[expose] public section

set_option maxRecDepth 2048

/-! D2: execute the destructive subtree traversal on the same returned banks.
Its cost is derived from the actual source recursion. The old shape supplies
the visit bound and sufficient fuel; no terminating execution or visit budget
is a premise of the final supported-subtree theorem. -/
namespace DynamicLexBFS.PaperReclaimMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperLeafFringeMean PaperReclaimMeanBase

def clear {width : Nat} (bits : Nat) : Nat → Nat → PaperAffineHash.Seed width → Banks →
    PaperVerifierMeter.Result Banks
  | 0,_,_,old => ⟨old,64,0⟩
  | fuel+1,i,seed,old =>
    let found := read bits i seed old
    match found.value.1 with
    | none => ⟨found.value.2,PaperVerifierMeter.units found+64,0⟩
    | some node =>
      match node.data with
      | .branch _ _ left right =>
        let l := clear bits fuel left seed found.value.2
        let r := clear bits fuel right seed l.value
        let out := erase bits i node.data seed r.value
        ⟨out.value,PaperVerifierMeter.units found+PaperVerifierMeter.units l+
          PaperVerifierMeter.units r+PaperVerifierMeter.units out+128,0⟩
      | .cell _ | .done _ _ =>
        let out := erase bits i node.data seed found.value.2
        ⟨out.value,PaperVerifierMeter.units found+PaperVerifierMeter.units out+64,0⟩

theorem stable_trans (bits : Nat) (a ad b bd c cd : List Entry)
    (middle final : CertificateReclaim.Stores Nat) (h1 : Stable bits a ad b bd middle)
    (h2 : Stable bits b bd c cd final) : Stable bits a ad c cd final :=
  ⟨h2.represented,h2.heap_closed,PaperIndexedWordFrame.keeps_trans _ a b c h1.frame h2.frame,
    Nat.le_trans h2.certificate_length h1.certificate_length,Nat.le_trans h2.done_length h1.done_length⟩

theorem clear_leaf (bits fuel i : Nat) (state : CertificateReclaim.Stores Nat) (node : Node Nat)
    (hn : state.heap i=some node) (hl : ∀ k t l r,node.data≠Data.branch k t l r) :
    CertificateReclaim.clear (fuel+1) i state=(CertificateReclaim.eraseRoot state i node.data,4) := by
  cases bits
  all_goals
    rw [CertificateReclaim.clear,hn]
    dsimp only
    cases hd : node.data with
    | cell c => rfl
    | done v t => rfl
    | branch k t l r => exact False.elim (hl k t l r hd)

set_option maxHeartbeats 1000000 in
theorem clear_mean {width : Nat} (bits fuel i : Nat) (state : CertificateReclaim.Stores Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : i<2^bits)
    (hroom : records.length+16<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd (clear bits fuel i seed (old seed)).value) ∧
      Stable bits records doneRecords nr dr (CertificateReclaim.clear fuel i state).1 ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (clear bits fuel i seed (old seed)))≤
        1073741824*((CertificateReclaim.clear fuel i state).2+1)*PaperAffineHash.samples width := by
  induction fuel generalizing i state records doneRecords cc dc old with
  | zero =>
    refine ⟨records,doneRecords,cc,dc,hold,
      ⟨hm,hc,PaperIndexedWordFrame.keeps_refl _ _,Nat.le_refl _,Nat.le_refl _⟩,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤1073741824*(0+1)*PaperAffineHash.samples width
    rw [PaperAffineHash.mean_constant];omega
  | succ fuel ih =>
    let a := fun seed => read bits i seed (old seed)
    obtain ⟨ca,postA,meanA⟩ := read_mean bits i state records doneRecords cc dc old hold hm hw hsize hi hroom
    let next := fun seed => (a seed).value.2
    cases hn : state.heap i with
    | none =>
      have execution : ∀ seed,clear bits (fuel+1) i seed (old seed)=
          ⟨next seed,PaperVerifierMeter.units (a seed)+64,0⟩ := by
        intro seed
        rw [clear,(postA seed).2,hn]
      refine ⟨records,doneRecords,ca,dc,?_,?_,?_⟩
      · intro seed;rw [execution seed];exact (postA seed).1
      · rw [CertificateReclaim.clear,hn]
        exact ⟨hm,hc,PaperIndexedWordFrame.keeps_refl _ _,Nat.le_refl _,Nat.le_refl _⟩
      · have cost : (fun seed => PaperVerifierMeter.units (clear bits (fuel+1) i seed (old seed)))=
            (fun seed => PaperVerifierMeter.units (a seed)+64) := by
          funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
        rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
        have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤4194304*PaperAffineHash.samples width := meanA
        rw [CertificateReclaim.clear,hn]
        dsimp only
        omega
    | some node =>
      have bound := hc i node hi hn
      have db := node_data_bound bits node bound
      have leaf (hl : ∀ k t l r,node.data≠Data.branch k t l r) :
          ∃ nr dr nc nd,
            (∀ seed,Models seed nr dr nc nd (clear bits (fuel+1) i seed (old seed)).value) ∧
            Stable bits records doneRecords nr dr (CertificateReclaim.clear (fuel+1) i state).1 ∧
            PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (clear bits (fuel+1) i seed (old seed)))≤
              1073741824*((CertificateReclaim.clear (fuel+1) i state).2+1)*PaperAffineHash.samples width := by
        obtain ⟨nr,dr,nc,nd,postB,stableB,meanB⟩ := erase_mean bits i node.data state records doneRecords ca dc next
          (fun seed => (postA seed).1) hm hc hw hsize hi db hroom droom
        let b := fun seed => erase bits i node.data seed (next seed)
        have execution : ∀ seed,clear bits (fuel+1) i seed (old seed)=
            ⟨(b seed).value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+64,0⟩ := by
          intro seed
          rw [clear,(postA seed).2,hn]
          dsimp only
          cases hd : node.data with
          | cell c => simp only [b,a,next,hd]
          | done v t => simp only [b,a,next,hd]
          | branch k t l r => exact False.elim (hl k t l r hd)
        refine ⟨nr,dr,nc,nd,?_,?_,?_⟩
        · intro seed;rw [execution seed];exact postB seed
        · rw [clear_leaf bits fuel i state node hn hl];exact stableB
        · have cost : (fun seed => PaperVerifierMeter.units (clear bits (fuel+1) i seed (old seed)))=
              (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+64) := by
            funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
          rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
            clear_leaf bits fuel i state node hn hl]
          dsimp only
          have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤4194304*PaperAffineHash.samples width := meanA
          have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤8388608*PaperAffineHash.samples width := meanB
          omega
      cases hd : node.data with
      | cell c => exact leaf (by intro k t l r he;rw [hd] at he;cases he)
      | done v t => exact leaf (by intro k t l r he;rw [hd] at he;cases he)
      | branch kind time left right =>
        have hl : left<2^bits := by simpa only [PaperCertificateWord.row,PaperCertificateWord.dataLeft,hd] using bound.2.2.2.2.2.1
        have hr : right<2^bits := by simpa only [PaperCertificateWord.row,PaperCertificateWord.dataRight,hd] using bound.2.2.2.2.2.2
        let lstate := (CertificateReclaim.clear fuel left state).1
        obtain ⟨lr,ld,lc,ldc,postL,stableL,meanL⟩ := ih left state records doneRecords ca dc next
          (fun seed => (postA seed).1) hm hc hl hroom droom
        let l := fun seed => clear bits fuel left seed (next seed)
        let afterL := fun seed => (l seed).value
        obtain ⟨rr,rd,rc,rdc,postR,stableR,meanR⟩ := ih right lstate lr ld lc ldc afterL postL
          stableL.represented stableL.heap_closed hr
          (by have h:=stableL.certificate_length;omega) (by have h:=stableL.done_length;omega)
        let r := fun seed => clear bits fuel right seed (afterL seed)
        let rstate := (CertificateReclaim.clear fuel right lstate).1
        let afterR := fun seed => (r seed).value
        obtain ⟨er,ed,ec,edc,postE,stableE,meanE⟩ := erase_mean bits i node.data rstate rr rd rc rdc afterR postR
          stableR.represented stableR.heap_closed hw hsize hi db
          (by have h:=stableL.certificate_length;have h2:=stableR.certificate_length;omega)
          (by have h:=stableL.done_length;have h2:=stableR.done_length;omega)
        let e := fun seed => erase bits i node.data seed (afterR seed)
        have execution : ∀ seed,clear bits (fuel+1) i seed (old seed)=
            ⟨(e seed).value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (l seed)+
              PaperVerifierMeter.units (r seed)+PaperVerifierMeter.units (e seed)+128,0⟩ := by
          intro seed
          rw [clear,(postA seed).2,hn]
          dsimp only
          simp only [a,next,l,afterL,r,afterR,e,hd]
        refine ⟨er,ed,ec,edc,?_,?_,?_⟩
        · intro seed;rw [execution seed];exact postE seed
        · rw [CertificateReclaim.clear,hn]
          dsimp only
          simpa only [hd,lstate,rstate] using
            stable_trans bits records doneRecords lr ld er ed lstate _ stableL
              (stable_trans bits lr ld rr rd er ed rstate _ stableR stableE)
        · have cost : (fun seed => PaperVerifierMeter.units (clear bits (fuel+1) i seed (old seed)))=
              (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (l seed)+
                PaperVerifierMeter.units (r seed)+PaperVerifierMeter.units (e seed)+128) := by
            funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
          rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
            PaperAffineHash.mean_add,PaperAffineHash.mean_constant,CertificateReclaim.clear,hn]
          dsimp only
          simp only [hd]
          have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤4194304*PaperAffineHash.samples width := meanA
          have ml : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (l seed))≤
              1073741824*((CertificateReclaim.clear fuel left state).2+1)*PaperAffineHash.samples width := meanL
          have mr : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (r seed))≤
              1073741824*((CertificateReclaim.clear fuel right lstate).2+1)*PaperAffineHash.samples width := meanR
          have me : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (e seed))≤8388608*PaperAffineHash.samples width := meanE
          simp only [lstate,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at ml mr ⊢
          omega

theorem supported_clear_mean {width : Nat} (bits : Nat) (state : CertificateReclaim.Stores Nat)
    (shape : Shape Nat) (parent born : Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hshape : CertificateHeap.Rep state.heap parent born shape) (hn : (handles shape).Nodup)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hi : root shape<2^bits)
    (hroom : records.length+16<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd
        (clear bits (CertificateReclaim.depth shape) (root shape) seed (old seed)).value) ∧
      Stable bits records doneRecords nr dr (CertificateReclaim.clear (CertificateReclaim.depth shape) (root shape) state).1 ∧
      CertificateReclaim.Cleared state (CertificateReclaim.clear (CertificateReclaim.depth shape) (root shape) state).1 shape ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (clear bits (CertificateReclaim.depth shape) (root shape) seed (old seed)))≤
        8589934592*((handles shape).length+1)*PaperAffineHash.samples width := by
  obtain ⟨nr,dr,nc,nd,post,stable,mean⟩ := clear_mean bits (CertificateReclaim.depth shape) (root shape)
    state records doneRecords cc dc old hold hm hc hw hsize hi hroom droom
  have source := CertificateReclaim.clear_correct_cost state shape parent born (CertificateReclaim.depth shape)
    hshape hn (Nat.le_refl _)
  refine ⟨nr,dr,nc,nd,post,stable,source.1,?_⟩
  exact Nat.le_trans mean (Nat.mul_le_mul_right (PaperAffineHash.samples width) (by have h:=source.2;omega))

end DynamicLexBFS.PaperReclaimMean
