module
public import PaperWholeSpaceReclaimEffect

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Compose the exact erase effect in the executed left/right/root
reclamation order. The usual read and representation laws supply each
successor model and the bounded addresses. -/
namespace DynamicLexBFS.PaperWholeSpaceReclaimEffect
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperLeafFringeMean
open PaperReclaimMeanBase PaperReclaimMean

theorem clear_returns {width : Nat} (bits fuel i : Nat) (state : CertificateReclaim.Stores Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hi : i<2^bits)
    (room : records.length+16<2^(width-2)) (doneRoom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd (clear bits fuel i seed (old seed)).value) ∧
      Stable bits records doneRecords nr dr (CertificateReclaim.clear fuel i state).1 ∧
      Effect bits records doneRecords nr dr := by
  induction fuel generalizing i state records doneRecords cc dc old with
  | zero =>
    exact ⟨records,doneRecords,cc,dc,hold,
      ⟨hm,hc,PaperIndexedWordFrame.keeps_refl _ _,Nat.le_refl _,Nat.le_refl _⟩,
      effect_refl bits records doneRecords⟩
  | succ fuel ih =>
    let a := fun seed => read bits i seed (old seed)
    obtain ⟨ca,postA,_⟩ := read_mean bits i state records doneRecords cc dc old hold hm hw size hi room
    let next := fun seed => (a seed).value.2
    cases found : state.heap i with
    | none =>
      refine ⟨records,doneRecords,ca,dc,?_,?_,effect_refl bits records doneRecords⟩
      · intro seed
        rw [clear,(postA seed).2,found]
        exact (postA seed).1
      · rw [CertificateReclaim.clear,found]
        exact ⟨hm,hc,PaperIndexedWordFrame.keeps_refl _ _,Nat.le_refl _,Nat.le_refl _⟩
    | some node =>
      have bound := hc i node hi found
      have dataBound := node_data_bound bits node bound
      have leaf (noBranch : ∀ k t l r,node.data≠Data.branch k t l r) :
          ∃ nr dr nc nd,
            (∀ seed,Models seed nr dr nc nd (clear bits (fuel+1) i seed (old seed)).value) ∧
            Stable bits records doneRecords nr dr (CertificateReclaim.clear (fuel+1) i state).1 ∧
            Effect bits records doneRecords nr dr := by
        obtain ⟨nr,dr,nc,nd,post,stable,effect⟩ := erase_returns (width:=width) bits i node.data state
          records doneRecords ca dc next (fun seed => (postA seed).1) hm hc hw size hi dataBound room doneRoom
        refine ⟨nr,dr,nc,nd,?_,?_,effect⟩
        · intro seed
          rw [clear,(postA seed).2,found]
          dsimp only
          cases eq : node.data with
          | cell => simpa only [next,a,eq] using post seed
          | done => simpa only [next,a,eq] using post seed
          | branch k t l r => exact (noBranch k t l r eq).elim
        · rw [clear_leaf bits fuel i state node found noBranch]
          exact stable
      cases data : node.data with
      | cell => exact leaf (by intro k t l r eq;rw [data] at eq;cases eq)
      | done => exact leaf (by intro k t l r eq;rw [data] at eq;cases eq)
      | branch kind t left right =>
        have hl : left<2^bits := by
          simpa only [PaperCertificateWord.row,PaperCertificateWord.dataLeft,data] using bound.2.2.2.2.2.1
        have hr : right<2^bits := by
          simpa only [PaperCertificateWord.row,PaperCertificateWord.dataRight,data] using bound.2.2.2.2.2.2
        let afterL := fun seed => (clear bits fuel left seed (next seed)).value
        let ls := (CertificateReclaim.clear fuel left state).1
        obtain ⟨lr,ld,lc,ldc,postL,stableL,effectL⟩ := ih left state records doneRecords ca dc next
          (fun seed => (postA seed).1) hm hc hl room doneRoom
        let afterR := fun seed => (clear bits fuel right seed (afterL seed)).value
        let rs := (CertificateReclaim.clear fuel right ls).1
        obtain ⟨rr,rd,rc,rdc,postR,stableR,effectR⟩ := ih right ls lr ld lc ldc afterL postL
          stableL.represented stableL.heap_closed hr
          (by have h:=stableL.certificate_length;omega) (by have h:=stableL.done_length;omega)
        obtain ⟨er,ed,ec,edc,postE,stableE,effectE⟩ := erase_returns (width:=width) bits i node.data rs rr rd rc rdc
          afterR postR stableR.represented stableR.heap_closed hw size hi dataBound
          (by have h:=stableL.certificate_length;have h' :=stableR.certificate_length;omega)
          (by have h:=stableL.done_length;have h' :=stableR.done_length;omega)
        refine ⟨er,ed,ec,edc,?_,?_,effect_trans bits records doneRecords lr ld er ed effectL
          (effect_trans bits lr ld rr rd er ed effectR effectE)⟩
        · intro seed
          rw [clear,(postA seed).2,found]
          dsimp only
          simpa only [afterR,afterL,next,a,data] using postE seed
        · rw [CertificateReclaim.clear,found]
          dsimp only
          simpa only [data,ls,rs] using stable_trans bits records doneRecords lr ld er ed ls _ stableL
            (stable_trans bits lr ld rr rd er ed rs _ stableR stableE)

end DynamicLexBFS.PaperWholeSpaceReclaimEffect
