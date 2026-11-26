module
public import PaperWholeSpaceReconstructPeak

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-! LEX:extra:reclamation and LEX:complexity:certificate_space. During a
subtree clear, the two resident dictionaries and the active migration
remain bounded by the records at entry. Released children no longer
contribute to the starting size of the next traversal. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionPoints
open CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean

def Within (cap : Nat) (points : List Nat) : Prop :=
  ∀ point ∈ points, point ≤ cap

theorem within_append {limit : Nat} {a b : List Nat}
    (first : Within limit a) (rest : Within limit b) : Within limit (a ++ b) :=
  fun point member => (List.mem_append.mp member).elim (first point) (rest point)

theorem within_mono {a b : Nat} {points : List Nat} (bound : Within a points)
    (enlarge : a ≤ b) : Within b points :=
  fun point member => Nat.le_trans (bound point member) enlarge

theorem read_peak {width : Nat} (bits i : Nat) (heap : Heap Nat) (records live : List Entry)
    (cc dc : Cursor) (seed : PaperAffineHash.Seed width) (old : Banks)
    (hold : Models seed records live cc dc old)
    (rep : PaperCertificateWord.Rep bits records heap) (hw : 2*bits+3≤width)
    (size : 7<2^bits) (valid : i<2^bits)
    (room : records.length+16<2^(width-2)) (doneRoom : live.length+16<2^(width-2)) :
    Within (128*(records.length+live.length+16))
      (certificate seed (PaperCertificateWord.read width bits i) old) := by
  have view := PaperCertificateWord.read_meaning (width:=width) bits i records heap cc rep hw (by omega) valid
  have calls : (meaning (PaperCertificateWord.read width bits i) cc records).calls≤7 := by
    rw [view]
    exact Nat.le_refl 7
  intro point seen
  have words := certificate_peak seed old _ records live cc dc hold (by omega) 7 calls
    (by omega) (by omega) point seen
  omega

theorem erase_peak {width : Nat} (bits i : Nat) (data : Data Nat)
    (state : CertificateReclaim.Stores Nat) (records live : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records live cc dc (old seed))
    (rep : PaperReclaimMeanBase.Rep bits records live state) (closed : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (valid : i<2^bits)
    (dataBound : PaperCertificateWord.DataBound bits data)
    (room : records.length+16<2^(width-2)) (doneRoom : live.length+16<2^(width-2)) (seed : PaperAffineHash.Seed width) :
    Within (128*(records.length+live.length+16)) (erase bits i data seed (old seed)) := by
  let client := PaperReclaimMeanBase.eraseCertificate width bits i data
  let clearDone := PaperReclaimMeanBase.eraseDone width bits data
  let view := meaning client cc records
  have spec := PaperReclaimMeanBase.erase_correct (width:=width) bits i data state records live cc dc rep closed hw
    size valid dataBound
  have calls : (meaning client cc records).calls≤8 := spec.certificate_calls
  have doneCalls : (meaning clearDone dc live).calls≤1 := spec.done_calls
  have small : view.records.length≤records.length := spec.certificate_length
  have returned := (PaperRequestMean.correct_mean (by omega : 2≤width) client
    (fun h => (old h).certificate) cc records (fun h => (hold h).certificate)
    (fun h => (hold h).certificate_cursor) (by omega)).1 seed
  let next : Banks := ⟨(run seed client (old seed).certificate).value.2,(old seed).done⟩
  have nextModel : Models seed view.records live view.cursor dc next :=
    ⟨returned.1,returned.2.2,(hold seed).done,(hold seed).done_cursor⟩
  change Within _ (certificate seed client (old seed) ++ done seed clearDone next)
  apply within_append
  · intro point seen
    have words := certificate_peak seed (old seed) client records live cc dc (hold seed)
      (by omega) 8 calls (by omega) (by omega) point seen
    omega
  · intro point seen
    have words := done_peak seed next clearDone view.records live view.cursor dc nextModel (by omega)
      1 doneCalls (by omega) (by omega) point seen
    omega

theorem clear_peak {width : Nat} (bits fuel i : Nat) (state : CertificateReclaim.Stores Nat)
    (records live : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records live cc dc (old seed))
    (rep : PaperReclaimMeanBase.Rep bits records live state) (closed : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (valid : i<2^bits)
    (room : records.length+16<2^(width-2)) (doneRoom : live.length+16<2^(width-2)) :
    ∀ seed, Within (128*(records.length+live.length+16)) (clear bits fuel i seed (old seed)) := by
  induction fuel generalizing i state records live cc dc old with
  | zero =>
    intro seed point seen
    change point ∈ [resident (old seed)] at seen
    rw [List.mem_singleton.mp seen]
    have words := resident_peak seed (old seed) records live cc dc (hold seed) (by omega) (by omega) (by omega)
    omega
  | succ fuel ih =>
    let next := fun seed => (PaperReclaimMeanBase.read bits i seed (old seed)).value.2
    obtain ⟨nc,found,_⟩ := PaperReclaimMeanBase.read_mean bits i state records live cc dc old hold rep hw size valid room
    have nextModel (seed) : Models seed records live nc dc (next seed) := (found seed).1
    intro seed
    rw [clear,(found seed).2]
    apply within_append (read_peak bits i state.heap records live cc dc seed (old seed) (hold seed) rep.heap
      hw size valid room doneRoom)
    cases reply : state.heap i with
    | none =>
      intro point seen
      change point ∈ [resident (next seed)] at seen
      rw [List.mem_singleton.mp seen]
      have words := resident_peak seed (next seed) records live nc dc (nextModel seed) (by omega) (by omega) (by omega)
      omega
    | some node =>
      have bound := closed i node valid reply
      have dataBound := PaperReclaimMeanBase.node_data_bound bits node bound
      have last := erase_peak bits i node.data state records live nc dc next nextModel rep closed hw size valid dataBound
        room doneRoom seed
      cases kind : node.data with
      | cell cell => simpa only [kind, next] using last
      | done vertex time => simpa only [kind, next] using last
      | branch event time left right =>
        have leftBound : left<2^bits := by
          simpa only [PaperCertificateWord.row,PaperCertificateWord.dataLeft,kind] using bound.2.2.2.2.2.1
        have rightBound : right<2^bits := by
          simpa only [PaperCertificateWord.row,PaperCertificateWord.dataRight,kind] using bound.2.2.2.2.2.2
        let leftState := (CertificateReclaim.clear fuel left state).1
        let leftRun := fun hash => (PaperReclaimMean.clear bits fuel left hash (next hash)).value
        obtain ⟨lr,ld,lc,ldc,returnedL,stableL,_⟩ := PaperReclaimMean.clear_mean bits fuel left state records live nc dc
          next nextModel rep closed hw size leftBound room doneRoom
        have leftCert : lr.length≤records.length := stableL.certificate_length
        have leftDone : ld.length≤live.length := stableL.done_length
        have rightPeak := ih right leftState lr ld lc ldc leftRun returnedL stableL.represented stableL.heap_closed
          rightBound (by omega) (by omega) seed
        let rightState := (CertificateReclaim.clear fuel right leftState).1
        let rightRun := fun hash => (PaperReclaimMean.clear bits fuel right hash (leftRun hash)).value
        obtain ⟨rr,rd,rc,rdc,returnedR,stableR,_⟩ := PaperReclaimMean.clear_mean bits fuel right leftState lr ld lc ldc
          leftRun returnedL stableL.represented stableL.heap_closed hw size rightBound (by omega) (by omega)
        have rightCert : rr.length≤lr.length := stableR.certificate_length
        have rightDone : rd.length≤ld.length := stableR.done_length
        have finalPeak := erase_peak bits i node.data rightState rr rd rc rdc rightRun returnedR stableR.represented
          stableR.heap_closed hw size valid dataBound (by omega) (by omega) seed
        simp only [kind] at finalPeak ⊢
        change Within _ (clear bits fuel left seed (next seed) ++ clear bits fuel right seed (leftRun seed) ++
          erase bits i (.branch event time left right) seed (rightRun seed))
        have leftPeak := ih left state records live nc dc next nextModel rep closed leftBound room doneRoom seed
        have rightFits : 128*(lr.length+ld.length+16)≤128*(records.length+live.length+16) := by omega
        have finalFits : 128*(rr.length+rd.length+16)≤128*(records.length+live.length+16) := by omega
        exact within_append (within_append leftPeak (within_mono rightPeak rightFits)) (within_mono finalPeak finalFits)

end DynamicLexBFS.PaperWholeSpaceCorrectionPoints
