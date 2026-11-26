module
public import PaperWholeSpaceClearEffect
public import PaperCollapseMean

@[expose] public section

set_option maxHeartbeats 1000000

/-! Collapse restores the surviving root and its fresh cell-map entry.
Those are legal columns. All other certificate fields and the exact
erase-only done effect pass through to the next phase. -/
namespace DynamicLexBFS.PaperWholeSpaceReclaimEffect
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperLeafFringeMean PaperReclaimMeanBase PaperCollapseMean PaperIndexedWordFrame PaperWholeSpaceFieldSupport

theorem install_outside {width : Nat} (bits i fresh : Nat) (node : Node Nat)
    (records : List Entry) (cc : Cursor) (hw : 2*bits+3≤width) (size : 7<2^bits)
    (hi : i<2^bits) (hf : fresh<2^bits) (hp : node.parent<2^bits) (hb : node.born<2^bits) :
    Keeps (OffFields bits) records (meaning (installProgram width bits i fresh node) cc records).records := by
  let value : Option (Node Nat) := some ⟨node.parent,node.born,.cell fresh⟩
  let a := meaning (PaperCertificateWord.writeFrom width bits i value 7) cc records
  have hv : ∀ n,value=some n → PaperCertificateWord.Bound bits (PaperCertificateWord.row n) := by
    intro n he
    change some (⟨node.parent,node.born,.cell fresh⟩ : Node Nat)=some n at he
    rw [←Option.some.inj he]
    exact PaperCertificateWord.make_bound bits node.parent node.born (.cell fresh) hp hb
      (PaperCertificateWord.child_bound bits (.cell fresh) (by omega) hf)
  have first := node_off_fields bits records a.records
    (PaperCertificateWord.write_frame (width:=width) bits i value records cc hw (by omega) hi hv)
  have final := write_map_off_fields (width:=width) bits fresh (some i) a.records a.cursor hw size hf
    (by intro n he;cases he;exact hi)
  simpa only [installProgram,meaning_charge,meaning_bind] using keeps_trans _ records a.records _ first final

theorem install_returns {width : Nat} (bits i fresh : Nat) (node : Node Nat)
    (state : CertificateReclaim.Stores Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hi : i<2^bits) (hf : fresh<2^bits)
    (hp : node.parent<2^bits) (hb : node.born<2^bits) (room : records.length+16<2^(width-2)) :
    ∃ nr nc,
      (∀ seed,Models seed nr doneRecords nc dc (install bits i fresh node seed (old seed)).value) ∧
      PaperCollapseMean.Post bits records doneRecords nr doneRecords (restored state i fresh node) ∧
      Effect bits records doneRecords nr doneRecords := by
  let p := installProgram width bits i fresh node
  let spec := meaning p cc records
  have checked := install_correct (width:=width) bits i fresh node state records doneRecords cc hm hc hw size hi hf hp hb
  have calls : spec.calls=8 := checked.2.2
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate)
    cc records (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor)
    (by change records.length+spec.calls<2^(width-2);omega)
  refine ⟨spec.records,spec.cursor,?_,checked.1,⟨install_outside bits i fresh node records cc hw size hi hf hp hb,fun _ h => h⟩⟩
  intro seed
  have proved := law.1 seed
  change Models seed (meaning p cc records).records doneRecords (meaning p cc records).cursor dc
    ⟨(run seed p (old seed).certificate).value.2,(old seed).done⟩
  generalize _execution : run seed p (old seed).certificate=out at proved ⊢
  exact ⟨proved.1,proved.2.2,(hold seed).done,(hold seed).done_cursor⟩

theorem collapse_returns {width : Nat} (bits fuel target fresh : Nat) (state : CertificateReclaim.Stores Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : Rep bits records doneRecords state) (hc : PaperCertificateWord.Closed bits state.heap)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hi : target<2^bits) (hf : fresh<2^bits)
    (room : records.length+16<2^(width-2)) (doneRoom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd (collapse bits fuel target fresh seed (old seed)).value) ∧
      PaperCollapseMean.Post bits records doneRecords nr dr (CertificateCollapse.collapse fuel target fresh state).1 ∧
      Effect bits records doneRecords nr dr := by
  let a := fun seed => read bits target seed (old seed)
  obtain ⟨ca,postA,_⟩ := read_mean bits target state records doneRecords cc dc old hold hm hw size hi room
  let next := fun seed => (a seed).value.2
  cases found : state.heap target with
  | none =>
    refine ⟨records,doneRecords,ca,dc,?_,?_,effect_refl bits records doneRecords⟩
    · intro seed
      rw [collapse,(postA seed).2,found]
      exact (postA seed).1
    · rw [CertificateCollapse.collapse,found]
      exact ⟨hm,hc,keeps_refl _ _,by omega,Nat.le_refl _⟩
  | some node =>
    have bound := hc target node hi found
    obtain ⟨br,bd,bc,bdc,postB,stableB,effectB⟩ := clear_returns (width:=width) bits fuel target state records doneRecords
      ca dc next (fun seed => (postA seed).1) hm hc hw size hi room doneRoom
    let cleared := fun seed => (PaperReclaimMean.clear bits fuel target seed (next seed)).value
    let source := (CertificateReclaim.clear fuel target state).1
    obtain ⟨nr,nc,postC,stableC,effectC⟩ := install_returns (width:=width) bits target fresh node source br bd bc bdc
      cleared postB stableB.represented stableB.heap_closed hw size hi hf bound.2.1 bound.2.2.1
      (by have h:=stableB.certificate_length;omega)
    let c := fun seed => install bits target fresh node seed (cleared seed)
    have execution : ∀ seed,collapse bits fuel target fresh seed (old seed)=
        ⟨(c seed).value,PaperVerifierMeter.units (a seed)+
          PaperVerifierMeter.units (PaperReclaimMean.clear bits fuel target seed (next seed))+
          PaperVerifierMeter.units (c seed)+128,0⟩ := by
      intro seed
      rw [collapse,(postA seed).2,found]
    refine ⟨nr,bd,nc,bdc,?_,?_,effect_trans bits records doneRecords br bd nr bd effectB effectC⟩
    · intro seed
      rw [execution seed]
      exact postC seed
    · rw [CertificateCollapse.collapse,found]
      refine ⟨stableC.represented,stableC.heap_closed,
        keeps_trans _ records br nr stableB.frame stableC.frame,?_,stableB.done_length⟩
      have first := stableB.certificate_length
      have second := stableC.certificate_length
      omega

end DynamicLexBFS.PaperWholeSpaceReclaimEffect
