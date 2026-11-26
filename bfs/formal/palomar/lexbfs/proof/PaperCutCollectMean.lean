module
public import PaperCutMeanDomains

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2: actual cut-root collection threads the banks produced by destructive
collapse and the incremented slot counter. Held member lists are retained by
reference; this loop does not scan them or copy a retained prefix. -/
namespace DynamicLexBFS.PaperCutCollectMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperLeafFringeMean

structure Output where
  rows : List (Nat × List Nat)
  nextSlot : Nat
  banks : Banks

def collect {width : Nat} (bits nextNode : Nat) : List (Nat × List Nat) → Nat →
    PaperAffineHash.Seed width → Banks → PaperVerifierMeter.Result Output
  | [],slot,_,old => ⟨⟨[],slot,old⟩,64,0⟩
  | (target,C)::rest,slot,seed,old =>
    let first := PaperCollapseMean.collapse bits nextNode target slot seed old
    let out := collect bits nextNode rest (slot+1) seed first.value
    ⟨⟨(slot,C)::out.value.rows,out.value.nextSlot,out.value.banks⟩,
      PaperVerifierMeter.units first+PaperVerifierMeter.units out+128,0⟩

structure Post (bits : Nat) (before beforeDone records doneRecords : List Entry)
    (groups : List (Nat × List Nat)) (state : CollapseView.State Nat) : Prop where
  represented : PaperReclaimMeanBase.Rep bits records doneRecords (CutCollect.execute groups state).state.stores
  heap_closed : PaperCertificateWord.Closed bits (CutCollect.execute groups state).state.stores.heap
  frame : PaperReclaimMeanBase.Frame bits before records
  certificate_length : records.length≤before.length+8*groups.length
  done_length : doneRecords.length≤beforeDone.length

theorem collect_mean {width : Nat} (bits : Nat) (groups : List (Nat × List Nat)) (state : CollapseView.State Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperReclaimMeanBase.Rep bits records doneRecords state.stores)
    (hc : PaperCertificateWord.Closed bits state.stores.heap)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hx : ∀ entry,entry∈groups → entry.1<2^bits) (hslot : state.nextSlot+groups.length<2^bits)
    (hroom : records.length+8*groups.length+16<2^(width-2)) (droom : doneRecords.length+16<2^(width-2)) :
    ∃ nr dr nc nd,
      (∀ seed,Models seed nr dr nc nd (collect bits state.nextNode groups state.nextSlot seed (old seed)).value.banks ∧
        (collect bits state.nextNode groups state.nextSlot seed (old seed)).value.rows=(CutCollect.execute groups state).rows ∧
        (collect bits state.nextNode groups state.nextSlot seed (old seed)).value.nextSlot=(CutCollect.execute groups state).state.nextSlot) ∧
      Post bits records doneRecords nr dr groups state ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units
        (collect bits state.nextNode groups state.nextSlot seed (old seed)))≤
        8589934592*((CutCollect.execute groups state).charge+1)*PaperAffineHash.samples width := by
  induction groups generalizing state records doneRecords cc dc old with
  | nil =>
    refine ⟨records,doneRecords,cc,dc,?_,
      ⟨hm,hc,PaperIndexedWordFrame.keeps_refl _ _,Nat.le_refl _,Nat.le_refl _⟩,?_⟩
    · intro seed;exact ⟨hold seed,rfl,rfl⟩
    · change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤8589934592*(0+1)*PaperAffineHash.samples width
      rw [PaperAffineHash.mean_constant];omega
  | cons entry rest ih =>
    rcases entry with ⟨target,C⟩
    let a := fun seed => PaperCollapseMean.collapse bits state.nextNode target state.nextSlot seed (old seed)
    obtain ⟨ar,ad,ac,adc,postA,stableA,meanA⟩ := PaperCollapseMean.collapse_mean bits state.nextNode target state.nextSlot
      state.stores records doneRecords cc dc old hold hm hc (by omega) hsize
      (hx _ List.mem_cons_self) (by simp only [List.length_cons] at hslot;omega)
      (by omega) droom
    let first := (CollapseView.collapse state target).1
    let next := fun seed => (a seed).value
    have slots : first.nextSlot+rest.length<2^bits := by
      change state.nextSlot+1+rest.length<2^bits
      simp only [List.length_cons] at hslot
      omega
    have room : ar.length+8*rest.length+16<2^(width-2) := by
      have h:=stableA.certificate_length
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at hroom
      omega
    obtain ⟨br,bd,bc,bdc,postB,stableB,meanB⟩ := ih first ar ad ac adc next postA stableA.represented stableA.heap_closed
      (fun entry he => hx entry (List.mem_cons_of_mem _ he)) slots room
      (by have h:=stableA.done_length;omega)
    let b := fun seed => collect bits first.nextNode rest first.nextSlot seed (next seed)
    have execution : ∀ seed,collect bits state.nextNode ((target,C)::rest) state.nextSlot seed (old seed)=
        ⟨⟨(state.nextSlot,C)::(b seed).value.rows,(b seed).value.nextSlot,(b seed).value.banks⟩,
          PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128,0⟩ := by
      intro seed;rw [collect];rfl
    refine ⟨br,bd,bc,bdc,?_,?_,?_⟩
    · intro seed;rw [execution seed]
      refine ⟨(postB seed).1,?_,?_⟩
      · rw [(postB seed).2.1];rfl
      · exact (postB seed).2.2
    · refine ⟨stableB.represented,stableB.heap_closed,
        PaperIndexedWordFrame.keeps_trans _ records ar br stableA.frame stableB.frame,?_,
        Nat.le_trans stableB.done_length stableA.done_length⟩
      have h1:=stableA.certificate_length
      have h2:=stableB.certificate_length
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · have cost : (fun seed => PaperVerifierMeter.units
          (collect bits state.nextNode ((target,C)::rest) state.nextSlot seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128) := by
        funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤
          2147483648*((CertificateCollapse.collapse state.nextNode target state.nextSlot state.stores).2+1)*PaperAffineHash.samples width := meanA
      have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤
          8589934592*((CutCollect.execute rest first).charge+1)*PaperAffineHash.samples width := meanB
      change _≤8589934592*((CertificateCollapse.collapse state.nextNode target state.nextSlot state.stores).2+3+
        (CutCollect.execute rest first).charge+6+1)*PaperAffineHash.samples width
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at ma mb ⊢
      omega

end DynamicLexBFS.PaperCutCollectMean
