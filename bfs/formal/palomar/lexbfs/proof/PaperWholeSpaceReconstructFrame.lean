module
public import PaperWholeSpaceFringeReset

@[expose] public section

/-! The native reconstruction result has the same certificate lookups as
its input. The theorem identifies the actual returned dictionary even
when its logical record list is presented in a different order. -/
namespace DynamicLexBFS.PaperWholeSpaceFringeReset
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperLeafFringeMean PaperWholeSpaceGroupingTrace

theorem model_lookup {width : Nat} (seed : PaperAffineHash.Seed width) (store : PaperLinearDictionary.State)
    (a b : List Entry) (x : PaperLinearDictionary.Model seed store a)
    (y : PaperLinearDictionary.Model seed store b) (q : Nat) :
    lookup a q=lookup b q :=
  (PaperRowLookup.rows_lookup _ store.table a x.rows x.words.1 q).symm.trans
    (PaperRowLookup.rows_lookup _ store.table b y.rows y.words.1 q)

theorem reconstruct_frame {width : Nat} (bits T : Nat) (input : List Nat)
    (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (shape : Shape Nat) (cells : Nat → List Nat)
    (hv : CertificateRecord.Valid state.certificate shape) (he : CertificateFootprint.Exact state.certificate shape)
    (hs : StoredExecutable.Supported state) (records doneRecords after : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none)) (heads : NoHeads bits records)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hT : T<2^bits)
    (hx : ∀ v ∈ input,v<2^bits) (hn : input.length<2^bits)
    (hroom : records.length+256*(input.length+EventCharge.laterEvents T (interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+1<2^(width-2))
    (returned : ∀ seed,PaperLinearDictionary.Model seed (reconstruct bits T input seed (old seed)).value.2.certificate after) :
    ∀ q,lookup after q=lookup records q := by
  let a := fun seed => leaves bits input seed (old seed)
  obtain ⟨ca,_,postA,_⟩ := leaves_mean bits input state done records doneRecords cc dc old hold hm hc hdone
    hw size hx (by omega) droom
  let pairs := (PaperCutPreparation.leaves state done input).value
  have domains := source_pairs bits input state done hc doneClosed hx
  let next := fun seed => (a seed).value.2.certificate
  let client := PaperFringeMean.program width bits T pairs
  let spec := meaning client ca records
  have length : pairs.length<input.length+1 := by rw [domains.1];omega
  have bound : pairs.length<2^bits := by omega
  have fringe := PaperFringeMean.stored_mean (width:=width) bits T pairs state shape cells hv he hs records ca next
    (fun seed => (postA seed).1.certificate) (fun seed => (postA seed).1.certificate_cursor)
    hm hc.certificate hmem hw size hT domains.2 bound (by rw [domains.1];exact hroom)
  let seed := PaperAffineHash.sample width 0 0
  have actual : (reconstruct bits T input seed (old seed)).value.2.certificate=(run seed client (next seed)).value.2 := by
    unfold reconstruct
    change (run seed (PaperFringeMean.program width bits T (a seed).value.1) (next seed)).value.2=_
    rw [(postA seed).2]
  have represented : PaperLinearDictionary.Model seed (run seed client (next seed)).value.2 after := by
    rw [←actual]
    exact returned seed
  intro q
  have same := model_lookup seed (run seed client (next seed)).value.2 after spec.records represented (fringe.1 seed).1 q
  exact same.trans (fringe_restores (width:=width) bits T pairs state hs records ca hm hc.certificate
    hmem heads hw size hT domains.2 bound q)

end DynamicLexBFS.PaperWholeSpaceFringeReset
