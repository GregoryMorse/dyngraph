module
public import PaperFringeMean

@[expose] public section

set_option maxRecDepth 2048

/-! D2 / S04.expectation: LEX:lem:fringe and LEX:thm:complexity.
The actual owner/cell/done queries produce the input of the accepted fringe
program. The done dictionary is a separate bank, reusing the existing query
interface; the certificate bank's memo keys remain reserved for the fringe.
No new encoding, precomputed leaf pairs or expected-cost premise is used. -/
namespace DynamicLexBFS.PaperLeafFringeMean
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

structure Banks where
  certificate : PaperLinearDictionary.State
  done : PaperLinearDictionary.State

structure Models {width : Nat} (seed : PaperAffineHash.Seed width)
    (records doneRecords : List Entry) (cc dc : Cursor) (banks : Banks) : Prop where
  certificate : PaperLinearDictionary.Model seed banks.certificate records
  certificate_cursor : banks.certificate.cursor=cc
  done : PaperLinearDictionary.Model seed banks.done doneRecords
  done_cursor : banks.done.cursor=dc

def head (width bits v : Nat) : Program width (Nat ⊕ Option Nat) :=
  charge 64 (bind (PaperMemberWordModel.readOwner width bits v) (fun owner =>
    match owner with
    | none => .halt (.inl v) 64
    | some cell => bind (PaperCellMapWord.read width bits cell) (fun leaf => .halt (.inr leaf) 64)))

theorem owner_meaning {width : Nat} (bits v : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : PaperMemberWordModel.Rep bits records state)
    (hw : 2*bits+3≤width) (hv : v<2^bits) :
    meaning (PaperMemberWordModel.readOwner width bits v) c records=
      ⟨state.owner v,records,PaperLinearPolicy.choose c records.length,0,1⟩ := by
  simp only [PaperMemberWordModel.readOwner,meaning]
  change (⟨lookup records (PaperMemberWordModel.ownerKey width bits v).val,records,
    PaperLinearPolicy.choose c records.length,0,1⟩ : View (Option Nat))=_
  rw [PaperMemberWordModel.owner_key_value bits v hw hv,hm.owner v hv]

theorem head_meaning {width : Nat} (bits v : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (c : Cursor) (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : v<2^bits) :
    meaning (head width bits v) c records=
      match state.partition.members.owner v with
      | none => ⟨Sum.inl v,records,PaperLinearPolicy.choose c records.length,128,1⟩
      | some cell => ⟨Sum.inr (state.cellNode cell),records,
          PaperLinearPolicy.choose (PaperLinearPolicy.choose c records.length) records.length,192,2⟩ := by
  have owner := owner_meaning (width:=width) bits v records state.partition.members c hm.partition.members (by omega) hv
  cases ho : state.partition.members.owner v with
  | none => simp only [head,meaning_charge,meaning_bind,owner,ho,meaning]
  | some cell =>
    have hcell := PaperMemberWordModel.cell_bound bits cell (hc.partition.members.owners v cell hv ho)
    have leaf := PaperCellMapWord.read_meaning (width:=width) bits cell records state.cellNode
      (PaperLinearPolicy.choose c records.length) hm.map (by omega) hsize hcell
    simp only [head,meaning_charge,meaning_bind,owner,ho,leaf,meaning]

theorem locate_bound (bits v : Nat) (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (hc : PaperMachineWord.Closed bits state) (hd : PaperFringeMean.Closed bits done) (hv : v<2^bits) :
    PaperRowPointerDomain.Pointer bits (PaperCutPreparation.locate state done v).value := by
  intro leaf he
  cases ho : state.partition.members.owner v with
  | none => exact hd v leaf hv (by simpa only [PaperCutPreparation.locate,ho] using he)
  | some cell =>
    exact hc.map cell leaf (PaperMemberWordModel.cell_bound bits cell (hc.partition.members.owners v cell hv ho))
      (by simpa only [PaperCutPreparation.locate,ho] using he)

theorem source_pairs (bits : Nat) (input : List Nat) (state : CertificateMachine.State Nat)
    (done : CertificateLeafMap.Map Nat) (hc : PaperMachineWord.Closed bits state)
    (hd : PaperFringeMean.Closed bits done) (hx : ∀ v,v∈input → v<2^bits) :
    (PaperCutPreparation.leaves state done input).value.length=input.length ∧
      ∀ z,z∈(PaperCutPreparation.leaves state done input).value → z.1<2^bits ∧ z.2<2^bits := by
  induction input with
  | nil => exact ⟨rfl,by intro z hz;cases hz⟩
  | cons v vs ih =>
    have tail := ih (fun w hw => hx w (List.mem_cons_of_mem _ hw))
    have leaf := locate_bound bits v state done hc hd (hx v List.mem_cons_self)
    have numeric : (PaperCutPreparation.locate state done v).value.getD 0<2^bits := by
      cases he : (PaperCutPreparation.locate state done v).value with
      | none => exact Nat.two_pow_pos bits
      | some n => exact leaf n he
    refine ⟨by simp only [PaperCutPreparation.leaves,List.length_cons,tail.1],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with hz | hz
    · subst z;exact ⟨hx v List.mem_cons_self,numeric⟩
    · exact tail.2 z hz

def locate {width : Nat} (bits v : Nat) (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result (Option Nat × Banks) :=
  let first := run seed (head width bits v) old.certificate
  match first.value.1 with
  | .inr leaf => ⟨(leaf,⟨first.value.2,old.done⟩),PaperVerifierMeter.units first+128,0⟩
  | .inl key =>
    let found := run seed (PaperPrefixScanWord.read width bits key) old.done
    ⟨(found.value.1,⟨first.value.2,found.value.2⟩),PaperVerifierMeter.units first+PaperVerifierMeter.units found+128,0⟩

set_option maxHeartbeats 1000000 in
theorem locate_mean {width : Nat} (bits v : Nat) (state : CertificateMachine.State Nat)
    (done : CertificateLeafMap.Map Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hv : v<2^bits)
    (hroom : records.length+2<2^(width-2)) (droom : doneRecords.length+1<2^(width-2)) :
    ∃ nc nd,
      (∀ seed,Models seed records doneRecords nc nd (locate bits v seed (old seed)).value.2 ∧
        (locate bits v seed (old seed)).value.1=(PaperCutPreparation.locate state done v).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (locate bits v seed (old seed)))≤
        4194304*PaperAffineHash.samples width := by
  let client := head width bits v
  let spec := meaning client cc records
  let a := fun seed => run seed client (old seed).certificate
  have semantic := head_meaning (width:=width) bits v records state cc hm hc hw hsize hv
  have counts : spec.words≤256 ∧ spec.calls≤2 := by
    change (meaning (head width bits v) cc records).words≤256 ∧ (meaning (head width bits v) cc records).calls≤2
    rw [semantic]
    cases state.partition.members.owner v with
    | none => change 128≤256 ∧ 1≤2;decide
    | some cell => change 192≤256 ∧ 2≤2;decide
  have sameRecords : spec.records=records := by
    change (meaning (head width bits v) cc records).records=records
    rw [semantic];cases state.partition.members.owner v <;> rfl
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) client (fun seed => (old seed).certificate)
    cc records (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor)
    (by have h : (meaning client cc records).calls≤2 := counts.2;omega)
  have postA : ∀ seed,PaperLinearDictionary.Model seed (a seed).value.2 records ∧
      (a seed).value.2.cursor=spec.cursor := by
    intro seed;have h := law.1 seed;rw [sameRecords] at h;exact ⟨h.1,h.2.2⟩
  have meanA : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤1048576*PaperAffineHash.samples width := by
    have bound : spec.words+262144*(spec.calls+1)≤1048576 := by have h1:=counts.1;have h2:=counts.2;omega
    exact Nat.le_trans law.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) bound)
  cases ho : state.partition.members.owner v with
  | some cell =>
    have reply : ∀ seed,(a seed).value.1=Sum.inr (state.cellNode cell) := by
      intro seed
      have h := (law.1 seed).2.1
      have semanticAnswer : spec.answer=Sum.inr (state.cellNode cell) := by
        change (meaning (head width bits v) cc records).answer=_
        rw [semantic];simp only [ho]
      exact h.trans semanticAnswer
    have execution : ∀ seed,locate bits v seed (old seed)=
        ⟨(state.cellNode cell,⟨(a seed).value.2,(old seed).done⟩),PaperVerifierMeter.units (a seed)+128,0⟩ := by
      intro seed
      unfold locate
      change ((match (a seed).value.1 with
        | .inr leaf => ⟨(leaf,⟨(a seed).value.2,(old seed).done⟩),PaperVerifierMeter.units (a seed)+128,0⟩
        | .inl key => let found := run seed (PaperPrefixScanWord.read width bits key) (old seed).done
            ⟨(found.value.1,⟨(a seed).value.2,found.value.2⟩),PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units found+128,0⟩) :
        PaperVerifierMeter.Result (Option Nat × Banks))=_
      rw [reply seed]
    refine ⟨spec.cursor,dc,?_,?_⟩
    · intro seed;rw [execution seed]
      exact ⟨⟨(postA seed).1,(postA seed).2,(hold seed).done,(hold seed).done_cursor⟩,
        by simp only [PaperCutPreparation.locate,ho]⟩
    · have cost : (fun seed => PaperVerifierMeter.units (locate bits v seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+128) := by
        funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant];omega
  | none =>
    have reply : ∀ seed,(a seed).value.1=Sum.inl v := by
      intro seed
      have h := (law.1 seed).2.1
      have semanticAnswer : spec.answer=Sum.inl v := by
        change (meaning (head width bits v) cc records).answer=_
        rw [semantic];simp only [ho]
      exact h.trans semanticAnswer
    let p := PaperPrefixScanWord.read width bits v
    let b := fun seed => run seed p (old seed).done
    have read := PaperPrefixScanWord.read_correct (width:=width) bits v doneRecords done dc hdone (by omega) hv
    have doneLaw := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).done)
      dc doneRecords (fun seed => (hold seed).done) (fun seed => (hold seed).done_cursor) (by rw [read];exact droom)
    have postB : ∀ seed,PaperLinearDictionary.Model seed (b seed).value.2 doneRecords ∧
        (b seed).value.2.cursor=PaperLinearPolicy.choose dc doneRecords.length ∧ (b seed).value.1=done v := by
      intro seed;have h:=doneLaw.1 seed;rw [read] at h;exact ⟨h.1,h.2.2,h.2.1⟩
    have meanB : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤1048576*PaperAffineHash.samples width := by
      have h:=doneLaw.2;rw [read] at h
      exact Nat.le_trans h (Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 64+262144*(1+1)≤1048576))
    have execution : ∀ seed,locate bits v seed (old seed)=
        ⟨(done v,⟨(a seed).value.2,(b seed).value.2⟩),
          PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128,0⟩ := by
      intro seed
      unfold locate
      change ((match (a seed).value.1 with
        | .inr leaf => ⟨(leaf,⟨(a seed).value.2,(old seed).done⟩),PaperVerifierMeter.units (a seed)+128,0⟩
        | .inl key => let found := run seed (PaperPrefixScanWord.read width bits key) (old seed).done
            ⟨(found.value.1,⟨(a seed).value.2,found.value.2⟩),PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units found+128,0⟩) :
        PaperVerifierMeter.Result (Option Nat × Banks))=_
      rw [reply seed]
      change (⟨((b seed).value.1,⟨(a seed).value.2,(b seed).value.2⟩),
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128,0⟩ : PaperVerifierMeter.Result (Option Nat × Banks))=_
      rw [(postB seed).2.2]
    refine ⟨spec.cursor,PaperLinearPolicy.choose dc doneRecords.length,?_,?_⟩
    · intro seed;rw [execution seed]
      exact ⟨⟨(postA seed).1,(postA seed).2,(postB seed).1,(postB seed).2.1⟩,
        by simp only [PaperCutPreparation.locate,ho]⟩
    · have cost : (fun seed => PaperVerifierMeter.units (locate bits v seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128) := by
        funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant];omega

def leaves {width : Nat} (bits : Nat) : List Nat → PaperAffineHash.Seed width → Banks →
    PaperVerifierMeter.Result (List (Nat × Nat) × Banks)
  | [],_,old => ⟨([],old),64,0⟩
  | v::vs,seed,old =>
    let first := locate bits v seed old
    let rest := leaves bits vs seed first.value.2
    ⟨((v,first.value.1.getD 0)::rest.value.1,rest.value.2),
      PaperVerifierMeter.units first+PaperVerifierMeter.units rest+128,0⟩

set_option maxHeartbeats 1000000 in
theorem leaves_mean {width : Nat} (bits : Nat) (input : List Nat) (state : CertificateMachine.State Nat)
    (done : CertificateLeafMap.Map Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hx : ∀ v,v∈input → v<2^bits)
    (hroom : records.length+2<2^(width-2)) (droom : doneRecords.length+1<2^(width-2)) :
    ∃ nc nd,
      (∀ seed,Models seed records doneRecords nc nd (leaves bits input seed (old seed)).value.2 ∧
        (leaves bits input seed (old seed)).value.1=(PaperCutPreparation.leaves state done input).value) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (leaves bits input seed (old seed)))≤
        8388608*(input.length+1)*PaperAffineHash.samples width := by
  induction input generalizing old cc dc with
  | nil =>
    refine ⟨cc,dc,?_,?_⟩
    · intro seed;exact ⟨hold seed,rfl⟩
    · simp only [leaves,PaperVerifierMeter.units,Nat.add_zero,PaperAffineHash.mean_constant,List.length_nil,Nat.zero_add,Nat.mul_one];omega
  | cons v vs ih =>
    let a := fun seed => locate bits v seed (old seed)
    have first := locate_mean bits v state done records doneRecords cc dc old hold hm hc hdone hw hsize
      (hx v List.mem_cons_self) hroom droom
    obtain ⟨ca,da,postA,meanA⟩ := first
    let next := fun seed => (a seed).value.2
    have rest := ih ca da next (fun seed => (postA seed).1) (fun w hw => hx w (List.mem_cons_of_mem _ hw))
    obtain ⟨cb,db,postB,meanB⟩ := rest
    let b := fun seed => leaves bits vs seed (next seed)
    have execution : ∀ seed,leaves bits (v::vs) seed (old seed)=
        ⟨((v,(PaperCutPreparation.locate state done v).value.getD 0)::(b seed).value.1,(b seed).value.2),
          PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128,0⟩ := by
      intro seed
      rw [leaves]
      change (⟨((v,(a seed).value.1.getD 0)::(b seed).value.1,(b seed).value.2),
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128,0⟩ :
        PaperVerifierMeter.Result (List (Nat × Nat) × Banks))=_
      rw [(postA seed).2]
    refine ⟨cb,db,?_,?_⟩
    · intro seed;rw [execution seed]
      refine ⟨(postB seed).1,?_⟩
      rw [(postB seed).2];rfl
    · have cost : (fun seed => PaperVerifierMeter.units (leaves bits (v::vs) seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128) := by
        funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
      rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤4194304*PaperAffineHash.samples width := meanA
      have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤8388608*(vs.length+1)*PaperAffineHash.samples width := meanB
      simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at mb ⊢
      omega

def reconstruct {width : Nat} (bits T : Nat) (input : List Nat) (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result (List (Nat × List Nat) × Banks) :=
  let prepared := leaves bits input seed old
  let fringe := run seed (PaperFringeMean.program width bits T prepared.value.1) prepared.value.2.certificate
  ⟨(fringe.value.1,⟨fringe.value.2,prepared.value.2.done⟩),
    PaperVerifierMeter.units prepared+PaperVerifierMeter.units fringe+128,0⟩

/-! The input is now the actual vertex list of PaperStoredComposition.reconstruct.
No prepared leaves, grouped fringe or phase table family is supplied. -/
set_option maxHeartbeats 1000000 in
theorem reconstruct_mean {width : Nat} (bits T : Nat) (input : List Nat)
    (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (shape : Shape Nat) (cells : Nat → List Nat)
    (hv : CertificateRecord.Valid state.certificate shape) (he : CertificateFootprint.Exact state.certificate shape)
    (hs : StoredExecutable.Supported state) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hdone : PaperPositionWordModel.Rep bits doneRecords done) (doneClosed : PaperFringeMean.Closed bits done)
    (hmem : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hT : T<2^bits)
    (hx : ∀ v,v∈input → v<2^bits) (hn : input.length<2^bits)
    (hroom : records.length+256*(input.length+EventCharge.laterEvents T (CertificateHeap.interpret cells shape)+1)<2^(width-2))
    (droom : doneRecords.length+1<2^(width-2)) :
    ∃ nr nc nd,
      (∀ seed,Models seed nr doneRecords nc nd (reconstruct bits T input seed (old seed)).value.2 ∧
        (reconstruct bits T input seed (old seed)).value.1=(PaperStoredComposition.reconstruct state done T hs input).value) ∧
      PaperMachineWord.Rep bits nr state ∧ PaperPositionWordModel.Rep bits nr (fun _ => none) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (reconstruct bits T input seed (old seed)))≤
        274877906944*(input.length+EventCharge.laterEvents T (CertificateHeap.interpret cells shape)+1)*PaperAffineHash.samples width := by
  let a := fun seed => leaves bits input seed (old seed)
  have prepared := leaves_mean bits input state done records doneRecords cc dc old hold hm hc hdone hw hsize hx (by omega) droom
  obtain ⟨ca,da,postA,meanA⟩ := prepared
  let pairs := (PaperCutPreparation.leaves state done input).value
  have domains := source_pairs bits input state done hc doneClosed hx
  let next := fun seed => (a seed).value.2.certificate
  let client := PaperFringeMean.program width bits T pairs
  let spec := meaning client ca records
  let b := fun seed => run seed client (next seed)
  have fringe := PaperFringeMean.stored_mean bits T pairs state shape cells hv he hs records ca next
    (fun seed => (postA seed).1.certificate) (fun seed => (postA seed).1.certificate_cursor)
    hm hc.certificate hmem hw hsize hT domains.2 (by rw [domains.1];exact hn) (by rw [domains.1];exact hroom)
  have execution : ∀ seed,reconstruct bits T input seed (old seed)=
      ⟨((b seed).value.1,⟨(b seed).value.2,(a seed).value.2.done⟩),
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128,0⟩ := by
    intro seed
    unfold reconstruct
    change (let fringe := run seed (PaperFringeMean.program width bits T (a seed).value.1) (next seed)
      ;(⟨(fringe.value.1,⟨fringe.value.2,(a seed).value.2.done⟩),
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units fringe+128,0⟩ :
        PaperVerifierMeter.Result (List (Nat × List Nat) × Banks)))=_
    rw [(postA seed).2]
  refine ⟨spec.records,spec.cursor,da,?_,fringe.2.1,fringe.2.2.1,?_⟩
  · intro seed;rw [execution seed]
    refine ⟨⟨(fringe.1 seed).1,(fringe.1 seed).2.2,(postA seed).1.done,(postA seed).1.done_cursor⟩,?_⟩
    exact (fringe.1 seed).2.1
  · have cost : (fun seed => PaperVerifierMeter.units (reconstruct bits T input seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128) := by
      funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have ma : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (a seed))≤8388608*(input.length+1)*PaperAffineHash.samples width := meanA
    have mb : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (b seed))≤
        137438953472*(input.length+EventCharge.laterEvents T (CertificateHeap.interpret cells shape)+1)*PaperAffineHash.samples width := by
      have h:=fringe.2.2.2;rw [domains.1] at h;exact h
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at ma mb ⊢
    omega

end DynamicLexBFS.PaperLeafFringeMean
