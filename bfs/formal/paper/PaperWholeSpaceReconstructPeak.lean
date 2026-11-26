module
public import PaperWholeSpaceCorrectionPoints
public import PaperCutMeanDomains

@[expose] public section

/-! LEX:complexity:certificate_space. The actual reconstruction's two
dictionaries coexist throughout the vertex lookups, memoized ascent and
grouping. Lookup phases preserve their sizes and the batched visit count
bounds the memo and grouping requests. -/
namespace DynamicLexBFS.PaperWholeSpaceCorrectionPoints
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean

private theorem dictionary_resident {width : Nat} (seed : PaperAffineHash.Seed width)
    (state : PaperLinearDictionary.State) (records : List Entry) (model : PaperLinearDictionary.Model seed state records)
    (hw : 2≤width) (room : records.length<2^(width-2)) :
    PaperCertificateSpaceModel.dictionaryWords state≤5*(records.length+1) := by
  have legal := PaperLinearDictionary.room_bits seed state records model hw room
  have result := (PaperCertificateSpaceDictionary.bound seed state records model (by omega)).1
  omega

theorem resident_peak {width : Nat} (seed : PaperAffineHash.Seed width) (old : Banks)
    (records doneRecords : List Entry) (cc dc : Cursor) (hold : Models seed records doneRecords cc dc old)
    (hw : 2≤width) (certRoom : records.length<2^(width-2)) (doneRoom : doneRecords.length<2^(width-2)) :
    resident old ≤ 5*(records.length+doneRecords.length+2) := by
  have first := dictionary_resident seed old.certificate records hold.certificate hw certRoom
  have other := dictionary_resident seed old.done doneRecords hold.done hw doneRoom
  unfold resident
  omega

theorem certificate_peak {width : Nat} {α : Type} (seed : PaperAffineHash.Seed width) (old : Banks)
    (client : Program width α) (records doneRecords : List Entry) (cc dc : Cursor)
    (hold : Models seed records doneRecords cc dc old) (hw : 2≤width) (calls : Nat)
    (requested : (meaning client cc records).calls≤calls)
    (certRoom : records.length+calls<2^(width-2)) (doneRoom : doneRecords.length<2^(width-2)) :
    ∀ point, point ∈ certificate seed client old → point≤128*(records.length+calls+1)+5*(doneRecords.length+1) := by
  have actual : (meaning client old.certificate.cursor records).calls≤calls := by rw [hold.certificate_cursor]; exact requested
  have active := PaperWholeSpaceDictionaryProgram.program_bound hw seed client old.certificate records hold.certificate (by omega)
  have inactive := dictionary_resident seed old.done doneRecords hold.done hw doneRoom
  intro point present
  obtain ⟨used,member,rfl⟩ := List.mem_map.mp present
  have seen := active used member
  omega

theorem done_peak {width : Nat} {α : Type} (seed : PaperAffineHash.Seed width) (old : Banks)
    (client : Program width α) (records doneRecords : List Entry) (cc dc : Cursor)
    (hold : Models seed records doneRecords cc dc old) (hw : 2≤width) (calls : Nat)
    (requested : (meaning client dc doneRecords).calls≤calls)
    (certRoom : records.length<2^(width-2)) (doneRoom : doneRecords.length+calls<2^(width-2)) :
    ∀ point, point ∈ done seed client old → point≤128*(doneRecords.length+calls+1)+5*(records.length+1) := by
  have actual : (meaning client old.done.cursor doneRecords).calls≤calls := by rw [hold.done_cursor]; exact requested
  have active := PaperWholeSpaceDictionaryProgram.program_bound hw seed client old.done doneRecords hold.done (by omega)
  have inactive := dictionary_resident seed old.certificate records hold.certificate hw certRoom
  intro point present
  obtain ⟨used,member,rfl⟩ := List.mem_map.mp present
  have seen := active used member
  omega

theorem locate_peak {width : Nat} (bits v : Nat) (seed : PaperAffineHash.Seed width) (old : Banks)
    (state : CertificateMachine.State Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (hold : Models seed records doneRecords cc dc old) (rep : PaperMachineWord.Rep bits records state)
    (closed : PaperMachineWord.Closed bits state) (hw : 2*bits+4≤width) (size : 7<2^bits) (label : v<2^bits)
    (certRoom : records.length+2<2^(width-2)) (doneRoom : doneRecords.length+1<2^(width-2)) :
    ∀ point, point ∈ locate bits v seed old → point≤128*(records.length+doneRecords.length+4) := by
  let client := PaperLeafFringeMean.head width bits v
  let spec := meaning client cc records
  let first := run seed client old.certificate
  have h := PaperLeafFringeMean.head_meaning (width:=width) bits v records state cc rep closed hw size label
  have fit : spec.calls≤2 ∧ spec.records=records := by
    dsimp only [spec,client]
    rw [h]
    cases state.partition.members.owner v with
    | none => exact ⟨Nat.le_succ 1,rfl⟩
    | some _ => exact ⟨Nat.le_refl 2,rfl⟩
  have actualRoom : records.length+(meaning client old.certificate.cursor records).calls<2^(width-2) := by
    rw [hold.certificate_cursor]
    change records.length+spec.calls<2^(width-2)
    omega
  have checked := PaperRequestCorrect.loop_correct (by omega : 2≤width) seed client ⟨old.certificate,0,0⟩
    records hold.certificate actualRoom
  change PaperLinearDictionary.Model seed first.value.2 (meaning client old.certificate.cursor records).records ∧
    first.value.1=(meaning client old.certificate.cursor records).answer ∧
    first.value.2.cursor=(meaning client old.certificate.cursor records).cursor at checked
  rw [hold.certificate_cursor,show (meaning client cc records).records=records from fit.2] at checked
  let next : Banks := ⟨first.value.2,old.done⟩
  have holds : Models seed records doneRecords spec.cursor dc next :=
    ⟨checked.1,checked.2.2,hold.done,hold.done_cursor⟩
  intro point member
  change point ∈ certificate seed client old ++
    (match first.value.1 with
     | .inr _ => [resident next]
     | .inl k => done seed (PaperPrefixScanWord.read width bits k) next) at member
  rcases List.mem_append.mp member with firstPoint | later
  · have bound := certificate_peak seed old client records doneRecords cc dc hold (by omega) 2 fit.1 certRoom
      (by omega) point firstPoint
    omega
  · cases value : first.value.1 with
    | inr n =>
      rw [value] at later
      have bound := resident_peak seed next records doneRecords spec.cursor dc holds (by omega) (by omega) (by omega)
      rw [List.mem_singleton.mp later]
      omega
    | inl k =>
      rw [value] at later
      have bound := done_peak seed next (PaperPrefixScanWord.read width bits k) records doneRecords spec.cursor dc holds
        (by omega) 1 (by change 1≤1; decide) (by omega) doneRoom point later
      omega

theorem leaves_peak {width : Nat} (bits : Nat) (input : List Nat) (state : CertificateMachine.State Nat)
    (visited : CertificateLeafMap.Map Nat) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (rep : PaperMachineWord.Rep bits records state) (closed : PaperMachineWord.Closed bits state)
    (doneRep : PaperPositionWordModel.Rep bits doneRecords visited) (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ v ∈ input,v<2^bits)
    (certRoom : records.length+2<2^(width-2)) (doneRoom : doneRecords.length+1<2^(width-2)) :
    ∀ seed point, point ∈ leaves bits input seed (old seed) → point≤128*(records.length+doneRecords.length+4) := by
  induction input generalizing cc dc old with
  | nil =>
    intro seed point member
    change point ∈ [resident (old seed)] at member
    rw [List.mem_singleton.mp member]
    have bound := resident_peak seed (old seed) records doneRecords cc dc (hold seed) (by omega) (by omega) (by omega)
    omega
  | cons v vs ih =>
    have label := labels v List.mem_cons_self
    obtain ⟨ac,ad,reply,_⟩ := PaperLeafFringeMean.locate_mean bits v state visited records doneRecords cc dc old hold
      rep closed doneRep hw size label certRoom doneRoom
    intro seed point member
    rcases List.mem_append.mp member with first | rest
    · exact locate_peak bits v seed (old seed) state records doneRecords cc dc (hold seed) rep closed hw size label certRoom doneRoom point first
    · exact ih ac ad (fun hash => (PaperLeafFringeMean.locate bits v hash (old hash)).value.2)
        (fun hash => (reply hash).1) (fun u member => labels u (List.mem_cons_of_mem _ member)) seed point rest

theorem reconstruct_peak {width : Nat} (bits T : Nat) (input : List Nat)
    (state : CertificateMachine.State Nat) (visited : CertificateLeafMap.Map Nat)
    (shape : Shape Nat) (cells : Nat → List Nat)
    (valid : CertificateRecord.Valid state.certificate shape) (exactFoot : CertificateFootprint.Exact state.certificate shape)
    (support : StoredExecutable.Supported state) (records doneRecords : List Entry) (cc dc : Cursor)
    (old : PaperAffineHash.Seed width → Banks) (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (rep : PaperMachineWord.Rep bits records state) (closed : PaperMachineWord.Closed bits state)
    (doneRep : PaperPositionWordModel.Rep bits doneRecords visited) (doneClosed : PaperFringeMean.Closed bits visited)
    (memo : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hw : 2*bits+4≤width) (size : 7<2^bits) (time : T<2^bits)
    (labels : ∀ v ∈ input,v<2^bits) (fits : input.length<2^bits)
    (certRoom : records.length+256*(input.length+EventCharge.laterEvents T (interpret cells shape)+1)<2^(width-2))
    (doneRoom : doneRecords.length+1<2^(width-2)) :
    let volume := input.length+EventCharge.laterEvents T (interpret cells shape)+1
    ∀ seed point, point ∈ reconstruct bits T input seed (old seed) →
      point≤128*(records.length+doneRecords.length+128*volume+4) := by
  let volume := input.length+EventCharge.laterEvents T (interpret cells shape)+1
  have smallRoom : records.length+2<2^(width-2) := by omega
  obtain ⟨ac,ad,prepared,_⟩ := PaperLeafFringeMean.leaves_mean bits input state visited records doneRecords cc dc old hold
    rep closed doneRep hw size labels smallRoom doneRoom
  let pairs := (PaperCutPreparation.leaves state visited input).value
  have domains := PaperLeafFringeMean.source_pairs bits input state visited closed doneClosed labels
  let client := PaperFringeMean.program width bits T pairs
  have forest := StoredExecutable.forest_eq state shape T valid exactFoot support
  have visits := (StoredCertificateWalk.walk_bound state.certificate shape cells T valid exactFoot (pairs.map Prod.snd)).2
  rw [← forest] at visits
  simp only [List.length_map,show pairs.length=input.length from domains.1] at visits
  have meaningLaw := PaperFringeMean.correct (width:=width) bits T pairs state support records ac rep closed.certificate
    memo hw size time domains.2 (by rw [show pairs.length=input.length from domains.1]; exact fits)
  have callBound : (meaning client ac records).calls ≤ 128*volume := by
    change (meaning (PaperFringeMean.program width bits T pairs) ac records).calls ≤ 128*volume
    have request := meaningLaw.calls
    rw [show pairs.length=input.length from domains.1] at request
    dsimp only [volume]
    omega
  change ∀ seed point, point ∈ reconstruct bits T input seed (old seed) →
    point ≤ 128*(records.length+doneRecords.length+128*volume+4)
  intro seed point member
  rcases List.mem_append.mp member with initial | suffix
  · have estimate := leaves_peak bits input state visited records doneRecords cc dc old hold rep closed doneRep
      hw size labels smallRoom doneRoom seed point initial
    omega
  · let next := (PaperLeafFringeMean.leaves bits input seed (old seed)).value.2
    change point ∈ certificate seed (PaperFringeMean.program width bits T
      (PaperLeafFringeMean.leaves bits input seed (old seed)).value.1) next at suffix
    rw [(prepared seed).2] at suffix
    have estimate := certificate_peak seed next client records doneRecords ac ad (prepared seed).1 (by omega)
      (128*volume) callBound (by dsimp only [volume]; omega) (by omega) point suffix
    omega

end DynamicLexBFS.PaperWholeSpaceCorrectionPoints
