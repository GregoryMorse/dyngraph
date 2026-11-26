module
public import PaperWholeSpacePositionReturn
public import PaperWholeSpaceCachePeak

@[expose] public section

set_option maxHeartbeats 2500000

/-! LEX:complexity:certificate_space. Observe position maintenance on the
actual returned residue. The resident position bank accompanies the
certificate read. Both resident certificate banks then accompany bucket
lookups and the position edits. -/
namespace DynamicLexBFS.PaperWholeSpacePositionInventory
open History Completion PaperBankProgram PaperHashBuckets PaperLinearCursor
open PaperWholeSpaceStoredStep PaperWholeSpaceDoneInventory
open PaperWholeSpaceCacheMaintenance (certificateBanks model_certificate_banks)
open PaperWholeSpaceCorrectionPoints (Within within_append certificate certificate_peak resident resident_peak)
open PaperCertificateSpaceModel (dictionaryWords)

def maintainPoints {width : Nat} (bits T removed count : Nat) (suffix : List Nat)
    (seed : PaperAffineHash.Seed width) (banks : Stores) (positions : PaperLinearDictionary.State) : List Nat :=
  let reader := PaperLiveEnumeration.residue width bits (count+1)
  let read := PaperRequestProgram.run seed reader (banks .certificate)
  let next := put banks .certificate read.value.2
  let blank := (PaperOuterModel.rankClear (fun _ => none) 0 removed).value
  let fill := PaperCleanupBucketsMean.fill width bits T read.value.1 blank
  let buckets := PaperCleanupBucketsMean.build bits T removed read.value.1 seed positions
  let editor := PaperPositionWordProgram.finish width bits T suffix buckets.value.1
  (certificate seed reader (certificateBanks banks)).map (dictionaryWords positions + ·) ++
    (PaperWholeSpaceDictionary.programPoints seed fill positions ++
      PaperWholeSpaceDictionary.programPoints seed editor buckets.value.2).map
      (resident (certificateBanks next) + ·)

theorem maintain_bank_peak {width : Nat} (bits : Nat) (E E' : Nat → Nat → Bool) (r : Nat)
    (V kept oldSuffix suffix : List Nat) (h : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (live : List Nat) (position : PositionStore.Store Nat) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (banks : PaperAffineHash.Seed width → Stores)
    (positions : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (oldModel : ∀ seed,PaperLinearDictionary.Model seed (positions seed) pr) (oldCursor : ∀ seed,(positions seed).cursor=pc)
    (bankModels : ∀ seed,Models seed (banks seed) records cursors)
    (root : r∈V) (unique : V.Nodup) (closed : Closed E V) (newClosed : Closed E' V)
    (oldRoot : RootedOrder E r V (kept++oldSuffix)) (newRoot : RootedOrder E' r V (kept++suffix))
    (replay : Equiv h (History.run E' 1 (kept++suffix) (Size.initial r V))) (model : LeafMachine.Model state (kept++suffix) h)
    (rep : StoredRep bits records state graph live) (oldPosition : PrefixVisited.Positions position (kept++oldSuffix))
    (positionRep : PaperPositionWordModel.Rep bits pr position) (only : OnlyDone bits pr)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (labels : ∀ v∈V,v<2^bits) (time : kept.length+suffix.length+1≤2^width)
    (certRoom : (records .certificate).length+9*(remaining V kept).length+5<2^(width-2))
    (doneRoom : (records .done).length<2^(width-2)) (posRoom : pr.length+2*(remaining V kept).length<2^(width-2)) :
    ∀ seed, Within (128*(pr.length+(records .certificate).length+(records .done).length+16*(V.length+1)+16))
      (maintainPoints bits kept.length oldSuffix.length V.length suffix seed (banks seed) (positions seed)) := by
  let T := kept.length
  let U := remaining V kept
  have history := residue_from_replay E' r V (kept++suffix) h state root unique newRoot replay model
  let raw := PartitionRead.residue state.base.partition (V.length+1)
  have rawMem (v) : v∈raw.1 ↔ v∈V ∧ v∉kept++suffix :=
    history.1.mem_iff.trans (mem_remaining V (kept++suffix) v)
  have rawSub : raw.1⊆U := by
    intro v member
    obtain ⟨inside,outside⟩ := (rawMem v).mp member
    exact (mem_remaining V kept v).mpr ⟨inside,fun h => outside (List.mem_append_left _ h)⟩
  have residueLen : raw.1.length≤U.length :=
    (history.1.nodup_iff.mpr (unique.filter _)).length_le_of_subset rawSub
  have readCost : raw.2≤9*U.length+5 := by
    have length : raw.1.length=(remaining V (kept++suffix)).length := history.1.length_eq
    have h : raw.2≤9*(remaining V (kept++suffix)).length+5 := history.2.1
    rw [←length] at h
    omega
  have volume : U.length≤V.length := List.length_filter_le _ _
  have positionRoom : pr.length+2*U.length<2^(width-2) := posRoom
  have capacity : (records .certificate).length+9*U.length+5<2^(width-2) := certRoom
  have oldLen : oldSuffix.length≤U.length := PaperCacheEvents.suffix_length E r V kept oldSuffix closed root oldRoot
  have newLen : suffix.length≤U.length := PaperCacheEvents.suffix_length E' r V kept suffix newClosed root newRoot
  let dead := (PaperBucketProgram.build position T raw.1 oldSuffix.length).value
  have deleted := stale_from_residue E r V kept oldSuffix suffix raw.1 position state.visited root closed oldRoot
    oldPosition history.1 history.2.2
  have deadLen : dead.length≤oldSuffix.length := deleted.2.2
  let reader := PaperLiveEnumeration.residue width bits (V.length+1)
  let view := PaperRequestProgram.meaning reader (cursors .certificate) (records .certificate)
  let read := fun seed => PaperRequestProgram.run seed reader (banks seed .certificate)
  have spec := PaperLiveEnumeration.residue_correct (width:=width) bits (V.length+1) (records .certificate)
    state.base.partition (cursors .certificate) rep.word.certificate.partition rep.word.closed.partition rep.word.closed.cells
    (by omega) (by omega)
  have requests : view.calls≤9*U.length+5 := Nat.le_trans spec.2.2.2 readCost
  have readLaw := PaperRequestMean.correct_mean (by omega : 2≤width) reader (fun seed => banks seed .certificate)
    (cursors .certificate) (records .certificate) (fun seed => (bankModels seed .certificate).1)
    (fun seed => (bankModels seed .certificate).2) (by change (records .certificate).length+view.calls<_; omega)
  have answers (seed) : (read seed).value.1=raw.1 := (readLaw.1 seed).2.1.trans spec.1
  let next := fun seed => put (banks seed) .certificate (read seed).value.2
  let nextCursors := put cursors .certificate view.cursor
  have returned (seed) : Models seed (next seed) records nextCursors := by
    intro bank
    cases bank with
    | certificate =>
      have checked := (readLaw.1 seed).1
      change PaperLinearDictionary.Model seed (read seed).value.2 view.records at checked
      rw [show view.records=records .certificate from spec.2.1] at checked
      exact ⟨checked,(readLaw.1 seed).2.2⟩
    | done => exact bankModels seed .done
    | incoming => exact bankModels seed .incoming
    | outgoing => exact bankModels seed .outgoing
  let blank := (PaperOuterModel.rankClear (α := Nat) (fun _ => none) 0 oldSuffix.length).value
  let fill := PaperCleanupBucketsMean.fill width bits T raw.1 blank
  let bucketView := PaperRequestProgram.meaning fill pc pr
  let bucket := fun seed => PaperCleanupBucketsMean.build bits T oldSuffix.length raw.1 seed (positions seed)
  have residueLabels (v) (member : v∈raw.1) : v<2^bits := labels v ((rawMem v).mp member).1
  have fills := PaperCleanupBucketsMean.fill_meaning (width:=width) bits T raw.1 blank position pr pc positionRep
    (by omega) residueLabels
  have fillCalls : bucketView.calls=raw.1.length := fills.2.2.2
  have bucketLaw := PaperCleanupBucketsMean.build_correct_mean bits T oldSuffix.length raw.1 position pr pc positions
    oldModel oldCursor positionRep (by omega) residueLabels (by omega)
  have suffixLabels (v) (member : v∈suffix) : v<2^bits :=
    labels v (reachable_in E' r V newClosed root v ((newRoot.2.2.1 v).mpr (List.mem_append_right _ member)))
  have deadLabels (v) (member : v∈dead) : v<2^bits :=
    labels v (reachable_in E r V closed root v ((oldRoot.2.2.1 v).mpr (List.mem_append_right _ ((deleted.2.1 v).mp member).1)))
  have editor := finish_inventory bits kept oldSuffix suffix dead pr bucketView.cursor position (fun seed => (bucket seed).value.2)
    (fun seed => (bucketLaw.1 seed).1) (fun seed => (bucketLaw.1 seed).2.1) oldPosition positionRep only
    oldRoot.2.1 newRoot.2.1 deleted.2.1 (by omega) suffixLabels deadLabels (by omega) (by omega)
  intro seed
  have certPeak := certificate_peak seed (certificateBanks (banks seed)) reader (records .certificate) (records .done)
    (cursors .certificate) (cursors .done) (model_certificate_banks seed (banks seed) records cursors (bankModels seed))
    (by omega) (9*U.length+5) requests (by omega) doneRoom
  have residentCert := resident_peak seed (certificateBanks (next seed)) (records .certificate) (records .done)
    (nextCursors .certificate) (nextCursors .done)
    (model_certificate_banks seed (next seed) records nextCursors (returned seed)) (by omega) (by omega) doneRoom
  have legal := PaperLinearDictionary.room_bits seed (positions seed) pr (oldModel seed) (by omega) (by omega)
  have residentPos := (PaperCertificateSpaceDictionary.bound seed (positions seed) pr (oldModel seed) (by omega)).1
  have bucketCalls : (PaperRequestProgram.meaning fill (positions seed).cursor pr).calls=raw.1.length := by
    rw [oldCursor seed]
    exact fillCalls
  have bucketPeak := PaperWholeSpaceDictionaryProgram.program_bound (by omega : 2≤width) seed fill (positions seed)
    pr (oldModel seed) (by rw [bucketCalls]; omega)
  unfold maintainPoints
  dsimp only
  change Within _ ((certificate seed reader (certificateBanks (banks seed))).map (dictionaryWords (positions seed) + ·) ++
    (PaperWholeSpaceDictionary.programPoints seed (PaperCleanupBucketsMean.fill width bits T (read seed).value.1 blank)
      (positions seed) ++ PaperWholeSpaceDictionary.programPoints seed
      (PaperPositionWordProgram.finish width bits T suffix
        (PaperCleanupBucketsMean.build bits T oldSuffix.length (read seed).value.1 seed (positions seed)).value.1)
      (PaperCleanupBucketsMean.build bits T oldSuffix.length (read seed).value.1 seed (positions seed)).value.2).map
        (resident (certificateBanks (next seed)) + ·))
  rw [answers seed,show (bucket seed).value.1=dead from (bucketLaw.1 seed).2.2]
  apply within_append
  · intro point member
    obtain ⟨used,inside,rfl⟩ := List.mem_map.mp member
    have bound := certPeak used inside
    omega
  · intro point member
    obtain ⟨used,inside,rfl⟩ := List.mem_map.mp member
    rcases List.mem_append.mp inside with filled | edited
    · have bound := bucketPeak used filled
      rw [bucketCalls] at bound
      omega
    · have bound := editor.2.2.2.2.2.2.1 seed used edited
      omega

end DynamicLexBFS.PaperWholeSpacePositionInventory
