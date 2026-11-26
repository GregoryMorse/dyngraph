module
public import PaperWholeSpacePositionInventory
public import PaperCleanupBucketsMean
public import PaperWholeSpaceCacheActive

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2500000

/-! D4.2 / LEX:thm:correct, LEX:extra:cache and S04.space.
The maintained position table is rebuilt from the emitted suffix and the
stale entries found by reading the returned certificate's live partition.
The bucket stream uses the old positions and is also the tree cleanup order. -/
namespace DynamicLexBFS.PaperWholeSpacePositionInventory
open History Completion CertificateHeap
open PaperBankProgram PaperHashBuckets PaperLinearCursor PaperVerifierMeter
open PaperWholeSpaceStoredStep PaperWholeSpaceDoneInventory

theorem residue_from_replay (E : Nat → Nat → Bool) (r : Nat) (V selected : List Nat) (h : Tree Nat)
    (state : LeafMachine.State Nat) (hr : r∈V) (hn : V.Nodup) (rooted : RootedOrder E r V selected)
    (replay : Equiv h (History.run E 1 selected (Size.initial r V))) (modeled : LeafMachine.Model state selected h) :
    let source := PartitionRead.residue state.base.partition (V.length+1)
    source.1.Perm (remaining V selected) ∧ source.2≤9*(remaining V selected).length+5 ∧
      IndexedReach.Seen state.visited selected := by
  obtain ⟨cells,live,shape,base,he,_⟩ := modeled.2
  have full := he.trans replay
  have same := PartitionIdentity.leaf_fringe state selected h cells live shape modeled base he
  have nonempty : selected≠[] := by
    intro empty
    have head := rooted.1
    rw [empty] at head
    cases head
  have ready := ready_equiv E r V selected (interpret cells shape) _
    (ready_prefix E r V selected hr hn nonempty rooted.2.2.2) full
  have perms := StoredPrefix.ready_fringe E r V selected (interpret cells shape) ready
  have enough : (live.map cells).flatten.length<V.length+1 := by
    rw [same]
    exact StoredEnumeration.recorded_fuel E r V selected (interpret cells shape) hr full
  have read := PartitionRead.residue_linear state.base.partition cells live (V.length+1) base.partition enough
  have loc := IndexedCompletion.model_seen (StoredMachine.project (LeafMachine.project state)) selected h modeled.1
  refine ⟨?_,?_,loc⟩
  · rw [read.1,same]
    exact perms
  · exact Nat.le_trans read.2 (by rw [same,perms.length_eq]; exact Nat.le_refl _)

theorem stale_from_residue (E : Nat → Nat → Bool) (r : Nat) (V kept oldSuffix suffix residue : List Nat)
    (position : PositionStore.Store Nat) (visited : Nat → Bool) (hr : r∈V) (closed : Closed E V)
    (rooted : RootedOrder E r V (kept++oldSuffix))
    (old : PrefixVisited.Positions position (kept++oldSuffix))
    (read : residue.Perm (remaining V (kept++suffix))) (seen : IndexedReach.Seen visited (kept++suffix)) :
    let dead := (PaperBucketProgram.build position kept.length residue oldSuffix.length).value
    dead=oldSuffix.reverse.filter (fun v => !visited v) ∧
      (∀ v,v∈dead ↔ v∈oldSuffix ∧ v∉suffix) ∧ dead.length≤oldSuffix.length := by
  let dead := (PaperBucketProgram.build position kept.length residue oldSuffix.length).value
  have disjoint : ∀ v∈residue,v∉kept := by
    intro v hv hk
    exact ((mem_remaining V (kept++suffix) v).mp (read.mem_iff.mp hv)).2 (List.mem_append_left _ hk)
  have member : ∀ v∈oldSuffix,v∈residue ↔ (!visited v)=true := by
    intro v hv
    have inV := reachable_in E r V closed hr v
      ((rooted.2.2.1 v).mpr (List.mem_append_right _ hv))
    rw [read.mem_iff,mem_remaining]
    cases visit : visited v with
    | false =>
      have miss : v∉kept++suffix := by
        intro hm
        have contradiction := (seen v).mpr hm
        rw [visit] at contradiction
        cases contradiction
      simp only [inV,miss,not_false_eq_true,and_self,Bool.not_false]
    | true =>
      have hit := (seen v).mp visit
      simp only [inV,hit,not_true_eq_false,and_false,Bool.not_true,Bool.false_eq_true]
  have key := CleanupBucketOrder.build_order_cost position kept oldSuffix residue (fun v => !visited v)
    old rooted.2.1 disjoint member
  have emit : dead=oldSuffix.reverse.filter (fun v => !visited v) :=
    (PaperBucketProgram.build_refines position kept.length residue oldSuffix.length).1.trans key.1
  refine ⟨emit,?_,?_⟩
  · intro v
    change v∈dead ↔ v∈oldSuffix ∧ v∉suffix
    rw [emit,List.mem_filter,List.mem_reverse]
    constructor
    · rintro ⟨hv,off⟩
      refine ⟨hv,?_⟩
      intro hs
      have on := (seen v).mpr (List.mem_append_right _ hs)
      rw [on] at off
      cases off
    · rintro ⟨hv,hs⟩
      have hk : v∉kept := by
        intro a
        exact (List.nodup_append.mp rooted.2.1).2.2 v a v hv rfl
      have off : visited v=false := by
        cases flag : visited v with
        | false => rfl
        | true => exact False.elim ((List.mem_append.mp ((seen v).mp flag)).elim hk hs)
      exact ⟨hv,by simp only [off,Bool.not_false]⟩
  · change dead.length≤oldSuffix.length
    rw [emit]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_reverse)

def maintain {width : Nat} (bits T removed registered : Nat) (suffix : List Nat)
    (seed : PaperAffineHash.Seed width) (banks : Stores) (positions : PaperLinearDictionary.State) :
    Result (List Nat × Stores × PaperLinearDictionary.State) :=
  let read := PaperRequestProgram.run seed (PaperLiveEnumeration.residue width bits (registered+1)) (banks .certificate)
  let bucket := PaperCleanupBucketsMean.build bits T removed read.value.1 seed positions
  let edited := PaperRequestProgram.run seed (PaperPositionWordProgram.finish width bits T suffix bucket.value.1) bucket.value.2
  ⟨(bucket.value.1,put banks .certificate read.value.2,edited.value.2),
    units read+units bucket+units edited+128,0⟩

theorem maintain_ordered_returns {width : Nat} (bits : Nat) (E E' : Nat → Nat → Bool) (r : Nat)
    (V kept oldSuffix suffix : List Nat) (h : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (live : List Nat) (position : PositionStore.Store Nat) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (banks : PaperAffineHash.Seed width → Stores)
    (positions : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (oldModel : ∀ seed,PaperLinearDictionary.Model seed (positions seed) pr)
    (oldCursor : ∀ seed,(positions seed).cursor=pc)
    (bankModels : ∀ seed,Models seed (banks seed) records cursors)
    (hr : r∈V) (hn : V.Nodup) (closed : Closed E V) (newClosed : Closed E' V)
    (oldRoot : RootedOrder E r V (kept++oldSuffix)) (newRoot : RootedOrder E' r V (kept++suffix))
    (replay : Equiv h (History.run E' 1 (kept++suffix) (Size.initial r V))) (model : LeafMachine.Model state (kept++suffix) h)
    (rep : StoredRep bits records state graph live) (oldPosition : PrefixVisited.Positions position (kept++oldSuffix))
    (positionRep : PaperPositionWordModel.Rep bits pr position) (only : OnlyDone bits pr)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (labels : ∀ v∈V,v<2^bits)
    (time : kept.length+suffix.length+1≤2^width)
    (certRoom : (records .certificate).length+9*(remaining V kept).length+5<2^(width-2))
    (posRoom : pr.length+2*(remaining V kept).length<2^(width-2)) :
    let U := remaining V kept
    let raw := (PartitionRead.residue state.base.partition (V.length+1)).1
    let dead := (PaperBucketProgram.build position kept.length raw oldSuffix.length).value
    let final := (PositionStore.replace position kept.length oldSuffix suffix).1
    let call := fun seed => maintain bits kept.length oldSuffix.length V.length suffix seed (banks seed) (positions seed)
    dead=oldSuffix.reverse.filter (fun v => decide (v∉suffix)) ∧
      (∀ v,v∈dead ↔ v∈oldSuffix ∧ v∉suffix) ∧ PrefixVisited.Positions final (kept++suffix) ∧
      ∃ bc pc' pr', (∀ seed,
        (call seed).value.1=dead ∧ Models seed (call seed).value.2.1 records bc ∧
        PaperLinearDictionary.Model seed (call seed).value.2.2 pr' ∧ (call seed).value.2.2.cursor=pc') ∧
        PaperPositionWordModel.Rep bits pr' final ∧ OnlyDone bits pr' ∧ pr'.length≤(kept++suffix).length ∧
        PaperAffineHash.mean (fun seed => units (call seed))≤8388608*(U.length+1)*PaperAffineHash.samples width := by
  let T := kept.length
  let U := remaining V kept
  change (records .certificate).length+9*U.length+5<2^(width-2) at certRoom
  change pr.length+2*U.length<2^(width-2) at posRoom
  let raw := PartitionRead.residue state.base.partition (V.length+1)
  let dead := (PaperBucketProgram.build position T raw.1 oldSuffix.length).value
  let reader := PaperLiveEnumeration.residue width bits (V.length+1)
  let readView := PaperRequestProgram.meaning reader (cursors .certificate) (records .certificate)
  let read := fun seed => PaperRequestProgram.run seed reader (banks seed .certificate)
  have found := residue_from_replay E' r V (kept++suffix) h state hr hn newRoot replay model
  have rawMem : ∀ v,v∈raw.1 ↔ v∈V ∧ v∉kept++suffix := by
    intro v
    exact found.1.mem_iff.trans (mem_remaining V (kept++suffix) v)
  have rawSub : raw.1⊆U := by
    intro v mem
    obtain ⟨inV,unseen⟩ := (rawMem v).mp mem
    exact (mem_remaining V kept v).mpr ⟨inV,fun hk => unseen (List.mem_append_left _ hk)⟩
  have rawLen : raw.1.length≤U.length :=
    (found.1.nodup_iff.mpr (hn.filter _)).length_le_of_subset rawSub
  have rawCost : raw.2≤9*U.length+5 := by
    have cost : raw.2≤9*(remaining V (kept++suffix)).length+5 := found.2.1
    have eqLength : raw.1.length=(remaining V (kept++suffix)).length := found.1.length_eq
    rw [←eqLength] at cost
    omega
  have oldLen : oldSuffix.length≤U.length := PaperCacheEvents.suffix_length E r V kept oldSuffix closed hr oldRoot
  have newLen : suffix.length≤U.length := PaperCacheEvents.suffix_length E' r V kept suffix newClosed hr newRoot
  have deadLaw := stale_from_residue E r V kept oldSuffix suffix raw.1 position state.visited hr closed oldRoot
    oldPosition found.1 found.2.2
  have deadLen : dead.length≤oldSuffix.length := deadLaw.2.2
  have readWord := PaperLiveEnumeration.residue_correct (width:=width) bits (V.length+1) (records .certificate)
    state.base.partition (cursors .certificate) rep.word.certificate.partition rep.word.closed.partition
    rep.word.closed.cells (by omega) (by omega)
  have readCalls : readView.calls≤raw.2 := readWord.2.2.2
  have readWords : readView.words≤16384*(raw.2+1) := readWord.2.2.1
  have readLaw := PaperRequestMean.correct_mean (by omega : 2≤width) reader (fun seed => banks seed .certificate)
    (cursors .certificate) (records .certificate) (fun seed => (bankModels seed .certificate).1)
    (fun seed => (bankModels seed .certificate).2)
    (by change (records .certificate).length+readView.calls<_;omega)
  have readReply (seed) : (read seed).value.1=raw.1 :=
    (readLaw.1 seed).2.1.trans readWord.1
  have readRecords : readView.records=records .certificate := readWord.2.1
  let bc := put cursors .certificate readView.cursor
  have readBanks (seed) : Models seed (put (banks seed) .certificate (read seed).value.2) records bc := by
    intro bank
    by_cases isCertificate : bank=.certificate
    · subst bank
      have observed := (readLaw.1 seed).1
      change PaperLinearDictionary.Model seed (read seed).value.2 readView.records at observed
      rw [readRecords] at observed
      exact ⟨observed,(readLaw.1 seed).2.2⟩
    · simpa only [bc,put,ite_eq_right isCertificate] using bankModels seed bank
  have readMean : PaperAffineHash.mean (fun seed => units (read seed))≤
      524288*(raw.2+1)*PaperAffineHash.samples width := by
    have scalar : readView.words+262144*(readView.calls+1)≤524288*(raw.2+1) := by omega
    exact Nat.le_trans readLaw.2 (Nat.mul_le_mul_right _ scalar)
  let bucket := fun seed => PaperCleanupBucketsMean.build bits T oldSuffix.length raw.1 seed (positions seed)
  let bucketView := PaperRequestProgram.meaning (PaperCleanupBucketsMean.fill width bits T raw.1
    (PaperOuterModel.rankClear (fun _ => none) 0 oldSuffix.length).value) pc pr
  have bucketLaw := PaperCleanupBucketsMean.build_correct_mean bits T oldSuffix.length raw.1 position pr pc
    positions oldModel oldCursor positionRep (by omega) (fun v h => labels v ((rawMem v).mp h).1)
    (by change pr.length+raw.1.length<_;omega)
  let final := (PositionStore.replace position kept.length oldSuffix suffix).1
  let editor := PaperPositionWordProgram.finish width bits T suffix dead
  let editView := PaperRequestProgram.meaning editor bucketView.cursor pr
  let edited := fun seed => PaperRequestProgram.run seed editor (bucket seed).value.2
  have suffixLabels (v) (hv : v∈suffix) : v<2^bits :=
    labels v (reachable_in E' r V newClosed hr v ((newRoot.2.2.1 v).mpr (List.mem_append_right _ hv)))
  have deadLabels (v) (hv : v∈dead) : v<2^bits :=
    labels v (reachable_in E r V closed hr v ((oldRoot.2.2.1 v).mpr (List.mem_append_right _ ((deadLaw.2.1 v).mp hv).1)))
  have writeLaw := finish_inventory bits kept oldSuffix suffix dead pr bucketView.cursor position
    (fun seed => (bucket seed).value.2) (fun seed => (bucketLaw.1 seed).1) (fun seed => (bucketLaw.1 seed).2.1)
    oldPosition positionRep only oldRoot.2.1 newRoot.2.1 deadLaw.2.1 (by omega) suffixLabels deadLabels
    (by omega) (by change pr.length+suffix.length+dead.length<_;omega)
  obtain ⟨pos,represented,keys,length,_,models,_,editMean⟩ := writeLaw
  let call := fun seed => maintain bits T oldSuffix.length V.length suffix seed (banks seed) (positions seed)
  have execution (seed) : call seed =
      ⟨(dead,put (banks seed) .certificate (read seed).value.2,(edited seed).value.2),
        units (read seed)+units (bucket seed)+units (edited seed)+128,0⟩ := by
    let actualBucket := PaperCleanupBucketsMean.build bits T oldSuffix.length (read seed).value.1 seed (positions seed)
    have sameBucket : actualBucket=bucket seed := by
      dsimp only [actualBucket,bucket]
      rw [readReply seed]
    have out := (bucketLaw.1 seed).2.2
    have exactDead : (bucket seed).value.1=dead := out
    let actualEdit := PaperRequestProgram.run seed
      (PaperPositionWordProgram.finish width bits T suffix actualBucket.value.1) actualBucket.value.2
    have sameEdit : actualEdit=edited seed := by
      dsimp only [actualEdit,edited,editor]
      rw [sameBucket,exactDead]
    change (⟨(actualBucket.value.1,put (banks seed) .certificate (read seed).value.2,actualEdit.value.2),
      units (read seed)+units actualBucket+units actualEdit+128,0⟩ : Result _)=_
    rw [sameEdit,sameBucket,exactDead]
  have ordered : dead=oldSuffix.reverse.filter (fun v => decide (v∉suffix)) := by
    have sequence : dead=oldSuffix.reverse.filter (fun v => !state.visited v) := deadLaw.1
    rw [sequence]
    apply List.filter_congr
    intro v inReverse
    have inOld : v∈oldSuffix := List.mem_reverse.mp inReverse
    have away : v∉kept := by
      intro present
      exact (List.nodup_append.mp oldRoot.2.1).2.2 v present v inOld rfl
    by_cases now : v∈suffix
    · have on : state.visited v=true := (found.2.2 v).mpr (List.mem_append_right _ now)
      simp [on,now]
    · have off : state.visited v=false := by
        cases flag : state.visited v with
        | false => rfl
        | true => exact False.elim ((List.mem_append.mp ((found.2.2 v).mp flag)).elim away now)
      simp [off,now]
  refine ⟨ordered,deadLaw.2.1,pos,bc,editView.cursor,editView.records,?_,represented,keys,length,?_⟩
  · intro seed
    change (call seed).value.1=dead ∧ Models seed (call seed).value.2.1 records bc ∧
      PaperLinearDictionary.Model seed (call seed).value.2.2 editView.records ∧
      (call seed).value.2.2.cursor=editView.cursor
    rw [execution seed]
    exact ⟨rfl,readBanks seed,(models seed).1,(models seed).2⟩
  · have summed : (fun seed => units (call seed)) =
        (fun seed => units (read seed)+units (bucket seed)+units (edited seed)+128) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤_
    rw [summed,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
      PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 128]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add readMean bucketLaw.2) editMean) _) ?_
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    have scalar : 524288*(raw.2+1)+1048576*(raw.1.length+oldSuffix.length+1)+
        (16*suffix.length+12*dead.length+24+262144*(suffix.length+dead.length+1))+128≤8388608*(U.length+1) := by
      omega
    exact Nat.mul_le_mul_right _ scalar

theorem maintain_returns {width : Nat} (bits : Nat) (E E' : Nat → Nat → Bool) (r : Nat)
    (V kept oldSuffix suffix : List Nat) (h : Tree Nat) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (live : List Nat) (position : PositionStore.Store Nat) (pr : List Entry) (pc : Cursor)
    (records : Records) (cursors : Cursors) (banks : PaperAffineHash.Seed width → Stores)
    (positions : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (oldModel : ∀ seed,PaperLinearDictionary.Model seed (positions seed) pr)
    (oldCursor : ∀ seed,(positions seed).cursor=pc)
    (bankModels : ∀ seed,Models seed (banks seed) records cursors)
    (hr : r∈V) (hn : V.Nodup) (closed : Closed E V) (newClosed : Closed E' V)
    (oldRoot : RootedOrder E r V (kept++oldSuffix)) (newRoot : RootedOrder E' r V (kept++suffix))
    (replay : Equiv h (History.run E' 1 (kept++suffix) (Size.initial r V))) (model : LeafMachine.Model state (kept++suffix) h)
    (rep : StoredRep bits records state graph live) (oldPosition : PrefixVisited.Positions position (kept++oldSuffix))
    (positionRep : PaperPositionWordModel.Rep bits pr position) (only : OnlyDone bits pr)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (labels : ∀ v∈V,v<2^bits)
    (time : kept.length+suffix.length+1≤2^width)
    (certRoom : (records .certificate).length+9*(remaining V kept).length+5<2^(width-2))
    (posRoom : pr.length+2*(remaining V kept).length<2^(width-2)) :
    let U := remaining V kept
    let raw := (PartitionRead.residue state.base.partition (V.length+1)).1
    let dead := (PaperBucketProgram.build position kept.length raw oldSuffix.length).value
    let final := (PositionStore.replace position kept.length oldSuffix suffix).1
    let call := fun seed => maintain bits kept.length oldSuffix.length V.length suffix seed (banks seed) (positions seed)
    (∀ v,v∈dead ↔ v∈oldSuffix ∧ v∉suffix) ∧ PrefixVisited.Positions final (kept++suffix) ∧
      ∃ bc pc' pr', (∀ seed,
        (call seed).value.1=dead ∧ Models seed (call seed).value.2.1 records bc ∧
        PaperLinearDictionary.Model seed (call seed).value.2.2 pr' ∧ (call seed).value.2.2.cursor=pc') ∧
        PaperPositionWordModel.Rep bits pr' final ∧ OnlyDone bits pr' ∧ pr'.length≤(kept++suffix).length ∧
        PaperAffineHash.mean (fun seed => units (call seed))≤8388608*(U.length+1)*PaperAffineHash.samples width := by
  exact (maintain_ordered_returns (width:=width) bits E E' r V kept oldSuffix suffix h state graph
    live position pr pc records cursors banks positions oldModel oldCursor bankModels hr hn closed newClosed
    oldRoot newRoot replay model rep oldPosition positionRep only hw size labels time certRoom posRoom).2

end DynamicLexBFS.PaperWholeSpacePositionInventory
