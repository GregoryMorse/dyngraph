module
public import PaperWholeSpaceFringe

@[expose] public section

/-! Whole-call D4: combine actual fringe input, memo/ancestor and grouping
observations, output construction and the explicit local-scratch leave event.
Bounds are derived from actual data/frames, not a supplied allocation budget. -/
namespace DynamicLexBFS.PaperWholeSpaceFringeBound
open History CertificateHeap PaperWholeSpaceWalk PaperWholeSpaceFringe

theorem input_frames (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat)
    (frames : Nat) (input : List Nat) :
    ∀ point,point∈inputPoints source done frames input → point.1+point.2≤frames+input.length := by
  induction input generalizing frames with
  | nil =>
    intro point member
    have same:=List.mem_singleton.mp member;subst point
    exact Nat.le_refl _
  | cons v vs ih =>
    intro point member
    simp only [inputPoints,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at member
    rcases member with rfl | tail
    · simp only [Nat.add_zero,List.length_cons];omega
    · rcases tail with recurse | same
      · have bound:=ih (frames+1) point recurse
        simp only [List.length_cons];omega
      · subst point
        change frames+(LeafInput.prepare source done (v::vs)).1.length≤frames+(v::vs).length
        rw [PaperWholeSpaceGroups.leaf_input_length]
        exact Nat.le_refl _

theorem batch_after (F : MemoWalk.Forest) (starts : List Nat) (memo : MemoWalk.Memo) (safe : memoSafe F memo) :
    memoSafe F (FringeProgram.batch F starts memo).memo := by
  induction starts generalizing memo with
  | nil => exact safe
  | cons x xs ih => exact ih (FringeProgram.walk F x memo).memo (PaperWholeSpaceWalkSafe.walk_after F x memo safe)

theorem final_memo (source : CertificateMachine.State Nat) (T : Nat) (supported : StoredExecutable.Supported source)
    (starts : List Nat) :
    PaperCertificateSpaceModel.indexWords (memoKeys source.certificate.next
      (FringeProgram.batch (StoredExecutable.forest source T supported) starts (fun _ => none)).memo).length≤
        64*(CertificateFootprint.allocated source.certificate).length+64 := by
  have safe:=batch_after (StoredExecutable.forest source T supported) starts (fun _ => none) (by intro _ _ impossible;cases impossible)
  have actual:=(PaperWholeSpaceWalkSafe.point_bound source T supported
    ⟨(FringeProgram.batch (StoredExecutable.forest source T supported) starts (fun _ => none)).memo,[]⟩ safe
    ⟨List.nodup_nil,fun _ h => nomatch h⟩).1
  dsimp only [walkWords] at actual
  omega

theorem index_lower (keys : Nat) : keys≤PaperCertificateSpaceModel.indexWords keys := by
  unfold PaperCertificateSpaceModel.indexWords;omega

theorem walk_migration (limit : Nat) (point : PaperWholeSpaceWalk.Point) :
    migration (memoKeys limit point.memo).length≤16*walkWords limit point+48 := by
  have lower:=index_lower (memoKeys limit point.memo).length
  unfold migration walkWords
  omega

theorem group_migration (state : FringeGrouping.State Nat) :
    migration state.keys.length≤PaperWholeSpaceGroupState.words state := by
  unfold migration PaperWholeSpaceGroupState.words
  omega

theorem bound (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) :
    ∀ point,point∈points source done T supported input →
      words source done T supported input point≤2048*(input.length+(CertificateFootprint.allocated source.certificate).length+1) := by
  let prepared:=(LeafInput.prepare source done input).1
  let F:=StoredExecutable.forest source T supported
  let batch:=FringeProgram.batch F (prepared.map Prod.snd) (fun _ => none)
  let labels:=PaperWholeSpaceGroupState.labels F prepared
  let finalGroup:=FringeGrouping.accumulate labels FringeGrouping.empty
  let rows:=(FringeProgram.reconstruct F prepared).cells
  let N:=(CertificateFootprint.allocated source.certificate).length
  have inputLength : prepared.length=input.length:=PaperWholeSpaceGroups.leaf_input_length source done input
  have labelLength : labels.length=input.length:=by
    rw [PaperWholeSpaceGroups.labels_length,inputLength]
  have memo : PaperCertificateSpaceModel.indexWords (memoKeys source.certificate.next batch.memo).length≤64*N+64:=
    final_memo source T supported (prepared.map Prod.snd)
  have groupBound : PaperWholeSpaceGroupState.words finalGroup≤64*input.length+128:=by
    have actual:=PaperWholeSpaceGroups.accumulated_words labels
    rw [labelLength] at actual;exact actual
  have output:=PaperWholeSpaceGroups.reconstruct_points F prepared
  have rowCount : rows.length≤input.length:=by simpa only [inputLength] using output.1
  have rowMass : (rows.map (fun row => row.2.length)).sum=input.length:=by simpa only [inputLength] using output.2.1
  intro point member
  change point∈(((inputPoints source done 0 input).map (fun p => Point.input p.1 p.2)++
    (batchPoints F (prepared.map Prod.snd) (fun _ => none)).map Point.walk)++
    (groupPoints labels FringeGrouping.empty).map Point.group)++[Point.output rows,Point.leave rows] at member
  change words source done T supported input point≤2048*(input.length+N+1)
  rcases List.mem_append.mp member with earlier | ending
  · rcases List.mem_append.mp earlier with initial | grouping
    · rcases List.mem_append.mp initial with preparing | walking
      · obtain ⟨p,actual,same⟩:=List.mem_map.mp preparing
        subst point
        have frame:=input_frames source done 0 input p actual
        simp only [Nat.zero_add] at frame
        change 16*input.length+8*p.1+8*p.2+64≤_
        omega
      · obtain ⟨p,actual,same⟩:=List.mem_map.mp walking
        subst point
        have walkBound : walkWords source.certificate.next p≤64*N+64:=
          (PaperWholeSpaceWalkSafe.batch_bound source T supported (prepared.map Prod.snd) p actual).1
        have extra:=walk_migration source.certificate.next p
        change 32*input.length+walkWords source.certificate.next p+migration (memoKeys source.certificate.next p.memo).length≤_
        omega
    · obtain ⟨state,actual,same⟩:=List.mem_map.mp grouping
      subst point
      have groupWords:= (PaperWholeSpaceGroups.points_bound labels state actual).2
      rw [labelLength] at groupWords
      have extra:=group_migration state
      change 32*input.length+PaperCertificateSpaceModel.indexWords (memoKeys source.certificate.next batch.memo).length+
        PaperWholeSpaceGroupState.words state+migration state.keys.length≤_
      omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ending
    rcases ending with rfl | rfl
    · have extra:=group_migration finalGroup
      change 32*input.length+PaperCertificateSpaceModel.indexWords (memoKeys source.certificate.next batch.memo).length+
        PaperWholeSpaceGroupState.words finalGroup+8*rows.length+8*(rows.map (fun row => row.2.length)).sum+
        migration finalGroup.keys.length+64≤_
      omega
    · change 16*input.length+8*rows.length+8*(rows.map (fun row => row.2.length)).sum+64≤_
      omega

theorem leave_exports (source : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported source) (input : List Nat) :
    let rows:=(StoredExecutable.reconstruct source done T supported input).cells
    Point.leave rows∈points source done T supported input ∧
      exported (Point.leave rows)=some rows ∧ hasMemo (Point.leave rows)=false := by
  dsimp only
  refine ⟨?_,rfl,rfl⟩
  unfold points
  exact List.mem_append_right _ (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl)))

end DynamicLexBFS.PaperWholeSpaceFringeBound
