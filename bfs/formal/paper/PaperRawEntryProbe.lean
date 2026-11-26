module
public import PaperRawEntryFacts

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Actual arc-status and position replies select the raw API guard.
The same returned dictionaries/cursors enter the next phase. All queries
are read-only and the expected constant is derived from the existing law.
Necessary dependency of the pre-helper RAW_ENTRY_TARGETS.json. -/
namespace DynamicLexBFS.PaperRawEntryProbe
open PaperVerifierMeter PaperHashBuckets PaperLinearCursor PaperActiveJoinHead
open PaperRawEntryProgram

attribute [local irreducible] PaperRequestProgram.run

theorem positions_mean {width : Nat} (bits : Nat) (ins oldArc : Bool) (x y : Nat)
    (tree : CircularTree.State Nat) (graph : PaperGraphIndex.State Nat) (position : PositionStore.Store Nat)
    (bounds : Nat → Option Nat) (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed) tree graph bounds)
    (represented : PaperPositionWordModel.Rep bits pr position)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (room : pr.length+1<2^(width-2)) :
    ∃ npc,
      (∀ seed,Frame bits seed tr tc pr npc records cursors
          (probePositions bits ins oldArc x y seed (old seed)).value.2 tree graph bounds ∧
        (probePositions bits ins oldArc x y seed (old seed)).value.1=
          (PaperFrontend.probe ins oldArc position x y).idle) ∧
      PaperAffineHash.mean (fun seed => units (probePositions bits ins oldArc x y seed (old seed)))≤
        2097152*PaperAffineHash.samples width := by
  by_cases same : oldArc=ins
  · refine ⟨pc,?_,?_⟩
    · intro seed
      simp only [probePositions,ite_eq_left same,PaperFrontend.probe]
      exact ⟨hold seed,True.intro⟩
    · simp only [probePositions,ite_eq_left same,units,Nat.add_zero,PaperAffineHash.mean_constant]
      omega
  · let first := fun seed => PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) (old seed).position
    let pc1 := PaperLinearPolicy.choose pc pr.length
    have spec1 := PaperPrefixScanWord.read_correct (width:=width) bits x pr position pc represented hw hx
    have law1 := PaperRequestMean.correct_mean (by omega : 2≤width) (PaperPrefixScanWord.read width bits x)
      (fun seed => (old seed).position) pc pr (fun seed => (hold seed).position)
      (fun seed => (hold seed).position_cursor) (by rw [spec1];exact room)
    have post1 : ∀ seed,PaperLinearDictionary.Model seed (first seed).value.2 pr ∧
        (first seed).value.2.cursor=pc1 ∧ (first seed).value.1=position x := by
      intro seed
      have h := law1.1 seed
      rw [spec1] at h
      exact ⟨h.1,h.2.2,h.2.1⟩
    have mean1 : PaperAffineHash.mean (fun seed => units (first seed))≤524352*PaperAffineHash.samples width := by
      have h := law1.2
      rw [spec1] at h
      exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 64+262144*(1+1)≤524352))
    have reply1 (seed : PaperAffineHash.Seed width) :
        (PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) (old seed).position).value.1=position x :=
      (post1 seed).2.2
    let next := fun seed => {(old seed) with position := (first seed).value.2}
    have frame1 : ∀ seed,Frame bits seed tr tc pr pc1 records cursors (next seed) tree graph bounds := by
      intro seed
      exact ⟨(hold seed).tree,(post1 seed).1,(post1 seed).2.1,(hold seed).banks,(hold seed).outgoing,(hold seed).incoming⟩
    cases found : position x with
    | none =>
      have execution (seed : PaperAffineHash.Seed width) :
          probePositions bits ins oldArc x y seed (old seed)=
            ⟨(true,next seed),units (first seed)+128,0⟩ := by
        simp only [probePositions,ite_eq_right same,reply1 seed,found] <;> rfl
      refine ⟨pc1,?_,?_⟩
      · intro seed
        rw [execution seed]
        exact ⟨frame1 seed,by simp only [PaperFrontend.probe,ite_eq_right same,found]⟩
      · have cost : (fun seed => units (probePositions bits ins oldArc x y seed (old seed)))=
            (fun seed => units (first seed)+128) := by
          funext seed
          rw [execution seed]
          exact Nat.add_zero _
        rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
        omega
    | some T =>
      let second := fun seed => PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits y) (first seed).value.2
      let pc2 := PaperLinearPolicy.choose pc1 pr.length
      have spec2 := PaperPrefixScanWord.read_correct (width:=width) bits y pr position pc1 represented hw hy
      have law2 := PaperRequestMean.correct_mean (by omega : 2≤width) (PaperPrefixScanWord.read width bits y)
        (fun seed => (first seed).value.2) pc1 pr (fun seed => (post1 seed).1)
        (fun seed => (post1 seed).2.1) (by rw [spec2];exact room)
      have post2 : ∀ seed,PaperLinearDictionary.Model seed (second seed).value.2 pr ∧
          (second seed).value.2.cursor=pc2 ∧ (second seed).value.1=position y := by
        intro seed
        have h := law2.1 seed
        rw [spec2] at h
        exact ⟨h.1,h.2.2,h.2.1⟩
      have mean2 : PaperAffineHash.mean (fun seed => units (second seed))≤524352*PaperAffineHash.samples width := by
        have h := law2.2
        rw [spec2] at h
        exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 64+262144*(1+1)≤524352))
      have reply2 (seed : PaperAffineHash.Seed width) :
          (PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits y)
            (PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) (old seed).position).value.2).value.1=position y :=
        (post2 seed).2.2
      let final := fun seed => {(old seed) with position := (second seed).value.2}
      have frame2 : ∀ seed,Frame bits seed tr tc pr pc2 records cursors (final seed) tree graph bounds := by
        intro seed
        exact ⟨(hold seed).tree,(post2 seed).1,(post2 seed).2.1,(hold seed).banks,(hold seed).outgoing,(hold seed).incoming⟩
      let idle := match position y with | none => false | some S => decide (S≤T)
      have execution (seed : PaperAffineHash.Seed width) :
          probePositions bits ins oldArc x y seed (old seed)=
            ⟨(idle,final seed),units (first seed)+units (second seed)+128,0⟩ := by
        simp only [probePositions,ite_eq_right same,reply1 seed,found,reply2 seed] <;> rfl
      refine ⟨pc2,?_,?_⟩
      · intro seed
        rw [execution seed]
        refine ⟨frame2 seed,?_⟩
        simp only [PaperFrontend.probe,ite_eq_right same,found]
        dsimp only [idle]
        cases position y <;> rfl
      · have cost : (fun seed => units (probePositions bits ins oldArc x y seed (old seed)))=
            (fun seed => units (first seed)+units (second seed)+128) := by
          funext seed
          rw [execution seed]
          exact Nat.add_zero _
        rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
        omega

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (x y : Nat)
    (tree : CircularTree.State Nat) (graph : PaperGraphIndex.State Nat) (position : PositionStore.Store Nat)
    (hg : PaperGraphIndex.Model E graph) (bounds : Nat → Option Nat)
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors)
    (pr : List Entry) (pc : Cursor) (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (old : PaperAffineHash.Seed width → PaperActiveJoinHead.State)
    (hold : ∀ seed,Frame bits seed tr tc pr pc records cursors (old seed) tree graph bounds)
    (represented : PaperPositionWordModel.Rep bits pr position)
    (outgoing : PaperRowWordModel.Rep bits (records .outgoing) graph.outgoing)
    (hw : 2*bits+2≤width) (hx : x<2^bits) (hy : y<2^bits)
    (outRoom : (records .outgoing).length+1<2^(width-2)) (positionRoom : pr.length+1<2^(width-2)) :
    ∃ nc npc,
      (∀ seed,Frame bits seed tr tc pr npc records nc (probe bits ins x y seed (old seed)).value.2 tree graph bounds ∧
        (probe bits ins x y seed (old seed)).value.1=(PaperFrontend.probe ins (E x y) position x y).idle) ∧
      PaperAffineHash.mean (fun seed => units (probe bits ins x y seed (old seed)))≤
        4194304*PaperAffineHash.samples width := by
  let getter := PaperRowWordModel.get width bits 0 x y
  let arc := fun seed => PaperRequestProgram.run seed getter ((old seed).banks .outgoing)
  let nextCursor := PaperLinearPolicy.choose (cursors .outgoing) (records .outgoing).length
  let nc := PaperBankProgram.put cursors .outgoing nextCursor
  have spec := PaperRowWordModel.get_index (width:=width) bits x y (records .outgoing) graph.outgoing
    (cursors .outgoing) outgoing hw hx hy
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) getter (fun seed => (old seed).banks .outgoing)
    (cursors .outgoing) (records .outgoing) (fun seed => ((hold seed).banks .outgoing).1)
    (fun seed => ((hold seed).banks .outgoing).2) (by rw [spec];exact outRoom)
  have queried : ∀ seed,PaperLinearDictionary.Model seed (arc seed).value.2 (records .outgoing) ∧
      (arc seed).value.2.cursor=nextCursor ∧ (arc seed).value.1=graph.outgoing.index x y := by
    intro seed
    have h := law.1 seed
    rw [spec] at h
    exact ⟨h.1,h.2.2,h.2.1⟩
  have meanArc : PaperAffineHash.mean (fun seed => units (arc seed))≤524352*PaperAffineHash.samples width := by
    have h := law.2
    rw [spec] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (by decide : 64+262144*(1+1)≤524352))
  have found : (graph.outgoing.index x y).isSome=E x y := by
    have h := (PaperGraphIndex.contains_correct_bound graph E hg x y).1
    simpa only [PaperGraphIndex.contains,(PaperChildIndex.readIndex_refines graph.outgoing.index x y).1] using h
  let next := fun seed => {(old seed) with banks := PaperBankProgram.put (old seed).banks .outgoing (arc seed).value.2}
  have nextFrames : ∀ seed,Frame bits seed tr tc pr pc records nc (next seed) tree graph bounds := by
    intro seed
    refine ⟨(hold seed).tree,(hold seed).position,(hold seed).position_cursor,?_,(hold seed).outgoing,(hold seed).incoming⟩
    intro bank
    cases bank with
    | outgoing => exact ⟨(queried seed).1,(queried seed).2.1⟩
    | incoming => exact (hold seed).banks .incoming
    | certificate => exact (hold seed).banks .certificate
    | done => exact (hold seed).banks .done
  obtain ⟨npc,post,mean⟩ := positions_mean bits ins (E x y) x y tree graph position bounds tr tc pr pc records nc
    next nextFrames represented hw hx hy positionRoom
  let positions := fun seed => probePositions bits ins (E x y) x y seed (next seed)
  have meanPositions : PaperAffineHash.mean (fun seed => units (positions seed))≤
      2097152*PaperAffineHash.samples width := mean
  have execution (seed : PaperAffineHash.Seed width) : probe bits ins x y seed (old seed)=
      ⟨(positions seed).value,units (arc seed)+units (positions seed)+128,0⟩ := by
    unfold probe
    change (let out := probePositions bits ins (arc seed).value.1.isSome x y seed (next seed)
      ;(⟨out.value,units (arc seed)+units out+128,0⟩ : Result (Bool × PaperActiveJoinHead.State)))=_
    rw [(queried seed).2.2,found]
  refine ⟨nc,npc,?_,?_⟩
  · intro seed
    rw [execution seed]
    exact post seed
  · have cost : (fun seed => units (probe bits ins x y seed (old seed)))=
        (fun seed => units (arc seed)+units (positions seed)+128) := by
      funext seed
      rw [execution seed]
      exact Nat.add_zero _
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    omega

end DynamicLexBFS.PaperRawEntryProbe
