module
public import PaperFirstHitPositionJoin

@[expose] public section

namespace DynamicLexBFS.PaperFirstHitSettledWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperFirstHitWordState

def inspect {width : Nat} (bits r v : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result ((Option Nat×Bool)×State) :=
  let out := PaperTreeReadWord.inspect bits r v seed old.tree.tables
  ⟨(out.value.1,⟨⟨out.value.2,old.tree.side⟩,old.position⟩),PaperVerifierMeter.units out+64,0⟩

theorem inspect_correct_mean {width : Nat} (bits r v : Nat) (tree : CircularTree.State Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions (old seed) tree marked hit bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hv : v<2^bits)
    (hroom : PaperTreeCallGrowth.Room width records 1) :
    (∀ seed,Post bits seed records (PaperTreeReadWord.inspected c records) pc positions
        (inspect bits r v seed (old seed)).value.2 tree marked hit bounds ∧
      (inspect bits r v seed (old seed)).value.1=(tree.parent v,CircularTree.rootEdge r tree v)) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (inspect bits r v seed (old seed)))≤
        8388608*PaperAffineHash.samples width := by
  have hi := PaperTreeReadWord.inspect_correct_mean bits r v tree marked hit bounds records c
    (fun seed => (old seed).tree.tables) (fun seed => (hold seed).tree.dictionaries)
    (fun seed => (hold seed).tree.control) (hold (PaperAffineHash.sample width 0 0)).tree.represented
    hw hb hr hv hroom
  refine ⟨?_,?_⟩
  · intro seed
    exact ⟨⟨⟨(hi.1 seed).1,(hi.1 seed).2.1,(hold seed).tree.represented,(hold seed).tree.native⟩,
      (hold seed).position,(hold seed).position_control⟩,(hi.1 seed).2.2⟩
  · have he : (fun seed => PaperVerifierMeter.units (inspect bits r v seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (PaperTreeReadWord.inspect bits r v seed (old seed).tree.tables)+64) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add hi.2 (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 64,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide : 4194304+64≤8388608)

def settled {width : Nat} (bits r T v : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result (Bool×State) :=
  let seen := inspect bits r v seed old
  let read := queries (.halt () 0) (PaperPrefixScanWord.read width bits (seen.value.1.1.getD r)) seed seen.value.2
  let answer := match seen.value.1.1 with
    | none => false | some p => if p=r then seen.value.1.2 else PaperFirstHitFlagsWord.prefix T read.value.1.2
  ⟨(answer,read.value.2),PaperVerifierMeter.units seen+PaperVerifierMeter.units read+128,0⟩

theorem settled_correct_mean {width : Nat} (bits r T v : Nat) (tree : CircularTree.State Nat)
    (position : PositionStore.Store Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions (old seed) tree marked hit bounds)
    (hm : PaperPositionWordModel.Rep bits positions position)
    (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hv : v<2^bits) (ht : T<2^width)
    (hroom : PaperTreeCallGrowth.Room width records 1) (proom : positions.length+1<2^(width-2)) :
    ∃ nc npc,
      (∀ seed,Post bits seed records nc npc positions (settled bits r T v seed (old seed)).value.2 tree marked hit bounds ∧
        (settled bits r T v seed (old seed)).value.1=CircularFirstHit.settled r position T tree v) ∧
      T<2^width ∧ PaperRowPointerDomain.Pointer width (position ((tree.parent v).getD r)) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (settled bits r T v seed (old seed)))≤
        16777216*PaperAffineHash.samples width := by
  let seen := fun seed => inspect bits r v seed (old seed)
  let old' := fun seed => (seen seed).value.2
  let c' := PaperTreeReadWord.inspected c records
  let key := (tree.parent v).getD r
  have hi := inspect_correct_mean bits r v tree marked hit bounds records c pc positions old hold hw hb hr hv hroom
  have hk : key<2^bits := by
    cases hp : tree.parent v with
    | none => change (tree.parent v).getD r<2^bits;rw [hp];exact hr
    | some p => change (tree.parent v).getD r<2^bits;rw [hp];exact hc.scalar .parent v p hv hp
  have hq := PaperFirstHitPositionJoin.correct_mean bits key tree position marked hit bounds records c' pc positions old'
    (fun seed => (hi.1 seed).1) hm (by omega) hk (by have h:=hroom.scalar;omega) proom
  let read := fun seed => queries (.halt () 0) (PaperPrefixScanWord.read width bits key) seed (old' seed)
  have execution : ∀ seed,settled bits r T v seed (old seed)=
      ⟨((match tree.parent v with
        | none => false | some p => if p=r then CircularTree.rootEdge r tree v else PaperFirstHitFlagsWord.prefix T (read seed).value.1.2),
        (read seed).value.2),PaperVerifierMeter.units (seen seed)+PaperVerifierMeter.units (read seed)+128,0⟩ := by
    intro seed
    simp only [settled,(hi.1 seed).2,seen,old',key,read]
  refine ⟨c',PaperLinearPolicy.choose pc positions.length,?_,ht,hq.2.1,?_⟩
  · intro seed
    refine ⟨?_,?_⟩
    · rw [execution seed];exact (hq.1 seed).1
    · have answer : (read seed).value.1.2=position key := (hq.1 seed).2
      rw [execution seed]
      change (match tree.parent v with
        | none => false | some p => if p=r then CircularTree.rootEdge r tree v else PaperFirstHitFlagsWord.prefix T (read seed).value.1.2)=_
      rw [answer]
      cases hraw : tree.parent v <;>
        simp only [CircularFirstHit.settled,key,hraw,PaperFirstHitFlagsWord.prefix,PrefixVisited.prefixFlag]
      all_goals rfl
  · have he : (fun seed => PaperVerifierMeter.units (settled bits r T v seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (seen seed)+PaperVerifierMeter.units (read seed)+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    have boundRead : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (read seed))≤
        2097152*PaperAffineHash.samples width := hq.2.2
    have boundSeen : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (seen seed))≤
        8388608*PaperAffineHash.samples width := hi.2
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    omega

end DynamicLexBFS.PaperFirstHitSettledWord
