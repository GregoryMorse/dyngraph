module
public import PaperSuffixRunMean

private theorem suffixClearStepAllowance (n : Nat) :
    8388608+4194304*(n+1)+16777216*(n+1)+128≤33554432*(n+1) := by omega

private theorem suffixClearRunAllowance (d v : Nat) :
    33554432*(d+1)+67108864*(v+1)+128≤67108864*(d+1+v+1) := by omega

@[expose] public section

namespace DynamicLexBFS.PaperSuffixResetMean
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

theorem step_correct_mean {width : Nat} (bits p : Nat) (graph : CircularIndex.State Nat Nat)
    (rows : Nat → List Nat) (state : Logical) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph state.tree state.marked state.hit bounds)
    (hc : PaperTreeWordState.Closed bits state.tree state.marked state.hit bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hw : 2*bits+4≤width) (hb : 3≤bits) (hp : p<2^bits)
    (hroom : Room width records (4*(degree graph p+1))) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := PaperFirstHitSuffixFlags.clearStep graph p state
    ∃ nr nc ngc,
      Growth records nr (4*(degree graph p+1)) ∧ PaperTreeWordState.Closed bits changed.tree changed.marked changed.hit bounds ∧
      (∀ seed,Post bits seed nr nc pc positions graphRecords ngc
        (PaperSuffixMeanProgram.clearStep bits p seed (old seed)).value graph changed.tree changed.marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.clearStep bits p seed (old seed)))≤
        33554432*(degree graph p+1)*PaperAffineHash.samples width := by
  have hm := mark_correct_mean bits true false p graph state.tree state.marked state.hit bounds records c pc positions graphRecords gc old
    hold hc hw hb hp (room_mono records (by omega) hroom)
  obtain ⟨r1,c1,g1,closed1,post1,mean1⟩ := hm
  let a := fun seed => mark bits true false p seed (old seed)
  let old1 := fun seed => (a seed).value
  have hr := read_correct_mean bits p graph rows state.tree (VirtualTree.writeFlag state.marked p false) state.hit bounds
    r1 c1 pc positions graphRecords gc old1 post1 hgraph hclosed hg (by omega) hp groom
  obtain ⟨gc1,read1,values,mean2⟩ := hr
  let b := fun seed => read bits p seed (old1 seed)
  let old2 := fun seed => (b seed).value.2
  have hc2 := PaperFirstHitSuffixFlags.clearFlags_correct_mean bits (neighbors graph p) graph state.tree
    (VirtualTree.writeFlag state.marked p false) state.hit bounds r1 c1 pc positions graphRecords gc1 old2
    (fun seed => (read1 seed).1) closed1 hw hb values
    (room_after records r1 g1 (room_mono records (by dsimp only [degree];omega) hroom))
  obtain ⟨nr,nc,g2,closed2,post2,mean3⟩ := hc2
  have growth := PaperTreeControllerSource.growth_add records r1 nr g1 g2
  have execution : ∀ seed,PaperSuffixMeanProgram.clearStep bits p seed (old seed)=
      ⟨(PaperFirstHitSuffixFlags.clearFlags bits (neighbors graph p) seed (old2 seed)).value,
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
          PaperVerifierMeter.units (PaperFirstHitSuffixFlags.clearFlags bits (neighbors graph p) seed (old2 seed))+128,0⟩ := by
    intro seed;simp only [PaperSuffixMeanProgram.clearStep,a,b,old1,old2,(read1 seed).2]
    rfl
  refine ⟨nr,nc,gc1,⟨by have h:=growth.children;dsimp only [degree];omega,
    by have h:=growth.roots;dsimp only [degree];omega,by have h:=growth.scalar;dsimp only [degree];omega⟩,closed2,?_,?_⟩
  · intro seed;rw [execution seed];exact post2 seed
  · have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.clearStep bits p seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
          PaperVerifierMeter.units (PaperFirstHitSuffixFlags.clearFlags bits (neighbors graph p) seed (old2 seed))+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mean1 mean2) mean3) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixClearStepAllowance (degree graph p))

theorem correct_mean {width : Nat} (bits : Nat) (xs : List Nat) (graph : CircularIndex.State Nat Nat)
    (rows : Nat → List Nat) (state : Logical) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph state.tree state.marked state.hit bounds)
    (hc : PaperTreeWordState.Closed bits state.tree state.marked state.hit bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (hx : ∀ p,p∈xs → p<2^bits) (hroom : Room width records (4*volume graph xs+1))
    (groom : graphRecords.length+2<2^(width-2)) :
    let changed := PaperFirstHitSuffixFlags.clearSource graph xs state
    ∃ nr nc ngc,
      Growth records nr (4*volume graph xs) ∧ PaperTreeWordState.Closed bits changed.tree changed.marked changed.hit bounds ∧
      (∀ seed,Post bits seed nr nc pc positions graphRecords ngc
        (PaperSuffixMeanProgram.clear bits xs seed (old seed)).value graph changed.tree changed.marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.clear bits xs seed (old seed)))≤
        67108864*(volume graph xs+1)*PaperAffineHash.samples width := by
  induction xs generalizing state records c gc old with
  | nil =>
    refine ⟨records,c,gc,⟨by change records.children.length≤records.children.length+0;omega,
      by change records.roots.length≤records.roots.length+0;omega,
      by change records.scalar.length≤records.scalar.length+0;omega⟩,hc,hold,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤67108864*PaperAffineHash.samples width
    rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 64]
    exact Nat.mul_le_mul_right _ (by decide : 64≤67108864)
  | cons p ps ih =>
    have first := step_correct_mean bits p graph rows state bounds records c pc positions graphRecords gc old hold hc hgraph hclosed hg
      hw hb (hx p List.mem_cons_self) (room_mono records (by rw [PaperFirstHitSuffixFlags.volume_cons];omega) hroom) groom
    obtain ⟨r1,c1,gc1,g1,closed1,post1,mean1⟩ := first
    let next := PaperFirstHitSuffixFlags.clearStep graph p state
    let a := fun seed => PaperSuffixMeanProgram.clearStep bits p seed (old seed)
    let old1 := fun seed => (a seed).value
    have room1 : Room width r1 (4*volume graph ps+1) := room_after records r1 g1
      (room_mono records (by rw [PaperFirstHitSuffixFlags.volume_cons];omega) hroom)
    have tail := ih (state:=next) (records:=r1) (c:=c1) (gc:=gc1) (old:=old1) (hold:=post1) (hc:=closed1)
      (hx:=fun q hq => hx q (List.mem_cons_of_mem _ hq)) (hroom:=room1)
    obtain ⟨nr,nc,ngc,gt,closedT,postT,meanT⟩ := tail
    have growth := PaperTreeControllerSource.growth_add records r1 nr g1 gt
    refine ⟨nr,nc,ngc,⟨by have h:=growth.children;rw [PaperFirstHitSuffixFlags.volume_cons];omega,
      by have h:=growth.roots;rw [PaperFirstHitSuffixFlags.volume_cons];omega,
      by have h:=growth.scalar;rw [PaperFirstHitSuffixFlags.volume_cons];omega⟩,closedT,postT,?_⟩
    have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.clear bits (p::ps) seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (PaperSuffixMeanProgram.clear bits ps seed (old1 seed))+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 meanT) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    rw [PaperFirstHitSuffixFlags.volume_cons]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixClearRunAllowance (degree graph p) (volume graph ps))

end DynamicLexBFS.PaperSuffixResetMean
