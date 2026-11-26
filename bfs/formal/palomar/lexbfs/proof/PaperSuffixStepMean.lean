module
public import PaperSuffixMeanProgram

private theorem suffixStepAllowance (n : Nat) :
    8388608+4194304*(n+1)+2147483648*(n+1)+128≤4294967296*(n+1) := by omega

@[expose] public section

namespace DynamicLexBFS.PaperSuffixStepMean
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

theorem correct_mean {width : Nat} (bits r T p : Nat) (graph : CircularIndex.State Nat Nat)
    (rows : Nat → List Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (position : PositionStore.Store Nat) (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree marked hit bounds)
    (hm : PaperPositionWordModel.Rep bits positions position) (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hpr : p≠r) (hcut : PrefixVisited.prefixFlag position T r=true) (hactive : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (ht : T<2^width)
    (hnextChild : tree.children.nextId+4*degree graph p<2^bits)
    (hnextRoot : tree.roots.nextId+2*degree graph p<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits)
    (hroom : Room width records (48*(degree graph p+1)))
    (proom : positions.length+1<2^(width-2)) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := PaperFirstHitSuffixSource.step r position T graph p ⟨tree,marked,hit⟩
    ∃ nr nc npc ngc,
      Growth records nr (48*(degree graph p+1)) ∧ PaperTreeWordState.Closed bits changed.tree changed.marked changed.hit bounds ∧
      (∀ seed,Post bits seed nr nc npc positions graphRecords ngc
        (PaperSuffixMeanProgram.step bits r T p seed (old seed)).value graph changed.tree changed.marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.step bits r T p seed (old seed)))≤
        4294967296*(degree graph p+1)*PaperAffineHash.samples width := by
  have hm1 := mark_correct_mean bits true true p graph tree marked hit bounds records c pc positions graphRecords gc old
    hold hc hw hb hp (room_mono records (by omega) hroom)
  obtain ⟨r1,c1,g1,closed1,post1,mean1⟩ := hm1
  let a := fun seed => mark bits true true p seed (old seed)
  let old1 := fun seed => (a seed).value
  have hr1 := read_correct_mean bits p graph rows tree (IndexedReach.mark marked p) hit bounds
    r1 c1 pc positions graphRecords gc old1 post1 hgraph hclosed hg (by omega) hp groom
  obtain ⟨gc1,read1,values,mean2⟩ := hr1
  let b := fun seed => read bits p seed (old1 seed)
  let old2 := fun seed => (b seed).value.2
  have post2 := fun seed => (read1 seed).1
  have room2 : Room width r1 (40*degree graph p+1) := room_after records r1 g1
    (room_mono records (by omega) hroom)
  have hseen : PaperPrefixView.view position T (IndexedReach.mark marked p) p=true := by
    simp [PaperPrefixView.view,IndexedReach.mark]
  have hr2 := row_correct_mean bits r T p (neighbors graph p) graph tree reference position
    (IndexedReach.mark marked p) hit bounds r1 c1 pc positions graphRecords gc1 old2 post2 hm closed1 hr htree
    hseen hpr hcut hactive hw hb hroot hp ht values hnextChild hnextRoot hlevel room2 proom
  obtain ⟨nr,nc,npc,g2,closed2,_,_,post3,mean3⟩ := hr2
  have growth := PaperTreeControllerSource.growth_add records r1 nr g1 g2
  have execution : ∀ seed,PaperSuffixMeanProgram.step bits r T p seed (old seed)=
      ⟨(row bits r T p (neighbors graph p) seed (old2 seed)).value,
        PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
          PaperVerifierMeter.units (row bits r T p (neighbors graph p) seed (old2 seed))+128,0⟩ := by
    intro seed
    simp only [PaperSuffixMeanProgram.step,a,b,old1,old2,(read1 seed).2]
    rfl
  refine ⟨nr,nc,npc,gc1,⟨by have h:=growth.children;dsimp only [degree];omega,
    by have h:=growth.roots;dsimp only [degree];omega,
    by have h:=growth.scalar;dsimp only [degree];omega⟩,closed2,?_,?_⟩
  · intro seed;rw [execution seed];exact post3 seed
  · have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.step bits r T p seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
          PaperVerifierMeter.units (row bits r T p (neighbors graph p) seed (old2 seed))+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mean1 mean2) mean3) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixStepAllowance (degree graph p))

end DynamicLexBFS.PaperSuffixStepMean
