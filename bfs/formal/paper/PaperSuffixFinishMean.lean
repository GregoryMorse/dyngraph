module
public import PaperSuffixResetMean

private theorem suffixFinishAllowance (v : Nat) :
    8589934592*(v+1)+67108864*(v+1)+128≤17179869184*(v+1) := by omega

@[expose] public section

/-! Expected cost of the SAME two-pass suffix used by PaperActiveStored.
Old representation/numeric domains are explicit. Intermediate states, row
replies, rooted/level invariants and request multiplicities are derived.
Global instantiation and the other whole-update clients remain separate. -/
namespace DynamicLexBFS.PaperSuffixFinishMean
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

theorem correct_mean {width : Nat} (bits r T : Nat) (E : Nat → Nat → Bool)
    (V pre xs : List Nat) (d : Nat → Nat) (graph : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (position : PositionStore.Store Nat) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph tree (fun _ => false) (fun _ => false) bounds)
    (hready : Ready E r V pre xs d position T ⟨tree,fun _ => false,fun _ => false⟩ reference)
    (hm : PaperPositionWordModel.Rep bits positions position)
    (hc : PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hedges : PaperGraphIndex.Rows graph E) (hr : r∈V) (hn : V.Nodup)
    (hcut : PrefixVisited.prefixFlag position T r=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (ht : T<2^width)
    (hx : ∀ p,p∈xs → p<2^bits) (hlevels : ∀ p,p∈xs → d p+1<2^bits)
    (hnextChild : tree.children.nextId+4*IndexedCost.mass (degree graph) xs<2^bits)
    (hnextRoot : tree.roots.nextId+2*IndexedCost.mass (degree graph) xs<2^bits)
    (hroom : Room width records (64*volume graph xs+4))
    (proom : positions.length+1<2^(width-2)) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := (PaperFirstHitFinish.run r position T graph xs tree).value
    ∃ nr nc npc ngc,
      Growth records nr (64*volume graph xs) ∧ PaperTreeWordState.Closed bits changed.fields.tree changed.marked changed.fields.hit bounds ∧
      changed.marked=(fun _ => false) ∧ changed.fields.hit=(fun _ => false) ∧
      (∀ seed,Post bits seed nr nc npc positions graphRecords ngc
        (PaperSuffixMeanProgram.finish bits r T xs seed (old seed)).value graph changed.fields.tree changed.marked changed.fields.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.finish bits r T xs seed (old seed)))≤
        17179869184*(volume graph xs+1)*PaperAffineHash.samples width := by
  have first := PaperSuffixRunMean.correct_mean bits r T E V pre xs d graph rows
    ⟨tree,fun _ => false,fun _ => false⟩ reference position bounds records c pc positions graphRecords gc old hold hready hm hc
    hgraph hclosed hg hedges hr hn hcut hw hb hroot ht hx hlevels hnextChild hnextRoot
    (room_mono records (by simp only [budget];omega) hroom) proom groom
  obtain ⟨r1,c1,pc1,gc1,g1,closed1,_,post1,mean1⟩ := first
  let a := fun seed => PaperSuffixMeanProgram.run bits r T xs seed (old seed)
  let old1 := fun seed => (a seed).value
  let afterPass := PaperFirstHitSuffixSource.run r position T graph xs ⟨tree,fun _ => false,fun _ => false⟩
  have room1 : Room width r1 (4*volume graph xs+1) := room_after records r1 g1
    (room_mono records (by simp only [budget];omega) hroom)
  have second := PaperSuffixResetMean.correct_mean bits xs graph rows afterPass bounds r1 c1 pc1 positions graphRecords gc1 old1
    post1 closed1 hgraph hclosed hg hw hb hx room1 groom
  obtain ⟨nr,nc,ngc,g2,closed2,post2,mean2⟩ := second
  have growth := PaperTreeControllerSource.growth_add records r1 nr g1 g2
  have same := PaperSuffixMeanProgram.source_finish r position T graph xs tree
  have ht := congrArg (fun s : PaperFirstHitPass.State Nat => s.fields.tree) same
  have hm := congrArg (fun s : PaperFirstHitPass.State Nat => s.marked) same
  have hh := congrArg (fun s : PaperFirstHitPass.State Nat => s.fields.hit) same
  have fresh := PaperFirstHitFinish.fresh_flags r position T graph xs tree
  refine ⟨nr,nc,pc1,ngc,⟨by have h:=growth.children;simp only [budget] at h;omega,
    by have h:=growth.roots;simp only [budget] at h;omega,
    by have h:=growth.scalar;simp only [budget] at h;omega⟩,?_,fresh.1,fresh.2,?_,?_⟩
  · rw [←ht,←hm,←hh];exact closed2
  · intro seed
    rw [←ht,←hm,←hh]
    exact post2 seed
  · have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.finish bits r T xs seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (PaperSuffixMeanProgram.clear bits xs seed (old1 seed))+128) := by
      funext seed;exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 mean2) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixFinishAllowance (volume graph xs))

end DynamicLexBFS.PaperSuffixFinishMean
