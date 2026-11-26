module
public import PaperSuffixStepMean

private theorem suffixRunAllowance (d v : Nat) :
    4294967296*(d+1)+8589934592*(v+1)+128≤8589934592*(d+1+v+1) := by omega

@[expose] public section

namespace DynamicLexBFS.PaperSuffixRunMean
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperHashBuckets PaperLinearCursor PaperTreeCallGrowth

theorem correct_mean {width : Nat} (bits r T : Nat) (E : Nat → Nat → Bool)
    (V pre xs : List Nat) (d : Nat → Nat) (graph : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (state : Logical) (reference : VirtualTree.State Nat) (position : PositionStore.Store Nat) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor)
    (positions graphRecords : List Entry) (gc : Cursor) (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions graphRecords gc (old seed) graph state.tree state.marked state.hit bounds)
    (hready : Ready E r V pre xs d position T state reference)
    (hm : PaperPositionWordModel.Rep bits positions position) (hc : PaperTreeWordState.Closed bits state.tree state.marked state.hit bounds)
    (hgraph : PaperRowWordModel.Rep bits graphRecords graph) (hclosed : PaperRowWordModel.Closed bits graph)
    (hg : CircularIndex.Model graph rows) (hedges : PaperGraphIndex.Rows graph E) (hr : r∈V) (hn : V.Nodup)
    (hcut : PrefixVisited.prefixFlag position T r=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (ht : T<2^width)
    (hx : ∀ p,p∈xs → p<2^bits) (hlevels : ∀ p,p∈xs → d p+1<2^bits)
    (hnextChild : state.tree.children.nextId+4*IndexedCost.mass (degree graph) xs<2^bits)
    (hnextRoot : state.tree.roots.nextId+2*IndexedCost.mass (degree graph) xs<2^bits)
    (hroom : Room width records (budget graph xs+1))
    (proom : positions.length+1<2^(width-2)) (groom : graphRecords.length+2<2^(width-2)) :
    let changed := PaperFirstHitSuffixSource.run r position T graph xs state
    ∃ nr nc npc ngc,
      Growth records nr (budget graph xs) ∧ PaperTreeWordState.Closed bits changed.tree changed.marked changed.hit bounds ∧
      (∃ ref,Ready E r V (pre++xs) [] d position T changed ref) ∧
      (∀ seed,Post bits seed nr nc npc positions graphRecords ngc
        (PaperSuffixMeanProgram.run bits r T xs seed (old seed)).value graph changed.tree changed.marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.run bits r T xs seed (old seed)))≤
        8589934592*(volume graph xs+1)*PaperAffineHash.samples width := by
  induction xs generalizing pre state reference records c pc gc old with
  | nil =>
    refine ⟨records,c,pc,gc,⟨by change records.children.length≤records.children.length+0;omega,
      by change records.roots.length≤records.roots.length+0;omega,
      by change records.scalar.length≤records.scalar.length+0;omega⟩,hc,?_,hold,?_⟩
    · exact ⟨reference,by simpa only [List.append_nil,PaperFirstHitSuffixSource.run] using hready⟩
    · change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤8589934592*PaperAffineHash.samples width
      rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 64]
      exact Nat.mul_le_mul_right _ (by decide : 64≤8589934592)
  | cons p ps ih =>
    have popped := PaperFirstHitSuffixSource.popped E r p V pre ps d position T state reference hready
    have hlevel : (state.tree.level p).getD 0+1<2^bits := by rw [popped.2.1];exact hlevels p List.mem_cons_self
    have first := PaperSuffixStepMean.correct_mean bits r T p graph rows state.tree reference position state.marked state.hit bounds
      records c pc positions graphRecords gc old hold hm hc hgraph hclosed hg hready.related hready.valid
      popped.1 hcut popped.2.2.1 hw hb hroot (hx p List.mem_cons_self) ht
      (by have h:=hnextChild;simp only [IndexedCost.mass] at h;omega)
      (by have h:=hnextRoot;simp only [IndexedCost.mass] at h;omega) hlevel
      (room_mono records (by rw [PaperFirstHitSuffixFlags.budget_cons];omega) hroom) proom groom
    obtain ⟨r1,c1,pc1,gc1,g1,closed1,post1,mean1⟩ := first
    let next := PaperFirstHitSuffixSource.step r position T graph p state
    let ref1 := nextReference r position T graph p state reference
    let a := fun seed => PaperSuffixMeanProgram.step bits r T p seed (old seed)
    let old1 := fun seed => (a seed).value
    have ready1 := advance E r p V pre ps d position T graph state reference hr hn hedges hcut hready
    have room1 : Room width r1 (budget graph ps+1) := room_after records r1 g1
      (by simpa only [PaperFirstHitSuffixFlags.budget_cons,Nat.add_assoc] using hroom)
    have frontier := row_frontier r position T (IndexedReach.mark state.marked p) state.hit p (neighbors graph p) state.tree
    have child1 : next.tree.children.nextId+4*IndexedCost.mass (degree graph) ps<2^bits := by
      have h:=frontier.1;have k:=hnextChild;simp only [IndexedCost.mass] at k
      change (PaperFirstHitRowSource.row r position T (IndexedReach.mark state.marked p) state.hit p (neighbors graph p) state.tree).tree.children.nextId+_<2^bits
      dsimp only [degree] at k;omega
    have root1 : next.tree.roots.nextId+2*IndexedCost.mass (degree graph) ps<2^bits := by
      have h:=frontier.2;have k:=hnextRoot;simp only [IndexedCost.mass] at k
      change (PaperFirstHitRowSource.row r position T (IndexedReach.mark state.marked p) state.hit p (neighbors graph p) state.tree).tree.roots.nextId+_<2^bits
      dsimp only [degree] at k;omega
    have tail := ih (pre:=pre++[p]) (state:=next) (reference:=ref1) (records:=r1) (c:=c1) (pc:=pc1) (gc:=gc1) (old:=old1)
      (hold:=post1) (hready:=ready1) (hc:=closed1)
      (hx:=fun q hq => hx q (List.mem_cons_of_mem _ hq))
      (hlevels:=fun q hq => hlevels q (List.mem_cons_of_mem _ hq))
      (hnextChild:=child1) (hnextRoot:=root1) (hroom:=room1)
    obtain ⟨nr,nc,npc,ngc,gt,closedT,readyT,postT,meanT⟩ := tail
    have growth := PaperTreeControllerSource.growth_add records r1 nr g1 gt
    refine ⟨nr,nc,npc,ngc,⟨by have h:=growth.children;rw [PaperFirstHitSuffixFlags.budget_cons];omega,
      by have h:=growth.roots;rw [PaperFirstHitSuffixFlags.budget_cons];omega,
      by have h:=growth.scalar;rw [PaperFirstHitSuffixFlags.budget_cons];omega⟩,closedT,?_,postT,?_⟩
    · simpa only [PaperFirstHitSuffixSource.run,next,List.append_assoc,List.singleton_append] using readyT
    · have he : (fun seed => PaperVerifierMeter.units (PaperSuffixMeanProgram.run bits r T (p::ps) seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (PaperSuffixMeanProgram.run bits r T ps seed (old1 seed))+128) := by
        funext seed;exact Nat.add_zero _
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 meanT) (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
      rw [PaperFirstHitSuffixFlags.volume_cons]
      exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (suffixRunAllowance (degree graph p) (volume graph ps))

end DynamicLexBFS.PaperSuffixRunMean
