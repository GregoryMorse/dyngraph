module
public import PaperFirstHitStepWord

@[expose] public section

namespace DynamicLexBFS.PaperFirstHitRowWord
open PaperHashBuckets PaperLinearCursor PaperFirstHitWordState PaperTreeCallGrowth

def row {width : Nat} (bits r T p : Nat) : List Nat → PaperAffineHash.Seed width → State → PaperVerifierMeter.Result State
  | [],_,old => ⟨old,64,0⟩
  | v::vs,seed,old =>
    let next := PaperFirstHitStepWord.step bits r T p v seed old
    let rest := row bits r T p vs seed next.value
    ⟨rest.value,PaperVerifierMeter.units next+PaperVerifierMeter.units rest+64,0⟩

theorem correct_mean {width : Nat} (bits r T p : Nat) (xs : List Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (position : PositionStore.Store Nat)
    (marked hit : Nat → Bool) (bounds : Nat → Option Nat)
    (records : PaperTreeWordState.Records) (c : PaperTreeWordState.Cursors) (pc : Cursor) (positions : List Entry)
    (old : PaperAffineHash.Seed width → State)
    (hold : ∀ seed,Post bits seed records c pc positions (old seed) tree marked hit bounds)
    (hm : PaperPositionWordModel.Rep bits positions position)
    (hc : PaperTreeWordState.Closed bits tree marked hit bounds)
    (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hseen : PaperPrefixView.view position T marked p=true) (hpr : p≠r)
    (hcut : PrefixVisited.prefixFlag position T r=true) (hactive : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (ht : T<2^width)
    (hx : ∀ v,v∈xs → v<2^bits)
    (hnextChild : tree.children.nextId+4*xs.length<2^bits) (hnextRoot : tree.roots.nextId+2*xs.length<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records (40*xs.length+1))
    (proom : positions.length+1<2^(width-2)) :
    let changed := PaperFirstHitRowSource.row r position T marked hit p xs tree
    ∃ nextRecords nc npc,
      Growth records nextRecords (40*xs.length) ∧ PaperTreeWordState.Closed bits changed.tree marked changed.hit bounds ∧
      PaperFirstHitRowSource.RowCorrect r position T marked hit p xs tree reference ∧
      changed.tree.level p=tree.level p ∧
      (∀ seed,Post bits seed nextRecords nc npc positions (row bits r T p xs seed (old seed)).value
        changed.tree marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (row bits r T p xs seed (old seed)))≤
        1073741824*(xs.length+1)*PaperAffineHash.samples width := by
  induction xs generalizing tree reference hit records c pc old with
  | nil =>
    have semantic := PaperFirstHitRowSource.row_correct r position T marked hit p [] tree reference hr htree hseen hpr hcut hactive
    refine ⟨records,c,pc,⟨by change records.children.length≤records.children.length+0;omega,
      by change records.roots.length≤records.roots.length+0;omega,
      by change records.scalar.length≤records.scalar.length+0;omega⟩,hc,semantic,rfl,hold,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤1073741824*PaperAffineHash.samples width
    rw [PaperAffineHash.mean_constant,Nat.mul_comm (PaperAffineHash.samples width) 64]
    exact Nat.mul_le_mul_right _ (by decide : 64≤1073741824)
  | cons v vs ih =>
    have semantic := PaperFirstHitRowSource.row_correct r position T marked hit p (v::vs) tree reference hr htree hseen hpr hcut hactive
    have hs := PaperFirstHitStepWord.correct_mean bits r T p v tree reference position marked hit bounds records c pc positions old
      hold hm hc hr htree hseen hpr hcut hactive hw hb hroot hp (hx v List.mem_cons_self) ht
      (by have h:=hnextChild;simp only [List.length_cons] at h;omega)
      (by have h:=hnextRoot;simp only [List.length_cons] at h;omega) hlevel
      (room_mono records (by simp only [List.length_cons];omega) hroom) proom
    obtain ⟨r1,c1,pc1,g1,closed1,correct1,post1,mean1⟩ := hs
    let next := PaperFirstHitRowSource.source r position T marked hit p v tree
    let ref1 := (PaperFirstHitRowSource.reference r position T marked hit p v reference).tree
    let a := fun seed => PaperFirstHitStepWord.step bits r T p v seed (old seed)
    let old1 := fun seed => (a seed).value
    have room1 : Room width r1 (40*vs.length+1) := room_after records r1 g1
      ⟨by have h:=hroom.children;simp only [List.length_cons] at h;omega,
       by have h:=hroom.roots;simp only [List.length_cons] at h;omega,
       by have h:=hroom.scalar;simp only [List.length_cons] at h;omega⟩
    have frontier := PaperFirstHitRowSource.frontier r position T marked hit p v tree
    have childGrowth : next.tree.children.nextId≤tree.children.nextId+4 := frontier.1
    have rootGrowth : next.tree.roots.nextId≤tree.roots.nextId+2 := frontier.2
    have childRoom : next.tree.children.nextId+4*vs.length<2^bits := by
      have h:=hnextChild;simp only [List.length_cons] at h;omega
    have rootRoom : next.tree.roots.nextId+2*vs.length<2^bits := by
      have h:=hnextRoot;simp only [List.length_cons] at h;omega
    have levelRoom : (next.tree.level p).getD 0+1<2^bits := by rw [correct1.level];exact hlevel
    have tail := ih (tree:=next.tree) (reference:=ref1) (hit:=next.hit) (records:=r1) (c:=c1) (pc:=pc1) (old:=old1)
      (hold:=post1) (hc:=closed1) (hr:=correct1.related.tree) (htree:=correct1.valid) (hactive:=correct1.pivot)
      (hx:=fun q hq => hx q (List.mem_cons_of_mem _ hq)) (hnextChild:=childRoom) (hnextRoot:=rootRoom)
      (hlevel:=levelRoom) (hroom:=room1)
    obtain ⟨nr,nc,npc,gt,closedT,_,levelT,postT,meanT⟩ := tail
    have growth := PaperTreeControllerSource.growth_add records r1 nr g1 gt
    refine ⟨nr,nc,npc,⟨?_,?_,?_⟩,?_,semantic,?_,?_,?_⟩
    · have h:=growth.children;simp only [List.length_cons];omega
    · have h:=growth.roots;simp only [List.length_cons];omega
    · have h:=growth.scalar;simp only [List.length_cons];omega
    · rw [PaperFirstHitRowSource.row_cons];exact closedT
    · rw [PaperFirstHitRowSource.row_cons];exact levelT.trans correct1.level
    · intro seed
      change Post bits seed nr nc npc positions (row bits r T p vs seed (old1 seed)).value
        (PaperFirstHitRowSource.row r position T marked hit p (v::vs) tree).tree marked
        (PaperFirstHitRowSource.row r position T marked hit p (v::vs) tree).hit bounds
      rw [PaperFirstHitRowSource.row_cons];exact postT seed
    · have he : (fun seed => PaperVerifierMeter.units (row bits r T p (v::vs) seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (row bits r T p vs seed (old1 seed))+64) := by
        funext seed;exact Nat.add_zero _
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 meanT) (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 64,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by simp only [List.length_cons];omega)

end DynamicLexBFS.PaperFirstHitRowWord
