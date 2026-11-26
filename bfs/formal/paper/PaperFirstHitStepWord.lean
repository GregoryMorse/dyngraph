module
public import PaperFirstHitRowSource
public import PaperFirstHitSettledWord

@[expose] public section

namespace DynamicLexBFS.PaperFirstHitStepWord
open PaperHashBuckets PaperLinearCursor PaperFirstHitWordState PaperTreeCallGrowth

def step {width : Nat} (bits r T p v : Nat) (seed : PaperAffineHash.Seed width) (old : State) :
    PaperVerifierMeter.Result State :=
  let guard := PaperFirstHitFlagsWord.guard bits T v seed old
  if guard.value.1 then ⟨guard.value.2,PaperVerifierMeter.units guard+64,0⟩ else
  let settled := PaperFirstHitSettledWord.settled bits r T v seed guard.value.2
  if settled.value.1 then
    let marked := PaperFirstHitFlagsWord.mark bits false true v seed settled.value.2
    ⟨marked.value,PaperVerifierMeter.units guard+PaperVerifierMeter.units settled+PaperVerifierMeter.units marked+128,0⟩
  else
    let assigned := PaperTreeControllerWord.assign bits r p v seed settled.value.2.tree.tables settled.value.2.tree.side
    let marked := PaperFirstHitFlagsWord.mark bits false true v seed ⟨assigned.value,settled.value.2.position⟩
    ⟨marked.value,PaperVerifierMeter.units guard+PaperVerifierMeter.units settled+
      PaperVerifierMeter.units assigned+PaperVerifierMeter.units marked+128,0⟩

theorem correct_mean {width : Nat} (bits r T p v : Nat) (tree : CircularTree.State Nat)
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
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (hv : v<2^bits) (ht : T<2^width)
    (hnextChild : tree.children.nextId+4<2^bits) (hnextRoot : tree.roots.nextId+2<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records 40)
    (proom : positions.length+1<2^(width-2)) :
    let changed := PaperFirstHitRowSource.source r position T marked hit p v tree
    ∃ nextRecords nc npc,
      Growth records nextRecords 40 ∧ PaperTreeWordState.Closed bits changed.tree marked changed.hit bounds ∧
      PaperFirstHitRowSource.Correct r position T marked hit p v tree reference ∧
      (∀ seed,Post bits seed nextRecords nc npc positions (step bits r T p v seed (old seed)).value
        changed.tree marked changed.hit bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (step bits r T p v seed (old seed)))≤
        536870912*PaperAffineHash.samples width := by
  have semantic := PaperFirstHitRowSource.correct r position T marked hit p v tree reference hr htree hseen hpr hcut hactive
  let g := fun seed => PaperFirstHitFlagsWord.guard bits T v seed (old seed)
  let old1 := fun seed => (g seed).value.2
  obtain ⟨c1,pc1,post1,_,_,mean1⟩ := PaperFirstHitFlagsWord.guard_correct_mean bits T v tree position marked hit bounds
    records c pc positions old hold hm hw hb hv ht (by have h:=hroom.scalar;omega) proom
  by_cases hs : (PaperPrefixView.view position T marked v || hit v)=true
  · have changed : PaperFirstHitRowSource.source r position T marked hit p v tree=⟨tree,hit⟩ := by
      rw [PaperFirstHitRowSource.shape,ite_eq_left hs]
    have execution : ∀ seed,step bits r T p v seed (old seed)=⟨(g seed).value.2,PaperVerifierMeter.units (g seed)+64,0⟩ := by
      intro seed;simp only [step,(post1 seed).2,ite_eq_left hs,g]
    refine ⟨records,c1,pc1,⟨by omega,by omega,by omega⟩,?_,semantic,?_,?_⟩
    · rw [changed];exact hc
    · intro seed;rw [execution seed,changed];exact (post1 seed).1
    · have he : (fun seed => PaperVerifierMeter.units (step bits r T p v seed (old seed)))=
          (fun seed => PaperVerifierMeter.units (g seed)+64) := by
        funext seed;rw [execution seed];exact Nat.add_zero _
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add mean1 (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 64,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide : 8388608+64≤536870912)
  · have hvr : v≠r := by
      intro he;subst v
      exact hs (by simp [PaperFirstHitRowSource.root_seen r position T marked hcut])
    have hpv : p≠v := by intro he;subst p;exact hs (by simp [hseen])
    let s := fun seed => PaperFirstHitSettledWord.settled bits r T v seed (old1 seed)
    let old2 := fun seed => (s seed).value.2
    obtain ⟨c2,pc2,post2,_,_,mean2⟩ := PaperFirstHitSettledWord.settled_correct_mean bits r T v tree position marked hit bounds
      records c1 pc1 positions old1 (fun seed => (post1 seed).1) hm hc hw hb hroot hv ht
      (room_mono records (by decide : 1≤40) hroom) proom
    by_cases hf : CircularFirstHit.settled r position T tree v=true
    · let m := fun seed => PaperFirstHitFlagsWord.mark bits false true v seed (old2 seed)
      obtain ⟨nr,nc,gm,closedM,postM,meanM⟩ := PaperFirstHitFlagsWord.mark_correct_mean bits false true v tree marked hit bounds
        records c2 pc2 positions old2 (fun seed => (post2 seed).1) hc hw hb hv (room_mono records (by decide : 1≤40) hroom)
      have changed : PaperFirstHitRowSource.source r position T marked hit p v tree=⟨tree,IndexedReach.mark hit v⟩ := by
        rw [PaperFirstHitRowSource.shape,ite_eq_right hs,ite_eq_left hf]
      have execution : ∀ seed,step bits r T p v seed (old seed)=
          ⟨(m seed).value,PaperVerifierMeter.units (g seed)+PaperVerifierMeter.units (s seed)+PaperVerifierMeter.units (m seed)+128,0⟩ := by
        intro seed
        simp only [step,(post1 seed).2,ite_eq_right hs,(post2 seed).2,ite_eq_left hf,g,s,old1,old2,m]
      refine ⟨nr,nc,pc2,⟨by have h:=gm.children;omega,by have h:=gm.roots;omega,by have h:=gm.scalar;omega⟩,
        ?_,semantic,?_,?_⟩
      · rw [changed];exact closedM
      · intro seed;rw [execution seed,changed];exact postM seed
      · have he : (fun seed => PaperVerifierMeter.units (step bits r T p v seed (old seed)))=
            (fun seed => PaperVerifierMeter.units (g seed)+PaperVerifierMeter.units (s seed)+PaperVerifierMeter.units (m seed)+128) := by
          funext seed;rw [execution seed];exact Nat.add_zero _
        rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
        refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mean1 mean2) meanM) (Nat.le_refl _)) ?_
        rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by decide : 8388608+16777216+4194304+128≤536870912)
    · let assigned := PaperTreeControllerSource.assign r tree p v
      let a := fun seed => PaperTreeControllerWord.assign bits r p v seed (old2 seed).tree.tables (PaperTreeWordState.native tree)
      have ha := PaperTreeControllerWord.assign_correct_mean (width:=width) bits r p v tree reference marked hit bounds records c2
        (fun seed => (old2 seed).tree.tables) (fun seed => (post2 seed).1.tree.dictionaries)
        (fun seed => (post2 seed).1.tree.control) (post2 (PaperAffineHash.sample width 0 0)).1.tree.represented
        hc hr htree hvr hpr hpv hactive hw hb hroot hp hv hnextChild hnextRoot hlevel
        (room_mono records (by decide : 32≤40) hroom)
      obtain ⟨ra,ca,ga,closedA,_,_,_,postA,meanA⟩ := ha
      let old3 := fun seed => (⟨(a seed).value,(old2 seed).position⟩ : State)
      have post3 : ∀ seed,Post bits seed ra ca pc2 positions (old3 seed) assigned marked hit bounds := by
        intro seed;exact ⟨postA seed,(post2 seed).1.position,(post2 seed).1.position_control⟩
      have roomA : Room width ra 8 := room_after records ra ga hroom
      let m := fun seed => PaperFirstHitFlagsWord.mark bits false true v seed (old3 seed)
      obtain ⟨nr,nc,gm,closedM,postM,meanM⟩ := PaperFirstHitFlagsWord.mark_correct_mean bits false true v assigned marked hit bounds
        ra ca pc2 positions old3 post3 closedA hw hb hv (room_mono ra (by decide : 1≤8) roomA)
      have changed : PaperFirstHitRowSource.source r position T marked hit p v tree=⟨assigned,IndexedReach.mark hit v⟩ := by
        rw [PaperFirstHitRowSource.shape,ite_eq_right hs,ite_eq_right hf]
      have execution : ∀ seed,step bits r T p v seed (old seed)=
          ⟨(m seed).value,PaperVerifierMeter.units (g seed)+PaperVerifierMeter.units (s seed)+
            PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (m seed)+128,0⟩ := by
        intro seed
        have settledReply := (post2 seed).2
        dsimp only [old1,g] at settledReply
        simp only [step,(post1 seed).2,ite_eq_right hs,settledReply,ite_eq_right hf]
        change (let out := PaperTreeControllerWord.assign bits r p v seed (old2 seed).tree.tables (old2 seed).tree.side
          let changed := PaperFirstHitFlagsWord.mark bits false true v seed ⟨out.value,(old2 seed).position⟩
          (⟨changed.value,PaperVerifierMeter.units (g seed)+PaperVerifierMeter.units (s seed)+
            PaperVerifierMeter.units out+PaperVerifierMeter.units changed+128,0⟩ : PaperVerifierMeter.Result State))=_
        rw [(post2 seed).1.tree.native]
      have growth := PaperTreeControllerSource.growth_add records ra nr ga gm
      refine ⟨nr,nc,pc2,⟨by have h:=growth.children;omega,by have h:=growth.roots;omega,by have h:=growth.scalar;omega⟩,
        ?_,semantic,?_,?_⟩
      · rw [changed];exact closedM
      · intro seed;rw [execution seed,changed];exact postM seed
      · have he : (fun seed => PaperVerifierMeter.units (step bits r T p v seed (old seed)))=
            (fun seed => PaperVerifierMeter.units (g seed)+PaperVerifierMeter.units (s seed)+
              PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (m seed)+128) := by
          funext seed;rw [execution seed];exact Nat.add_zero _
        rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,
          PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
        refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mean1 mean2) meanA) meanM)
          (Nat.le_refl _)) ?_
        rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by decide : 8388608+16777216+134217728+4194304+128≤536870912)

end DynamicLexBFS.PaperFirstHitStepWord
