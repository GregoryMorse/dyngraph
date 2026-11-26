module
public import PaperTreeReparentWord

@[expose] public section

namespace DynamicLexBFS.PaperTreeControllerWord
open PaperTreeWordState PaperTreeCallGrowth

def assign {width : Nat} (bits r p v : Nat) (seed : PaperAffineHash.Seed width) (old : Tables) (side : Side) :
    PaperVerifierMeter.Result State :=
  let seen := PaperTreeReadWord.inspect bits r v seed old
  let rest := if seen.value.1.1=some p then PaperTreeReadWord.level bits p v seed seen.value.2 side
    else PaperTreeReparentWord.reparent bits r p v seed seen.value.2 side
  ⟨rest.value,PaperVerifierMeter.units seen+PaperVerifierMeter.units rest+128,0⟩

theorem assign_correct_mean {width : Nat} (bits r p v : Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hvr : v≠r) (hpr : p≠r) (hpv : p≠v) (hactive : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (hv : v<2^bits)
    (hnextChild : tree.children.nextId+4<2^bits) (hnextRoot : tree.roots.nextId+2<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records 32) :
    let changed := PaperTreeControllerSource.assign r tree p v
    ∃ nextRecords nextCursors,
      Growth records nextRecords 32 ∧ Closed bits changed visited done bounds ∧
      CircularTree.Related r changed (VirtualReparent.assign r reference p v).1 ∧
      VirtualTree.Model r (VirtualReparent.assign r reference p v).1 ∧
      VirtualTree.fields r (VirtualReparent.assign r reference p v).1=
        FirstHitStore.assign (VirtualTree.fields r reference) p v ∧
      (∀ seed,Post bits seed nextRecords nextCursors (assign bits r p v seed (old seed) (native tree)).value
        changed visited done bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (assign bits r p v seed (old seed) (native tree)))≤
        134217728*PaperAffineHash.samples width := by
  let seen := fun seed => PaperTreeReadWord.inspect bits r v seed (old seed)
  let old' := fun seed => (seen seed).value.2
  let c' := PaperTreeReadWord.inspected c records
  have hi := PaperTreeReadWord.inspect_correct_mean bits r v tree visited done bounds records c old hd hcur hm
    hw hb hroot hv (room_mono records (by decide : 1≤32) hroom)
  have hd' : ∀ seed,Model seed (old' seed) records := fun seed => (hi.1 seed).1
  have hcur' : ∀ seed,Control (old' seed) c' := fun seed => (hi.1 seed).2.1
  have semantic := PaperTreeControllerSource.assign_valid r tree reference p v hr htree hvr hpr hpv hactive
  by_cases hsame : tree.parent v=some p
  · have active : reference.present v=true := by
      have hraw : reference.parent v=some p := by rw [←hr.parent];exact hsame
      exact (htree.parent_present v p hraw).1
    have hl := PaperTreeReadWord.level_correct_mean (width:=width) bits r p v tree reference visited done bounds records c'
      old' hd' hcur' hm hc hr htree hvr active hw hb hp hv hlevel (room_mono records (by decide : 2≤32) hroom)
    obtain ⟨rec1,cur1,g1,closed1,_,_,post1,mean1⟩ := hl
    have changed : PaperTreeControllerSource.assign r tree p v=PaperTreeReadWord.leveled tree p v := by
      rw [PaperTreeControllerSource.assign_shape,ite_eq_left hsame]
    have execution : ∀ seed,assign bits r p v seed (old seed) (native tree)=
        ⟨(PaperTreeReadWord.level bits p v seed (old' seed) (native tree)).value,
          PaperVerifierMeter.units (seen seed)+
          PaperVerifierMeter.units (PaperTreeReadWord.level bits p v seed (old' seed) (native tree))+128,0⟩ := by
      intro seed
      simp only [assign,(hi.1 seed).2.2,ite_eq_left hsame,seen,old']
    refine ⟨rec1,cur1,⟨by have h:=g1.children;omega,by have h:=g1.roots;omega,by have h:=g1.scalar;omega⟩,
      ?_,semantic.1,semantic.2.1,semantic.2.2,?_,?_⟩
    · rw [changed];exact closed1
    · intro seed;rw [execution seed,changed];exact post1 seed
    · have he : (fun seed => PaperVerifierMeter.units (assign bits r p v seed (old seed) (native tree)))=
          (fun seed => PaperVerifierMeter.units (seen seed)+
            PaperVerifierMeter.units (PaperTreeReadWord.level bits p v seed (old' seed) (native tree))+128) := by
        funext seed;rw [execution seed];exact Nat.add_zero _
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hi.2 mean1) (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 4194304+4194304+128≤134217728)
  · have hrp := PaperTreeReparentWord.correct_mean (width:=width) bits r p v tree reference visited done bounds records c'
      old' hd' hcur' hm hc hr htree hvr hpv hactive hw hb hroot hp hv hnextChild hnextRoot hlevel hroom
    obtain ⟨rec1,cur1,g1,closed1,_,_,_,post1,mean1⟩ := hrp
    have changed : PaperTreeControllerSource.assign r tree p v=PaperTreeControllerSource.reparent r tree p v := by
      rw [PaperTreeControllerSource.assign_shape,ite_eq_right hsame]
    have execution : ∀ seed,assign bits r p v seed (old seed) (native tree)=
        ⟨(PaperTreeReparentWord.reparent bits r p v seed (old' seed) (native tree)).value,
          PaperVerifierMeter.units (seen seed)+
          PaperVerifierMeter.units (PaperTreeReparentWord.reparent bits r p v seed (old' seed) (native tree))+128,0⟩ := by
      intro seed
      simp only [assign,(hi.1 seed).2.2,ite_eq_right hsame,seen,old']
    refine ⟨rec1,cur1,g1,?_,semantic.1,semantic.2.1,semantic.2.2,?_,?_⟩
    · rw [changed];exact closed1
    · intro seed;rw [execution seed,changed];exact post1 seed
    · have he : (fun seed => PaperVerifierMeter.units (assign bits r p v seed (old seed) (native tree)))=
          (fun seed => PaperVerifierMeter.units (seen seed)+
            PaperVerifierMeter.units (PaperTreeReparentWord.reparent bits r p v seed (old' seed) (native tree))+128) := by
        funext seed;rw [execution seed];exact Nat.add_zero _
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hi.2 mean1) (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 4194304+67108864+128≤134217728)

def cleanup {width : Nat} (bits r v : Nat) (seed : PaperAffineHash.Seed width) (old : Tables) (side : Side) :
    PaperVerifierMeter.Result State :=
  let prepared := PaperTreePrepareWord.prepare bits r v seed old side
  let removed := PaperTreeNodeWord.node bits false r v seed prepared.value.tables prepared.value.side
  ⟨removed.value,PaperVerifierMeter.units prepared+PaperVerifierMeter.units removed+128,0⟩

theorem cleanup_correct_mean {width : Nat} (bits r v : Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hvr : v≠r) (hleaf : ∀ w,reference.parent w≠some v)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hv : v<2^bits)
    (hnextChild : tree.children.nextId+3<2^bits) (hnextRoot : tree.roots.nextId+1<2^bits)
    (hroom : Room width records 24) :
    let changed := PaperTreeControllerSource.cleanup r tree v
    ∃ nextRecords nextCursors,
      Growth records nextRecords 24 ∧ Closed bits changed visited done bounds ∧
      CircularTree.Related r changed (VirtualCleanupStep.erase r reference v).1 ∧
      VirtualCleanupStep.Correct r reference v (VirtualCleanupStep.erase r reference v).1 ∧
      (∀ seed,Post bits seed nextRecords nextCursors (cleanup bits r v seed (old seed) (native tree)).value
        changed visited done bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (cleanup bits r v seed (old seed) (native tree)))≤
        67108864*PaperAffineHash.samples width := by
  let a := fun seed => PaperTreePrepareWord.prepare bits r v seed (old seed) (native tree)
  let t1 := PaperTreePrepareSource.prepare r tree v
  let ref1 := PaperTreePrepareSource.prepared r reference v
  have ha := PaperTreePrepareWord.correct_mean (width:=width) bits r v tree reference visited done bounds records c old
    hd hcur hm hc hr htree hvr hw hb hroot hv (by omega) hnextRoot (room_mono records (by decide : 12≤24) hroom)
  obtain ⟨rec1,cur1,g1,closed1,rel1,prepared,post1,mean1⟩ := ha
  let tables1 := fun seed => (a seed).value.tables
  have room1 : Room width rec1 12 := room_after records rec1 g1 hroom
  have pre1 : PaperTreeWordSource.NodePre false r ref1 v :=
    ⟨prepared.raw,prepared.dummy,PaperTreeControllerSource.prepared_leaf r reference v hvr hleaf ref1 prepared⟩
  have frontier1 := PaperTreePrepareSource.frontier r tree v
  have level1 := PaperTreePrepareSource.root_level_room bits r t1 ref1 rel1 prepared.valid hb
  have hb' := PaperTreeNodeWord.correct_mean (width:=width) bits false r v t1 ref1 visited done bounds rec1 cur1 tables1
    (fun seed => (post1 seed).dictionaries) (fun seed => (post1 seed).control)
    (post1 (PaperAffineHash.sample width 0 0)).represented closed1 rel1 prepared.valid pre1 hw hb hroot hv
    (by have h:=frontier1.1;dsimp only [t1];omega) level1
    (by have h:=room1.children;omega) (by have h:=room1.scalar;omega)
  obtain ⟨rec2,cur2,closed2,_,_,post2,mean2⟩ := hb'
  let b := fun seed => PaperTreeNodeWord.node bits false r v seed (tables1 seed) (native t1)
  obtain ⟨childRows,childModel,_⟩ := rel1.children
  have g2 := node_growth bits false r v t1 childRows visited done bounds rec1 rec2 cur1
    (PaperAffineHash.sample width 0 0) (tables1 (PaperAffineHash.sample width 0 0))
    (post1 (PaperAffineHash.sample width 0 0)).dictionaries (post1 (PaperAffineHash.sample width 0 0)).control
    (post1 (PaperAffineHash.sample width 0 0)).represented closed1 childModel
    (post2 (PaperAffineHash.sample width 0 0)).dictionaries
    hw hb hroot hv (by have h:=frontier1.1;dsimp only [t1];omega) level1 room1
  have execution : ∀ seed,cleanup bits r v seed (old seed) (native tree)=
      ⟨(b seed).value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128,0⟩ := by
    intro seed
    unfold cleanup
    change (let removed := PaperTreeNodeWord.node bits false r v seed (tables1 seed) (a seed).value.side
      (⟨removed.value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units removed+128,0⟩ :
        PaperVerifierMeter.Result State))=_
    rw [(post1 seed).native]
  have semantic := PaperTreeControllerSource.cleanup_valid r tree reference v hr htree hvr hleaf
  refine ⟨rec2,cur2,PaperTreeControllerSource.growth_add records rec1 rec2 g1 g2,?_,semantic.1,semantic.2,?_,?_⟩
  · rw [PaperTreeControllerSource.cleanup_shape];exact closed2
  · intro seed;rw [execution seed,PaperTreeControllerSource.cleanup_shape];exact post2 seed
  · have he : (fun seed => PaperVerifierMeter.units (cleanup bits r v seed (old seed) (native tree)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add mean1 mean2) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 33554432+16777216+128≤67108864)

end DynamicLexBFS.PaperTreeControllerWord
