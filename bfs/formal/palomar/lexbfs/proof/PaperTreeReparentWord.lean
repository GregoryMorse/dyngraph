module
public import PaperTreeControllerSource

@[expose] public section

namespace DynamicLexBFS.PaperTreeReparentWord
open PaperTreeWordState PaperTreeCallGrowth

def reparent {width : Nat} (bits r p v : Nat) (seed : PaperAffineHash.Seed width) (old : Tables) (side : Side) :
    PaperVerifierMeter.Result State :=
  let prepared := PaperTreePrepareWord.prepare bits r v seed old side
  let attached := PaperTreeEdgeWord.edge bits true r p v seed prepared.value.tables prepared.value.side
  let leveled := PaperTreeReadWord.level bits p v seed attached.value.tables attached.value.side
  ⟨leveled.value,PaperVerifierMeter.units prepared+PaperVerifierMeter.units attached+PaperVerifierMeter.units leveled+128,0⟩

theorem correct_mean {width : Nat} (bits r p v : Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hvr : v≠r) (hpv : p≠v) (hactive : reference.present p=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hp : p<2^bits) (hv : v<2^bits)
    (hnextChild : tree.children.nextId+4<2^bits) (hnextRoot : tree.roots.nextId+2<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records 32) :
    let changed := PaperTreeControllerSource.reparent r tree p v
    ∃ nextRecords nextCursors,
      Growth records nextRecords 32 ∧ Closed bits changed visited done bounds ∧
      CircularTree.Related r changed (VirtualReparent.reparent r reference p v).1 ∧
      VirtualTree.Model r (VirtualReparent.reparent r reference p v).1 ∧
      VirtualTree.fields r (VirtualReparent.reparent r reference p v).1=
        AuxFields.put (VirtualTree.fields r reference) v (some p) (some ((reference.level p).getD 0+1)) ∧
      (∀ seed,Post bits seed nextRecords nextCursors (reparent bits r p v seed (old seed) (native tree)).value
        changed visited done bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (reparent bits r p v seed (old seed) (native tree)))≤
        67108864*PaperAffineHash.samples width := by
  let a := fun seed => PaperTreePrepareWord.prepare bits r v seed (old seed) (native tree)
  let t1 := PaperTreePrepareSource.prepare r tree v
  let ref1 := PaperTreePrepareSource.prepared r reference v
  have ha := PaperTreePrepareWord.correct_mean (width:=width) bits r v tree reference visited done bounds records c old
    hd hcur hm hc hr htree hvr hw hb hroot hv (by omega) (by omega) (room_mono records (by decide : 12≤32) hroom)
  obtain ⟨rec1,cur1,g1,closed1,rel1,prepared,post1,mean1⟩ := ha
  let tables1 := fun seed => (a seed).value.tables
  have room1 : Room width rec1 20 := room_after records rec1 g1 hroom
  have pre1 : PaperTreeWordSource.EdgePre true r ref1 p v :=
    ⟨prepared.raw,prepared.dummy,prepared.monotone p hactive⟩
  have frontier1 := PaperTreePrepareSource.frontier r tree v
  have hb' := PaperTreeEdgeWord.correct_mean (width:=width) bits true r p v t1 ref1 visited done bounds rec1 cur1 tables1
    (fun seed => (post1 seed).dictionaries) (fun seed => (post1 seed).control)
    (post1 (PaperAffineHash.sample width 0 0)).represented closed1 rel1 prepared.valid pre1 hw hb hroot hp hv
    (by have h:=frontier1.1;dsimp only [t1];omega)
    (by have h:=frontier1.2;dsimp only [t1];omega)
    (by have h:=room1.children;omega) (by have h:=room1.roots;omega) (by have h:=room1.scalar;omega)
  obtain ⟨rec2,cur2,closed2,rel2,valid2,post2,mean2⟩ := hb'
  let t2 := PaperTreeWordSource.edge true r t1 p v
  let ref2 := PaperTreeWordSource.edgeReference true r ref1 p v
  let b := fun seed => PaperTreeEdgeWord.edge bits true r p v seed (tables1 seed) (native t1)
  let tables2 := fun seed => (b seed).value.tables
  obtain ⟨childRows,childModel,_⟩ := rel1.children
  obtain ⟨rootRows,rootModel,_⟩ := rel1.roots
  have g2 := edge_growth bits true r p v t1 childRows rootRows visited done bounds rec1 rec2 cur1
    (PaperAffineHash.sample width 0 0) (tables1 (PaperAffineHash.sample width 0 0))
    (post1 (PaperAffineHash.sample width 0 0)).dictionaries (post1 (PaperAffineHash.sample width 0 0)).control
    (post1 (PaperAffineHash.sample width 0 0)).represented closed1 childModel rootModel
    (post2 (PaperAffineHash.sample width 0 0)).dictionaries
    hw hroot hp hv (by have h:=frontier1.1;dsimp only [t1];omega)
    (by have h:=frontier1.2;dsimp only [t1];omega)
    (room_mono rec1 (by decide : 12≤20) room1)
  have room2 : Room width rec2 8 := room_after rec1 rec2 g2 room1
  have level1 : t1.level p=tree.level p :=
    (congrFun rel1.level p).trans ((prepared.levels p hpv).trans (congrFun hr.level p).symm)
  have level2 : (t2.level p).getD 0+1<2^bits := by
    rw [PaperTreeControllerSource.edge_levels,level1];exact hlevel
  have active2 : ref2.present v=true := by
    have h := VirtualEdges.add_correct_cost r ref1 p v prepared.valid prepared.raw prepared.dummy (prepared.monotone p hactive)
    exact (congrFun h.2.2.2.1 v).trans prepared.present
  have hd' := PaperTreeReadWord.level_correct_mean (width:=width) bits r p v t2 ref2 visited done bounds rec2 cur2 tables2
    (fun seed => (post2 seed).dictionaries) (fun seed => (post2 seed).control)
    (post2 (PaperAffineHash.sample width 0 0)).represented closed2 rel2 valid2 hvr active2 hw hb hp hv level2
    (room_mono rec2 (by decide : 2≤8) room2)
  obtain ⟨rec3,cur3,g3,closed3,_,_,post3,mean3⟩ := hd'
  let d := fun seed => PaperTreeReadWord.level bits p v seed (tables2 seed) (native t2)
  have execution : ∀ seed,reparent bits r p v seed (old seed) (native tree)=
      ⟨(d seed).value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+
        PaperVerifierMeter.units (d seed)+128,0⟩ := by
    intro seed
    unfold reparent
    change (let attached := PaperTreeEdgeWord.edge bits true r p v seed (tables1 seed) (a seed).value.side
      let leveled := PaperTreeReadWord.level bits p v seed attached.value.tables attached.value.side
      (⟨leveled.value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units attached+PaperVerifierMeter.units leveled+128,0⟩ :
        PaperVerifierMeter.Result State))=_
    rw [(post1 seed).native]
    change (let leveled := PaperTreeReadWord.level bits p v seed (tables2 seed) (b seed).value.side
      (⟨leveled.value,PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units leveled+128,0⟩ :
        PaperVerifierMeter.Result State))=_
    rw [(post2 seed).native]
  have semantic := PaperTreeControllerSource.reparent_valid r tree reference p v hr htree hvr hpv hactive
  have g12 := PaperTreeControllerSource.growth_add records rec1 rec2 g1 g2
  have g123 := PaperTreeControllerSource.growth_add records rec2 rec3 g12 g3
  have growth : Growth records rec3 32 := ⟨by have h:=g123.children;omega,
    by have h:=g123.roots;omega,by have h:=g123.scalar;omega⟩
  refine ⟨rec3,cur3,growth,?_,semantic.1,semantic.2.1,semantic.2.2,?_,?_⟩
  · rw [PaperTreeControllerSource.reparent_shape];exact closed3
  · intro seed;rw [execution seed,PaperTreeControllerSource.reparent_shape];exact post3 seed
  · have he : (fun seed => PaperVerifierMeter.units (reparent bits r p v seed (old seed) (native tree)))=
        (fun seed => PaperVerifierMeter.units (a seed)+PaperVerifierMeter.units (b seed)+PaperVerifierMeter.units (d seed)+128) := by
      funext seed;rw [execution seed];exact Nat.add_zero _
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add mean1 mean2) mean3) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width)
      (by decide : 33554432+16777216+4194304+128≤67108864)

end DynamicLexBFS.PaperTreeReparentWord
