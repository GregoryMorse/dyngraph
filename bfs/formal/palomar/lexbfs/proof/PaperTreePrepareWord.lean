module
public import PaperTreePrepareSource

@[expose] public section

namespace DynamicLexBFS.PaperTreePrepareWord
open PaperHashBuckets PaperLinearCursor PaperTreeWordState PaperTreeCallGrowth

def prepare {width : Nat} (bits r v : Nat) (seed : PaperAffineHash.Seed width) (old : Tables) (side : Side) :
    PaperVerifierMeter.Result State :=
  let seen := PaperTreeReadWord.inspect bits r v seed old
  let rest := match seen.value.1 with
    | (none,_) => PaperTreeNodeWord.node bits true r v seed seen.value.2 side
    | (some p,real) => if p≠r ∨ real=true then PaperTreeEdgeWord.edge bits false r p v seed seen.value.2 side
      else ⟨⟨seen.value.2,side⟩,64,0⟩
  ⟨rest.value,PaperVerifierMeter.units seen+PaperVerifierMeter.units rest+128,0⟩

theorem correct_mean {width : Nat} (bits r v : Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference) (hvr : v≠r)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hv : v<2^bits)
    (hnextChild : tree.children.nextId+2<2^bits) (hnextRoot : tree.roots.nextId+1<2^bits)
    (hroom : Room width records 12) :
    let changed := PaperTreePrepareSource.prepare r tree v
    ∃ nextRecords nextCursors,
      Growth records nextRecords 12 ∧ Closed bits changed visited done bounds ∧
      CircularTree.Related r changed (PaperTreePrepareSource.prepared r reference v) ∧
      VirtualPrepare.Prepared r reference v (PaperTreePrepareSource.prepared r reference v) ∧
      (∀ seed,Post bits seed nextRecords nextCursors (prepare bits r v seed (old seed) (native tree)).value
        changed visited done bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (prepare bits r v seed (old seed) (native tree)))≤
        33554432*PaperAffineHash.samples width := by
  let seen := fun seed => PaperTreeReadWord.inspect bits r v seed (old seed)
  let old' := fun seed => (seen seed).value.2
  let c' := PaperTreeReadWord.inspected c records
  have hi := PaperTreeReadWord.inspect_correct_mean bits r v tree visited done bounds records c old hd hcur hm hw hb
    hroot hv (room_mono records (by decide : 1≤12) hroom)
  have hd' : ∀ seed,Model seed (old' seed) records := fun seed => (hi.1 seed).1
  have hcur' : ∀ seed,Control (old' seed) c' := fun seed => (hi.1 seed).2.1
  have semantic := PaperTreePrepareSource.valid r tree reference v hr htree hvr
  have hlevel := PaperTreePrepareSource.root_level_room bits r tree reference hr htree hb
  obtain ⟨childRows,hchildRows,_⟩ := hr.children
  obtain ⟨rootRows,hrootRows,_⟩ := hr.roots
  cases hp : tree.parent v with
  | none =>
    have hmissing : reference.present v=false := by
      have hraw : reference.parent v=none := by rw [←hr.parent];exact hp
      cases he : reference.present v with
      | false => rfl
      | true => obtain ⟨p,hp'⟩ := htree.present_parent v hvr he;rw [hraw] at hp';cases hp'
    have hn := PaperTreeNodeWord.correct_mean (width:=width) bits true r v tree reference visited done bounds records c'
      old' hd' hcur' hm hc hr htree hmissing hw hb hroot hv (by omega) hlevel
      (by have h:=hroom.children;omega) (by have h:=hroom.scalar;omega)
    obtain ⟨nextRecords,nextCursors,hclosed,_,_,hpost,hmean⟩ := hn
    have hchanged : PaperTreePrepareSource.prepare r tree v=PaperTreeWordSource.node true r tree v := by
      simp only [PaperTreePrepareSource.shape,hp]
    have hvalue : ∀ seed,(prepare bits r v seed (old seed) (native tree)).value=
        (PaperTreeNodeWord.node bits true r v seed (old' seed) (native tree)).value := by
      intro seed
      simp only [prepare,seen,old',(hi.1 seed).2.2,hp]
    have hg := node_growth bits true r v tree childRows visited done bounds records nextRecords c'
      (PaperAffineHash.sample width 0 0) (old' (PaperAffineHash.sample width 0 0))
      (hd' _) (hcur' _) hm hc hchildRows (hpost _).dictionaries hw hb hroot hv (by omega) hlevel hroom
    refine ⟨nextRecords,nextCursors,hg,?_,semantic.1,semantic.2,?_,?_⟩
    · rw [hchanged];exact hclosed
    · intro seed;rw [hvalue seed,hchanged];exact hpost seed
    · have he : (fun seed => PaperVerifierMeter.units (prepare bits r v seed (old seed) (native tree)))=
          (fun seed => PaperVerifierMeter.units (seen seed)+
            PaperVerifierMeter.units (PaperTreeNodeWord.node bits true r v seed (old' seed) (native tree))+128) := by
        funext seed;simp only [prepare,seen,old',(hi.1 seed).2.2,hp,PaperVerifierMeter.units,Nat.add_zero]
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hi.2 hmean) (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 4194304+16777216+128≤33554432)
  | some p =>
    have hparent : p<2^bits := hc.scalar .parent v p hv hp
    by_cases he : p≠r ∨ CircularTree.rootEdge r tree v=true
    · have hraw : reference.parent v=some p := by rw [←hr.parent];exact hp
      have hreal : VirtualTree.parent r reference v=some p := by
        by_cases hpr : p=r
        · subst p
          have hf : CircularTree.rootEdge r tree v=true := he.resolve_left (by simp)
          have hf' : reference.rootEdge v=true := by rw [←CircularTree.root_edge_eq r tree reference hr];exact hf
          exact (VirtualTree.raw_root r reference htree v).mpr hf'
        · exact (VirtualTree.raw_nonroot r reference v p hpr).mpr hraw
      have hn := PaperTreeEdgeWord.correct_mean (width:=width) bits false r p v tree reference visited done bounds records c'
        old' hd' hcur' hm hc hr htree hreal hw hb hroot hparent hv hnextChild hnextRoot hroom.children
        (by have h:=hroom.roots;omega) (by have h:=hroom.scalar;omega)
      obtain ⟨nextRecords,nextCursors,hclosed,_,_,hpost,hmean⟩ := hn
      have hchanged : PaperTreePrepareSource.prepare r tree v=PaperTreeWordSource.edge false r tree p v := by
        simp only [PaperTreePrepareSource.shape,hp,ite_eq_left he]
      have hvalue : ∀ seed,(prepare bits r v seed (old seed) (native tree)).value=
          (PaperTreeEdgeWord.edge bits false r p v seed (old' seed) (native tree)).value := by
        intro seed;simp only [prepare,seen,old',(hi.1 seed).2.2,hp,ite_eq_left he]
      have hg := edge_growth bits false r p v tree childRows rootRows visited done bounds records nextRecords c'
        (PaperAffineHash.sample width 0 0) (old' (PaperAffineHash.sample width 0 0))
        (hd' _) (hcur' _) hm hc hchildRows hrootRows (hpost _).dictionaries hw hroot hparent hv hnextChild hnextRoot hroom
      refine ⟨nextRecords,nextCursors,hg,?_,semantic.1,semantic.2,?_,?_⟩
      · rw [hchanged];exact hclosed
      · intro seed;rw [hvalue seed,hchanged];exact hpost seed
      · have heq : (fun seed => PaperVerifierMeter.units (prepare bits r v seed (old seed) (native tree)))=
            (fun seed => PaperVerifierMeter.units (seen seed)+
              PaperVerifierMeter.units (PaperTreeEdgeWord.edge bits false r p v seed (old' seed) (native tree))+128) := by
          funext seed;simp only [prepare,seen,old',(hi.1 seed).2.2,hp,ite_eq_left he,PaperVerifierMeter.units,Nat.add_zero]
        rw [heq,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
        refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hi.2 hmean) (Nat.le_refl _)) ?_
        rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
        exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 4194304+16777216+128≤33554432)
    · have hchanged : PaperTreePrepareSource.prepare r tree v=tree := by simp only [PaperTreePrepareSource.shape,hp,ite_eq_right he]
      have hvalue : ∀ seed,(prepare bits r v seed (old seed) (native tree)).value=⟨old' seed,native tree⟩ := by
        intro seed;simp only [prepare,seen,old',(hi.1 seed).2.2,hp,ite_eq_right he]
      refine ⟨records,c',⟨by omega,by omega,by omega⟩,?_,semantic.1,semantic.2,?_,?_⟩
      · rw [hchanged];exact hc
      · intro seed;rw [hvalue seed,hchanged];exact ⟨hd' seed,hcur' seed,hm,rfl⟩
      · have heq : (fun seed => PaperVerifierMeter.units (prepare bits r v seed (old seed) (native tree)))=
            (fun seed => PaperVerifierMeter.units (seen seed)+192) := by
          funext seed;simp only [prepare,seen,(hi.1 seed).2.2,hp,ite_eq_right he,PaperVerifierMeter.units,Nat.add_zero,Nat.add_assoc]
        rw [heq,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
        refine Nat.le_trans (Nat.add_le_add hi.2 (Nat.le_refl _)) ?_
        rw [Nat.mul_comm (PaperAffineHash.samples width) 192,←Nat.add_mul]
        exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 4194304+192≤33554432)

end DynamicLexBFS.PaperTreePrepareWord
