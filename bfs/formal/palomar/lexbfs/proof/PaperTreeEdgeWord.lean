module
public import PaperTreeNodeWord

@[expose] public section

namespace DynamicLexBFS.PaperTreeEdgeWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperTreeWordState

def edge {width : Nat} (bits : Nat) (ins : Bool) (r p v : Nat) (seed : PaperAffineHash.Seed width)
    (old : Tables) (side : Side) : PaperVerifierMeter.Result State :=
  if p=r then
    let roots := run seed (PaperRowWordProgram.program width bits ins r v side.roots) old.roots
    ⟨⟨⟨old.children,roots.value.2,old.scalar⟩,⟨side.children,roots.value.1⟩⟩,PaperVerifierMeter.units roots+128,0⟩
  else
    let children := run seed (PaperRowWordProgram.transfer width bits (!ins)
      (if ins then r else p) (if ins then p else r) v side.children) old.children
    let scalar := run seed (PaperDynamicScalar.write width bits .parent v (some (if ins then p else r))) old.scalar
    ⟨⟨⟨children.value.2,old.roots,scalar.value.2⟩,⟨children.value.1,side.roots⟩⟩,
      PaperVerifierMeter.units children+PaperVerifierMeter.units scalar+128,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (r p v : Nat)
    (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) (records : Records) (c : Cursors)
    (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hr : CircularTree.Related r tree reference) (hv : VirtualTree.Model r reference)
    (hpre : PaperTreeWordSource.EdgePre ins r reference p v)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hparent : p<2^bits) (hvertex : v<2^bits)
    (hnextChild : tree.children.nextId+2<2^bits) (hnextRoot : tree.roots.nextId+1<2^bits)
    (hroomChild : records.children.length+12<2^(width-2))
    (hroomRoot : records.roots.length+6<2^(width-2)) (hroomScalar : records.scalar.length+1<2^(width-2)) :
    let changed := PaperTreeWordSource.edge ins r tree p v
    ∃ nextRecords nextCursors,
      Closed bits changed visited done bounds ∧
      CircularTree.Related r changed (PaperTreeWordSource.edgeReference ins r reference p v) ∧
      VirtualTree.Model r (PaperTreeWordSource.edgeReference ins r reference p v) ∧
      (∀ seed,Post bits seed nextRecords nextCursors (edge bits ins r p v seed (old seed) (native tree)).value
        changed visited done bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (edge bits ins r p v seed (old seed) (native tree)))≤
        16777216*PaperAffineHash.samples width := by
  let changed := PaperTreeWordSource.edge ins r tree p v
  have semantic := PaperTreeWordSource.edge_valid ins r tree reference p v hr hv hpre
  have projected := PaperTreeWordSource.edge_project ins r tree p v visited done bounds
  by_cases hpr : p=r
  · let client := PaperRowWordProgram.program width bits ins r v (PaperRowWordModel.native tree.roots)
    let a := meaning client c.roots records.roots
    obtain ⟨rows,hrows,_⟩ := hr.roots
    have ha := PaperRowWordProgram.correct (width:=width) bits ins r v records.roots tree.roots rows c.roots
      hm.roots hc.roots hrows (by omega) hroot hvertex hnextRoot
    have had := PaperRequestMean.correct_mean (by omega : 2≤width) client (fun seed => (old seed).roots)
      c.roots records.roots (fun seed => (hd seed).roots) (fun seed => (hcur seed).roots)
      (by
        change records.roots.length+a.calls<2^(width-2)
        have h : a.calls≤6 := ha.calls;omega)
    have hchildren : changed.children=tree.children := by
      simp only [changed,PaperTreeWordSource.edge_shape,ite_eq_left hpr]
    have hroots : changed.roots=(PaperRowWordProgram.source ins tree.roots r v).value := by
      simp only [changed,PaperTreeWordSource.edge_shape,ite_eq_left hpr]
    rw [ite_eq_left hpr] at projected
    let nextRecords : Records := ⟨records.children,a.records,records.scalar⟩
    let nextCursors : Cursors := ⟨c.children,a.cursor,c.scalar⟩
    have hrep : Rep bits nextRecords changed visited done bounds := by
      refine ⟨?_,?_,?_⟩
      · rw [hchildren];exact hm.children
      · rw [hroots];exact ha.represented
      · rw [projected];exact hm.scalar
    have hclosed : Closed bits changed visited done bounds := by
      refine ⟨?_,?_,?_⟩
      · rw [hchildren];exact hc.children
      · rw [hroots];exact ha.closed
      · rw [projected];exact hc.scalar
    refine ⟨nextRecords,nextCursors,hclosed,semantic.1,semantic.2,?_,?_⟩
    · intro seed
      simp only [edge,ite_eq_left hpr]
      refine ⟨⟨(hd seed).children,(had.1 seed).1,(hd seed).scalar⟩,
        ⟨(hcur seed).children,(had.1 seed).2.2,(hcur seed).scalar⟩,hrep,?_⟩
      have hanswer : (run seed client (old seed).roots).value.1=PaperRowWordModel.native changed.roots := by
        rw [hroots];exact (had.1 seed).2.1.trans ha.native
      change (⟨PaperRowWordModel.native tree.children,(run seed client (old seed).roots).value.1⟩ : Side)=native changed
      rw [hanswer]
      change (⟨PaperRowWordModel.native tree.children,PaperRowWordModel.native changed.roots⟩ : Side)=
        ⟨PaperRowWordModel.native changed.children,PaperRowWordModel.native changed.roots⟩
      rw [hchildren]
    · have hbound : a.words+262144*(a.calls+1)≤4194304 := by
        have h1 : a.words≤4096 := ha.words
        have h2 : a.calls≤6 := ha.calls
        exact Nat.le_trans (Nat.add_le_add h1 (Nat.mul_le_mul_left 262144 (Nat.add_le_add_right h2 1)))
          (by decide : 4096+262144*(6+1)≤4194304)
      have hmean := Nat.le_trans had.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)
      have he : (fun seed => PaperVerifierMeter.units (edge bits ins r p v seed (old seed) (native tree)))=
          (fun seed => PaperVerifierMeter.units (run seed client (old seed).roots)+128) := by
        funext seed;simp only [edge,ite_eq_left hpr,PaperVerifierMeter.units,Nat.add_zero]
        rfl
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add hmean (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
      exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 4194304+128≤16777216)
  · let childClient := PaperRowWordProgram.transfer width bits (!ins)
      (if ins then r else p) (if ins then p else r) v (PaperRowWordModel.native tree.children)
    let scalarClient := PaperDynamicScalar.write width bits .parent v (some (if ins then p else r))
    let a := meaning childClient c.children records.children
    let b := meaning scalarClient c.scalar records.scalar
    obtain ⟨rows,hrows,_⟩ := hr.children
    have hfrom : (if ins then r else p)<2^bits := by cases ins <;> assumption
    have hto : (if ins then p else r)<2^bits := by cases ins <;> assumption
    have ha := PaperRowWordProgram.transfer_correct (width:=width) bits (!ins) (if ins then r else p) (if ins then p else r) v
      records.children tree.children rows c.children hm.children hc.children hrows (by omega) hfrom hto hvertex hnextChild
    have hvalue : ∀ n,some (if ins then p else r)=some n → n<2^bits := by
      intro n he;cases he;exact hto
    have hb' := PaperDynamicScalar.write_correct bits .parent v (some (if ins then p else r)) records.scalar
      (PaperDynamicScalar.project tree visited done bounds) c.scalar hm.scalar hc.scalar hw hb hvertex hvalue
    have had := PaperRequestMean.correct_mean (by omega : 2≤width) childClient (fun seed => (old seed).children)
      c.children records.children (fun seed => (hd seed).children) (fun seed => (hcur seed).children)
      (by
        change records.children.length+a.calls<2^(width-2)
        have h : a.calls≤12 := ha.2.2.2.2;omega)
    have hbd := PaperRequestMean.correct_mean (by omega : 2≤width) scalarClient (fun seed => (old seed).scalar)
      c.scalar records.scalar (fun seed => (hd seed).scalar) (fun seed => (hcur seed).scalar)
      (by
        change records.scalar.length+b.calls<2^(width-2)
        have h : b.calls=1 := hb'.2.2.2
        rw [h];exact hroomScalar)
    have hchildren : changed.children=(PaperTreeWordSource.moved ins r p v tree.children).value := by
      simp only [changed,PaperTreeWordSource.edge_shape,ite_eq_right hpr]
    have hroots : changed.roots=tree.roots := by
      simp only [changed,PaperTreeWordSource.edge_shape,ite_eq_right hpr]
    rw [ite_eq_right hpr] at projected
    let nextRecords : Records := ⟨a.records,records.roots,b.records⟩
    let nextCursors : Cursors := ⟨a.cursor,c.roots,b.cursor⟩
    have hrep : Rep bits nextRecords changed visited done bounds := by
      refine ⟨?_,?_,?_⟩
      · rw [hchildren];exact ha.1
      · rw [hroots];exact hm.roots
      · rw [projected];exact hb'.1
    have hclosed : Closed bits changed visited done bounds := by
      refine ⟨?_,?_,?_⟩
      · rw [hchildren];exact ha.2.2.1
      · rw [hroots];exact hc.roots
      · rw [projected];exact hb'.2.1
    refine ⟨nextRecords,nextCursors,hclosed,semantic.1,semantic.2,?_,?_⟩
    · intro seed
      simp only [edge,ite_eq_right hpr]
      refine ⟨⟨(had.1 seed).1,(hd seed).roots,(hbd.1 seed).1⟩,
        ⟨(had.1 seed).2.2,(hcur seed).roots,(hbd.1 seed).2.2⟩,hrep,?_⟩
      have hanswer : (run seed childClient (old seed).children).value.1=PaperRowWordModel.native changed.children := by
        rw [hchildren];exact (had.1 seed).2.1.trans ha.2.1
      change (⟨(run seed childClient (old seed).children).value.1,PaperRowWordModel.native tree.roots⟩ : Side)=native changed
      rw [hanswer]
      change (⟨PaperRowWordModel.native changed.children,PaperRowWordModel.native tree.roots⟩ : Side)=
        ⟨PaperRowWordModel.native changed.children,PaperRowWordModel.native changed.roots⟩
      rw [hroots]
    · have hboundA : a.words+262144*(a.calls+1)≤8388608 := by
        have h1 : a.words≤8256 := ha.2.2.2.1
        have h2 : a.calls≤12 := ha.2.2.2.2
        exact Nat.le_trans (Nat.add_le_add h1 (Nat.mul_le_mul_left 262144 (Nat.add_le_add_right h2 1)))
          (by decide : 8256+262144*(12+1)≤8388608)
      have hboundB : b.words+262144*(b.calls+1)≤1048576 := by
        have h1 : b.words=64 := hb'.2.2.1
        have h2 : b.calls=1 := hb'.2.2.2
        rw [h1,h2];decide
      have hmeanA := Nat.le_trans had.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hboundA)
      have hmeanB := Nat.le_trans hbd.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hboundB)
      have he : (fun seed => PaperVerifierMeter.units (edge bits ins r p v seed (old seed) (native tree)))=
          (fun seed => PaperVerifierMeter.units (run seed childClient (old seed).children)+
            PaperVerifierMeter.units (run seed scalarClient (old seed).scalar)+128) := by
        funext seed;simp only [edge,ite_eq_right hpr,PaperVerifierMeter.units,Nat.add_zero]
        rfl
      rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hmeanA hmeanB) (Nat.le_refl _)) ?_
      rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 8388608+1048576+128≤16777216)

end DynamicLexBFS.PaperTreeEdgeWord
