module
public import PaperTreeWordSource

@[expose] public section

namespace DynamicLexBFS.PaperTreeNodeWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperTreeWordState

def node {width : Nat} (bits : Nat) (ins : Bool) (r v : Nat) (seed : PaperAffineHash.Seed width)
    (old : Tables) (side : Side) : PaperVerifierMeter.Result State :=
  let children := run seed (PaperRowWordProgram.program width bits ins r v side.children) old.children
  let scalar := run seed (PaperScalarMaintenance.node width bits ins r v) old.scalar
  ⟨⟨⟨children.value.2,old.roots,scalar.value.2⟩,⟨children.value.1,side.roots⟩⟩,
    PaperVerifierMeter.units children+PaperVerifierMeter.units scalar+128,0⟩

theorem correct_mean {width : Nat} (bits : Nat) (ins : Bool) (r v : Nat)
    (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) (records : Records) (c : Cursors)
    (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hr : CircularTree.Related r tree reference) (hv : VirtualTree.Model r reference)
    (hpre : PaperTreeWordSource.NodePre ins r reference v)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hroot : r<2^bits) (hvertex : v<2^bits)
    (hnext : tree.children.nextId+1<2^bits) (hlevel : (tree.level r).getD 0+1<2^bits)
    (hroomChild : records.children.length+6<2^(width-2))
    (hroomScalar : records.scalar.length+4<2^(width-2)) :
    let changed := PaperTreeWordSource.node ins r tree v
    ∃ nextRecords nextCursors,
      Closed bits changed visited done bounds ∧
      CircularTree.Related r changed (PaperTreeWordSource.nodeReference ins r reference v) ∧
      VirtualTree.Model r (PaperTreeWordSource.nodeReference ins r reference v) ∧
      (∀ seed,Post bits seed nextRecords nextCursors (node bits ins r v seed (old seed) (native tree)).value
        changed visited done bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (node bits ins r v seed (old seed) (native tree)))≤
        16777216*PaperAffineHash.samples width := by
  let changed := PaperTreeWordSource.node ins r tree v
  let childClient := PaperRowWordProgram.program width bits ins r v (PaperRowWordModel.native tree.children)
  let scalarClient := PaperScalarMaintenance.node width bits ins r v
  let a := meaning childClient c.children records.children
  let b := meaning scalarClient c.scalar records.scalar
  obtain ⟨rows,hrows,_⟩ := hr.children
  have ha := PaperRowWordProgram.correct (width:=width) bits ins r v records.children tree.children rows c.children
    hm.children hc.children hrows (by omega) hroot hvertex hnext
  have hb' := PaperScalarMaintenance.node_correct bits ins r v records.scalar
    (PaperDynamicScalar.project tree visited done bounds) c.scalar hm.scalar hc.scalar hw hb hroot hvertex hlevel
  have had := PaperRequestMean.correct_mean (by omega : 2≤width) childClient (fun seed => (old seed).children)
    c.children records.children (fun seed => (hd seed).children) (fun seed => (hcur seed).children)
    (by
      change records.children.length+a.calls<2^(width-2)
      have h : a.calls≤6 := ha.calls;omega)
  have hbd := PaperRequestMean.correct_mean (by omega : 2≤width) scalarClient (fun seed => (old seed).scalar)
    c.scalar records.scalar (fun seed => (hd seed).scalar) (fun seed => (hcur seed).scalar)
    (by
      change records.scalar.length+b.calls<2^(width-2)
      have h : b.calls≤4 := hb'.2.2.2;omega)
  have fields := PaperTreeWordSource.node_fields ins r tree reference v visited done bounds hr hv hpre
  have semantic := PaperTreeWordSource.node_valid ins r tree reference v hr hv hpre
  let nextRecords : Records := ⟨a.records,records.roots,b.records⟩
  let nextCursors : Cursors := ⟨a.cursor,c.roots,b.cursor⟩
  have hrep : Rep bits nextRecords changed visited done bounds := by
    refine ⟨?_,?_,?_⟩
    · rw [fields.1];exact ha.represented
    · rw [fields.2.1];exact hm.roots
    · rw [fields.2.2];exact hb'.1
  have hclosed : Closed bits changed visited done bounds := by
    refine ⟨?_,?_,?_⟩
    · rw [fields.1];exact ha.closed
    · rw [fields.2.1];exact hc.roots
    · rw [fields.2.2];exact hb'.2.1
  refine ⟨nextRecords,nextCursors,hclosed,semantic.1,semantic.2,?_,?_⟩
  · intro seed
    refine ⟨⟨(had.1 seed).1,(hd seed).roots,(hbd.1 seed).1⟩,
      ⟨(had.1 seed).2.2,(hcur seed).roots,(hbd.1 seed).2.2⟩,hrep,?_⟩
    have hanswer : (run seed childClient (old seed).children).value.1=PaperRowWordModel.native changed.children := by
      rw [fields.1];exact (had.1 seed).2.1.trans ha.native
    change (⟨(run seed childClient (old seed).children).value.1,PaperRowWordModel.native tree.roots⟩ : Side)=native changed
    rw [hanswer]
    change (⟨PaperRowWordModel.native changed.children,PaperRowWordModel.native tree.roots⟩ : Side)=
      ⟨PaperRowWordModel.native changed.children,PaperRowWordModel.native changed.roots⟩
    rw [fields.2.1]
  · have hboundA : a.words+262144*(a.calls+1)≤4194304 := by
      have h1 : a.words≤4096 := ha.words
      have h2 : a.calls≤6 := ha.calls
      exact Nat.le_trans (Nat.add_le_add h1 (Nat.mul_le_mul_left 262144 (Nat.add_le_add_right h2 1)))
        (by decide : 4096+262144*(6+1)≤4194304)
    have hboundB : b.words+262144*(b.calls+1)≤4194304 := by
      have h1 : b.words≤1024 := hb'.2.2.1
      have h2 : b.calls≤4 := hb'.2.2.2
      exact Nat.le_trans (Nat.add_le_add h1 (Nat.mul_le_mul_left 262144 (Nat.add_le_add_right h2 1)))
        (by decide : 1024+262144*(4+1)≤4194304)
    have hmeanA := Nat.le_trans had.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hboundA)
    have hmeanB := Nat.le_trans hbd.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hboundB)
    have he : (fun seed => PaperVerifierMeter.units (node bits ins r v seed (old seed) (native tree)))=
        (fun seed => PaperVerifierMeter.units (run seed childClient (old seed).children)+
          PaperVerifierMeter.units (run seed scalarClient (old seed).scalar)+128) := by
      funext seed;rfl
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hmeanA hmeanB) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 4194304+4194304+128≤16777216)

end DynamicLexBFS.PaperTreeNodeWord
