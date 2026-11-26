module
public import PaperTreeCallGrowth

@[expose] public section

namespace DynamicLexBFS.PaperTreeReadWord
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperTreeWordState PaperTreeCallGrowth

def inspected (c : Cursors) (records : Records) : Cursors :=
  ⟨c.children,PaperLinearPolicy.choose c.roots records.roots.length,
    PaperLinearPolicy.choose c.scalar records.scalar.length⟩

def inspect {width : Nat} (bits r v : Nat) (seed : PaperAffineHash.Seed width) (old : Tables) :
    PaperVerifierMeter.Result ((Option Nat × Bool) × Tables) :=
  let raw := run seed (PaperDynamicScalar.read width bits .parent v) old.scalar
  let root := run seed (PaperRowWordModel.get width bits 0 r v) old.roots
  ⟨((raw.value.1,root.value.1.isSome),⟨old.children,root.value.2,raw.value.2⟩),
    PaperVerifierMeter.units raw+PaperVerifierMeter.units root+128,0⟩

theorem inspect_correct_mean {width : Nat} (bits r v : Nat) (tree : CircularTree.State Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) (records : Records) (c : Cursors)
    (old : PaperAffineHash.Seed width → Tables) (hd : ∀ seed,Model seed (old seed) records)
    (hcur : ∀ seed,Control (old seed) c) (hm : Rep bits records tree visited done bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hv : v<2^bits)
    (hroom : Room width records 1) :
    (∀ seed,Model seed (inspect bits r v seed (old seed)).value.2 records ∧
      Control (inspect bits r v seed (old seed)).value.2 (inspected c records) ∧
      (inspect bits r v seed (old seed)).value.1=(tree.parent v,CircularTree.rootEdge r tree v)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (inspect bits r v seed (old seed)))≤
      4194304*PaperAffineHash.samples width := by
  have ha := PaperDynamicScalar.read_correct (width:=width) bits .parent v records.scalar
    (PaperDynamicScalar.project tree visited done bounds) c.scalar hm.scalar hw hb hv
  have hb' := PaperRowWordModel.get_index (width:=width) bits r v records.roots tree.roots c.roots
    hm.roots (by omega) hr hv
  let a := PaperDynamicScalar.read width bits .parent v
  let b := PaperRowWordModel.get width bits 0 r v
  have had := PaperRequestMean.correct_mean (by omega : 2≤width) a (fun seed => (old seed).scalar)
    c.scalar records.scalar (fun seed => (hd seed).scalar) (fun seed => (hcur seed).scalar)
    (by rw [ha];exact hroom.scalar)
  have hbd := PaperRequestMean.correct_mean (by omega : 2≤width) b (fun seed => (old seed).roots)
    c.roots records.roots (fun seed => (hd seed).roots) (fun seed => (hcur seed).roots)
    (by rw [hb'];exact hroom.roots)
  refine ⟨?_,?_⟩
  · intro seed
    have h1 := had.1 seed;have h2 := hbd.1 seed
    rw [ha] at h1
    rw [hb'] at h2
    refine ⟨⟨(hd seed).children,h2.1,h1.1⟩,⟨(hcur seed).children,h2.2.2,h1.2.2⟩,?_⟩
    change ((run seed a (old seed).scalar).value.1,(run seed b (old seed).roots).value.1.isSome)=_
    rw [h1.2.1,h2.2.1]
    rfl
  · have hmeanA : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed a (old seed).scalar))≤
        1048576*PaperAffineHash.samples width := by
      have h:=had.2;rw [ha] at h
      exact Nat.le_trans h (Nat.mul_le_mul_right (PaperAffineHash.samples width)
        (by decide : 64+262144*(1+1)≤1048576))
    have hmeanB : PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed b (old seed).roots))≤
        1048576*PaperAffineHash.samples width := by
      have h:=hbd.2;rw [hb'] at h
      exact Nat.le_trans h (Nat.mul_le_mul_right (PaperAffineHash.samples width)
        (by decide : 64+262144*(1+1)≤1048576))
    have he : (fun seed => PaperVerifierMeter.units (inspect bits r v seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed a (old seed).scalar)+
          PaperVerifierMeter.units (run seed b (old seed).roots)+128) := by
      funext seed
      simp only [inspect,a,b,PaperVerifierMeter.units,Nat.add_zero]
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hmeanA hmeanB) (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 1048576+1048576+128≤4194304)

def decode (r : Nat) (raw : Option Nat) (real : Bool) : Option Nat :=
  match raw with | none => none | some p => if p=r then if real then some r else none else some p

theorem decode_source (r : Nat) (tree : CircularTree.State Nat) (v : Nat) :
    decode r (tree.parent v) (CircularTree.rootEdge r tree v)=(PaperTreeEdits.parent r tree v).value := by
  cases hp : tree.parent v with
  | none => simp only [decode,PaperTreeEdits.parent,hp]
  | some p =>
    by_cases hpr : p=r <;> cases hf : (tree.roots.index r v).isSome <;>
      simp [decode,PaperTreeEdits.parent,PaperTreeEdits.rootEdge,PaperChildIndex.readIndex,CircularTree.rootEdge,hp,hpr,hf]

def parent {width : Nat} (bits r v : Nat) (seed : PaperAffineHash.Seed width) (old : Tables) :
    PaperVerifierMeter.Result (Option Nat × Tables) :=
  let found := inspect bits r v seed old
  ⟨(decode r found.value.1.1 found.value.1.2,found.value.2),PaperVerifierMeter.units found+64,0⟩

theorem parent_correct_mean {width : Nat} (bits r v : Nat) (tree : CircularTree.State Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) (records : Records) (c : Cursors)
    (old : PaperAffineHash.Seed width → Tables) (hd : ∀ seed,Model seed (old seed) records)
    (hcur : ∀ seed,Control (old seed) c) (hm : Rep bits records tree visited done bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (hv : v<2^bits)
    (hroom : Room width records 1) :
    (∀ seed,Model seed (parent bits r v seed (old seed)).value.2 records ∧
      Control (parent bits r v seed (old seed)).value.2 (inspected c records) ∧
      (parent bits r v seed (old seed)).value.1=(PaperTreeEdits.parent r tree v).value) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (parent bits r v seed (old seed)))≤
      8388608*PaperAffineHash.samples width := by
  have hi := inspect_correct_mean bits r v tree visited done bounds records c old hd hcur hm hw hb hr hv hroom
  refine ⟨?_,?_⟩
  · intro seed
    refine ⟨(hi.1 seed).1,(hi.1 seed).2.1,?_⟩
    exact (congrArg (fun reply : Option Nat × Bool => decode r reply.1 reply.2) (hi.1 seed).2.2).trans (decode_source r tree v)
  · have he : (fun seed => PaperVerifierMeter.units (parent bits r v seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (inspect bits r v seed (old seed))+64) := by
      funext seed
      simp only [parent,PaperVerifierMeter.units,Nat.add_zero]
    rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    refine Nat.le_trans (Nat.add_le_add hi.2 (Nat.le_refl _)) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 64,←Nat.add_mul]
    exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 4194304+64≤8388608)

def levelClient (width bits p v : Nat) : Program width Unit :=
  PaperRequestBind.bind (PaperDynamicScalar.read width bits .level p) (fun found =>
    PaperDynamicScalar.write width bits .level v (some (found.getD 0+1)))

def leveled (tree : CircularTree.State Nat) (p v : Nat) :=
  (PaperTreeEdits.setLevel tree v ((tree.level p).getD 0+1)).value

theorem level_project (tree : CircularTree.State Nat) (p v : Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) :
    PaperDynamicScalar.project (leveled tree p v) visited done bounds=
      PaperDynamicScalar.put (PaperDynamicScalar.project tree visited done bounds) .level v
        (some ((tree.level p).getD 0+1)) := by
  funext f q
  by_cases hq : q=v <;> cases f <;>
    simp [leveled,PaperTreeEdits.setLevel,PaperDynamicScalar.project,PaperDynamicScalar.put,hq]

theorem level_meaning {width : Nat} (bits p v : Nat) (tree : CircularTree.State Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) (records : List Entry) (c : Cursor)
    (hm : PaperDynamicScalar.Rep bits records (PaperDynamicScalar.project tree visited done bounds))
    (hc : PaperDynamicScalar.Closed bits (PaperDynamicScalar.project tree visited done bounds))
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hp : p<2^bits) (hv : v<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) :
    let view := meaning (levelClient width bits p v) c records
    PaperDynamicScalar.Rep bits view.records (PaperDynamicScalar.project (leveled tree p v) visited done bounds) ∧
      PaperDynamicScalar.Closed bits (PaperDynamicScalar.project (leveled tree p v) visited done bounds) ∧
      view.words=128 ∧ view.calls=2 := by
  have hread := PaperDynamicScalar.read_correct (width:=width) bits .level p records
    (PaperDynamicScalar.project tree visited done bounds) c hm hw hb hp
  have hwrite := PaperDynamicScalar.write_correct (width:=width) bits .level v (some ((tree.level p).getD 0+1)) records
    (PaperDynamicScalar.project tree visited done bounds) (PaperLinearPolicy.choose c records.length) hm hc hw hb hv
    (by intro n he;cases he;exact hlevel)
  simp only [levelClient,PaperRequestBind.meaning_bind,hread]
  rw [level_project]
  refine ⟨hwrite.1,hwrite.2.1,?_,?_⟩
  · have h := hwrite.2.2.1
    change 64+(meaning (PaperDynamicScalar.write width bits .level v (some ((tree.level p).getD 0+1)))
      (PaperLinearPolicy.choose c records.length) records).words=128
    rw [h]
  · have h := hwrite.2.2.2
    change 1+(meaning (PaperDynamicScalar.write width bits .level v (some ((tree.level p).getD 0+1)))
      (PaperLinearPolicy.choose c records.length) records).calls=2
    rw [h]

def level {width : Nat} (bits p v : Nat) (seed : PaperAffineHash.Seed width) (old : Tables) (side : Side) :
    PaperVerifierMeter.Result State :=
  let changed := run seed (levelClient width bits p v) old.scalar
  ⟨⟨⟨old.children,old.roots,changed.value.2⟩,side⟩,PaperVerifierMeter.units changed+128,0⟩

theorem level_correct_mean {width : Nat} (bits r p v : Nat) (tree : CircularTree.State Nat)
    (reference : VirtualTree.State Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (records : Records) (c : Cursors) (old : PaperAffineHash.Seed width → Tables)
    (hd : ∀ seed,Model seed (old seed) records) (hcur : ∀ seed,Control (old seed) c)
    (hm : Rep bits records tree visited done bounds) (hc : Closed bits tree visited done bounds)
    (hr : CircularTree.Related r tree reference) (htree : VirtualTree.Model r reference)
    (hvr : v≠r) (hactive : reference.present v=true)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hp : p<2^bits) (hv : v<2^bits)
    (hlevel : (tree.level p).getD 0+1<2^bits) (hroom : Room width records 2) :
    ∃ nextRecords nextCursors,
      Growth records nextRecords 2 ∧ Closed bits (leveled tree p v) visited done bounds ∧
      CircularTree.Related r (leveled tree p v) (VirtualLevels.setLevel reference v ((tree.level p).getD 0+1)).1 ∧
      VirtualTree.Model r (VirtualLevels.setLevel reference v ((tree.level p).getD 0+1)).1 ∧
      (∀ seed,Post bits seed nextRecords nextCursors (level bits p v seed (old seed) (native tree)).value
        (leveled tree p v) visited done bounds) ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (level bits p v seed (old seed) (native tree)))≤
        4194304*PaperAffineHash.samples width := by
  let client := levelClient width bits p v
  let spec := meaning client c.scalar records.scalar
  have hs := level_meaning bits p v tree visited done bounds records.scalar c.scalar hm.scalar hc.scalar hw hb hp hv hlevel
  have hd' := PaperRequestMean.correct_mean (by omega : 2≤width) client (fun seed => (old seed).scalar)
    c.scalar records.scalar (fun seed => (hd seed).scalar) (fun seed => (hcur seed).scalar)
    (by change records.scalar.length+spec.calls<2^(width-2);have h : spec.calls=2 := hs.2.2.2;rw [h];exact hroom.scalar)
  let nextRecords : Records := ⟨records.children,records.roots,spec.records⟩
  let nextCursors : Cursors := ⟨c.children,c.roots,spec.cursor⟩
  have related := (CircularTreeLevels.set_refines r tree reference v ((tree.level p).getD 0+1) hr).1
  rw [←(PaperTreeEdits.level_refines tree v ((tree.level p).getD 0+1)).1] at related
  have hrep : Rep bits nextRecords (leveled tree p v) visited done bounds := ⟨hm.children,hm.roots,hs.1⟩
  have hclosed : Closed bits (leveled tree p v) visited done bounds := ⟨hc.children,hc.roots,hs.2.1⟩
  have hpost : ∀ seed,Post bits seed nextRecords nextCursors
      (level bits p v seed (old seed) (native tree)).value (leveled tree p v) visited done bounds := by
    intro seed
    exact ⟨⟨(hd seed).children,(hd seed).roots,(hd'.1 seed).1⟩,
      ⟨(hcur seed).children,(hcur seed).roots,(hd'.1 seed).2.2⟩,hrep,rfl⟩
  have hgrowth : Growth records nextRecords 2 := by
    have seed := PaperAffineHash.sample width 0 0
    have hg := run_growth client seed (old seed).scalar records.scalar spec.records c.scalar 2
      (hd seed).scalar (hcur seed).scalar (hd'.1 seed).1 (by omega) (Nat.le_of_eq hs.2.2.2) hroom.scalar
    exact ⟨by change records.children.length≤records.children.length+2;omega,
      by change records.roots.length≤records.roots.length+2;omega,hg⟩
  refine ⟨nextRecords,nextCursors,hgrowth,hclosed,related,
    VirtualLevels.set_model r reference v _ htree hvr hactive,hpost,?_⟩
  have hbound : spec.words+262144*(spec.calls+1)≤1048576 := by
    have h1 : spec.words=128 := hs.2.2.1
    have h2 : spec.calls=2 := hs.2.2.2
    rw [h1,h2];decide
  have hmean := Nat.le_trans hd'.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hbound)
  have he : (fun seed => PaperVerifierMeter.units (level bits p v seed (old seed) (native tree)))=
      (fun seed => PaperVerifierMeter.units (run seed client (old seed).scalar)+128) := by funext seed;rfl
  rw [he,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
  refine Nat.le_trans (Nat.add_le_add hmean (Nat.le_refl _)) ?_
  rw [Nat.mul_comm (PaperAffineHash.samples width) 128,←Nat.add_mul]
  exact Nat.mul_le_mul_right (PaperAffineHash.samples width) (by decide : 1048576+128≤4194304)

end DynamicLexBFS.PaperTreeReadWord
