module
public import PaperInitialDiscoveryRun

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 initializer: construct the three fresh tree dictionaries and root
metadata. Default empty rows are the initialized child/root owners; no
whole universe is scanned to create empty rows or clear scratch flags. -/
namespace DynamicLexBFS.PaperInitialDiscoverySeed
open PaperTreeWordState PaperTreeCallGrowth PaperVerifierMeter PaperHashBuckets PaperHashChain PaperLinearCursor
open PaperRequestProgram PaperRequestBind

def program (width bits r : Nat) : Program width Unit :=
  bind (PaperDynamicScalar.write width bits .level r (some 0)) (fun _ =>
    PaperDynamicScalar.write width bits .present r (some 1))

def execute {width : Nat} (bits r : Nat) (fresh : Table) (seed : PaperAffineHash.Seed width) : Result State :=
  let empty := PaperLinearHistory.create fresh
  let scalar := run seed (program width bits r) empty.value
  ⟨⟨⟨empty.value,empty.value,scalar.value.2⟩,native (CircularTree.initial r).1⟩,
    units scalar+3*units empty+256,0⟩

theorem empty_owner (r : Nat) :
    (CircularIndexInit.initOwner (CircularIndex.empty : CircularIndex.State Nat Nat) r).1=CircularIndex.empty := by
  have head : CircularIndex.put (fun _ : Nat => (none : Option Nat)) r none=(fun _ => none) := by
    funext q;simp [CircularIndex.put]
  have index : CircularIndex.put (fun _ _ : Nat => (none : Option Nat)) r (fun _ => none)=(fun _ _ => none) := by
    funext q;simp [CircularIndex.put]
  have count : CircularIndex.put (fun _ : Nat => 0) r 0=(fun _ => 0) := by
    funext q;simp [CircularIndex.put]
  simp only [CircularIndexInit.initOwner,CircularIndex.empty,CircularFamily.empty,head,index,count]

theorem empty_row (bits : Nat) : PaperRowWordModel.Rep bits [] (CircularIndex.empty : CircularIndex.State Nat Nat) := by
  exact ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem empty_row_closed (bits : Nat) : PaperRowWordModel.Closed bits (CircularIndex.empty : CircularIndex.State Nat Nat) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,Nat.two_pow_pos bits⟩
  · intro i hi n found;cases found
  · intro i hi n found;cases found
  · intro i v hi found;cases found
  · intro p hp n found;cases found
  · intro p v hp hv n found;cases found
  · intro p hp;exact Nat.two_pow_pos bits

theorem initial_projection (r : Nat) :
    PaperDynamicScalar.project (CircularTree.initial r).1 (fun _ => false) (fun _ => false) (fun _ => none)=
      PaperDynamicScalar.put (PaperDynamicScalar.put (fun _ _ => none) .level r (some 0)) .present r (some 1) := by
  funext field v
  cases field <;> by_cases he : v=r <;>
    simp [PaperDynamicScalar.project,PaperDynamicScalar.put,PaperDynamicScalar.encode,CircularTree.initial,he]

theorem correct_mean {width : Nat} (bits r : Nat) (fresh : Table)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (hr : r<2^bits) (room : 2<2^(width-2)) :
    ∃ records cursors,
      records.children=[] ∧ records.roots=[] ∧ records.scalar.length≤2 ∧
      Closed bits (CircularTree.initial r).1 (fun _ => false) (fun _ => false) (fun _ => none) ∧
      (∀ seed,Post bits seed records cursors (execute (width:=width) bits r fresh seed).value (CircularTree.initial r).1
        (fun _ => false) (fun _ => false) (fun _ => none)) ∧
      PaperAffineHash.mean (fun seed => units (execute (width:=width) bits r fresh seed))≤2097152*PaperAffineHash.samples width := by
  let empty : PaperDynamicScalar.Store := fun _ _ => none
  have emptyRep : PaperDynamicScalar.Rep bits [] empty := fun _ _ _ => rfl
  have emptyClosed : PaperDynamicScalar.Closed bits empty := by intro f v n hv found;cases found
  let first := meaning (PaperDynamicScalar.write width bits .level r (some 0)) ⟨0,0⟩ []
  have a:=PaperDynamicScalar.write_correct (width:=width) bits .level r (some 0) [] empty ⟨0,0⟩
    emptyRep emptyClosed hw hb hr (by intro n found;cases found;exact Nat.two_pow_pos bits)
  let second := meaning (PaperDynamicScalar.write width bits .present r (some 1)) first.cursor first.records
  have b:=PaperDynamicScalar.write_correct (width:=width) bits .present r (some 1) first.records
    (PaperDynamicScalar.put empty .level r (some 0)) first.cursor a.1 a.2.1 hw hb hr
    (by intro n found;cases found;have h:=Nat.pow_le_pow_right (by decide : 1≤2) hb;omega)
  let spec := meaning (program width bits r) ⟨0,0⟩ []
  have normalized : spec=⟨(),second.records,second.cursor,128,2⟩ := by
    simp only [spec,program,meaning_bind]
    change (⟨second.answer,second.records,second.cursor,first.words+second.words,first.calls+second.calls⟩ : View Unit)=_
    have answer : second.answer=() := Subsingleton.elim _ _
    rw [answer,a.2.2.1,a.2.2.2,b.2.2.1,b.2.2.2]
  have actual := PaperRequestMean.correct_mean (by omega : 2≤width) (program width bits r)
    (fun _ => (PaperLinearHistory.create fresh).value) ⟨0,0⟩ []
    (fun seed => PaperLinearHistory.create_correct seed fresh) (fun _ => rfl)
    (by change 0+spec.calls<2^(width-2);rw [normalized];exact room)
  have growth:=client_growth (program width bits r) ⟨0,0⟩ []
    (PaperLinearHistory.create_correct (PaperAffineHash.sample width 0 0) fresh).words
  let records : Records := ⟨[],[],spec.records⟩
  let cursors : Cursors := ⟨⟨0,0⟩,⟨0,0⟩,spec.cursor⟩
  have rowClosed:=empty_row_closed bits
  have children : (CircularTree.initial r).1.children=(CircularIndex.empty : CircularIndex.State Nat Nat) := empty_owner r
  have roots : (CircularTree.initial r).1.roots=(CircularIndex.empty : CircularIndex.State Nat Nat) := empty_owner r
  have scalarRep : PaperDynamicScalar.Rep bits spec.records
      (PaperDynamicScalar.project (CircularTree.initial r).1 (fun _ => false) (fun _ => false) (fun _ => none)) := by
    rw [initial_projection,normalized];exact b.1
  have scalarClosed : PaperDynamicScalar.Closed bits
      (PaperDynamicScalar.project (CircularTree.initial r).1 (fun _ => false) (fun _ => false) (fun _ => none)) := by
    rw [initial_projection];exact b.2.1
  have represented : Rep bits records (CircularTree.initial r).1 (fun _ => false) (fun _ => false) (fun _ => none) :=
    ⟨by rw [children];exact empty_row bits,by rw [roots];exact empty_row bits,scalarRep⟩
  refine ⟨records,cursors,rfl,rfl,?_,⟨by rw [children];exact rowClosed,by rw [roots];exact rowClosed,scalarClosed⟩,?_,?_⟩
  · change spec.records.length≤2
    have calls : spec.calls=2 := congrArg (fun out : View Unit => out.calls) normalized
    change spec.records.length≤0+spec.calls at growth
    rw [calls] at growth
    exact growth
  · intro seed
    exact ⟨⟨PaperLinearHistory.create_correct seed fresh,PaperLinearHistory.create_correct seed fresh,(actual.1 seed).1⟩,
      ⟨rfl,rfl,(actual.1 seed).2.2⟩,represented,rfl⟩
  · have equal : (fun seed => units (execute bits r fresh seed))=
        (fun seed => units (run seed (program width bits r) (PaperLinearHistory.create fresh).value)+1792) := by rfl
    rw [equal,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have bound:=actual.2
    change PaperAffineHash.mean _≤(spec.words+262144*(spec.calls+1))*PaperAffineHash.samples width at bound
    rw [normalized] at bound
    refine Nat.le_trans (Nat.add_le_add_right bound _) ?_
    rw [Nat.mul_comm (PaperAffineHash.samples width) 1792,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide : 128+262144*(2+1)+1792≤2097152)

end DynamicLexBFS.PaperInitialDiscoverySeed
