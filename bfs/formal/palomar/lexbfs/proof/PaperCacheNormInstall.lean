module
public import PaperCacheNormSource
public import PaperMachineWord

@[expose] public section

namespace DynamicLexBFS.PaperCacheNormInstall
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter

def CacheKey (bits q : Nat) : Prop := ∃ i f,i<2^bits ∧ f<8 ∧ q=PaperWordKeys.pack bits 7 i f
def Frame (bits : Nat) (before after : List Entry) := PaperIndexedWordFrame.Keeps (fun q => ¬CacheKey bits q) before after

def program (width bits tip parent born fresh : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperCertificateWord.writeFrom width bits tip (some ⟨parent,born,.cell fresh⟩) 7) (fun _ =>
    bind (PaperCellMapWord.write width bits 0 none) (fun _ =>
      bind (PaperCellMapWord.write width bits fresh (some tip)) (fun _ => .halt (fresh+1,tip) 64))))

structure Correct (bits : Nat) (records : List Entry) (view : View (Nat × Nat))
    (state : CertificateMachine.State Nat) (tip : Nat) : Prop where
  represented : PaperMachineWord.Rep bits view.records state
  closed : PaperMachineWord.Closed bits state
  answer : view.answer=(state.nextSlot,tip)
  words : view.words=704
  calls : view.calls=9
  frame : Frame bits records view.records

theorem correct {width : Nat} (bits tip parent born : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (c : Cursor) (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (htip : tip<2^bits) (hp : parent<2^bits) (hb : born<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1)) :
    Correct bits records (meaning (program width bits tip parent born state.nextSlot) c records)
      (PaperCacheNormSource.replaceBase state tip parent born) tip := by
  let fresh := state.nextSlot
  let value : Option (Node Nat) := some ⟨parent,born,.cell fresh⟩
  have hf : fresh<2^bits := PaperMemberWordModel.cell_bound bits fresh hc.slot
  have hv : ∀ n,value=some n → PaperCertificateWord.Bound bits (PaperCertificateWord.row n) := by
    intro n he
    change some (⟨parent,born,.cell fresh⟩ : Node Nat)=some n at he
    rw [←Option.some.inj he]
    exact PaperCertificateWord.make_bound bits parent born (.cell fresh) hp hb
      (PaperCertificateWord.child_bound bits (.cell fresh) (by omega) hf)
  let a := meaning (PaperCertificateWord.writeFrom width bits tip value 7) c records
  have ha := PaperCertificateWord.write_correct bits tip value records state.certificate.heap c hm.certificate hc.certificate hw (by omega) htip hv
  have mapA := PaperCellMapWord.node_frame bits records a.records state.cellNode hm.map hsize ha.2.2.2.2
  have partA := PaperCertificateWord.frame_partition bits records a.records state.partition (by omega) hm.partition ha.2.2.2.2
  let b := meaning (PaperCellMapWord.write width bits 0 none) a.cursor a.records
  have hv0 : ∀ n,(none : Option Nat)=some n → n<2^bits := by intro n he;cases he
  have hvtip : ∀ n,some tip=some n → n<2^bits := by intro n he;cases he;exact htip
  have mapB := PaperCellMapWord.write_rep bits 0 none a.records state.cellNode mapA hw hsize (Nat.two_pow_pos bits) hv0
  have nodeB := PaperCellMapWord.write_node_frame bits 0 none a.records (write state.certificate.heap tip value) ha.1 hw hsize (Nat.two_pow_pos bits) hv0
  have partB := PaperCellMapWord.write_partition_frame bits 0 none a.records state.partition partA hw hsize (Nat.two_pow_pos bits) hv0
  let d := meaning (PaperCellMapWord.write width bits fresh (some tip)) b.cursor b.records
  have mapD := PaperCellMapWord.write_rep bits fresh (some tip) b.records (CertificateCellMap.put state.cellNode 0 none) mapB hw hsize hf hvtip
  have nodeD := PaperCellMapWord.write_node_frame bits fresh (some tip) b.records (write state.certificate.heap tip value) nodeB hw hsize hf hvtip
  have partD := PaperCellMapWord.write_partition_frame bits fresh (some tip) b.records state.partition partB hw hsize hf hvtip
  have closedMap := PaperCellMapWord.write_closed bits fresh (some tip) (CertificateCellMap.put state.cellNode 0 none)
    (PaperCellMapWord.write_closed bits 0 none state.cellNode hc.map hv0) hvtip
  have frameD : Frame bits records d.records := by
    intro q hq
    have hnode : ¬PaperCertificateWord.NodeKey bits q := by
      rintro ⟨i,f,hi,hf,he⟩
      exact hq ⟨i,f,hi,by omega,he⟩
    have hzero : q≠PaperWordKeys.pack bits 7 0 7 := fun he => hq ⟨0,7,Nat.two_pow_pos bits,by decide,he⟩
    have hfresh : q≠PaperWordKeys.pack bits 7 fresh 7 := fun he => hq ⟨fresh,7,hf,by decide,he⟩
    change PaperHashBuckets.lookup (PaperHashChain.after b.records (PaperCellMapWord.action width bits fresh (some tip))) q=_
    rw [PaperCellMapWord.write_other bits fresh (some tip) b.records hw hsize hf hvtip q hfresh]
    change PaperHashBuckets.lookup (PaperHashChain.after a.records (PaperCellMapWord.action width bits 0 none)) q=_
    rw [PaperCellMapWord.write_other bits 0 none a.records hw hsize (Nat.two_pow_pos bits) hv0 q hzero]
    exact ha.2.2.2.2 q hnode
  have view_eq : meaning (program width bits tip parent born fresh) c records=
      ⟨(fresh+1,tip),d.records,d.cursor,a.words+256,a.calls+2⟩ := by
    simp only [program,meaning_charge,meaning_bind,PaperCellMapWord.write,meaning]
    change (⟨(fresh+1,tip),d.records,d.cursor,a.words+(64+(64+64))+64,a.calls+(1+(1+0))⟩ : View (Nat × Nat))=_
    congr 1 <;> omega
  rw [view_eq]
  refine ⟨⟨partD,nodeD,mapD⟩,⟨hc.partition,hc.cells,ha.2.1,closedMap,hc.counter,hslot⟩,rfl,?_,?_,frameD⟩
  · have hh : a.words=448 := ha.2.2.1
    change a.words+256=704
    omega
  · have hh : a.calls=7 := ha.2.2.2.1
    change a.calls+2=9
    omega

end DynamicLexBFS.PaperCacheNormInstall
