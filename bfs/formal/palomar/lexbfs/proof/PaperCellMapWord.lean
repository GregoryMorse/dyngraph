module
public import PaperCertificateWord

@[expose] public section

namespace DynamicLexBFS.PaperCellMapWord
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor
open PaperRequestProgram PaperRequestBind PaperIndexedWordFrame PaperVerifierMeter

def Rep (bits : Nat) (records : List Entry) (map : CertificateCellMap.Map) : Prop :=
  ∀ cell,cell<2^bits → lookup records (pack bits 7 cell 7)=map cell

def Closed (bits : Nat) (map : CertificateCellMap.Map) : Prop :=
  ∀ cell value,cell<2^bits → map cell=some value → value<2^bits

def cellKey (width bits cell : Nat) := key width bits 7 cell 7
def action (width bits cell : Nat) (value : Option Nat) := edit width (cellKey width bits cell) value
def read (width bits cell : Nat) : Program width (Option Nat) :=
  .ask (.get (cellKey width bits cell)) 64 (fun a => .halt a 0)
def write (width bits cell : Nat) (value : Option Nat) : Program width Unit :=
  .ask (action width bits cell value) 64 (fun _ => .halt () 0)

theorem empty_rep (bits : Nat) : Rep bits [] (fun _ => none) := by intro cell hcell;rfl
theorem empty_closed (bits : Nat) : Closed bits (fun _ => none) := by intro cell value hcell he;cases he

theorem key_value {width : Nat} (bits cell : Nat) (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hc : cell<2^bits) :
    (cellKey width bits cell).val=pack bits 7 cell 7 := PaperWordKeys.key_value width 3 bits 7 cell 7 (by decide) hc hsize hw

theorem read_meaning {width : Nat} (bits cell : Nat) (records : List Entry) (map : CertificateCellMap.Map) (c : Cursor)
    (hm : Rep bits records map) (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hc : cell<2^bits) :
    meaning (read width bits cell) c records=⟨map cell,records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  simp only [read,meaning]
  change (⟨lookup records (cellKey width bits cell).val,records,PaperLinearPolicy.choose c records.length,64,1⟩ : View (Option Nat))=_
  rw [key_value bits cell hw hsize hc,hm cell hc]

theorem write_rep {width : Nat} (bits cell : Nat) (value : Option Nat) (records : List Entry) (map : CertificateCellMap.Map)
    (hm : Rep bits records map) (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hc : cell<2^bits)
    (hv : ∀ n,value=some n → n<2^bits) : Rep bits (after records (action width bits cell value)) (CertificateCellMap.put map cell value) := by
  have hb : ∀ n,value=some n → n<2^width := fun n he => Nat.lt_of_lt_of_le (hv n he) (Nat.pow_le_pow_right (by decide : 1≤2) (by omega))
  intro q hq
  rw [action,edit_lookup records (cellKey width bits cell) value hb,key_value bits cell hw hsize hc]
  by_cases he : q=cell
  · subst q;simp only [update,CertificateCellMap.put,ite_true]
  · have hk : pack bits 7 q 7≠pack bits 7 cell 7 := by
      intro heq;exact he (pack_injective bits 7 q 7 7 cell 7 hq hsize hc hsize heq).2.1
    rw [update_other _ _ _ _ hk]
    simpa only [CertificateCellMap.put,ite_eq_right he] using hm q hq

theorem write_closed (bits cell : Nat) (value : Option Nat) (map : CertificateCellMap.Map)
    (hc : Closed bits map) (hv : ∀ n,value=some n → n<2^bits) : Closed bits (CertificateCellMap.put map cell value) := by
  intro q n hq he
  by_cases h : q=cell
  · simp only [CertificateCellMap.put,ite_eq_left h] at he;exact hv n he
  · simp only [CertificateCellMap.put,ite_eq_right h] at he;exact hc q n hq he

theorem write_other {width : Nat} (bits cell : Nat) (value : Option Nat) (records : List Entry)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hc : cell<2^bits) (hv : ∀ n,value=some n → n<2^bits)
    (q : Nat) (hq : q≠pack bits 7 cell 7) : lookup (after records (action width bits cell value)) q=lookup records q := by
  have hb : ∀ n,value=some n → n<2^width := fun n he => Nat.lt_of_lt_of_le (hv n he) (Nat.pow_le_pow_right (by decide : 1≤2) (by omega))
  rw [action,edit_lookup records (cellKey width bits cell) value hb,key_value bits cell hw hsize hc]
  exact update_other _ _ _ _ hq

theorem write_node_frame {width : Nat} (bits cell : Nat) (value : Option Nat) (records : List Entry) (heap : CertificateHeap.Heap Nat)
    (hm : PaperCertificateWord.Rep bits records heap) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hc : cell<2^bits) (hv : ∀ n,value=some n → n<2^bits) :
    PaperCertificateWord.Rep bits (after records (action width bits cell value)) heap := by
  intro i f hi hf
  rw [write_other bits cell value records hw hsize hc hv _ (by
    intro he;have hh := pack_injective bits 7 i f 7 cell 7 hi (by omega) hc hsize he;omega)]
  exact hm i f hi hf

theorem node_frame (bits : Nat) (before after : List Entry) (map : CertificateCellMap.Map)
    (hm : Rep bits before map) (hsize : 7<2^bits) (hf : PaperCertificateWord.Frame bits before after) : Rep bits after map := by
  intro cell hc
  rw [hf _ (by
    rintro ⟨i,f,hi,hf,he⟩
    have hh := pack_injective bits 7 cell 7 7 i f hc hsize hi (by omega) he
    omega)]
  exact hm cell hc

theorem write_partition_frame {width : Nat} (bits cell : Nat) (value : Option Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (hm : PaperOuterWordModel.Rep bits records state)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hc : cell<2^bits) (hv : ∀ n,value=some n → n<2^bits) :
    PaperOuterWordModel.Rep bits (after records (action width bits cell value)) state := by
  have hk (tag owner slot : Nat) (ho : owner<2^bits) (hs : slot<2^bits) (ht : tag≠7) :=
    write_other bits cell value records hw hsize hc hv (pack bits tag owner slot)
      (pack_tag_ne bits tag owner slot 7 cell 7 ho hs hc hsize ht)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro dir v hv
    have ht : PaperIndexedWordModel.tag dir≠7 := by cases dir <;> decide
    rw [hk _ 1 v (by omega) hv ht]
    exact hm.members.links dir v hv
  · intro v hv
    rw [hk 6 0 v (Nat.two_pow_pos bits) hv (by decide)]
    exact hm.members.owner v hv
  · intro dir v hv
    have ht : PaperIndexedWordModel.tag dir≠7 := by cases dir <;> decide
    rw [hk _ 0 v (Nat.two_pow_pos bits) hv ht]
    exact hm.outer dir v hv

def hit (width bits source fresh next : Nat) : Program width Unit :=
  bind (write width bits source (some (next+1))) (fun _ => write width bits fresh (some next))

def pop (width bits source next : Nat) (empty : Bool) : Program width Unit :=
  write width bits source (if empty then none else some (next+1))

theorem hit_correct {width : Nat} (bits source fresh next : Nat) (records : List Entry) (map : CertificateCellMap.Map) (c : Cursor)
    (hm : Rep bits records map) (hc : Closed bits map) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : source<2^bits) (hf : fresh<2^bits) (hn : next+1<2^bits) :
    Rep bits (meaning (hit width bits source fresh next) c records).records (CertificateCellMap.hitMap map source fresh next) ∧
    Closed bits (CertificateCellMap.hitMap map source fresh next) ∧
    (meaning (hit width bits source fresh next) c records).words=128 ∧
    (meaning (hit width bits source fresh next) c records).calls=2 := by
  have hv1 : ∀ n,some (next+1)=some n → n<2^bits := by intro n he;cases he;exact hn
  have hv2 : ∀ n,some next=some n → n<2^bits := by intro n he;cases he;omega
  have h1 := write_rep bits source (some (next+1)) records map hm hw hsize hs hv1
  have h2 := write_rep bits fresh (some next) (after records (action width bits source (some (next+1))))
    (CertificateCellMap.put map source (some (next+1))) h1 hw hsize hf hv2
  have c1 := write_closed bits source (some (next+1)) map hc hv1
  have c2 := write_closed bits fresh (some next) _ c1 hv2
  simp only [hit,meaning_bind,write,meaning]
  exact ⟨h2,c2,True.intro,True.intro⟩

theorem pop_correct {width : Nat} (bits source next : Nat) (empty : Bool) (records : List Entry) (map : CertificateCellMap.Map) (c : Cursor)
    (hm : Rep bits records map) (hc : Closed bits map) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : source<2^bits) (hn : next+1<2^bits) :
    Rep bits (meaning (pop width bits source next empty) c records).records (CertificateCellMap.popMap map source next empty) ∧
    Closed bits (CertificateCellMap.popMap map source next empty) ∧
    (meaning (pop width bits source next empty) c records).words=64 ∧
    (meaning (pop width bits source next empty) c records).calls=1 := by
  have hv : ∀ n,(if empty then none else some (next+1))=some n → n<2^bits := by
    cases empty with
    | false => intro n he;have hh := Option.some.inj he;omega
    | true => intro n he;cases he
  exact ⟨write_rep bits source _ records map hm hw hsize hs hv,write_closed bits source _ map hc hv,rfl,rfl⟩

theorem hit_frames {width : Nat} (bits source fresh next : Nat) (records : List Entry) (heap : CertificateHeap.Heap Nat)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperCertificateWord.Rep bits records heap)
    (hp : PaperOuterWordModel.Rep bits records state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : source<2^bits) (hf : fresh<2^bits) (hn : next+1<2^bits) :
    PaperCertificateWord.Rep bits (meaning (hit width bits source fresh next) c records).records heap ∧
    PaperOuterWordModel.Rep bits (meaning (hit width bits source fresh next) c records).records state := by
  have hv1 : ∀ n,some (next+1)=some n → n<2^bits := by intro n he;cases he;exact hn
  have hv2 : ∀ n,some next=some n → n<2^bits := by intro n he;cases he;omega
  have n1 := write_node_frame bits source (some (next+1)) records heap hm hw hsize hs hv1
  have p1 := write_partition_frame bits source (some (next+1)) records state hp hw hsize hs hv1
  have n2 := write_node_frame bits fresh (some next) (after records (action width bits source (some (next+1)))) heap n1 hw hsize hf hv2
  have p2 := write_partition_frame bits fresh (some next) (after records (action width bits source (some (next+1)))) state p1 hw hsize hf hv2
  simp only [hit,meaning_bind,write,meaning]
  exact ⟨n2,p2⟩

theorem pop_frames {width : Nat} (bits source next : Nat) (empty : Bool) (records : List Entry) (heap : CertificateHeap.Heap Nat)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperCertificateWord.Rep bits records heap)
    (hp : PaperOuterWordModel.Rep bits records state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : source<2^bits) (hn : next+1<2^bits) :
    PaperCertificateWord.Rep bits (meaning (pop width bits source next empty) c records).records heap ∧
    PaperOuterWordModel.Rep bits (meaning (pop width bits source next empty) c records).records state := by
  have hv : ∀ n,(if empty then none else some (next+1))=some n → n<2^bits := by
    cases empty with
    | false => intro n he;have hh := Option.some.inj he;omega
    | true => intro n he;cases he
  exact ⟨write_node_frame bits source _ records heap hm hw hsize hs hv,
    write_partition_frame bits source _ records state hp hw hsize hs hv⟩

theorem read_mean {width : Nat} (bits cell : Nat) (records : List Entry) (map : CertificateCellMap.Map) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records map) (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hc : cell<2^bits)
    (hroom : records.length+2<2^(width-2)) :
    let p := read width bits cell
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 records ∧
      (run seed p (old seed)).value.1=map cell) ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤16777216*PaperAffineHash.samples width := by
  have hs := read_meaning bits cell records map c hm hw hsize hc
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (read width bits cell) old c records hdict hcursor (by rw [hs];change records.length+1<2^(width-2);omega)
  refine ⟨?_,?_⟩
  · intro seed;have h := ht.1 seed;rw [hs] at h;exact ⟨h.1,h.2.1⟩
  · have h := ht.2;rw [hs] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right (PaperAffineHash.samples width) (by omega : 64+262144*(1+1)≤16777216))

theorem write_mean {width : Nat} (bits cell : Nat) (value : Option Nat) (records : List Entry) (map : CertificateCellMap.Map) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records map) (hc : Closed bits map) (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hcell : cell<2^bits)
    (hv : ∀ n,value=some n → n<2^bits) (hroom : records.length+2<2^(width-2)) :
    let p := write width bits cell value
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records) ∧
    Rep bits spec.records (CertificateCellMap.put map cell value) ∧ Closed bits (CertificateCellMap.put map cell value) ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤16777216*PaperAffineHash.samples width := by
  have hcalls : (meaning (write width bits cell value) c records).calls=1 := rfl
  have hwords : (meaning (write width bits cell value) c records).words=64 := rfl
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (write width bits cell value) old c records hdict hcursor (by rw [hcalls];omega)
  refine ⟨fun seed => (ht.1 seed).1,write_rep bits cell value records map hm hw hsize hcell hv,write_closed bits cell value map hc hv,?_⟩
  have hb : (meaning (write width bits cell value) c records).words+262144*((meaning (write width bits cell value) c records).calls+1)≤16777216 := by rw [hwords,hcalls];omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem hit_mean {width : Nat} (bits source fresh next : Nat) (records : List Entry) (map : CertificateCellMap.Map) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records map) (hc : Closed bits map) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : source<2^bits) (hf : fresh<2^bits) (hn : next+1<2^bits) (hroom : records.length+2<2^(width-2)) :
    let p := hit width bits source fresh next
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records) ∧
    Rep bits spec.records (CertificateCellMap.hitMap map source fresh next) ∧ Closed bits (CertificateCellMap.hitMap map source fresh next) ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤16777216*PaperAffineHash.samples width := by
  have hp := hit_correct bits source fresh next records map c hm hc hw hsize hs hf hn
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (hit width bits source fresh next) old c records hdict hcursor (by rw [hp.2.2.2];exact hroom)
  refine ⟨fun seed => (ht.1 seed).1,hp.1,hp.2.1,?_⟩
  have hb : (meaning (hit width bits source fresh next) c records).words+262144*((meaning (hit width bits source fresh next) c records).calls+1)≤16777216 := by rw [hp.2.2.1,hp.2.2.2];omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem pop_mean {width : Nat} (bits source next : Nat) (empty : Bool) (records : List Entry) (map : CertificateCellMap.Map) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records map) (hc : Closed bits map) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : source<2^bits) (hn : next+1<2^bits) (hroom : records.length+2<2^(width-2)) :
    let p := pop width bits source next empty
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records) ∧
    Rep bits spec.records (CertificateCellMap.popMap map source next empty) ∧ Closed bits (CertificateCellMap.popMap map source next empty) ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤16777216*PaperAffineHash.samples width := by
  have hp := pop_correct bits source next empty records map c hm hc hw hsize hs hn
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (pop width bits source next empty) old c records hdict hcursor (by rw [hp.2.2.2];omega)
  refine ⟨fun seed => (ht.1 seed).1,hp.1,hp.2.1,?_⟩
  have hb : (meaning (pop width bits source next empty) c records).words+262144*((meaning (pop width bits source next empty) c records).calls+1)≤16777216 := by rw [hp.2.2.1,hp.2.2.2];omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperCellMapWord
