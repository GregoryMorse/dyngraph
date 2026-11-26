module
public import PaperFrontWordCost

@[expose] public section

/-! Fixed-field certificate records in the mathematical word model.
The logical heap and row-edit lists are specifications, never runtime inputs
to dictionary execution. A record read/write performs seven real requests. -/
namespace DynamicLexBFS.PaperCertificateWord
open History CertificateHeap PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore
open PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter PaperIndexedWordFrame

structure Row where
  tag : Nat
  parent : Nat
  born : Nat
  payload : Nat
  stamp : Nat
  left : Nat
  right : Nat

def dataTag : Data Nat → Nat
  | .cell _ => 0 | .done _ _ => 1
  | .branch .root _ _ _ => 2 | .branch (.hit _) _ _ _ => 3 | .branch (.pop _) _ _ _ => 4

def dataPayload : Data Nat → Nat
  | .cell slot => slot | .done v _ => v
  | .branch .root _ _ _ => 0 | .branch (.hit v) _ _ _ => v | .branch (.pop v) _ _ _ => v

def dataStamp : Data Nat → Nat | .cell _ => 0 | .done _ t => t | .branch _ t _ _ => t
def dataLeft : Data Nat → Nat | .branch _ _ l _ => l | _ => 0
def dataRight : Data Nat → Nat | .branch _ _ _ r => r | _ => 0

def row (node : Node Nat) : Row :=
  ⟨dataTag node.data,node.parent,node.born,dataPayload node.data,dataStamp node.data,dataLeft node.data,dataRight node.data⟩

def field (r : Row) : Nat → Nat
  | 0 => r.tag | 1 => r.parent | 2 => r.born | 3 => r.payload
  | 4 => r.stamp | 5 => r.left | 6 => r.right | _ => 0

def column (node : Option (Node Nat)) (f : Nat) : Option Nat := node.map (fun n => field (row n) f)

def decode (tag parent born payload stamp left right : Option Nat) : Option (Node Nat) :=
  match tag with
  | none => none
  | some t =>
    match t with
    | 0 => some ⟨parent.getD 0,born.getD 0,.cell (payload.getD 0)⟩
    | 1 => some ⟨parent.getD 0,born.getD 0,.done (payload.getD 0) (stamp.getD 0)⟩
    | 2 => some ⟨parent.getD 0,born.getD 0,.branch .root (stamp.getD 0) (left.getD 0) (right.getD 0)⟩
    | 3 => some ⟨parent.getD 0,born.getD 0,.branch (.hit (payload.getD 0)) (stamp.getD 0) (left.getD 0) (right.getD 0)⟩
    | 4 => some ⟨parent.getD 0,born.getD 0,.branch (.pop (payload.getD 0)) (stamp.getD 0) (left.getD 0) (right.getD 0)⟩
    | _ => none

theorem decode_columns (node : Option (Node Nat)) :
    decode (column node 0) (column node 1) (column node 2) (column node 3)
      (column node 4) (column node 5) (column node 6)=node := by
  cases node with
  | none => rfl
  | some n =>
    rcases n with ⟨parent,born,data⟩
    cases data with
    | cell slot => rfl
    | done v t => rfl
    | branch kind t l r => cases kind <;> rfl

def Bound (bits : Nat) (r : Row) : Prop :=
  r.tag<2^bits ∧ r.parent<2^bits ∧ r.born<2^bits ∧ r.payload<2^bits ∧
    r.stamp<2^bits ∧ r.left<2^bits ∧ r.right<2^bits

def DataBound (bits : Nat) (data : Data Nat) := Bound bits (row ⟨0,0,data⟩)
def Closed (bits : Nat) (heap : Heap Nat) : Prop :=
  ∀ i node,i<2^bits → heap i=some node → Bound bits (row node)

theorem field_bound (bits : Nat) (r : Row) (f : Nat) (hr : Bound bits r) (hf : f<7) : field r f<2^bits := by
  have hc : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr.1
  · exact hr.2.1
  · exact hr.2.2.1
  · exact hr.2.2.2.1
  · exact hr.2.2.2.2.1
  · exact hr.2.2.2.2.2.1
  · exact hr.2.2.2.2.2.2

theorem make_bound (bits parent born : Nat) (data : Data Nat)
    (hp : parent<2^bits) (hb : born<2^bits) (hd : DataBound bits data) : Bound bits (row ⟨parent,born,data⟩) :=
  ⟨hd.1,hp,hb,hd.2.2.2⟩

def KindBound (bits : Nat) : Kind Nat → Prop | .root => True | .hit v | .pop v => v<2^bits
def ChildBound (bits : Nat) : CertificateRecord.Child Nat → Prop
  | .cell c => c<2^bits | .done v t => v<2^bits ∧ t<2^bits

theorem child_bound (bits : Nat) (child : CertificateRecord.Child Nat) (hsize : 7≤2^bits) (hc : ChildBound bits child) :
    DataBound bits (CertificateRecord.childData child) := by
  cases child with
  | cell c => change 0<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ c<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ 0<2^bits;change c<2^bits at hc;omega
  | done v t => change 1<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ v<2^bits ∧ t<2^bits ∧ 0<2^bits ∧ 0<2^bits;change v<2^bits ∧ t<2^bits at hc;omega

theorem branch_bound (bits : Nat) (kind : Kind Nat) (time left right : Nat) (hsize : 7≤2^bits)
    (hk : KindBound bits kind) (ht : time<2^bits) (hl : left<2^bits) (hr : right<2^bits) :
    DataBound bits (.branch kind time left right) := by
  cases kind with
  | root => change 2<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ time<2^bits ∧ left<2^bits ∧ right<2^bits;omega
  | hit v => change 3<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ v<2^bits ∧ time<2^bits ∧ left<2^bits ∧ right<2^bits;change v<2^bits at hk;omega
  | pop v => change 4<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ v<2^bits ∧ time<2^bits ∧ left<2^bits ∧ right<2^bits;change v<2^bits at hk;omega

theorem empty_closed (bits : Nat) : Closed bits (fun _ => none) := by intro i n hi he;cases he

theorem write_closed (bits : Nat) (heap : Heap Nat) (i : Nat) (value : Option (Node Nat))
    (hc : Closed bits heap) (hv : ∀ n,value=some n → Bound bits (row n)) : Closed bits (CertificateHeap.write heap i value) := by
  intro q n hq he
  by_cases h : q=i
  · simp only [CertificateHeap.write,ite_eq_left h] at he;exact hv n he
  · simp only [CertificateHeap.write,ite_eq_right h] at he;exact hc q n hq he

def Rep (bits : Nat) (records : List Entry) (heap : Heap Nat) : Prop :=
  ∀ i f,i<2^bits → f<7 → lookup records (pack bits 7 i f)=column (heap i) f

def NodeKey (bits q : Nat) : Prop := ∃ i f,i<2^bits ∧ f<7 ∧ q=pack bits 7 i f
def Frame (bits : Nat) (before after : List Entry) := Keeps (fun q => ¬NodeKey bits q) before after

theorem empty_rep (bits : Nat) : Rep bits [] (fun _ => none) := by intro i f hi hf;rfl

theorem old_tag_disjoint (bits tag owner slot : Nat) (hsize : 7≤2^bits) (ho : owner<2^bits) (hs : slot<2^bits) (ht : tag≠7) :
    ¬NodeKey bits (pack bits tag owner slot) := by
  rintro ⟨i,f,hi,hf,he⟩
  have hfb : f<2^bits := Nat.lt_of_lt_of_le hf (by omega : 7≤2^bits)
  exact ht (pack_injective bits tag owner slot 7 i f ho hs hi hfb he).1

def nodeKey (width bits i f : Nat) := key width bits 7 i f
def action (width bits i f : Nat) (value : Option (Node Nat)) := edit width (nodeKey width bits i f) (column value f)
def getField (width bits i f : Nat) : Program width (Option Nat) :=
  .ask (.get (nodeKey width bits i f)) 64 (fun a => .halt a 0)
def putField (width bits i f : Nat) (value : Option (Node Nat)) : Program width Unit :=
  .ask (action width bits i f value) 64 (fun _ => .halt () 0)

theorem key_value {width : Nat} (bits i f : Nat) (hw : 2*bits+3≤width) (hi : i<2^bits) (hf : f<2^bits) :
    (nodeKey width bits i f).val=pack bits 7 i f := PaperWordKeys.key_value width 3 bits 7 i f (by decide) hi hf hw

theorem column_word_bound {width : Nat} (bits f : Nat) (value : Option (Node Nat)) (hw : bits≤width) (hf : f<7)
    (hv : ∀ n,value=some n → Bound bits (row n)) : ∀ v,column value f=some v → v<2^width := by
  intro v he
  cases value with
  | none => cases he
  | some n =>
    have hb := field_bound bits (row n) f (hv n rfl) hf
    have heq : field (row n) f=v := Option.some.inj he
    exact Nat.lt_of_lt_of_le (heq ▸ hb) (Nat.pow_le_pow_right (by decide : 1≤2) hw)

theorem get_meaning {width : Nat} (bits i f : Nat) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (hm : Rep bits records heap) (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits) (hf : f<7) :
    meaning (getField width bits i f) c records=
      ⟨column (heap i) f,records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  simp only [getField,meaning]
  change (⟨lookup records (nodeKey width bits i f).val,records,PaperLinearPolicy.choose c records.length,64,1⟩ : View (Option Nat))=_
  rw [key_value bits i f hw hi (by omega),hm i f hi hf]

def writeFrom (width bits i : Nat) (value : Option (Node Nat)) : Nat → Program width Unit
  | 0 => .halt () 0
  | n+1 => bind (putField width bits i n value) (fun _ => writeFrom width bits i value n)

def rowsFrom (width bits i : Nat) (value : Option (Node Nat)) : Nat → List Entry → List Entry
  | 0,records => records
  | n+1,records => rowsFrom width bits i value n (after records (action width bits i n value))

theorem write_meaning (width bits i n : Nat) (value : Option (Node Nat)) (records : List Entry) (c : Cursor) :
    (meaning (writeFrom width bits i value n) c records).records=rowsFrom width bits i value n records ∧
    (meaning (writeFrom width bits i value n) c records).words=64*n ∧
    (meaning (writeFrom width bits i value n) c records).calls=n := by
  induction n generalizing records c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [writeFrom,meaning_bind,putField,meaning,rowsFrom]
    have ht := ih (after records (action width bits i n value)) (PaperLinearPolicy.choose c (after records (action width bits i n value)).length)
    exact ⟨ht.1,by rw [ht.2.1];omega,by rw [ht.2.2];omega⟩

theorem rows_lookup {width : Nat} (bits i n : Nat) (value : Option (Node Nat)) (records : List Entry)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits) (hn : n≤7)
    (hv : ∀ node,value=some node → Bound bits (row node)) (q f : Nat) (hq : q<2^bits) (hf : f<7) :
    lookup (rowsFrom width bits i value n records) (pack bits 7 q f)=
      if q=i ∧ f<n then column value f else lookup records (pack bits 7 q f) := by
  induction n generalizing records with
  | zero => simp only [rowsFrom,Nat.not_lt_zero,and_false,ite_false]
  | succ n ih =>
    rw [rowsFrom,ih _ (by omega)]
    rw [action,edit_lookup records (nodeKey width bits i n) (column value n)
      (column_word_bound bits n value (by omega) (by omega) hv),key_value bits i n hw hi (by omega)]
    by_cases hsmall : q=i ∧ f<n
    · rw [ite_eq_left hsmall,ite_eq_left (show q=i ∧ f<n+1 by omega)]
    · rw [ite_eq_right hsmall]
      by_cases he : q=i ∧ f=n
      · rw [ite_eq_left (show q=i ∧ f<n+1 from ⟨he.1,by omega⟩)]
        obtain ⟨rfl,rfl⟩ := he
        simp only [update,ite_true]
      · have hk : pack bits 7 q f≠pack bits 7 i n := by
          intro heq
          have h := pack_injective bits 7 q f 7 i n hq (by omega) hi (by omega) heq
          exact he ⟨h.2.1,h.2.2⟩
        rw [update_other _ _ _ _ hk,ite_eq_right (show ¬(q=i ∧ f<n+1) by omega)]

theorem write_rep {width : Nat} (bits i : Nat) (value : Option (Node Nat)) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (hm : Rep bits records heap) (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits)
    (hv : ∀ n,value=some n → Bound bits (row n)) :
    Rep bits (meaning (writeFrom width bits i value 7) c records).records (CertificateHeap.write heap i value) := by
  rw [(write_meaning width bits i 7 value records c).1]
  intro q f hq hf
  rw [rows_lookup bits i 7 value records hw hsize hi (by decide) hv q f hq hf]
  by_cases he : q=i
  · rw [ite_eq_left ⟨he,hf⟩]
    simp only [CertificateHeap.write,ite_eq_left he]
  · rw [ite_eq_right (show ¬(q=i ∧ f<7) from fun h => he h.1)]
    simpa only [CertificateHeap.write,ite_eq_right he] using hm q f hq hf

def advance : Nat → Cursor → Nat → Cursor
  | 0,c,_ => c
  | n+1,c,count => advance n (PaperLinearPolicy.choose c count) count

def read (width bits i : Nat) : Program width (Option (Node Nat)) :=
  bind (getField width bits i 0) (fun tag => bind (getField width bits i 1) (fun parent =>
    bind (getField width bits i 2) (fun born => bind (getField width bits i 3) (fun payload =>
      bind (getField width bits i 4) (fun stamp => bind (getField width bits i 5) (fun left =>
        bind (getField width bits i 6) (fun right => .halt (decode tag parent born payload stamp left right) 0)))))))

theorem read_meaning {width : Nat} (bits i : Nat) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (hm : Rep bits records heap) (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits) :
    meaning (read width bits i) c records=⟨heap i,records,advance 7 c records.length,448,7⟩ := by
  have hg (f : Nat) (hf : f<7) (cursor : Cursor) := get_meaning bits i f records heap cursor hm hw hsize hi hf
  simp only [read,meaning_bind,hg 0 (by decide),hg 1 (by decide),hg 2 (by decide),hg 3 (by decide),
    hg 4 (by decide),hg 5 (by decide),hg 6 (by decide),meaning,decode_columns,advance] <;> rfl

theorem rows_frame {width : Nat} (bits i n : Nat) (value : Option (Node Nat)) (records : List Entry)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits) (hn : n≤7)
    (hv : ∀ node,value=some node → Bound bits (row node)) : Frame bits records (rowsFrom width bits i value n records) := by
  induction n generalizing records with
  | zero => exact keeps_refl _ _
  | succ n ih =>
    have ht := ih (after records (action width bits i n value)) (by omega)
    apply keeps_trans _ records (after records (action width bits i n value)) _ ?_ ht
    intro q hq
    rw [action,edit_lookup records (nodeKey width bits i n) (column value n)
      (column_word_bound bits n value (by omega) (by omega) hv),key_value bits i n hw hi (by omega)]
    apply update_other
    intro he
    exact hq ⟨i,n,hi,by omega,he⟩

theorem write_frame {width : Nat} (bits i : Nat) (value : Option (Node Nat)) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits)
    (hv : ∀ n,value=some n → Bound bits (row n)) :
    Frame bits records (meaning (writeFrom width bits i value 7) c records).records := by
  rw [(write_meaning width bits i 7 value records c).1]
  exact rows_frame bits i 7 value records hw hsize hi (by decide) hv

theorem write_correct {width : Nat} (bits i : Nat) (value : Option (Node Nat)) (records : List Entry) (heap : Heap Nat) (c : Cursor)
    (hm : Rep bits records heap) (hc : Closed bits heap) (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (hi : i<2^bits)
    (hv : ∀ n,value=some n → Bound bits (row n)) :
    Rep bits (meaning (writeFrom width bits i value 7) c records).records (CertificateHeap.write heap i value) ∧
    Closed bits (CertificateHeap.write heap i value) ∧
    (meaning (writeFrom width bits i value 7) c records).words=448 ∧
    (meaning (writeFrom width bits i value 7) c records).calls=7 ∧
    Frame bits records (meaning (writeFrom width bits i value 7) c records).records :=
  ⟨write_rep bits i value records heap c hm hw hsize hi hv,write_closed bits heap i value hc hv,
    (write_meaning width bits i 7 value records c).2.1,(write_meaning width bits i 7 value records c).2.2,
    write_frame bits i value records c hw hsize hi hv⟩

theorem frame_partition (bits : Nat) (before after : List Entry) (state : IndexedRefinement.State Nat)
    (hsize : 7≤2^bits) (hm : PaperOuterWordModel.Rep bits before state) (hf : Frame bits before after) :
    PaperOuterWordModel.Rep bits after state := by
  have hk (tag owner slot : Nat) (ho : owner<2^bits) (hs : slot<2^bits) (ht : tag≠7) :=
    hf (pack bits tag owner slot) (old_tag_disjoint bits tag owner slot hsize ho hs ht)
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

def fork (width bits next target : Nat) (kind : Kind Nat) (time : Nat) (left right : CertificateRecord.Child Nat) : Program width Nat :=
  charge 64 (bind (read width bits target) (fun old =>
    match old with
    | none => .halt next 0
    | some old => charge 64 (
      bind (writeFrom width bits next (some ⟨target,time,CertificateRecord.childData left⟩) 7) (fun _ =>
        bind (writeFrom width bits (next+1) (some ⟨target,time,CertificateRecord.childData right⟩) 7) (fun _ =>
          bind (writeFrom width bits target (some ⟨old.parent,old.born,.branch kind time next (next+1)⟩) 7)
            (fun _ => .halt (next+2) 0))))))

def replaceData (width bits next target : Nat) (data : Data Nat) : Program width Nat :=
  charge 64 (bind (read width bits target) (fun old =>
    match old with
    | none => .halt next 0
    | some old => bind (writeFrom width bits target (some ⟨old.parent,old.born,data⟩) 7) (fun _ => .halt next 0)))

def certificatePop (width bits next target source v time : Nat) (empty : Bool) : Program width Nat :=
  charge 64 (if empty then replaceData width bits next target (.done v time)
    else fork width bits next target (.pop v) time (.done v time) (.cell source))

structure Matches (bits : Nat) (before : List Entry) (view : View Nat) (out : Result (CertificateRecord.State Nat)) : Prop where
  represented : Rep bits view.records out.value.heap
  closed : Closed bits out.value.heap
  answer : view.answer=out.value.next
  counter : out.value.next<2^bits
  words : view.words=out.words+448*out.requests
  calls : view.calls=7*out.requests
  frame : Frame bits before view.records

theorem fork_correct {width : Nat} (bits target : Nat) (kind : Kind Nat) (time : Nat) (left right : CertificateRecord.Child Nat)
    (records : List Entry) (state : CertificateRecord.State Nat) (c : Cursor)
    (hm : Rep bits records state.heap) (hc : Closed bits state.heap) (hw : 2*bits+3≤width) (hsize : 7≤2^bits)
    (htarget : target<2^bits) (hnext : state.next+2<2^bits) (htime : time<2^bits)
    (hkind : KindBound bits kind) (hl : ChildBound bits left) (hr : ChildBound bits right) :
    Matches bits records (meaning (fork width bits state.next target kind time left right) c records)
      (PaperRecordingStep.fork state target kind time left right) := by
  have hread := read_meaning bits target records state.heap c hm hw hsize htarget
  simp only [fork,meaning_charge,meaning_bind,hread]
  cases ho : state.heap target with
  | none =>
    simp only [ho,meaning,PaperRecordingStep.fork]
    exact ⟨hm,hc,rfl,by change state.next<2^bits;omega,rfl,rfl,keeps_refl _ _⟩
  | some old =>
    have hold := hc target old htarget ho
    let one : Node Nat := ⟨target,time,CertificateRecord.childData left⟩
    let two : Node Nat := ⟨target,time,CertificateRecord.childData right⟩
    let root : Node Nat := ⟨old.parent,old.born,.branch kind time state.next (state.next+1)⟩
    have h1 : Bound bits (row one) := make_bound bits target time _ htarget htime (child_bound bits left hsize hl)
    have h2 : Bound bits (row two) := make_bound bits target time _ htarget htime (child_bound bits right hsize hr)
    have h3 : Bound bits (row root) := make_bound bits old.parent old.born _ hold.2.1 hold.2.2.1
      (branch_bound bits kind time state.next (state.next+1) hsize hkind htime (by omega) (by omega))
    let a := meaning (writeFrom width bits state.next (some one) 7) (advance 7 c records.length) records
    have ha := write_correct bits state.next (some one) records state.heap (advance 7 c records.length) hm hc hw hsize
      (by omega) (by intro n he;cases he;exact h1)
    let b := meaning (writeFrom width bits (state.next+1) (some two) 7) a.cursor a.records
    have hb := write_correct bits (state.next+1) (some two) a.records (CertificateHeap.write state.heap state.next (some one))
      a.cursor ha.1 ha.2.1 hw hsize (by omega) (by intro n he;cases he;exact h2)
    have hd := write_correct bits target (some root) b.records
      (CertificateHeap.write (CertificateHeap.write state.heap state.next (some one)) (state.next+1) (some two))
      b.cursor hb.1 hb.2.1 hw hsize htarget (by intro n he;cases he;exact h3)
    let d := meaning (writeFrom width bits target (some root) 7) b.cursor b.records
    simp only [meaning_charge,meaning_bind,meaning,PaperRecordingStep.fork,ho]
    refine ⟨hd.1,hd.2.1,rfl,by omega,?_,?_,keeps_trans _ records a.records _ ha.2.2.2.2 (keeps_trans _ a.records b.records _ hb.2.2.2.2 hd.2.2.2.2)⟩
    · change 448+(a.words+(b.words+(d.words+0))+64)+64=128+448*4
      rw [ha.2.2.1,hb.2.2.1,hd.2.2.1]
    · change 7+(a.calls+(b.calls+(d.calls+0)))=7*4
      rw [ha.2.2.2.1,hb.2.2.2.1,hd.2.2.2.1]

theorem replace_correct {width : Nat} (bits target : Nat) (data : Data Nat) (records : List Entry)
    (state : CertificateRecord.State Nat) (c : Cursor) (hm : Rep bits records state.heap) (hc : Closed bits state.heap)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (htarget : target<2^bits) (hnext : state.next<2^bits) (hdata : DataBound bits data) :
    Matches bits records (meaning (replaceData width bits state.next target data) c records) (PaperRecordingStep.replaceData state target data) := by
  have hread := read_meaning bits target records state.heap c hm hw hsize htarget
  simp only [replaceData,meaning_charge,meaning_bind,hread]
  cases ho : state.heap target with
  | none =>
    simp only [ho,meaning,PaperRecordingStep.replaceData]
    exact ⟨hm,hc,rfl,hnext,rfl,rfl,keeps_refl _ _⟩
  | some old =>
    have hold := hc target old htarget ho
    have hb := make_bound bits old.parent old.born data hold.2.1 hold.2.2.1 hdata
    have hwritten := write_correct bits target (some ⟨old.parent,old.born,data⟩) records state.heap (advance 7 c records.length)
      hm hc hw hsize htarget (by intro n he;cases he;exact hb)
    simp only [meaning_bind,meaning,PaperRecordingStep.replaceData,ho]
    refine ⟨hwritten.1,hwritten.2.1,rfl,hnext,?_,?_,hwritten.2.2.2.2⟩
    · rw [hwritten.2.2.1];rfl
    · rw [hwritten.2.2.2.1];rfl

theorem pop_correct {width : Nat} (bits target source v time : Nat) (empty : Bool) (records : List Entry)
    (state : CertificateRecord.State Nat) (c : Cursor) (hm : Rep bits records state.heap) (hc : Closed bits state.heap)
    (hw : 2*bits+3≤width) (hsize : 7≤2^bits) (htarget : target<2^bits) (hnext : state.next+2<2^bits)
    (hsource : source<2^bits) (hv : v<2^bits) (htime : time<2^bits) :
    Matches bits records (meaning (certificatePop width bits state.next target source v time empty) c records)
      (PaperRecordingStep.certificatePop state target source v time empty) := by
  have hdone := child_bound bits (.done v time) hsize (show ChildBound bits (.done v time) from ⟨hv,htime⟩)
  cases empty with
  | false =>
    have hs := fork_correct bits target (.pop v) time (.done v time) (.cell source) records state c hm hc hw hsize
      htarget hnext htime hv ⟨hv,htime⟩ hsource
    simp only [certificatePop,Bool.false_eq_true,ite_false,meaning_charge,PaperRecordingStep.certificatePop]
    refine ⟨hs.represented,hs.closed,hs.answer,hs.counter,?_,hs.calls,hs.frame⟩
    rw [hs.words]
    dsimp only
    omega
  | true =>
    have hs := replace_correct bits target (.done v time) records state c hm hc hw hsize htarget (by omega) hdone
    simp only [certificatePop,ite_true,meaning_charge,PaperRecordingStep.certificatePop]
    refine ⟨hs.represented,hs.closed,hs.answer,hs.counter,?_,hs.calls,hs.frame⟩
    rw [hs.words]
    dsimp only
    omega

theorem source_bounds (state : CertificateRecord.State Nat) (target : Nat) (kind : Kind Nat) (time : Nat)
    (left right : CertificateRecord.Child Nat) (data : Data Nat) (source v : Nat) (empty : Bool) :
    (PaperRecordingStep.fork state target kind time left right).words≤256 ∧
    (PaperRecordingStep.fork state target kind time left right).requests≤4 ∧
    (PaperRecordingStep.replaceData state target data).words≤256 ∧
    (PaperRecordingStep.replaceData state target data).requests≤4 ∧
    (PaperRecordingStep.certificatePop state target source v time empty).words≤256 ∧
    (PaperRecordingStep.certificatePop state target source v time empty).requests≤4 := by
  cases ho : state.heap target <;> cases empty <;>
    simp [PaperRecordingStep.fork,PaperRecordingStep.replaceData,PaperRecordingStep.certificatePop,ho]

theorem correct_mean {width : Nat} (bits : Nat) (p : Program width Nat) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State) (out : Result (CertificateRecord.State Nat))
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Matches bits records (meaning p c records) out) (hw : 2*bits+3≤width)
    (hwords : out.words≤256) (hcalls : out.requests≤4) (hroom : records.length+28<2^(width-2)) :
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=out.value.next) ∧ Rep bits spec.records out.value.heap ∧
    Closed bits out.value.heap ∧ out.value.next<2^bits ∧ Frame bits records spec.records ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤16777216*PaperAffineHash.samples width := by
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) p old c records hdict hcursor (by rw [hm.calls];omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hm.answer⟩,hm.represented,hm.closed,hm.counter,hm.frame,?_⟩
  have hb : (meaning p c records).words+262144*((meaning p c records).calls+1)≤16777216 := by rw [hm.words,hm.calls];omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

theorem fork_correct_mean {width : Nat} (bits target : Nat) (kind : Kind Nat) (time : Nat) (left right : CertificateRecord.Child Nat)
    (records : List Entry) (state : CertificateRecord.State Nat) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state.heap) (hc : Closed bits state.heap) (hw : 2*bits+3≤width) (hsize : 7≤2^bits)
    (htarget : target<2^bits) (hnext : state.next+2<2^bits) (htime : time<2^bits)
    (hkind : KindBound bits kind) (hl : ChildBound bits left) (hr : ChildBound bits right)
    (hroom : records.length+28<2^(width-2)) :
    let p := fork width bits state.next target kind time left right
    let spec := meaning p c records
    let out := PaperRecordingStep.fork state target kind time left right
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=out.value.next) ∧ Rep bits spec.records out.value.heap ∧
    Closed bits out.value.heap ∧ out.value.next<2^bits ∧ Frame bits records spec.records ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤16777216*PaperAffineHash.samples width := by
  have hb := source_bounds state target kind time left right (.cell 0) 0 0 false
  exact correct_mean bits _ records c old _ hdict hcursor
    (fork_correct bits target kind time left right records state c hm hc hw hsize htarget hnext htime hkind hl hr)
    hw hb.1 hb.2.1 hroom

theorem replace_correct_mean {width : Nat} (bits target : Nat) (data : Data Nat) (records : List Entry)
    (state : CertificateRecord.State Nat) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state.heap) (hc : Closed bits state.heap) (hw : 2*bits+3≤width) (hsize : 7≤2^bits)
    (htarget : target<2^bits) (hnext : state.next<2^bits) (hdata : DataBound bits data)
    (hroom : records.length+28<2^(width-2)) :
    let p := replaceData width bits state.next target data
    let spec := meaning p c records
    let out := PaperRecordingStep.replaceData state target data
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=out.value.next) ∧ Rep bits spec.records out.value.heap ∧
    Closed bits out.value.heap ∧ out.value.next<2^bits ∧ Frame bits records spec.records ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤16777216*PaperAffineHash.samples width := by
  have hb := source_bounds state target .root 0 (.cell 0) (.cell 0) data 0 0 false
  exact correct_mean bits _ records c old _ hdict hcursor
    (replace_correct bits target data records state c hm hc hw hsize htarget hnext hdata)
    hw hb.2.2.1 hb.2.2.2.1 hroom

theorem pop_correct_mean {width : Nat} (bits target source v time : Nat) (empty : Bool) (records : List Entry)
    (state : CertificateRecord.State Nat) (c : Cursor) (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hcursor : ∀ seed,(old seed).cursor=c)
    (hm : Rep bits records state.heap) (hc : Closed bits state.heap) (hw : 2*bits+3≤width) (hsize : 7≤2^bits)
    (htarget : target<2^bits) (hnext : state.next+2<2^bits) (hsource : source<2^bits) (hv : v<2^bits) (htime : time<2^bits)
    (hroom : records.length+28<2^(width-2)) :
    let p := certificatePop width bits state.next target source v time empty
    let spec := meaning p c records
    let out := PaperRecordingStep.certificatePop state target source v time empty
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=out.value.next) ∧ Rep bits spec.records out.value.heap ∧
    Closed bits out.value.heap ∧ out.value.next<2^bits ∧ Frame bits records spec.records ∧
    PaperAffineHash.mean (fun seed => units (run seed p (old seed)))≤16777216*PaperAffineHash.samples width := by
  have hb := source_bounds state target .root time (.cell 0) (.cell 0) (.cell 0) source v empty
  exact correct_mean bits _ records c old _ hdict hcursor
    (pop_correct bits target source v time empty records state c hm hc hw hsize htarget hnext hsource hv htime)
    hw hb.2.2.2.2.1 hb.2.2.2.2.2 hroom

end DynamicLexBFS.PaperCertificateWord
