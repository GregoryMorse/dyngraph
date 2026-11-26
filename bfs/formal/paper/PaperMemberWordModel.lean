module
public import PaperIndexedWordFrame
public import PaperRecordingCells

@[expose] public section

namespace DynamicLexBFS.PaperMemberWordModel
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor PaperRequestProgram
open PaperIndexedWordTransport PaperIndexedWordFrame

def vertexCode (v : Nat) := encode (IndexedCells.member v)
def cellCode (c : Nat) := encode (IndexedCells.sentinel (α:=Nat) c)
def Vertex (bits v : Nat) : Prop := vertexCode v<2^bits
def Cell (bits c : Nat) : Prop := cellCode c<2^bits
def Outer (bits : Nat) (q : Nat) : Prop := Region bits 4 0 q ∨ Region bits 5 0 q

structure Rep (bits : Nat) (records : List Entry) (state : IndexedCells.State Nat) : Prop where
  links : PaperIndexedWordModel.Rep bits 1 none records (transport encode decode state.links)
  owner : ∀ v,v<2^bits → lookup records (pack bits 6 0 v)=state.owner v

structure Closed (bits : Nat) (state : IndexedCells.State Nat) : Prop where
  links : PaperIndexedWordModel.Closed bits (transport encode decode state.links)
  owners : ∀ v c,v<2^bits → state.owner v=some c → Cell bits c

def owned (state : IndexedCells.State Nat) (v : Nat) (value : Option Nat) : IndexedCells.State Nat :=
  ⟨state.links,IndexedOwners.put state.owner v value⟩
def linked (state : IndexedCells.State Nat) (links : IndexedLinks.Heap (IndexedCells.Address Nat)) : IndexedCells.State Nat :=
  ⟨links,state.owner⟩
def ownerKey (width bits v : Nat) := key width bits 6 0 v
def ownerAction (width bits v : Nat) (value : Option Nat) : Action width := edit width (ownerKey width bits v) value
def readOwner (width bits v : Nat) : Program width (Option Nat) := .ask (.get (ownerKey width bits v)) 0 (fun a => .halt a 0)
def writeOwner (width bits v : Nat) (value : Option Nat) : Program width Unit := .ask (ownerAction width bits v value) 0 (fun _ => .halt () 0)

theorem vertex_bound (bits v : Nat) (hv : Vertex bits v) : v<2^bits := by
  simp only [Vertex,vertexCode,IndexedCells.member,encode] at hv;omega
theorem cell_bound (bits c : Nat) (hc : Cell bits c) : c<2^bits := by
  simp only [Cell,cellCode,IndexedCells.sentinel,encode] at hc;omega

theorem empty_rep (bits : Nat) : Rep bits [] (IndexedCells.empty : IndexedCells.State Nat) := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [member_empty]
  exact PaperIndexedWordModel.empty_rep bits 1 none

theorem empty_closed (bits : Nat) : Closed bits (IndexedCells.empty : IndexedCells.State Nat) := by
  refine ⟨?_,?_⟩
  · rw [member_empty];exact PaperIndexedWordModel.empty_closed bits none (by intro n he;cases he)
  · intro v c hv he;cases he

theorem owned_closed (bits : Nat) (state : IndexedCells.State Nat) (v : Nat) (value : Option Nat)
    (hc : Closed bits state) (ht : ∀ c,value=some c → Cell bits c) : Closed bits (owned state v value) := by
  refine ⟨hc.links,?_⟩
  intro q c hq he
  by_cases hv : q=v
  · simp only [owned,IndexedOwners.put,ite_eq_left hv] at he;exact ht c he
  · simp only [owned,IndexedOwners.put,ite_eq_right hv] at he;exact hc.owners q c hq he

theorem owner_key_value {width : Nat} (bits v : Nat) (hw : 2*bits+3≤width) (hv : v<2^bits) :
    (ownerKey width bits v).val=pack bits 6 0 v :=
  PaperWordKeys.key_value width 3 bits 6 0 v (by decide) (Nat.two_pow_pos bits) hv hw

theorem owner_value_words {width : Nat} (bits : Nat) (value : Option Nat) (hw : 2*bits+3≤width)
    (ht : ∀ c,value=some c → Cell bits c) : ∀ c,value=some c → c<2^width := by
  intro c he
  exact Nat.lt_of_lt_of_le (cell_bound bits c (ht c he))
    (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width))

theorem read_meaning {width : Nat} (bits v : Nat) (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor)
    (hr : Rep bits records state) (hw : 2*bits+3≤width) (hv : Vertex bits v) :
    meaning (readOwner width bits v) c records=⟨state.owner v,records,PaperLinearPolicy.choose c records.length,0,1⟩ := by
  simp only [readOwner,meaning]
  change (⟨lookup records (ownerKey width bits v).val,records,PaperLinearPolicy.choose c records.length,0,1⟩ : View (Option Nat))=_
  rw [owner_key_value bits v hw (vertex_bound bits v hv),hr.owner v (vertex_bound bits v hv)]

theorem owner_write_rep {width : Nat} (bits v : Nat) (value : Option Nat) (records : List Entry) (state : IndexedCells.State Nat)
    (hm : Rep bits records state) (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : Vertex bits v)
    (ht : ∀ c,value=some c → Cell bits c) : Rep bits (after records (ownerAction width bits v value)) (owned state v value) := by
  have hval := owner_value_words bits value hw ht
  have hkey := owner_key_value bits v hw (vertex_bound bits v hv)
  refine ⟨?_,?_⟩
  · intro dir q hq
    rw [ownerAction,edit_lookup records (ownerKey width bits v) value hval,hkey]
    have hn : pack bits (PaperIndexedWordModel.tag dir) 1 q≠pack bits 6 0 v := by
      intro he
      have ht := pack_injective bits _ 1 q 6 0 v hrow hq (Nat.two_pow_pos bits) (vertex_bound bits v hv) he
      omega
    rw [update_other _ _ _ _ hn];exact hm.links dir q hq
  · intro q hq
    rw [ownerAction,edit_lookup records (ownerKey width bits v) value hval,hkey]
    by_cases he : q=v
    · subst q;simp only [update,owned,IndexedOwners.put,ite_true]
    · have hn : pack bits 6 0 q≠pack bits 6 0 v := by
        intro heq
        exact he (pack_injective bits 6 0 q 6 0 v (Nat.two_pow_pos bits) hq (Nat.two_pow_pos bits) (vertex_bound bits v hv) heq).2.2
      rw [update_other _ _ _ _ hn]
      simpa only [owned,IndexedOwners.put,ite_eq_right he] using hm.owner q hq

theorem owner_write_outer {width : Nat} (bits v : Nat) (value : Option Nat) (records : List Entry)
    (hw : 2*bits+3≤width) (hv : Vertex bits v) (ht : ∀ c,value=some c → Cell bits c) :
    Keeps (Outer bits) records (after records (ownerAction width bits v value)) := by
  intro q hq
  have hval := owner_value_words bits value hw ht
  rw [ownerAction,edit_lookup records (ownerKey width bits v) value hval q,owner_key_value bits v hw (vertex_bound bits v hv)]
  apply update_other
  intro he
  rcases hq with hq | hq
  · obtain ⟨u,hu,hqu⟩ := hq
    rw [hqu] at he
    exact (by decide : (4:Nat)≠6) (pack_injective bits 4 0 u 6 0 v (Nat.two_pow_pos bits) hu (Nat.two_pow_pos bits) (vertex_bound bits v hv) he).1
  · obtain ⟨u,hu,hqu⟩ := hq
    rw [hqu] at he
    exact (by decide : (5:Nat)≠6) (pack_injective bits 5 0 u 6 0 v (Nat.two_pow_pos bits) hu (Nat.two_pow_pos bits) (vertex_bound bits v hv) he).1

structure Words (width bits : Nat) (state : IndexedCells.State Nat) : Prop where
  links : PaperIndexedWordModel.WordDomain width bits 1 none (transport encode decode state.links)
  owner_keys : ∀ v,v<2^bits → pack bits 6 0 v<2^width
  owner_values : ∀ v c,v<2^bits → state.owner v=some c → c<2^width

theorem word_domain (width bits : Nat) (state : IndexedCells.State Nat) (hw : 2*bits+3≤width)
    (hrow : 1<2^bits) (hc : Closed bits state) : Words width bits state := by
  refine ⟨PaperIndexedWordModel.word_domain width bits 1 none _ hw hrow (by intro n he;cases he) hc.links,?_,?_⟩
  · intro v hv
    exact pack_bound width 3 bits 6 0 v (by decide) (Nat.two_pow_pos bits) hv hw
  · intro v c hv he
    exact Nat.lt_of_lt_of_le (cell_bound bits c (hc.owners v c hv he))
      (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width))

end DynamicLexBFS.PaperMemberWordModel
