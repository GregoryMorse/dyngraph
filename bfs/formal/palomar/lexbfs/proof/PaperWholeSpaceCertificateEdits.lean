module
public import PaperWholeSpaceCertificateKeys
public import PaperMachineFrame
public import PaperMemberWordProgram
public import PaperOuterWordModel

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. The actual indexed list and
certificate writes preserve the absence of unclassified keys. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperWordKeys PaperWordStore
open PaperRequestProgram PaperRequestBind PaperIndexedWordFrame
open PaperMemberWordModel PaperMemberWordLinks PaperIndexedWordTransport

def CertificateFrame (bits : Nat) (before after : List Entry) : Prop :=
  Keeps (fun q => ¬ CertificateKey bits q) before after

theorem certificate_frame_refl (bits : Nat) (records : List Entry) :
    CertificateFrame bits records records := fun _ _ => rfl

theorem member_key (bits : Nat) (back : Bool) (address : Nat) (bound : address<2^bits) :
    CertificateKey bits (pack bits (PaperIndexedWordModel.tag back) 1 address) :=
  Or.inl (Or.inr (Or.inl ⟨back,address,bound,rfl⟩))

theorem outer_key (bits : Nat) (back : Bool) (address : Nat) (bound : address<2^bits) :
    CertificateKey bits (pack bits (PaperIndexedWordModel.tag back) 0 address) :=
  Or.inl (Or.inl (Or.inr ⟨back,address,bound,rfl⟩))

theorem tagged_certificate (bits q : Nat) (tagged : PaperMachineFrame.Tagged bits q) :
    CertificateKey bits q :=
  Or.inl (Or.inl (Or.inl tagged))

theorem node_domain (bits : Nat) (before after : List Entry) (size : 7<2^bits)
    (h : PaperCertificateWord.Frame bits before after) : CertificateFrame bits before after := by
  intro q outside
  apply h q
  rintro ⟨node,field,hn,hf,rfl⟩
  exact outside (tagged_certificate bits _ ⟨node,field,hn,by omega,rfl⟩)

theorem map_domain {width : Nat} (bits cell : Nat) (value : Option Nat)
    (records : List Entry) (c : Cursor) (hw : 2*bits+3≤width) (size : 7<2^bits)
    (hc : cell<2^bits) (hv : ∀ n, value=some n → n<2^bits) :
    CertificateFrame bits records (meaning (PaperCellMapWord.write width bits cell value) c records).records := by
  intro q outside
  exact PaperCellMapWord.write_other bits cell value records hw size hc hv q
    (fun eq => outside (tagged_certificate bits q ⟨cell,7,hc,size,eq⟩))

theorem owner_domain {width : Nat} (bits v : Nat) (value : Option Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (hv : Vertex bits v) (valueFits : ∀ n,value=some n → Cell bits n) :
    CertificateFrame bits records (meaning (writeOwner width bits v value) c records).records := by
  change CertificateFrame bits records (after records (ownerAction width bits v value))
  intro q outside
  have bound := vertex_bound bits v hv
  rw [ownerAction,edit_lookup records (ownerKey width bits v) value (owner_value_words bits value hw valueFits),
    owner_key_value bits v hw bound]
  apply update_other
  intro eq
  exact outside (Or.inl (Or.inr (Or.inr ⟨v,bound,eq⟩)))

theorem member_domain {width : Nat} (bits : Nat) (op : PaperIndexedWordCost.Op)
    (a b : IndexedCells.Address Nat) (v : Nat) (value : Option Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (ha : encode a<2^bits) (hb : encode b<2^bits)
    (hv : Vertex bits v) (valueFits : ∀ n,value=some n → Cell bits n) :
    CertificateFrame bits records
      (meaning (PaperMemberWordProgram.edited width bits op (encode a) (encode b) v value) c records).records := by
  let view := meaning (linksProgram width bits op (encode a) (encode b)) c records
  have first : CertificateFrame bits records view.records :=
    program_keeps bits 1 none op (encode a) (encode b) records (transport encode decode state.links)
      c _ hm.links hc.links hw row ha hb (fun back address h outside => outside (member_key bits back address h))
  have last := owner_domain bits v value view.records view.cursor hw hv valueFits
  rw [PaperMemberWordProgram.edited,meaning_bind]
  exact keeps_trans (fun q => ¬ CertificateKey bits q) records view.records _ first last

theorem outer_domain {width : Nat} (bits a b : Nat) (op : PaperIndexedWordCost.Op) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (c : Cursor) (hm : PaperIndexedWordModel.Rep bits 0 (some 0) records heap)
    (hc : PaperIndexedWordModel.Closed bits heap) (hw : 2*bits+3≤width) (ha : a<2^bits) (hb : b<2^bits) :
    CertificateFrame bits records (meaning (PaperOuterWordModel.outerProgram width bits op a b) c records).records :=
  program_keeps bits 0 (some 0) op a b records heap c _ hm hc hw (Nat.two_pow_pos bits) ha hb
    (fun back address h outside => outside (outer_key bits back address h))

end DynamicLexBFS.PaperWholeSpaceEntry
