module
public import PaperIndexedWordModel
public import IndexedCells

@[expose] public section

/-! Address change is a mathematical refinement. The actual member codec
below is parity tagging: a bounded shift/add and a shift/mask on decoding.
The generic equalities do not assert a cost for arbitrary encoding functions. -/
namespace DynamicLexBFS.PaperIndexedWordTransport

def transport {κ : Type} (encode : κ → Nat) (decode : Nat → κ) (heap : IndexedLinks.Heap κ) : IndexedLinks.Heap Nat :=
  ⟨fun n => encode (heap.next (decode n)),fun n => encode (heap.prev (decode n))⟩

theorem transport_write {κ : Type} [DecidableEq κ] (encode : κ → Nat) (decode : Nat → κ)
    (hl : ∀ a,decode (encode a)=a) (hr : ∀ n,encode (decode n)=n) (f : κ → κ) (address value : κ) :
    (fun n => encode (IndexedLinks.write f address value (decode n)))=
      IndexedLinks.write (fun n => encode (f (decode n))) (encode address) (encode value) := by
  funext n
  by_cases he : n=encode address
  · subst n;simp only [hl,IndexedLinks.write,ite_true]
  · have hn : decode n≠address := by
      intro hd;apply he;rw [←hr n,hd]
    simp only [IndexedLinks.write,ite_eq_right hn,ite_eq_right he]

theorem unlink_transport {κ : Type} [DecidableEq κ] (encode : κ → Nat) (decode : Nat → κ)
    (hl : ∀ a,decode (encode a)=a) (hr : ∀ n,encode (decode n)=n) (heap : IndexedLinks.Heap κ) (v : κ) :
    transport encode decode (PaperRecordingLinks.unlink heap v).value=
      (PaperRecordingLinks.unlink (transport encode decode heap) (encode v)).value := by
  simp only [PaperRecordingLinks.unlink,transport,hl]
  congr 1
  · exact transport_write encode decode hl hr heap.next (heap.prev v) (heap.next v)
  · exact transport_write encode decode hl hr heap.prev (heap.next v) (heap.prev v)

theorem insert_transport {κ : Type} [DecidableEq κ] (encode : κ → Nat) (decode : Nat → κ)
    (hl : ∀ a,decode (encode a)=a) (hr : ∀ n,encode (decode n)=n) (heap : IndexedLinks.Heap κ) (pivot fresh : κ) :
    transport encode decode (PaperRecordingLinks.insertBefore heap pivot fresh).value=
      (PaperRecordingLinks.insertBefore (transport encode decode heap) (encode pivot) (encode fresh)).value := by
  have hn := transport_write encode decode hl hr (IndexedLinks.write heap.next (heap.prev pivot) fresh) fresh pivot
  rw [transport_write encode decode hl hr heap.next (heap.prev pivot) fresh] at hn
  have hp := transport_write encode decode hl hr (IndexedLinks.write heap.prev pivot fresh) fresh (heap.prev pivot)
  rw [transport_write encode decode hl hr heap.prev pivot fresh] at hp
  simp only [PaperRecordingLinks.insertBefore,transport,hl]
  congr 1

theorem move_transport {κ : Type} [DecidableEq κ] (encode : κ → Nat) (decode : Nat → κ)
    (hl : ∀ a,decode (encode a)=a) (hr : ∀ n,encode (decode n)=n) (heap : IndexedLinks.Heap κ) (v pivot : κ) :
    transport encode decode (PaperRecordingLinks.moveBefore heap v pivot).value=
      (PaperRecordingLinks.moveBefore (transport encode decode heap) (encode v) (encode pivot)).value := by
  change transport encode decode (PaperRecordingLinks.insertBefore (PaperRecordingLinks.unlink heap v).value pivot v).value=_
  rw [insert_transport encode decode hl hr,unlink_transport encode decode hl hr]
  rfl

def encode : Sum Nat Nat → Nat | .inl n => 2*n | .inr n => 2*n+1
def decode (n : Nat) : Sum Nat Nat := if n%2=0 then .inl (n/2) else .inr (n/2)

theorem decode_encode (a : Sum Nat Nat) : decode (encode a)=a := by
  cases a with
  | inl n =>
    have hm : (2*n)%2=0 := by omega
    have hd : (2*n)/2=n := by omega
    rw [encode,decode,hm,ite_eq_left rfl,hd]
  | inr n =>
    have hm : (2*n+1)%2=1 := by omega
    have hd : (2*n+1)/2=n := by omega
    rw [encode,decode,hm,ite_eq_right (by decide : (1:Nat)≠0),hd]

theorem encode_decode (n : Nat) : encode (decode n)=n := by
  by_cases he : n%2=0
  · simp only [decode,ite_eq_left he,encode];omega
  · simp only [decode,ite_eq_right he,encode];omega

theorem encode_bound (bits : Nat) (a : Sum Nat Nat) (hb : match a with | .inl n => n<2^bits | .inr n => n<2^bits) :
    encode a<2^(bits+1) := by
  cases a <;> simp only [encode,Nat.pow_succ] <;> omega

theorem member_empty : transport encode decode (IndexedCells.empty : IndexedCells.State Nat).links=PaperIndexedWordModel.empty none := by
  change (⟨fun n => encode (decode n),fun n => encode (decode n)⟩ : IndexedLinks.Heap Nat)=⟨id,id⟩
  congr 1 <;> funext n <;> exact encode_decode n

end DynamicLexBFS.PaperIndexedWordTransport
