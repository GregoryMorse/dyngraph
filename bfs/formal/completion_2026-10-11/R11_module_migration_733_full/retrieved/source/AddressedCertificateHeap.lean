module
public import SparseNameResolve
public import CertificateHeap

@[expose] public section


set_option autoImplicit false

/-! A proof-side image of certificate nodes at allocated addresses.
Operational reads and writes are the existing indexed heap primitives;
their simulation uses the name annotation only in the proof. Sparse
support and pointer bounds are proved. Vertex and timestamp encoding,
graph-program allocation/lifetime instantiation, and complete instruction
composition are further obligations. This image is not a runtime scan. -/
namespace DynamicLexBFS.AddressedCertificateHeap
open CertificateHeap SparseNameBindings
variable {α : Type}

def encodeData (names slots : State) : Data α → Data α
  | .cell slot => .cell (SparseNameResolve.resolve slots slot)
  | .done vertex time => .done vertex time
  | .branch kind time left right => .branch kind time
      (SparseNameResolve.resolve names left) (SparseNameResolve.resolve names right)

def encodeNode (names slots : State) (node : Node α) : Node α :=
  ⟨SparseNameResolve.resolve names node.parent,node.born,encodeData names slots node.data⟩

def image (names slots : State) (heap : Heap α) (physical : Nat) : Option (Node α) :=
  match names.reverse physical with
  | none => none
  | some logical => (heap logical).map (encodeNode names slots)

theorem lookup (names slots : State) (live starts : List Nat) (hm : Model names live starts)
    (heap : Heap α) (logical physical : Nat) (hf : names.forward logical=some physical) :
    image names slots heap physical=(heap logical).map (encodeNode names slots) := by
  rw [image,(hm.inverse logical physical).mp hf]

theorem write_simulation (names slots : State) (live starts : List Nat) (hm : Model names live starts)
    (heap : Heap α) (logical physical : Nat) (value : Option (Node α))
    (hf : names.forward logical=some physical) :
    image names slots (CertificateHeap.write heap logical value)=
      CertificateHeap.write (image names slots heap) physical (value.map (encodeNode names slots)) := by
  funext address
  by_cases he : address=physical
  · subst address
    have hr := (hm.inverse logical physical).mp hf
    simp only [image,hr,CertificateHeap.write,ite_eq_left]
  · cases hr : names.reverse address with
    | none => simp only [image,hr,CertificateHeap.write,ite_eq_right he]
    | some other =>
      have ho : other≠logical := by
        intro h
        subst other
        have hold := (hm.inverse logical address).mpr hr
        have hp : physical=address := Option.some.inj (hf.symm.trans hold)
        exact he hp.symm
      simp only [image,hr,CertificateHeap.write,ite_eq_right he,ite_eq_right ho]

def entries (names slots : State) (heap : Heap α) : List (Nat × Node α) :=
  (SparseReservationCount.reserved names.pool).filterMap
    (fun physical => (image names slots heap physical).map (fun node => (physical,node)))

theorem finite_support (names slots : State) (live starts : List Nat) (hm : Model names live starts)
    (heap : Heap α) (physical : Nat) (node : Node α) :
    image names slots heap physical=some node ↔ (physical,node)∈entries names slots heap := by
  constructor
  · intro hn
    have ht : names.pool.live physical=true := by
      cases hr : names.reverse physical with
      | none =>
        simp only [image,hr] at hn
        cases hn
      | some logical => exact (hm.reserved physical).mpr ⟨logical,hr⟩
    have hp := (SparseReservationCount.member names.pool live starts hm.pool physical).mpr
      ((hm.pool.partition.liveFields physical).mp ht)
    apply List.mem_filterMap.mpr
    exact ⟨physical,hp,by simp only [hn,Option.map_some]⟩
  · intro h
    obtain ⟨source,_,hp⟩ := List.mem_filterMap.mp h
    cases hr : image names slots heap source with
    | none =>
      simp only [hr,Option.map_none] at hp
      cases hp
    | some value =>
      have hid : (source,value)=(physical,node) := Option.some.inj
        (by simpa only [hr,Option.map_some] using hp)
      have hk : source=physical := congrArg Prod.fst hid
      have hv : value=node := congrArg Prod.snd hid
      rw [←hk,←hv]
      exact hr

theorem entry_count (names slots : State) (heap : Heap α) :
    (entries names slots heap).length≤SparseReservationCount.count names.pool := by
  exact List.length_filterMap_le _ _

theorem key_bound (names slots : State) (live starts : List Nat) (hm : Model names live starts)
    (heap : Heap α) (physical : Nat) (node : Node α)
    (hn : image names slots heap physical=some node) : 1≤physical ∧ physical≤names.pool.capacity := by
  cases hr : names.reverse physical with
  | none =>
    simp only [image,hr] at hn
    cases hn
  | some logical =>
    exact SparseNameRelease.physical_bounds names live starts hm logical physical
      ((hm.inverse logical physical).mpr hr)

theorem encoded_pointer_bounds (names slots : State) (live starts cellLive cellStarts : List Nat)
    (hm : Model names live starts) (hs : Model slots cellLive cellStarts) (node : Node α) :
    (encodeNode names slots node).parent≤names.pool.capacity ∧
      match (encodeNode names slots node).data with
      | .cell slot => slot≤slots.pool.capacity
      | .done _ _ => True
      | .branch _ _ left right => left≤names.pool.capacity ∧ right≤names.pool.capacity := by
  have hp := SparseNameResolve.bound names live starts hm node.parent
  cases hd : node.data with
  | cell slot =>
    simp only [encodeNode,hd,encodeData]
    exact ⟨hp,SparseNameResolve.bound slots cellLive cellStarts hs slot⟩
  | done vertex time =>
    simp only [encodeNode,hd,encodeData]
    exact ⟨hp,True.intro⟩
  | branch kind time left right =>
    simp only [encodeNode,hd,encodeData]
    exact ⟨hp,SparseNameResolve.bound names live starts hm left,
      SparseNameResolve.bound names live starts hm right⟩

end DynamicLexBFS.AddressedCertificateHeap
