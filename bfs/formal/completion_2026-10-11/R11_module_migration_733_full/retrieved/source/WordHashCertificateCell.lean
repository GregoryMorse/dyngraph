module
public import WordCertificateReachable
public import WordHashBoundedAPI

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashCertificateCell
open WordHashLookupPacket WordHashBoundedMap WordHashDenseBank
variable {width buckets : Nat}

def contents (hash : Word width → Fin buckets) (stored : WordHashGlobalTable.Table width) :
    WordCertificateBackend.Contents Nat :=
  ⟨fun _ => none,WordHashBoundedAPI.lookupNat stored hash,fun _ => none⟩

def cellSet (hash : Word width → Fin buckets) (stored : WordHashGlobalTable.Table width)
    (key : Nat) : Option Nat → WordHashGlobalTable.Table width
  | none => stored
  | some value =>
    match WordHashBoundedAPI.putNat stored hash key value with
    | .ok updated => updated
    | .error _ => stored

def ops (hash : Word width → Fin buckets) :
    WordCertificateReachable.Ops Nat (WordHashGlobalTable.Table width) :=
  ⟨contents hash,fun _ _ => none,fun stored _ _ => stored,
    fun stored key => WordHashBoundedAPI.lookupNat stored hash key,cellSet hash,
    fun stored _ _ => stored⟩

def Good (hash : Word width → Fin buckets) (capacity : Nat)
    (stored : WordHashGlobalTable.Table width) : Prop :=
  ∃ records,Rep hash capacity records stored

def WriteReady (hash : Word width → Fin buckets) (stored : WordHashGlobalTable.Table width)
    (key : Nat) : Option Nat → Prop
  | none => False
  | some value => key < 2^width ∧ value < 2^width ∧
    (WordHashBoundedAPI.lookupNat stored hash key ≠ none ∨ stored.count.val < stored.data.size/4)

theorem write (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (stored : WordHashGlobalTable.Table width) (key : Nat) (value : Option Nat)
    (hg : Good hash capacity stored) (hs : WriteReady hash stored key value) :
    contents hash (cellSet hash stored key value) =
      {contents hash stored with cell := CertificateCellMap.put (contents hash stored).cell key value} ∧
    Good hash capacity (cellSet hash stored key value) := by
  cases value with
  | none => cases hs
  | some value =>
    obtain ⟨records,hr⟩ := hg
    obtain ⟨hk,hv,hroom⟩ := hs
    have hquery := WordHashBoundedAPI.query width capacity buckets hash records stored hr key
    have hl := WordHashBoundedAPI.layout width capacity buckets hash records stored hr
    have hadmit : WordHashBoundedAPI.Admitted capacity records key value := by
      refine ⟨hk,hv,?_⟩
      rcases hroom with hp | hp
      · exact Or.inl (by rw [←hquery];exact hp)
      · exact Or.inr (by rw [←hl.1,←hl.2.1];exact hp)
    obtain ⟨updated,he,hm,hmap⟩ := WordHashBoundedAPI.correct width capacity buckets hash records stored hr key value hadmit
    have hold : WordHashBoundedAPI.lookupNat stored hash = view records := by
      funext query
      exact WordHashBoundedAPI.query width capacity buckets hash records stored hr query
    have hset : cellSet hash stored key (some value) = updated := by
      simp only [cellSet,he]
    rw [hset]
    refine ⟨?_,_,hm⟩
    · change WordCertificateBackend.Contents.mk (fun _ => none)
        (WordHashBoundedAPI.lookupNat updated hash) (fun _ => none) =
        WordCertificateBackend.Contents.mk (fun _ => none)
          (CertificateCellMap.put (WordHashBoundedAPI.lookupNat stored hash) key (some value)) (fun _ => none)
      rw [hmap,hold]

def contract (hash : Word width → Fin buckets) (capacity : Nat) :
    WordCertificateReachable.Contract (ops hash) where
  Good := Good hash capacity
  heapReadReady := fun _ _ => True
  heapWriteReady := fun _ _ _ => False
  cellReadReady := fun _ _ => True
  cellWriteReady := WriteReady hash
  doneWriteReady := fun _ _ _ => False
  heap_lookup := by intro _ _ _ _;rfl
  cell_lookup := by intro _ _ _ _;rfl
  heap_set := by intro _ _ _ _ impossible;cases impossible
  cell_set := by
    intro stored key value hg hs
    exact write width capacity buckets hash stored key value hg hs
  done_set := by intro _ _ _ _ impossible;cases impossible

theorem initial (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hw : 18 < 2^width)
    (hp : 5*(capacity+1)+1 < 2^width) (hl : records.length ≤ capacity)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    Good hash capacity (WordHashReservedTable.table width capacity buckets hash records) :=
  ⟨records.reverse,WordHashDenseBank.initial width capacity buckets hash records hw hp hl hn⟩

theorem program_refinement {β : Type} (width capacity buckets : Nat)
    (hash : Word width → Fin buckets) (program : WordCertificateInstructionProgram.Program Nat β)
    (state : WordCertificateReachable.State (WordHashGlobalTable.Table width))
    (hg : Good hash capacity state.world)
    (hs : WordCertificateReachable.Safe (ops hash) (contract hash capacity) program state) :
    ((WordCertificateReachable.run (ops hash) program state).1,
      WordCertificateReachable.project (ops hash) (WordCertificateReachable.run (ops hash) program state).2.1,
      (WordCertificateReachable.run (ops hash) program state).2.2) =
        WordCertificateInstructionProgram.run program (WordCertificateReachable.project (ops hash) state) ∧
    Good hash capacity (WordCertificateReachable.run (ops hash) program state).2.1.world :=
  WordCertificateReachable.refinement (ops hash) (contract hash capacity) program state hg hs

end DynamicLexBFS.WordHashCertificateCell
