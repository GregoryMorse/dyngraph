module
public import WordHashLookupArray

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupArrayRun
open WordHashLookupPacket WordHashLookupMachine WordHashBucketLookup WeightedPrimitiveCost
variable {σ : Type}

def fuel (width : Nat) (records : List Entry) : Word width := word width (records.length+1)

def head (width : Nat) (records : List Entry) : Word width := word width (WordHashLinkedBuild.build records 1).1

def run (width : Nat) (records : List Entry) (query : Word width) : Packet width :=
  WordHashLookupPacketExec.run (5*(records.length+1)+1) (WordHashLookupArray.read (WordHashLookupArray.create width records))
    (encode width (initial (fuel width records).val (head width records).val query.val))

def states (width : Nat) (records : List Entry) (query : Word width) : List (Packet width) :=
  WordHashLookupPacketExec.states (5*(records.length+1)+1) (WordHashLookupArray.read (WordHashLookupArray.create width records))
    (encode width (initial (fuel width records).val (head width records).val query.val))

theorem head_bound (width : Nat) (records : List Entry) (hc : records.length+1<2^width) :
    (WordHashLinkedBuild.build records 1).1<2^width := by
  rcases WordHashLookupMachineConstructed.head_range records 1 with hz | ho
  · rw [hz];omega
  · rw [ho];omega

theorem result (width : Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    (decode (run width records query)).answer=lookup records query.val ∧
      (decode (run width records query)).pc=.done := by
  have hf : (fuel width records).val=records.length+1 := word_value width _ hc
  have hhead : (head width records).val=(WordHashLinkedBuild.build records 1).1 :=
    word_value width _ (head_bound width records hc)
  have h := WordHashLookupPacketExec.result width
    (WordHashLookupArray.read (WordHashLookupArray.create width records)) (fuel width records) (head width records) query hw
  dsimp only at h
  have hl := WordHashLinkedLookup.result
    (WordHashLookupPacketExec.heapView (WordHashLookupArray.read (WordHashLookupArray.create width records)))
    (WordHashLinkedBuild.build records 1).1 records query.val (records.length+1)
    (WordHashLookupArray.chain width records hv hc) (by omega)
  simp only [hf,hhead] at h
  dsimp only [run]
  rw [hf,hhead]
  exact ⟨h.1.trans hl,h.2⟩

theorem length_bound (width : Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    (states width records query).length≤5*examined records query.val+3 := by
  have hf : (fuel width records).val=records.length+1 := word_value width _ hc
  have hhead : (head width records).val=(WordHashLinkedBuild.build records 1).1 :=
    word_value width _ (head_bound width records hc)
  have hchain := WordHashLookupArray.chain width records hv hc
  rw [←hhead] at hchain
  have h := WordHashLookupPacketExec.length_bound width
    (WordHashLookupArray.read (WordHashLookupArray.create width records)) (fuel width records) (head width records) query
    records hw hchain (by rw [hf];omega)
  simpa only [states,hf] using h

theorem bucket_result (width : Nat) (hash : Nat → Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    (decode (run width (bucket hash records query.val) query)).answer=lookup records query.val ∧
      (decode (run width (bucket hash records query.val) query)).pc=.done := by
  have hlen : (bucket hash records query.val).length≤records.length := List.length_filter_le _ _
  have h := result width (bucket hash records query.val) query hw
    (fun pair hp => hv pair (List.mem_filter.mp hp).1) (by omega)
  exact ⟨h.1.trans (lookup_bucket hash records query.val),h.2⟩

theorem representation_independent (width : Nat) (first second : Nat → Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    (decode (run width (bucket first records query.val) query)).answer=
      (decode (run width (bucket second records query.val) query)).answer :=
  (bucket_result width first records query hw hv hc).1.trans
    (bucket_result width second records query hw hv hc).1.symm

theorem mean (width : Nat) (hash : σ → Nat → Nat) (records : List Entry) (query : Word width) (buckets : Nat)
    (weight : σ → Nat) (seeds : List σ)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) (hn : (records.map Prod.fst).Nodup) (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query.val →
      buckets*weighted weight (WordHashBucketMean.collision hash query.val pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed => (states width (bucket (hash seed) records query.val) query).length) seeds≤13*mass weight seeds := by
  have h := weighted_mono weight (fun seed => (states width (bucket (hash seed) records query.val) query).length)
    (fun seed => 5*examined (bucket (hash seed) records query.val) query.val+3) seeds (by
      intro seed _
      have hlen : (bucket (hash seed) records query.val).length≤records.length := List.length_filter_le _ _
      exact length_bound width _ query hw (fun pair hp => hv pair (List.mem_filter.mp hp).1) (by omega))
  have he : weighted weight (fun seed => 5*examined (bucket (hash seed) records query.val) query.val+3) seeds=
      5*weighted weight (fun seed => examined (bucket (hash seed) records query.val) query.val) seeds+3*mass weight seeds := by
    clear hu h
    induction seeds with
    | nil => rfl
    | cons seed rest ih =>
      simp only [weighted,mass]
      rw [Nat.mul_add (weight seed),Nat.mul_left_comm (weight seed) 5,ih]
      omega
  rw [he] at h
  have hb := WordHashBucketMean.bucket_visits_mean hash records query.val buckets weight seeds hn hb hl hu
  have hm := Nat.mul_le_mul_left 5 hb
  omega

theorem stored_layout (width : Nat) (records : List Entry) :
    WordHashLookupArray.storageWords (WordHashLookupArray.create width records)+10=4*records.length+11 := by
  rw [WordHashLookupArray.storage]

end DynamicLexBFS.WordHashLookupArrayRun
