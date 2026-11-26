module
public import WordHashLookupArrayFast
public import WordHashLookupArrayRun

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashStoredLookup
open WordHashLookupPacket WordHashLookupMachine WordHashBucketLookup WeightedPrimitiveCost
variable {σ : Type}

def initialPacket (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (query : Word width) : Packet width :=
  encode width (initial (word width (data.size+1)).val
    (word width (if data.size=0 then 0 else 1)).val query.val)

def run (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (query : Word width) : Packet width :=
  WordHashLookupPacketExec.run (5*(data.size+1)+1) (WordHashLookupArray.read data) (initialPacket width data query)

def states (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (query : Word width) : List (Packet width) :=
  WordHashLookupPacketExec.states (5*(data.size+1)+1) (WordHashLookupArray.read data) (initialPacket width data query)

theorem initial_equivalent (width : Nat) (records : List Entry) (query : Word width) :
    initialPacket width (WordHashLookupArrayFast.create width records) query=
      encode width (initial (WordHashLookupArrayRun.fuel width records).val
        (WordHashLookupArrayRun.head width records).val query.val) := by
  dsimp only [initialPacket,WordHashLookupArrayRun.fuel,WordHashLookupArrayRun.head]
  rw [WordHashLookupArrayFast.size]
  cases records with
  | nil => rfl
  | cons pair rest => rcases pair with ⟨key,value⟩;rfl

theorem equivalent (width : Nat) (records : List Entry) (query : Word width) :
    run width (WordHashLookupArrayFast.create width records) query=WordHashLookupArrayRun.run width records query := by
  dsimp only [run,WordHashLookupArrayRun.run]
  rw [initial_equivalent,WordHashLookupArrayFast.size,WordHashLookupArrayFast.equivalent]

theorem states_equivalent (width : Nat) (records : List Entry) (query : Word width) :
    states width (WordHashLookupArrayFast.create width records) query=WordHashLookupArrayRun.states width records query := by
  dsimp only [states,WordHashLookupArrayRun.states]
  rw [initial_equivalent,WordHashLookupArrayFast.size,WordHashLookupArrayFast.equivalent]

theorem result (width : Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    (decode (run width (WordHashLookupArrayFast.create width records) query)).answer=lookup records query.val ∧
      (decode (run width (WordHashLookupArrayFast.create width records) query)).pc=.done := by
  rw [equivalent]
  exact WordHashLookupArrayRun.result width records query hw hv hc

theorem length_bound (width : Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    (states width (WordHashLookupArrayFast.create width records) query).length≤5*examined records query.val+3 := by
  rw [states_equivalent]
  exact WordHashLookupArrayRun.length_bound width records query hw hv hc

theorem bucket_result (width : Nat) (hash : Nat → Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) :
    (decode (run width (WordHashLookupArrayFast.create width (bucket hash records query.val)) query)).answer=
      lookup records query.val ∧
    (decode (run width (WordHashLookupArrayFast.create width (bucket hash records query.val)) query)).pc=.done := by
  rw [equivalent]
  exact WordHashLookupArrayRun.bucket_result width hash records query hw hv hc

theorem mean (width : Nat) (hash : σ → Nat → Nat) (records : List Entry) (query : Word width) (buckets : Nat)
    (weight : σ → Nat) (seeds : List σ)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : records.length+1<2^width) (hn : (records.map Prod.fst).Nodup) (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query.val →
      buckets*weighted weight (WordHashBucketMean.collision hash query.val pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed =>
      (states width (WordHashLookupArrayFast.create width (bucket (hash seed) records query.val)) query).length) seeds≤
      13*mass weight seeds := by
  simp only [states_equivalent]
  exact WordHashLookupArrayRun.mean width hash records query buckets weight seeds hw hv hc hn hb hl hu

end DynamicLexBFS.WordHashStoredLookup
