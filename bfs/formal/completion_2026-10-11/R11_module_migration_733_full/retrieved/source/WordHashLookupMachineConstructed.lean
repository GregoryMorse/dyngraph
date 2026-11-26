module
public import WordHashLookupMachineMetrics
public import WordHashLinkedTable

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupMachineConstructed
open WordHashBucketLookup WordHashLinkedLookup WordHashLookupMachine WeightedPrimitiveCost
variable {σ : Type}

theorem head_range (records : List Entry) (base : Nat) :
    (WordHashLinkedBuild.build records base).1=0 ∨ (WordHashLinkedBuild.build records base).1=base := by
  cases records with
  | nil => exact Or.inl rfl
  | cons pair rest => rcases pair with ⟨key,value⟩;exact Or.inr rfl

theorem heap_fits (width : Nat) (records : List Entry) (base : Nat)
    (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hb : base+records.length<2^width) : HeapFits width (WordHashLinkedBuild.build records base).2 := by
  induction records generalizing base with
  | nil => intro address node hs;cases hs
  | cons pair rest ih =>
    rcases pair with ⟨key,value⟩
    intro address node hs
    by_cases he : address=base
    · subst address
      simp only [WordHashLinkedBuild.build,WordHashLinkedBuild.write,ite_true] at hs
      have hn := Option.some.inj hs
      subst node
      have hpair := hv (key,value) List.mem_cons_self
      have hnext := head_range rest (base+1)
      simp only [List.length_cons] at hb
      refine ⟨hpair.1,hpair.2,?_⟩
      rcases hnext with hz | hn
      · rw [hz];dsimp only;omega
      · rw [hn];dsimp only;omega
    · simp only [WordHashLinkedBuild.build,WordHashLinkedBuild.write,he,ite_false] at hs
      have hrest := ih (base+1) (fun other ho => hv other (List.mem_cons_of_mem (key,value) ho))
        (by simp only [List.length_cons] at hb;omega)
      exact hrest address node hs

theorem constructed_result (hash : Nat → Nat) (records : List Entry) (query : Nat) :
    let table := WordHashLinkedTable.create hash records
    let heap := table.heaps (hash query)
    let address := table.heads (hash query)
    let fuel := table.count+1
    (run (5*fuel+1) heap (initial fuel address query)).answer=lookup records query ∧
      (run (5*fuel+1) heap (initial fuel address query)).pc=.done := by
  have hm := WordHashLookupMachine.result
    ((WordHashLinkedTable.create hash records).heaps (hash query))
    ((WordHashLinkedTable.create hash records).heads (hash query)) query
    ((WordHashLinkedTable.create hash records).count+1)
  have hl := WordHashLinkedTable.result hash records query
  exact ⟨hm.1.trans hl,hm.2⟩

theorem constructed_words (width : Nat) (hash : Nat → Nat) (records : List Entry) (query : Nat)
    (hp : 7<2^width) (hq : query<2^width) (hc : records.length+1<2^width)
    (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width) :
    let table := WordHashLinkedTable.create hash records
    let heap := table.heaps (hash query)
    let address := table.heads (hash query)
    let fuel := table.count+1
    ∀ middle,middle∈states (5*fuel+1) heap (initial fuel address query) →
      (WordHashLookupMachineMetrics.words middle).length=10 ∧
        (∀ word,word∈WordHashLookupMachineMetrics.words middle → word<2^width) := by
  let selected := bucket hash records query
  have hlen : selected.length≤records.length := List.length_filter_le _ _
  have hv' : ∀ pair ∈ selected,pair.1<2^width ∧ pair.2<2^width := by
    intro pair he;exact hv pair (List.mem_filter.mp he).1
  have hh := heap_fits width selected 1 hv' (by omega)
  have ha := head_range selected 1
  have hs : Fits width (initial (records.length+1) (WordHashLinkedBuild.build selected 1).1 query) := by
    refine ⟨hc,?_,hq,?_,?_⟩
    · rcases ha with hz | hn
      · rw [hz];dsimp only [initial];omega
      · rw [hn];dsimp only [initial];omega
    · intro node he;cases he
    · intro value he;cases he
  have hf := WordHashLookupMachine.states_fit width (5*(records.length+1)+1)
    (WordHashLinkedBuild.build selected 1).2 _ hh hs
  dsimp only
  intro middle he
  exact ⟨WordHashLookupMachineMetrics.words_length middle,
    WordHashLookupMachineMetrics.fits_words width middle hp (hf middle he)⟩

theorem constructed_mean (hash : σ → Nat → Nat) (records : List Entry) (query buckets : Nat)
    (weight : σ → Nat) (seeds : List σ)
    (hn : (records.map Prod.fst).Nodup) (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query →
      buckets*weighted weight (WordHashBucketMean.collision hash query pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed =>
      let table := WordHashLinkedTable.create (hash seed) records
      (states (5*(table.count+1)+1) (table.heaps (hash seed query))
        (initial (table.count+1) (table.heads (hash seed query)) query)).length) seeds≤13*mass weight seeds :=
  WordHashLookupMachineMetrics.mean hash
    (fun seed => (WordHashLinkedTable.create (hash seed) records).heaps (hash seed query))
    (fun seed => (WordHashLinkedTable.create (hash seed) records).heads (hash seed query))
    (fun seed => (WordHashLinkedTable.create (hash seed) records).count+1)
    records query buckets weight seeds
    (fun seed _ => WordHashLinkedTable.queried_chain (hash seed) records query)
    (fun seed _ => WordHashLinkedTable.queried_fuel (hash seed) records query) hn hb hl hu

end DynamicLexBFS.WordHashLookupMachineConstructed
