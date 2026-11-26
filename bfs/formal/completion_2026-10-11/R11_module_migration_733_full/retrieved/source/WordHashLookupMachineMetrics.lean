module
public import WordHashLookupMachine

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupMachineMetrics
open WordHashBucketLookup WordHashLinkedLookup WordHashLookupMachine WeightedPrimitiveCost
variable {σ : Type}

def pcWord : PC → Nat
  | .fuel => 0 | .null => 1 | .load => 2 | .compare => 3 | .value => 4 | .next => 5 | .done => 6

theorem pc_bound (pc : PC) : pcWord pc<7 := by cases pc <;> decide

def words (state : Registers) : List Nat :=
  [pcWord state.pc,state.fuel,state.cursor,state.query,
   if state.node.isSome then 1 else 0,(state.node.map Node.key).getD 0,
   (state.node.map Node.value).getD 0,(state.node.map Node.next).getD 0,
   if state.answer.isSome then 1 else 0,state.answer.getD 0]

theorem words_length (state : Registers) : (words state).length=10 := rfl

theorem fits_words (width : Nat) (state : Registers) (hw : 7<2^width) (hs : Fits width state) :
    ∀ word,word∈words state → word<2^width := by
  have hp := pc_bound state.pc
  rcases hs with ⟨hf,hc,hq,hn,ha⟩
  intro word hmem
  cases hm : state.node with
  | none =>
    cases hr : state.answer with
    | none => simp [words,hm,hr] at hmem;omega
    | some value => have hv := ha value hr;simp [words,hm,hr] at hmem;omega
  | some node =>
    obtain ⟨hk,hv,ht⟩ := hn node hm
    cases hr : state.answer with
    | none => simp [words,hm,hr] at hmem;omega
    | some value => have hv' := ha value hr;simp [words,hm,hr] at hmem;omega

theorem states_done (budget : Nat) (heap : Heap) (state : Registers) (hd : state.pc=.done) :
    states budget heap state=[state] := by cases budget <;> simp only [states,hd,ite_true]

theorem states_add (first second : Nat) (heap : Heap) (state : Registers) :
    (states (first+second) heap state).length+1=
      (states first heap state).length+(states second heap (run first heap state)).length := by
  induction first generalizing state with
  | zero => simp only [Nat.zero_add,states,run,List.length_cons,List.length_nil];omega
  | succ first ih =>
    by_cases hd : state.pc=.done
    · rw [run_done (first+1) heap state hd]
      rw [states_done (first+1+second) heap state hd,states_done (first+1) heap state hd,
        states_done second heap state hd]
      rfl
    · simp only [Nat.succ_add,states,run,hd,ite_false,List.length_cons]
      have h := ih (step heap state)
      omega

theorem length_bound (heap : Heap) (address : Nat) (records : List Entry) (query fuel : Nat)
    (hc : Chain heap address records) (hf : records.length≤fuel) :
    (states (5*fuel+1) heap (initial fuel address query)).length≤5*examined records query+3 := by
  induction hc generalizing fuel with
  | nil => cases fuel <;> simp [states,initial,step,examined,Nat.mul_succ]
  | cons address node rest hn hs ht ih =>
    cases fuel with
    | zero => simp only [List.length_cons] at hf;omega
    | succ fuel =>
      have hr : rest.length≤fuel := by simp only [List.length_cons] at hf;omega
      have hbudget : 5*(fuel+1)+1=5+(5*fuel+1) := by omega
      rw [hbudget]
      by_cases he : node.key=query
      · have hdone : (run 5 heap (initial (fuel+1) address query)).pc=.done := by
          simp [run,initial,step,hn,hs,he]
        have hlen : (states 5 heap (initial (fuel+1) address query)).length=6 := by
          simp [states,initial,step,hn,hs,he]
        have hsum := states_add 5 (5*fuel+1) heap (initial (fuel+1) address query)
        rw [hlen,states_done _ _ _ hdone] at hsum
        simp only [List.length_cons,List.length_nil] at hsum
        simp only [examined,he,ite_true]
        omega
      · have hblock : run 5 heap (initial (fuel+1) address query)=initial fuel node.next query := by
          simp [run,initial,step,hn,hs,he]
        have hlen : (states 5 heap (initial (fuel+1) address query)).length=6 := by
          simp [states,initial,step,hn,hs,he]
        have hsum := states_add 5 (5*fuel+1) heap (initial (fuel+1) address query)
        rw [hblock,hlen] at hsum
        have h := ih fuel hr
        simp only [examined,he,ite_false]
        omega

theorem mean (hash : σ → Nat → Nat) (heaps : σ → Heap) (heads : σ → Nat) (fuel : σ → Nat)
    (records : List Entry) (query buckets : Nat) (weight : σ → Nat) (seeds : List σ)
    (hc : ∀ seed ∈ seeds,Chain (heaps seed) (heads seed) (bucket (hash seed) records query))
    (hf : ∀ seed ∈ seeds,(bucket (hash seed) records query).length≤fuel seed)
    (hn : (records.map Prod.fst).Nodup) (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query →
      buckets*weighted weight (WordHashBucketMean.collision hash query pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed => (states (5*fuel seed+1) (heaps seed) (initial (fuel seed) (heads seed) query)).length) seeds≤
      13*mass weight seeds := by
  have hv := weighted_mono weight
    (fun seed => (states (5*fuel seed+1) (heaps seed) (initial (fuel seed) (heads seed) query)).length)
    (fun seed => 5*examined (bucket (hash seed) records query) query+3) seeds
    (fun seed hs => length_bound (heaps seed) (heads seed) _ query (fuel seed) (hc seed hs) (hf seed hs))
  have hm : weighted weight (fun seed => 5*examined (bucket (hash seed) records query) query+3) seeds=
      5*weighted weight (fun seed => examined (bucket (hash seed) records query) query) seeds+3*mass weight seeds := by
    clear hu hv hc hf
    induction seeds with
    | nil => rfl
    | cons seed rest ih =>
      simp only [weighted,mass]
      rw [Nat.mul_add (weight seed),Nat.mul_left_comm (weight seed) 5,ih]
      omega
  rw [hm] at hv
  have h := WordHashBucketMean.bucket_visits_mean hash records query buckets weight seeds hn hb hl hu
  have hs := Nat.mul_le_mul_left 5 h
  omega

end DynamicLexBFS.WordHashLookupMachineMetrics
