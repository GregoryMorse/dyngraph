module
public import WordHashScalarArrayStep
public import WordHashScalarMean

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashScalarArrayRun
open WordHashScalarLanguage WordHashLookupPacket WordHashBucketLookup WeightedPrimitiveCost
variable {σ : Type}

def run {width : Nat} : Nat → Input width → Packet width → Packet width
  | 0,_,state => state
  | budget+1,input,state => if pc state.pc.val=.done then state else
      run budget input (WordHashScalarArrayStep.exec input WordHashScalarStep.code state)

def charge {width : Nat} : Nat → Input width → Packet width → Nat
  | 0,_,_ => 7
  | budget+1,input,state => if pc state.pc.val=.done then 14 else
      WordHashScalarArrayStep.charge input WordHashScalarStep.code state+22+
        charge budget input (WordHashScalarArrayStep.exec input WordHashScalarStep.code state)

theorem equivalent (width budget : Nat) (input : Input width) (state : Packet width) (hw : 18<2^width) :
    run budget input state=WordHashScalarRun.run budget input state := by
  induction budget generalizing state with
  | zero => rfl
  | succ budget ih =>
    simp only [run,WordHashScalarRun.run,WordHashScalarArrayStep.fixed_equivalent width input state hw]
    split
    · rfl
    · exact ih _

theorem charge_bound (width budget : Nat) (input : Input width) (state : Packet width) (hw : 18<2^width) :
    charge budget input state≤WordHashScalarRun.charge budget input state := by
  induction budget generalizing state with
  | zero => exact Nat.le_refl _
  | succ budget ih =>
    simp only [charge,WordHashScalarRun.charge,WordHashScalarArrayStep.fixed_equivalent width input state hw]
    split
    · exact Nat.le_refl _
    · have hs := WordHashScalarArrayStep.charge_bound width input WordHashScalarStep.code state
        (by omega) (by rw [WordHashScalarArrayStep.fixed_maximum];omega)
      exact Nat.add_le_add (Nat.add_le_add_right hs 22) (ih _)

def lookup (width : Nat) (input : Input width) (query : Word width) : Packet width :=
  run (word width (5*(input.count.val+1)+1)).val input (WordHashScalarRun.initialState width input query)

def lookupCharge (width : Nat) (input : Input width) (query : Word width) : Nat :=
  charge (word width (5*(input.count.val+1)+1)).val input (WordHashScalarRun.initialState width input query)

theorem lookup_equivalent (width : Nat) (input : Input width) (query : Word width) (hw : 18<2^width) :
    lookup width input query=WordHashScalarRun.lookup width input query :=
  equivalent width _ input _ hw

theorem lookup_charge_bound (width : Nat) (input : Input width) (query : Word width) (hw : 18<2^width) :
    lookupCharge width input query≤WordHashScalarRun.lookupCharge width input query :=
  charge_bound width _ input _ hw

theorem result (width : Nat) (records : List Entry) (query : Word width)
    (hw : 18<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : 5*(records.length+1)+1<2^width) :
    (decode (lookup width (WordHashScalarRun.prepare width (WordHashLookupArrayFast.create width records)) query)).answer=
      WordHashBucketLookup.lookup records query.val ∧
    (decode (lookup width (WordHashScalarRun.prepare width (WordHashLookupArrayFast.create width records)) query)).pc=.done := by
  rw [lookup_equivalent width _ query hw]
  exact WordHashScalarRun.result width records query (by omega) hv hc

theorem mean (width : Nat) (hash : σ → Nat → Nat) (records : List Entry) (query : Word width) (buckets : Nat)
    (weight : σ → Nat) (seeds : List σ)
    (hw : 18<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : 5*(records.length+1)+1<2^width) (hn : (records.map Prod.fst).Nodup) (hb : 0<buckets) (hl : records.length≤buckets)
    (hu : ∀ pair ∈ records,pair.1≠query.val →
      buckets*weighted weight (WordHashBucketMean.collision hash query.val pair.1) seeds≤mass weight seeds) :
    weighted weight (fun seed => lookupCharge width
      (WordHashScalarRun.prepare width (WordHashLookupArrayFast.create width (bucket (hash seed) records query.val))) query)
      seeds≤1924*mass weight seeds :=
  Nat.le_trans (weighted_mono weight _ _ seeds (fun seed _ => lookup_charge_bound width _ query hw))
    (WordHashScalarMean.mean width hash records query buckets weight seeds (by omega) hv hc hn hb hl hu)

end DynamicLexBFS.WordHashScalarArrayRun
