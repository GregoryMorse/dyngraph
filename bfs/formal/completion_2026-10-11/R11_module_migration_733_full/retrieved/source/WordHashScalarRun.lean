module
public import WordHashScalarStep

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashScalarRun
open WordHashScalarLanguage WordHashLookupPacket WordHashBucketLookup WeightedPrimitiveCost
variable {σ : Type}

def run {width : Nat} : Nat → Input width → Packet width → Packet width
  | 0,_,state => state
  | budget+1,input,state =>
      if pc state.pc.val=.done then state else run budget input (exec input WordHashScalarStep.code state)

def states {width : Nat} : Nat → Input width → Packet width → List (Packet width)
  | 0,_,state => [state]
  | budget+1,input,state =>
      if pc state.pc.val=.done then [state] else state::states budget input (exec input WordHashScalarStep.code state)

def charge {width : Nat} : Nat → Input width → Packet width → Nat
  | 0,_,_ => 7
  | budget+1,input,state =>
      if pc state.pc.val=.done then 14 else
        cost input WordHashScalarStep.code state+22+charge budget input (exec input WordHashScalarStep.code state)

theorem refinement (width budget : Nat) (input : Input width) (state : Packet width)
    (hw : 7<2^width) (hn : input.count.val=input.data.size/4) :
    run budget input state=WordHashLookupPacketExec.run budget (WordHashPackedArray.read width input.data) state := by
  induction budget generalizing state with
  | zero => rfl
  | succ budget ih =>
    simp only [run,WordHashLookupPacketExec.run,WordHashScalarStep.equivalent width input state hw hn]
    split
    · rfl
    · exact ih _

theorem states_refinement (width budget : Nat) (input : Input width) (state : Packet width)
    (hw : 7<2^width) (hn : input.count.val=input.data.size/4) :
    states budget input state=WordHashLookupPacketExec.states budget (WordHashPackedArray.read width input.data) state := by
  induction budget generalizing state with
  | zero => rfl
  | succ budget ih =>
    simp only [states,WordHashLookupPacketExec.states,WordHashScalarStep.equivalent width input state hw hn]
    split
    · rfl
    · rw [ih]

theorem charge_bound (width budget : Nat) (input : Input width) (state : Packet width) :
    charge budget input state≤148*(states budget input state).length := by
  induction budget generalizing state with
  | zero => change 7≤148*1;decide
  | succ budget ih =>
    simp only [charge,states]
    split
    · change 14≤148*1;decide
    · have hr := ih (exec input WordHashScalarStep.code state)
      have hc := WordHashScalarStep.cost_bound width input state
      simp only [List.length_cons]
      omega

def prepare (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width))) : Input width :=
  ⟨WordHashPackedArray.pack width data,word width data.size⟩

def initialState (width : Nat) (input : Input width) (query : Word width) : Packet width :=
  encode width (WordHashLookupMachine.initial (word width (input.count.val+1)).val
    (word width (if input.count.val=0 then 0 else 1)).val query.val)

def lookup (width : Nat) (input : Input width) (query : Word width) : Packet width :=
  run (word width (5*(input.count.val+1)+1)).val input (initialState width input query)

def lookupCharge (width : Nat) (input : Input width) (query : Word width) : Nat :=
  charge (word width (5*(input.count.val+1)+1)).val input (initialState width input query)

theorem prepared_header (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (hc : data.size<2^width) :
    (prepare width data).count.val=(prepare width data).data.size/4 := by
  simp only [prepare,word_value width _ hc,WordHashPackedArray.size,Nat.mul_div_cancel_left _ (by decide : 0<4)]

theorem initial_equivalent (width : Nat) (data : Array (Option (WordHashLookupPacketExec.Record width)))
    (query : Word width) (hc : data.size<2^width) :
    initialState width (prepare width data) query=WordHashStoredLookup.initialPacket width data query := by
  simp only [initialState,prepare,word_value width _ hc,WordHashStoredLookup.initialPacket]

theorem lookup_equivalent (width : Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hc : 5*(records.length+1)+1<2^width) :
    lookup width (prepare width (WordHashLookupArrayFast.create width records)) query=
      WordHashStoredLookup.run width (WordHashLookupArrayFast.create width records) query := by
  have hn : (WordHashLookupArrayFast.create width records).size<2^width := by rw [WordHashLookupArrayFast.size];omega
  have ha : 4*(WordHashLookupArrayFast.create width records).size<2^width := by rw [WordHashLookupArrayFast.size];omega
  have he : WordHashPackedArray.read width (prepare width (WordHashLookupArrayFast.create width records)).data=
      WordHashLookupArray.read (WordHashLookupArrayFast.create width records) := by
    funext address
    exact WordHashPackedArray.read_pack width _ address (by omega) ha
  dsimp only [lookup]
  rw [initial_equivalent width _ query hn,refinement width _ _ _ hw (prepared_header width _ hn),he]
  have hl : (word width records.length).val=records.length := word_value width _ (by omega)
  simp only [prepare,WordHashLookupArrayFast.size,hl,word_value width _ hc,WordHashStoredLookup.run]

theorem states_equivalent (width : Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hc : 5*(records.length+1)+1<2^width) :
    states (word width (5*((prepare width (WordHashLookupArrayFast.create width records)).count.val+1)+1)).val
      (prepare width (WordHashLookupArrayFast.create width records))
      (initialState width (prepare width (WordHashLookupArrayFast.create width records)) query)=
      WordHashStoredLookup.states width (WordHashLookupArrayFast.create width records) query := by
  have hn : (WordHashLookupArrayFast.create width records).size<2^width := by rw [WordHashLookupArrayFast.size];omega
  have ha : 4*(WordHashLookupArrayFast.create width records).size<2^width := by rw [WordHashLookupArrayFast.size];omega
  have he : WordHashPackedArray.read width (prepare width (WordHashLookupArrayFast.create width records)).data=
      WordHashLookupArray.read (WordHashLookupArrayFast.create width records) := by
    funext address
    exact WordHashPackedArray.read_pack width _ address (by omega) ha
  rw [initial_equivalent width _ query hn,states_refinement width _ _ _ hw (prepared_header width _ hn),he]
  have hl : (word width records.length).val=records.length := word_value width _ (by omega)
  simp only [prepare,WordHashLookupArrayFast.size,hl,word_value width _ hc,WordHashStoredLookup.states]

theorem result (width : Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : 5*(records.length+1)+1<2^width) :
    (decode (lookup width (prepare width (WordHashLookupArrayFast.create width records)) query)).answer=
      WordHashBucketLookup.lookup records query.val ∧
    (decode (lookup width (prepare width (WordHashLookupArrayFast.create width records)) query)).pc=.done := by
  rw [lookup_equivalent width records query hw hc]
  exact WordHashStoredLookup.result width records query hw hv (by omega)

theorem lookup_charge_bound (width : Nat) (records : List Entry) (query : Word width)
    (hw : 7<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : 5*(records.length+1)+1<2^width) :
    lookupCharge width (prepare width (WordHashLookupArrayFast.create width records)) query≤
      148*(5*examined records query.val+3) := by
  have h := charge_bound width (word width (5*((prepare width (WordHashLookupArrayFast.create width records)).count.val+1)+1)).val
    (prepare width (WordHashLookupArrayFast.create width records))
    (initialState width (prepare width (WordHashLookupArrayFast.create width records)) query)
  rw [states_equivalent width records query hw hc] at h
  have hl := WordHashStoredLookup.length_bound width records query hw hv (by omega)
  exact Nat.le_trans h (Nat.mul_le_mul_left 148 hl)

end DynamicLexBFS.WordHashScalarRun
