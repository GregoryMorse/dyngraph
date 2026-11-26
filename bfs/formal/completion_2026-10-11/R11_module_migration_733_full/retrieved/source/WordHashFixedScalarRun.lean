module
public import WordHashFixedScalarStep

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFixedScalarRun
open WordHashScalarLanguage WordHashLookupPacket WordHashBucketLookup

def run {width : Nat} : Nat → Input width → Packet width → Packet width
  | 0,_,packet => packet
  | budget+1,input,packet => if pc packet.pc.val=.done then packet else
      run budget input (WordHashFixedScalarStep.exec input WordHashScalarStep.code packet)

theorem equivalent (width budget : Nat) (input : Input width) (packet : Packet width) (hw : 18<2^width) :
    run budget input packet=WordHashScalarArrayRun.run budget input packet := by
  induction budget generalizing packet with
  | zero => rfl
  | succ budget ih =>
    simp only [run,WordHashScalarArrayRun.run,WordHashFixedScalarStep.fixed_equivalent width input packet hw]
    split
    · rfl
    · exact ih _

def lookup (width : Nat) (input : Input width) (query : Word width) : Packet width :=
  run (word width (5*(input.count.val+1)+1)).val input (WordHashScalarRun.initialState width input query)

theorem lookup_equivalent (width : Nat) (input : Input width) (query : Word width) (hw : 18<2^width) :
    lookup width input query=WordHashScalarArrayRun.lookup width input query :=
  equivalent width _ input _ hw

theorem result (width : Nat) (records : List Entry) (query : Word width)
    (hw : 18<2^width) (hv : ∀ pair ∈ records,pair.1<2^width ∧ pair.2<2^width)
    (hc : 5*(records.length+1)+1<2^width) :
    (decode (lookup width (WordHashScalarRun.prepare width (WordHashLookupArrayFast.create width records)) query)).answer=
      WordHashBucketLookup.lookup records query.val ∧
    (decode (lookup width (WordHashScalarRun.prepare width (WordHashLookupArrayFast.create width records)) query)).pc=.done := by
  rw [lookup_equivalent width _ query hw]
  exact WordHashScalarArrayRun.result width records query hw hv hc

end DynamicLexBFS.WordHashFixedScalarRun
