module
public import PaperInitializedDomainSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D4 input word width. Input magnitudes/row-record counts, universe size
and finite history length give an explicit logarithmic word choice. This
coarse polynomial envelope selects words; it does not replace suffix time. -/
namespace DynamicLexBFS.PaperInitializedDomainWord
open PaperInitializedDomainModel PaperGlobalDomainModel PaperBankProgram PaperGraphSupport

theorem initial_bits (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (hg : PaperGraphIndex.Model E graph) (support : Support E V)
    (k : Nat) (hk : 1≤k) (input : inputSize graph records≤2^k) (vertices : V.length≤2^k) :
    envelope graph V records≤2^(2*k+21) := by
  let s:=2^k
  have two : 2≤s := Nat.pow_le_pow_right (by decide : 1≤2) hk
  have square:=Nat.mul_le_mul vertices vertices
  have selfSquare : s≤s*s := by
    calc s=s*1 := by simp
         _≤s*s := Nat.mul_le_mul_left s (by omega)
  have squareFour : 4≤s*s := Nat.mul_le_mul two two
  have volume:=PaperInitializedDomainSource.volume_bound E V graph hg support
  have B : PaperInitialSearchFacts.volume graph V≤s+2*(s*s)+1 := by
    unfold degreeBudget at volume
    change V.length*V.length≤s*s at square
    change V.length≤s at vertices
    omega
  have power : 2097152*(s*s)=2^(2*k+21) := by
    rw [show 2*k+21=k+k+21 by omega,Nat.pow_add,Nat.pow_add]
    change (2^21)*(2^k*2^k)=(2^k*2^k)*(2^21)
    ac_rfl
  rw [←power]
  unfold envelope
  change inputSize graph records≤s at input
  omega

theorem word_margin (E : Nat → Nat → Bool) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (records : Records) (hg : PaperGraphIndex.Model E graph) (support : Support E V)
    (actions : List (PaperGrowingStored.Action Nat)) (k : Nat) (hk : 1≤k)
    (input : inputSize graph records≤2^k) (vertices : V.length≤2^k) (calls : actions.length≤2^k) :
    need (envelope graph V records) V.length actions.length<2^(6*k+95) := by
  have initial:=initial_bits E V graph records hg support k hk input vertices
  have larger:=Nat.pow_le_pow_right (by decide : 1≤2) (by omega : k≤2*k+21)
  have room:=PaperGlobalDomainWord.word_margin (envelope graph V records) V.length actions.length (2*k+21)
    (by omega) initial (Nat.le_trans vertices larger) (Nat.le_trans calls larger)
  simpa only [show 3*(2*k+21)+32=6*k+95 by omega] using room

end DynamicLexBFS.PaperInitializedDomainWord
