module
public import PaperInitializedDomainWord

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D4 item 1 exit: all initializer and raw-history numeric margins are
derived from input data. There is no future model or numeric-prefix input. -/
namespace DynamicLexBFS.PaperInitializedDomainBounds
open PaperInitializedDomainModel PaperGlobalDomainModel PaperRawHistoryModel
open PaperGraphSupport PaperBankProgram

theorem work_margin (H n q B : Nat) (bounded : B≤degreeBudget n) :
    H+1048576*B+512<need H n q := by
  have mono:=PaperFiniteDomainSource.degree_mono n (n+2*q+2) (by omega)
  have product:=Nat.mul_le_mul (by omega : 1≤q+1) (by omega : B+1≤degreeBudget (n+2*q+2)+1)
  simp only [Nat.one_mul] at product
  have scaled:=Nat.mul_le_mul_left 2097152 product
  rw [←Nat.mul_assoc] at scaled
  unfold need
  omega

theorem establish {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (actions : List (PaperGrowingStored.Action Nat))
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r∈V) (unique : V.Nodup)
    (records : Records) (hw : 2*bits+4≤width) (hb : 3≤bits)
    (addedLabels : ∀ action,action∈actions → ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v)
    (inputRoom : need (envelope graph V records) V.length actions.length<2^bits) :
    PaperMemberWordModel.Cell bits (64*PaperInitialSearchFacts.volume graph V+256) ∧
      Room width (PaperInitialSearchSeed.records records) (1048576*PaperInitialSearchFacts.volume graph V) ∧
      Safe width bits (initialFootprint graph V records) r E V
        ⟨graph,(PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing)
          (PaperFirstHitPass.neighbors graph.incoming) r V).state⟩ actions := by
  let H:=envelope graph V records
  let B:=PaperInitialSearchFacts.volume graph V
  have counts:=PaperInitializedDomainSource.counters E r V graph hg support root unique records
  have lengths:=PaperInitializedDomainSource.lengths graph V records
  have safe:=PaperGlobalDomainSafe.safe_from_input bits r E V _ (initialFootprint graph V records) actions H
    counts lengths addedLabels hw hb inputRoom
  have bounded:=PaperInitializedDomainSource.volume_bound E V graph hg support
  have margin:=work_margin H V.length actions.length B bounded
  have power:=Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width-2)
  refine ⟨?_,?_,safe⟩
  · change 2*(64*B+256)<2^bits
    have initial : 64*B+256≤H := by dsimp only [H,envelope];omega
    have room : 2*H<need H V.length actions.length := by unfold need;omega
    have scaled:=Nat.mul_le_mul_left 2 initial
    exact Nat.lt_of_le_of_lt scaled (Nat.lt_trans room inputRoom)
  · intro bank
    have seed:=PaperInitializedDomainSource.seed_lengths graph records bank
    have initial : inputSize graph records≤H := by dsimp only [H,envelope];omega
    have words : (PaperInitialSearchSeed.records records bank).length+1048576*B<2^bits := by
      have fit:=Nat.lt_trans margin inputRoom
      omega
    exact Nat.lt_of_lt_of_le words power

end DynamicLexBFS.PaperInitializedDomainBounds
