module
public import PaperVerifierPopulateSource
public import PaperVerifierNullable
public import PaperVerifierMapInit
public import PaperVerifierMapBasic

@[expose] public section

namespace DynamicLexBFS.PaperVerifierPopulateModel
open History CandidateTree PaperHashBuckets PaperLinearCursor PaperRequestProgram
open PaperVerifierWordTable PaperVerifierWriteScope

def Fits (bits : Nat) : CandidateTree.View Nat → Prop
  | .cell i C => i<2^bits ∧ ∀ v,v∈C → v<2^bits
  | .done i v _ => i<2^bits ∧ v<2^bits
  | .branch i k _ _ l r => i<2^bits ∧
      (match k with | .root => True | .hit v | .pop v => v<2^bits) ∧ Fits bits l ∧ Fits bits r

def Rep (bits tag leafOwner restOwner : Nat) (leafDomain restDomain : Nat → Prop)
    (records : List Entry) (M : CandidatePopulate.Maps Nat) : Prop :=
  PaperVerifierMapBasic.Rep bits tag leafOwner leafDomain records M.leaf ∧
    PaperVerifierMapBasic.Rep bits tag restOwner restDomain records (PaperVerifierNullable.index M.rest)

theorem root_bound (bits : Nat) (h : CandidateTree.View Nat) (hf : Fits bits h) : root h<2^bits := by
  cases h <;> exact hf.1

theorem leaf_write {width : Nat} (bits tag leafOwner restOwner v i : Nat) (leafDomain restDomain : Nat → Prop)
    (records : List Entry) (c : Cursor) (M : CandidatePopulate.Maps Nat) (hm : Rep bits tag leafOwner restOwner leafDomain restDomain records M)
    (hw : 2*bits+3≤width) (ht : tag<8) (hl : leafOwner<2^bits) (hr : restOwner<2^bits) (hne : leafOwner≠restOwner)
    (hd : ∀ q,leafDomain q → q<2^bits) (he : ∀ q,restDomain q → q<2^bits) (hv : v<2^bits) (hi : i<2^bits) :
    Rep bits tag leafOwner restOwner leafDomain restDomain
      (meaning (write width bits tag leafOwner v (some i)) c records).records ⟨RawMapCheck.put M.leaf v i,M.rest⟩ := by
  have hi' : i<2^width := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide : 1≤2) (by omega))
  have hp := PaperVerifierMapBasic.write_rep bits tag leafOwner v (some i) leafDomain records M.leaf hm.1 hw ht hl hv hd
    (by intro n hn;cases hn;exact hi')
  have hf := PaperVerifierMapBasic.rep_after_other bits tag restOwner tag leafOwner restDomain
    (write width bits tag leafOwner v (some i)) records c (PaperVerifierNullable.index M.rest) hm.2
    (write_writes bits tag leafOwner v (some i) hw ht hl hv) hr hl he (Or.inr (Ne.symm hne))
  rw [write_meaning]
  exact ⟨hp,hf⟩

theorem rest_write {width : Nat} (bits tag leafOwner restOwner v : Nat) (b : Option Nat) (leafDomain restDomain : Nat → Prop)
    (records : List Entry) (c : Cursor) (M : CandidatePopulate.Maps Nat) (hm : Rep bits tag leafOwner restOwner leafDomain restDomain records M)
    (hw : 2*bits+3≤width) (ht : tag<8) (hl : leafOwner<2^bits) (hr : restOwner<2^bits) (hne : leafOwner≠restOwner)
    (hd : ∀ q,leafDomain q → q<2^bits) (he : ∀ q,restDomain q → q<2^bits) (hv : v<2^bits)
    (hb : ∀ n,b=some n → n<2^bits) :
    Rep bits tag leafOwner restOwner leafDomain restDomain
      (meaning (write width bits tag restOwner v (some (PaperVerifierNullable.code b))) c records).records
      ⟨M.leaf,RawMapCheck.put M.rest v b⟩ := by
  have hb' := PaperVerifierNullable.code_bound bits width b (by omega) hb
  have hp := PaperVerifierMapBasic.write_rep bits tag restOwner v (some (PaperVerifierNullable.code b)) restDomain records
    (PaperVerifierNullable.index M.rest) hm.2 hw ht hr hv he (by intro n hn;cases hn;exact hb')
  have hf := PaperVerifierMapBasic.rep_after_other bits tag leafOwner tag restOwner leafDomain
    (write width bits tag restOwner v (some (PaperVerifierNullable.code b))) records c M.leaf hm.1
    (write_writes bits tag restOwner v (some (PaperVerifierNullable.code b)) hw ht hr hv) hl hr hd (Or.inr hne)
  rw [write_meaning]
  refine ⟨hf,?_⟩
  rw [PaperVerifierNullable.put_transport]
  exact hp

end DynamicLexBFS.PaperVerifierPopulateModel
