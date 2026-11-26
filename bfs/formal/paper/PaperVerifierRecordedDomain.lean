module
public import PaperVerifierReplayFields
public import PaperVerifierCacheWord

@[expose] public section

namespace DynamicLexBFS.PaperVerifierRecordedDomain
open History

def volume (E : Nat → Nat → Bool) (V order : List Nat) (C : CandidateCertificate.Input Nat) : Nat :=
  V.length+Size.arcs E V+1+PaperVerifierCacheWord.volume V order C.tree C.leaf C.rest C.residue

def InputFits (width bits : Nat) (C : CandidateCertificate.Input Nat) : Prop :=
  PaperVerifierWordCompare.Fits bits (CandidateTree.forget C.tree) ∧
    (∀ i,i∈CandidateTree.ids C.tree → i<2^bits) ∧
    (∀ row,row∈C.leaf → row.1<2^bits ∧ row.2<2^width) ∧
    (∀ row,row∈C.rest → row.1<2^bits ∧ ∀ n,row.2=some n → n<2^bits) ∧
    ∀ v,v∈C.residue → v<2^bits

theorem population_fits (bits : Nat) (h : CandidateTree.View Nat)
    (hf : PaperVerifierWordCompare.Fits bits (CandidateTree.forget h))
    (hi : ∀ i,i∈CandidateTree.ids h → i<2^bits) : PaperVerifierPopulateModel.Fits bits h := by
  induction h with
  | cell i C => exact ⟨hi i (CandidateTree.root_member (.cell i C)),hf⟩
  | done i v t => exact ⟨hi i (CandidateTree.root_member (.done i v t)),hf.1⟩
  | branch i k t cache l r ihl ihr =>
    refine ⟨hi i (CandidateTree.root_member (.branch i k t cache l r)),hf.1,?_,?_⟩
    · exact ihl hf.2.2.2.1 (fun q hq => hi q (by simp only [CandidateTree.ids,List.mem_cons,List.mem_append];exact Or.inr (Or.inl hq)))
    · exact ihr hf.2.2.2.2 (fun q hq => hi q (by simp only [CandidateTree.ids,List.mem_cons,List.mem_append];exact Or.inr (Or.inr hq)))

theorem room_from_margin (width bits size : Nat) (hw : 2*bits+4≤width) (hb : 10≤bits) (hm : 64*size<2^bits) :
    131072*size<2^(width-2) := by
  have hp : 1024≤2^bits := Nat.pow_le_pow_right (by decide : 1≤2) hb
  have hleft := Nat.mul_le_mul_left 2048 (Nat.succ_le_of_lt hm)
  have hcoef : 2048≤4*(2^bits) := by omega
  have hright := Nat.mul_le_mul_right (2^bits) hcoef
  have heq : 2^(bits+bits+2)=((2^bits)*(2^bits))*4 := by rw [Nat.pow_add,Nat.pow_add]
  have hpow : ((2^bits)*(2^bits))*4≤2^(width-2) := by
    rw [←heq]
    exact Nat.pow_le_pow_right (by decide : 1≤2) (by omega)
  have hright' : 2048*(2^bits)≤((2^bits)*(2^bits))*4 := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hright
  omega

theorem promised_volume (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat) (K : Nat)
    (hr : r∈V) (hn : V.Nodup) (ho : Completion.RootedOrder E r V order)
    (hc : TreeCompare.weight (CandidateTree.forget C.tree)≤K*(V.length+Size.arcs E V+1))
    (hm : C.leaf.length+C.rest.length+C.residue.length≤K*(V.length+Size.arcs E V+1)) :
    volume E V order C≤(2*K+6)*(V.length+Size.arcs E V+1) := by
  have hl := CandidateBounds.order_length E r V order hr hn ho
  unfold volume PaperVerifierCacheWord.volume
  calc
    _≤2*(K*(V.length+Size.arcs E V+1))+6*(V.length+Size.arcs E V+1) := by omega
    _=(2*K+6)*(V.length+Size.arcs E V+1) := by simp only [Nat.add_mul,Nat.mul_assoc]

end DynamicLexBFS.PaperVerifierRecordedDomain
