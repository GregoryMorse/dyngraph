module
public import PaperVerifierWordCompare
public import PaperRecordWordProgram

@[expose] public section

/-! Derive canonical output word fields from mathematical replay and the
already proved recorder equivalence. No extra heap refinement is needed. -/
namespace DynamicLexBFS.PaperVerifierReplayFields
open History PaperVerifierWordCompare

theorem equiv_fits (bits : Nat) {a b : Tree Nat} (he : Equiv a b) (hb : Fits bits b) : Fits bits a := by
  induction he with
  | cell hp => exact fun v hv => hb v (hp.mem_iff.mp hv)
  | done v t => exact hb
  | branch hl hr ihl ihr => exact ⟨hb.1,hb.2.1,hb.2.2.1,ihl hb.2.2.2.1,ihr hb.2.2.2.2⟩

theorem refine_fits (bits p t : Nat) (A : Nat → Bool) (h : Tree Nat)
    (hp : p<2^bits) (ht : t<2^bits) (hf : Fits bits h) : Fits bits (refine p t A h) := by
  induction h with
  | cell C =>
    simp only [refine,MemberLists.record]
    split
    · exact hf
    · exact ⟨hp,ht,(by intro v hv;cases hv),
        (fun v hv => hf v (List.mem_filter.mp hv).1),fun v hv => hf v (List.mem_filter.mp hv).1⟩
  | done v s => exact hf
  | branch k s cache l r ihl ihr => exact ⟨hf.1,hf.2.1,hf.2.2.1,ihl hf.2.2.2.1,ihr hf.2.2.2.2⟩

theorem pop_fits (bits v t : Nat) (h : Tree Nat)
    (hv : v<2^bits) (ht : t<2^bits) (hf : Fits bits h) : Fits bits (pop v t h) := by
  induction h with
  | cell C =>
    simp only [pop]
    split
    · split
      · exact ⟨hv,ht⟩
      · exact ⟨hv,ht,(by intro q hq;cases hq),⟨hv,ht⟩,fun q hq => hf q (List.mem_of_mem_erase hq)⟩
    · exact hf
  | done w s => exact hf
  | branch k s cache l r ihl ihr => exact ⟨hf.1,hf.2.1,hf.2.2.1,ihl hf.2.2.2.1,ihr hf.2.2.2.2⟩

theorem run_fits (bits : Nat) (E : Nat → Nat → Bool) (t : Nat) (order : List Nat) (h : Tree Nat)
    (hv : ∀ v,v∈order → v<2^bits) (ht : t+order.length<2^bits) (hf : Fits bits h) : Fits bits (run E t order h) := by
  induction order generalizing t h with
  | nil => exact hf
  | cons v vs ih =>
    have hb : v<2^bits := hv v List.mem_cons_self
    have ht' : t<2^bits := by simp only [List.length_cons] at ht;omega
    exact ih (t+1) (step E v t h) (fun q hq => hv q (List.mem_cons_of_mem v hq))
      (by simp only [List.length_cons] at ht;omega) (refine_fits bits v t (E v) _ hb ht' (pop_fits bits v t h hb ht' hf))

theorem initial_fits (bits r : Nat) (V : List Nat) (hr : r∈V) (hv : ∀ v,v∈V → v<2^bits) : Fits bits (Size.initial r V) := by
  unfold Size.initial
  split
  · intro v he;have he' : v=r := List.mem_singleton.mp he;subst v;exact hv r hr
  · exact ⟨True.intro,Nat.two_pow_pos bits,(by intro v he;cases he),
      (by intro v he;have he' : v=r := List.mem_singleton.mp he;subst v;exact hv r hr),
      fun v he => hv v (List.mem_of_mem_erase he)⟩

theorem order_subset (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (hr : r∈V) (hn : V.Nodup) (ho : Completion.RootedOrder E r V order) : ∀ v,v∈order → v∈V := by
  have hne : order≠[] := by intro he;have h := ho.1;simp only [he,List.head?_nil] at h;cases h
  exact (Completion.ready_prefix E r V order hr hn hne ho.2.2.2).subset

theorem canonical_fits (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (actual : Tree Nat)
    (hr : r∈V) (hn : V.Nodup) (ho : Completion.RootedOrder E r V order)
    (hv : ∀ v,v∈V → v<2^bits) (ht : V.length+1<2^bits)
    (he : Equiv actual (run E 1 order (Size.initial r V))) : Fits bits actual := by
  have hl := CandidateBounds.order_length E r V order hr hn ho
  exact equiv_fits bits he (run_fits bits E 1 order _
    (fun v hmem => hv v (order_subset E r V order hr hn ho v hmem)) (by omega) (initial_fits bits r V hr hv))

end DynamicLexBFS.PaperVerifierReplayFields
