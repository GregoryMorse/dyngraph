module
public import PaperLinearPolicy

@[expose] public section

namespace DynamicLexBFS.PaperAffineQuery
open PaperAffineHash PaperLinearCursor PaperHashBuckets PaperHashChain PaperBucketRows

theorem route_coarse {width : Nat} (c : Cursor) (_hc : Valid c) (hb : c.bits+1≤width)
    (seed : Seed width) (left right : Nat) (he : route c seed left=route c seed right) :
    hashPrefix c.bits seed left=hashPrefix c.bits seed right := by
  have hl := prefix_range (width:=width) c.bits (by omega) seed left
  have hr := prefix_range (width:=width) c.bits (by omega) seed right
  have hfl := prefix_succ (width:=width) c.bits hb seed left
  have hfr := prefix_succ (width:=width) c.bits hb seed right
  unfold route at he
  simp only [Nat.pow_succ] at he
  repeat (first | split at he | omega)

theorem collision_mean {width : Nat} (bits : Nat) (hb : bits≤width) (query : Nat)
    (records : List Entry) (hq : query<2^width) (hw : ∀ entry∈records,entry.1<2^width) :
    2^bits*mean (fun seed : Seed width => collisions (hashPrefix bits seed) query records)≤
      2*records.length*samples width := by
  induction records with
  | nil => simp only [collisions,mean_constant,Nat.mul_zero,List.length_nil,Nat.zero_mul];exact Nat.le_refl 0
  | cons entry rest ih =>
    have ht := ih (fun item hi => hw item (List.mem_cons_of_mem entry hi))
    by_cases he : entry.1=query
    · have hh : (fun seed : Seed width => collisions (hashPrefix bits seed) query (entry::rest))=
          (fun seed => collisions (hashPrefix bits seed) query rest) := by
        funext seed;simp only [collisions,he,ne_eq,not_true_eq_false,false_and,ite_false,Nat.zero_add]
      rw [hh]
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul] at ht ⊢
      omega
    · have hp := pair_mean (width:=width) bits hb entry.1 query (hw entry (List.mem_cons_self)) hq he
      have hh : (fun seed : Seed width => collisions (hashPrefix bits seed) query (entry::rest))=
          (fun seed => (if hashPrefix bits seed entry.1=hashPrefix bits seed query then 1 else 0)+
            collisions (hashPrefix bits seed) query rest) := by
        funext seed;simp [collisions,he]
      rw [hh,mean_add,Nat.mul_add]
      have hsum := Nat.add_le_add hp ht
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul] at hsum ⊢
      omega

theorem coarse_mean {width : Nat} (bits : Nat) (hb : bits≤width) (query : Nat) (records : List Entry)
    (hq : query<2^width) (hw : ∀ entry∈records,entry.1<2^width) (hn : (records.map Prod.fst).Nodup)
    (hl : records.length≤2*2^bits) :
    mean (fun seed : Seed width => (bucket (hashPrefix bits seed) records query).length)≤5*samples width := by
  have hm := mean_mono (fun seed : Seed width => (bucket (hashPrefix bits seed) records query).length)
    (fun seed => 1+collisions (hashPrefix bits seed) query records) (by
      intro seed
      rw [bucket_length]
      have ho := own_bound records query hn
      omega)
  rw [mean_add,mean_constant,Nat.mul_one] at hm
  have hc := collision_mean (width:=width) bits hb query records hq hw
  have hs := Nat.mul_le_mul_left (2^bits) hm
  rw [Nat.mul_add] at hs
  have hl' := Nat.mul_le_mul_right (samples width) (Nat.mul_le_mul_left 2 hl)
  have ht : 2^bits*mean (fun seed : Seed width => (bucket (hashPrefix bits seed) records query).length)≤
      2^bits*(5*samples width) := by
    calc
      _ ≤ 2^bits*samples width+2*records.length*samples width := Nat.le_trans hs (Nat.add_le_add_left hc _)
      _ ≤ 2^bits*samples width+2*(2*2^bits)*samples width := Nat.add_le_add_left hl' _
      _ = _ := by
        rw [←Nat.mul_assoc (2^bits) 5 (samples width),Nat.mul_comm (2^bits) 5]
        simp only [Nat.mul_assoc]
        omega
  exact Nat.le_of_mul_le_mul_left ht (Nat.two_pow_pos bits)

theorem filter_length (records : List Entry) (p q : Entry → Bool)
    (h : ∀ entry,p entry=true → q entry=true) : (records.filter p).length≤(records.filter q).length := by
  induction records with
  | nil => exact Nat.le_refl 0
  | cons entry rest ih =>
    have hh := h entry
    cases hp : p entry <;> cases hq : q entry <;> simp_all <;> omega

theorem row_mean {width : Nat} (c : Cursor) (hc : Valid c) (hb : c.bits+1≤width)
    (tables : Seed width → Table) (records : List Entry) (query : Nat)
    (hm : ∀ seed,Rows (route c seed) (tables seed) records) (hq : query<2^width)
    (hf : PaperHashHistory.WellFormed width records) (hl : records.length≤2*2^c.bits) :
    mean (fun seed => ((tables seed) (route c seed query)).length)≤5*samples width := by
  have ht := coarse_mean (width:=width) c.bits (by omega) query records hq (fun entry he => (hf.2 entry he).1) hf.1 hl
  have hbnd := mean_mono (fun seed => ((tables seed) (route c seed query)).length)
    (fun seed => (bucket (hashPrefix c.bits seed) records query).length) (by
      intro seed
      rw [(hm seed (route c seed query)).length_eq]
      apply filter_length
      intro entry he
      have hr : route c seed entry.1=route c seed query := of_decide_eq_true he
      exact decide_eq_true (route_coarse c hc hb seed entry.1 query hr))
  exact Nat.le_trans hbnd ht

end DynamicLexBFS.PaperAffineQuery
