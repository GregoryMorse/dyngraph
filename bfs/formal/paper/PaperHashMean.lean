module
public import PaperHashChain

@[expose] public section

/-! Exact finite uniform means for the actual chained dictionary. The seed
is uniform among odd multipliers and may be retained across all requests.
No pair-collision or primitive-mean contract is supplied by a caller. -/
namespace DynamicLexBFS.PaperHashMean
open PaperHashWords PaperHashMultiplyShift PaperHashSums PaperHashBuckets PaperHashChain PaperVerifierMeter
variable {width bits : Nat}

def seedAt (width raw : Nat) : Seed width :=
  ⟨raw%(2^(width-1)),Nat.mod_lt _ (Nat.two_pow_pos (width-1))⟩

theorem seedAt_eq (raw : Nat) (hr : raw<2^(width-1)) : seedAt width raw=⟨raw,hr⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hr)

theorem pair_mean (hw : 0<width) (hb : bits≤width) (query k : Nat)
    (hq : query<2^width) (hk : k<2^width) (hne : k≠query) :
    2^bits*total (2^(width-1)) (fun raw =>
      if hashKey hw hb (seedAt width raw) k=hashKey hw hb (seedAt width raw) query then 1 else 0) ≤ 2*2^(width-1) := by
  have hn : word width k≠word width query := by
    intro he
    have hv := congrArg Fin.val he
    rw [word_value width k hk,word_value width query hq] at hv
    exact hne hv
  have hc := (PaperHashUniversal.uniform_collision_factor_two bits hw hb (word width k) (word width query) hn).2
  have he : total (2^(width-1)) (fun raw =>
      if hashKey hw hb (seedAt width raw) k=hashKey hw hb (seedAt width raw) query then 1 else 0)=
      PaperHashUniversal.collisionCount bits hw hb (word width k) (word width query) := by
    unfold PaperHashUniversal.collisionCount
    apply total_congr
    intro raw hr
    rw [dite_eq_left hr,seedAt_eq raw hr]
    simp only [hashKey,Fin.ext_iff]
    rfl
  rw [he]
  exact hc

theorem collisions_mean (hw : 0<width) (hb : bits≤width) (query : Nat) (records : List Entry)
    (hq : query<2^width) (hkeys : ∀ entry ∈ records, entry.1<2^width) :
    2^bits*total (2^(width-1)) (fun raw => collisions (hashKey hw hb (seedAt width raw)) query records) ≤
      2*records.length*2^(width-1) := by
  induction records with
  | nil => simp only [collisions,total_constant,List.length_nil,Nat.mul_zero,Nat.zero_mul]; exact Nat.le_refl 0
  | cons pair rest ih =>
    have ht := ih (fun entry he => hkeys entry (List.mem_cons_of_mem pair he))
    by_cases he : pair.1=query
    · have hh : (fun raw => collisions (hashKey hw hb (seedAt width raw)) query (pair::rest))=
          (fun raw => collisions (hashKey hw hb (seedAt width raw)) query rest) := by
        funext raw; simp [collisions,he]
      rw [hh]
      have hl : rest.length≤(pair::rest).length := by simp only [List.length_cons]; omega
      exact Nat.le_trans ht (Nat.mul_le_mul_right (2^(width-1)) (Nat.mul_le_mul_left 2 hl))
    · have hp := pair_mean hw hb query pair.1 hq (hkeys pair (List.mem_cons_self)) he
      have hh : (fun raw => collisions (hashKey hw hb (seedAt width raw)) query (pair::rest))=
          (fun raw => (if hashKey hw hb (seedAt width raw) pair.1=hashKey hw hb (seedAt width raw) query then 1 else 0)+
            collisions (hashKey hw hb (seedAt width raw)) query rest) := by
        funext raw; simp [collisions,he]
      rw [hh,total_add,Nat.mul_add]
      calc
        _ ≤ 2*2^(width-1)+2*rest.length*2^(width-1) := Nat.add_le_add hp ht
        _ = _ := by simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul]; omega

theorem bucket_mean (hw : 0<width) (hb : bits≤width) (query : Nat) (records : List Entry)
    (hq : query<2^width) (hkeys : ∀ entry ∈ records, entry.1<2^width)
    (hn : (records.map Prod.fst).Nodup) (hload : records.length≤2^bits) :
    total (2^(width-1)) (fun raw => (bucket (hashKey hw hb (seedAt width raw)) records query).length) ≤
      3*2^(width-1) := by
  have hm := total_mono (2^(width-1))
    (fun raw => (bucket (hashKey hw hb (seedAt width raw)) records query).length)
    (fun raw => 1+collisions (hashKey hw hb (seedAt width raw)) query records)
    (by intro raw _; rw [bucket_length]; have h := own_bound records query hn; omega)
  rw [total_add,total_constant,Nat.mul_one] at hm
  have hc := collisions_mean hw hb query records hq hkeys
  have hs := Nat.mul_le_mul_left (2^bits) hm
  rw [Nat.mul_add] at hs
  have hl := Nat.mul_le_mul_right (2^(width-1)) (Nat.mul_le_mul_left 2 hload)
  have hfinal : 2^bits*total (2^(width-1))
      (fun raw => (bucket (hashKey hw hb (seedAt width raw)) records query).length) ≤
      2^bits*(3*2^(width-1)) := by
    calc
      _ ≤ 2^bits*2^(width-1)+2*records.length*2^(width-1) := Nat.le_trans hs (Nat.add_le_add_left hc _)
      _ ≤ 2^bits*2^(width-1)+2*2^bits*2^(width-1) := Nat.add_le_add_left hl _
      _ = _ := by
        rw [← Nat.mul_assoc (2^bits) 3 (2^(width-1)),Nat.mul_comm (2^bits) 3]
        simp only [Nat.mul_assoc]
        omega
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.two_pow_pos bits)

theorem step_mean (hw : 0<width) (hb : bits≤width) (tables : Nat → Table) (records : List Entry)
    (action : Action width)
    (hmodel : ∀ raw, raw<2^(width-1) → Model (hashKey hw hb (seedAt width raw)) (tables raw) records)
    (hn : (records.map Prod.fst).Nodup) (hwords : ∀ entry ∈ records, entry.1<2^width ∧ entry.2<2^width)
    (hload : records.length≤2^bits) :
    total (2^(width-1)) (fun raw => units (step hw hb (seedAt width raw) (tables raw) action)) ≤
      4096*2^(width-1) := by
  have hkey : key action<2^width := by cases action <;> exact Fin.isLt _
  have hbuck := bucket_mean hw hb (key action) records hkey (fun entry he => (hwords entry he).1) hn hload
  have hm := total_mono (2^(width-1))
    (fun raw => units (step hw hb (seedAt width raw) (tables raw) action))
    (fun raw => 1024*((bucket (hashKey hw hb (seedAt width raw)) records (key action)).length+1)) (by
      intro raw hr
      have hc := step_bound hw hb (seedAt width raw) (tables raw) action
      rw [(hmodel raw hr) (hashKey hw hb (seedAt width raw) (key action))] at hc
      exact hc)
  rw [total_scale,total_add,total_constant,Nat.mul_one] at hm
  omega

end DynamicLexBFS.PaperHashMean
