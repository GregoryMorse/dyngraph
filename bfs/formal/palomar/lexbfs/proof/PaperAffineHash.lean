module
public import PaperHashHistory

@[expose] public section

namespace DynamicLexBFS.PaperAffineHash
open PaperHashWords PaperHashSums PaperHashCount PaperHashMultiplyShift

structure Seed (width : Nat) where
  odd : Fin (2^(width-1))
  offset : Word width

def sample (width a z : Nat) : Seed width :=
  ⟨PaperHashMean.seedAt width a,word width z⟩

def value {width : Nat} (seed : Seed width) (key : Nat) : Nat :=
  ((2*seed.odd.val+1)*key+seed.offset.val)%2^width

def hashPrefix {width : Nat} (bits : Nat) (seed : Seed width) (key : Nat) : Nat :=
  value seed key / 2^(width-bits)

def mean {width : Nat} (cost : Seed width → Nat) : Nat :=
  total (2^(width-1)) (fun a => total (2^width) (fun z => cost (sample width a z)))

def samples (width : Nat) : Nat := 2^(width-1)*2^width

theorem mean_add {width : Nat} (left right : Seed width → Nat) :
    mean (fun seed => left seed+right seed)=mean left+mean right := by
  simp only [mean,total_add]

theorem mean_constant (width n : Nat) : mean (width:=width) (fun _ => n)=samples width*n := by
  simp only [mean,total_constant,samples,Nat.mul_assoc]

theorem mean_scale {width : Nat} (n : Nat) (cost : Seed width → Nat) :
    mean (fun seed => n*cost seed)=n*mean cost := by
  simp only [mean,total_scale]

theorem mean_mono {width : Nat} (left right : Seed width → Nat) (h : ∀ seed,left seed≤right seed) :
    mean left≤mean right := by
  apply total_mono
  intro a _
  exact total_mono _ _ _ (fun z _ => h (sample width a z))

theorem prefix_range {width : Nat} (bits : Nat) (hb : bits≤width) (seed : Seed width) (key : Nat) :
    hashPrefix bits seed key<2^bits := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (width-bits))).mpr
  rw [power_split width bits hb]
  exact Nat.mod_lt _ (Nat.two_pow_pos width)

theorem prefix_succ {width : Nat} (bits : Nat) (hb : bits+1≤width) (seed : Seed width) (key : Nat) :
    hashPrefix (bits+1) seed key / 2=hashPrefix bits seed key := by
  have hp : 2^(width-bits)=2^(width-(bits+1))*2 := by
    have he : width-bits=(width-(bits+1))+1 := by omega
    rw [he,Nat.pow_succ]
  simp only [hashPrefix,Nat.div_div_eq_div_mul,hp]

theorem quotient_count (bins block bucket : Nat) (hp : 0<block) (hb : bucket<bins) :
    total (bins*block) (fun z => if z/block=bucket then 1 else 0)=block := by
  have hsum := total_congr (bins*block)
    (fun z => (if z/block=bucket then 1 else 0)+(if z/block<bucket then 1 else 0))
    (fun z => if z/block<bucket+1 then 1 else 0) (by
      intro z _
      by_cases he : z/block=bucket <;> by_cases hl : z/block<bucket <;> simp [he,hl] <;> omega)
  have hlow : ∀ b, total (bins*block) (fun z => if z/block<b then 1 else 0)=min (bins*block) (b*block) := by
    intro b
    have he := total_congr (bins*block) (fun z => if z/block<b then 1 else 0)
      (fun z => if z<b*block then 1 else 0) (by
        intro z _
        simp only [Nat.div_lt_iff_lt_mul hp])
    exact he.trans (total_low _ _)
  rw [total_add,hlow,hlow] at hsum
  have hlo := Nat.mul_le_mul_right block (by omega : bucket≤bins)
  have hhi := Nat.mul_le_mul_right block (by omega : bucket+1≤bins)
  rw [Nat.min_eq_right hlo,Nat.min_eq_right hhi,Nat.add_mul,Nat.one_mul] at hsum
  omega

theorem fixed_multiplier_bucket {width : Nat} (bits : Nat) (hb : bits≤width)
    (a : Fin (2^(width-1))) (key bucket : Nat) (hk : bucket<2^bits) :
    total (2^width) (fun z => if hashPrefix bits ⟨a,word width z⟩ key=bucket then 1 else 0)=2^(width-bits) := by
  have he : (fun z => if hashPrefix bits ⟨a,word width z⟩ key=bucket then 1 else 0)=
      (fun z => if ((z+(2*a.val+1)*key)%2^width)/2^(width-bits)=bucket then 1 else 0) := by
    funext z
    simp only [hashPrefix,value,word,Nat.add_mod,Nat.mod_mod,Nat.add_comm]
  rw [he]
  have hc := quotient_count (2^bits) (2^(width-bits)) bucket (Nat.two_pow_pos (width-bits)) hk
  rw [power_split width bits hb] at hc
  exact (total_shift (2^width) ((2*a.val+1)*key)
    (fun z => if z/2^(width-bits)=bucket then 1 else 0) (Nat.two_pow_pos width)).trans hc

theorem fixed_bucket {width : Nat} (bits : Nat) (hb : bits≤width) (key bucket : Nat) (hk : bucket<2^bits) :
    2^bits*mean (fun seed : Seed width => if hashPrefix bits seed key=bucket then 1 else 0)=samples width := by
  have he : mean (fun seed : Seed width => if hashPrefix bits seed key=bucket then 1 else 0)=
      2^(width-1)*2^(width-bits) := by
    unfold mean sample
    simp only [fixed_multiplier_bucket bits hb _ key bucket hk,total_constant]
  rw [he,samples,← Nat.mul_assoc,Nat.mul_comm (2^bits) (2^(width-1)),Nat.mul_assoc,power_split width bits hb]

def mass {width : Nat} (bits bucket : Nat) (seed : Seed width) (records : List PaperHashBuckets.Entry) : Nat :=
  (records.filter (fun entry => decide (hashPrefix bits seed entry.1=bucket))).length

theorem mass_mean {width : Nat} (bits bucket : Nat) (hb : bits≤width) (hk : bucket<2^bits)
    (records : List PaperHashBuckets.Entry) :
    2^bits*mean (fun seed : Seed width => mass bits bucket seed records)=records.length*samples width := by
  induction records with
  | nil => simp only [mass,List.filter_nil,List.length_nil,mean_constant,Nat.mul_zero,Nat.zero_mul]
  | cons entry rest ih =>
    have he : (fun seed : Seed width => mass bits bucket seed (entry::rest))=
        (fun seed => (if hashPrefix bits seed entry.1=bucket then 1 else 0)+mass bits bucket seed rest) := by
      funext seed
      by_cases h : hashPrefix bits seed entry.1=bucket <;> simp [mass,h,Nat.add_comm]
    rw [he,mean_add,Nat.mul_add,fixed_bucket bits hb entry.1 bucket hk,ih]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem mass_bounded_mean {width : Nat} (bits bucket : Nat) (hb : bits≤width) (hk : bucket<2^bits)
    (records : List PaperHashBuckets.Entry) (load : Nat) (hl : records.length≤load*2^bits) :
    mean (fun seed : Seed width => mass bits bucket seed records)≤load*samples width := by
  have he := mass_mean bits bucket hb hk records
  have hm := Nat.mul_le_mul_right (samples width) hl
  rw [←he] at hm
  have hr : load*2^bits*samples width=2^bits*(load*samples width) := by
    rw [Nat.mul_comm load (2^bits),Nat.mul_assoc]
  rw [hr] at hm
  exact Nat.le_of_mul_le_mul_left hm (Nat.two_pow_pos bits)

theorem affine_collision_window {width : Nat} (bits : Nat) (_hb : bits≤width) (seed : Seed width)
    (left right : Nat) (hl : left<right) (_hr : right<2^width)
    (he : hashPrefix bits seed left=hashPrefix bits seed right) :
    window (2^width) (2^(width-bits)) (((2*seed.odd.val+1)*(right-left))%2^width)=1 := by
  have hd : left+(right-left)=right := by omega
  have ha := congrArg (fun n => (2*seed.odd.val+1)*n) hd
  simp only [Nat.mul_add] at ha
  have hs : (value seed left+((2*seed.odd.val+1)*(right-left))%2^width)%2^width=value seed right := by
    unfold value
    rw [←Nat.add_mod]
    congr 1
    omega
  have hc := modular_window (2^width) (2^(width-bits)) (value seed left) (value seed right)
    (((2*seed.odd.val+1)*(right-left))%2^width) (Nat.two_pow_pos (width-bits))
    (Nat.mod_lt _ (Nat.two_pow_pos width)) (Nat.mod_lt _ (Nat.two_pow_pos width)) hs he
  exact ite_eq_left hc

theorem pair_mean_ordered {width : Nat} (bits : Nat) (hb : bits≤width) (left right : Nat)
    (hl : left<right) (hr : right<2^width) :
    2^bits*mean (fun seed : Seed width => if hashPrefix bits seed left=hashPrefix bits seed right then 1 else 0)≤
      2*samples width := by
  have hm : mean (fun seed : Seed width => if hashPrefix bits seed left=hashPrefix bits seed right then 1 else 0)≤
      2^width*total (2^(width-1)) (fun a => window (2^width) (2^(width-bits)) (((2*a+1)*(right-left))%2^width)) := by
    unfold mean
    rw [←total_scale]
    apply total_mono
    intro a ha
    rw [←total_constant]
    apply total_mono
    intro z hz
    dsimp only
    have hs : (sample width a z).odd.val=a := by
      simp only [sample,PaperHashMean.seedAt_eq a ha]
    by_cases he : hashPrefix bits (sample width a z) left=hashPrefix bits (sample width a z) right
    · rw [ite_eq_left he]
      have hh := affine_collision_window bits hb (sample width a z) left right hl hr he
      rw [hs] at hh
      rw [hh]
      exact Nat.le_refl 1
    · rw [ite_eq_right he];exact Nat.zero_le _
  have hc := difference_window_count width bits (right-left) hb (by omega) (by omega)
  have ht := Nat.mul_le_mul_left (2^bits) (Nat.le_trans hm (Nat.mul_le_mul_left (2^width) hc))
  have hp : 2^width=2*2^(width-1) := by
    have hw : 1≤width := by
      cases width with
      | zero => simp only [Nat.pow_zero] at hr;omega
      | succ width => omega
    simpa only [Nat.pow_one] using (power_split width 1 hw).symm
  have he : 2^bits*(2^width*2^(width-bits))=2*samples width := by
    rw [←Nat.mul_assoc,Nat.mul_comm (2^bits) (2^width),Nat.mul_assoc,power_split width bits hb]
    rw [samples]
    exact (congrArg (fun n => n*2^width) hp).trans (Nat.mul_assoc 2 (2^(width-1)) (2^width))
  rw [he] at ht
  exact ht

theorem pair_mean {width : Nat} (bits : Nat) (hb : bits≤width) (left right : Nat)
    (hl : left<2^width) (hr : right<2^width) (hn : left≠right) :
    2^bits*mean (fun seed : Seed width => if hashPrefix bits seed left=hashPrefix bits seed right then 1 else 0)≤
      2*samples width := by
  by_cases he : left<right
  · exact pair_mean_ordered bits hb left right he hr
  · have ht := pair_mean_ordered bits hb right left (by omega) hl
    simpa only [eq_comm] using ht

end DynamicLexBFS.PaperAffineHash
