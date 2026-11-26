module
public import WordHashOddUnits

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.FiniteHashSums
open WordHashOddUnits

def total (count : Nat) (cost : Nat → Nat) : Nat := ((List.range count).map cost).sum

theorem total_zero (cost : Nat → Nat) : total 0 cost=0 := rfl

theorem total_succ (count : Nat) (cost : Nat → Nat) : total (count+1) cost=total count cost+cost count := by
  simp only [total,List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem total_congr (count : Nat) (left right : Nat → Nat) (he : ∀ index,index<count → left index=right index) :
    total count left=total count right := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [total_succ,total_succ,ih (by intro index hi;exact he index (by omega)),he count (by omega)]

theorem total_add (count : Nat) (left right : Nat → Nat) :
    total count (fun index=>left index+right index)=total count left+total count right := by
  induction count with
  | zero => rfl
  | succ count ih => rw [total_succ,total_succ,total_succ,ih];omega

theorem total_constant (count value : Nat) : total count (fun _=>value)=count*value := by
  induction count with
  | zero => simp only [total_zero,Nat.zero_mul]
  | succ count ih => rw [total_succ,ih,Nat.succ_mul]

theorem total_scale (count factor : Nat) (cost : Nat → Nat) :
    total count (fun index=>factor*cost index)=factor*total count cost := by
  induction count with
  | zero => simp only [total_zero,Nat.mul_zero]
  | succ count ih => rw [total_succ,total_succ,ih,Nat.mul_add]

theorem total_mono (count : Nat) (left right : Nat → Nat) (he : ∀ index,index<count → left index≤right index) :
    total count left≤total count right := by
  induction count with
  | zero => exact Nat.le_refl 0
  | succ count ih =>
    rw [total_succ,total_succ]
    exact Nat.add_le_add (ih (by intro index hi;exact he index (by omega))) (he count (by omega))

theorem total_split (first second : Nat) (cost : Nat → Nat) :
    total (first+second) cost=total first cost+total second (fun index=>cost (first+index)) := by
  induction second with
  | zero => simp only [Nat.add_zero,total_zero]
  | succ second ih => rw [Nat.add_succ,total_succ,ih,total_succ];omega

theorem total_periodic (blocks period : Nat) (cost : Nat → Nat) :
    total (blocks*period) (fun index=>cost (index%period))=blocks*total period cost := by
  induction blocks with
  | zero => simp only [Nat.zero_mul,total_zero]
  | succ blocks ih =>
    have ht : total period (fun index=>cost ((blocks*period+index)%period))=total period cost:=by
      apply total_congr
      intro index hi
      simp [Nat.add_mod,Nat.mod_eq_of_lt hi]
    rw [Nat.succ_mul,total_split,ih,ht,Nat.succ_mul]

theorem total_low (count bound : Nat) : total count (fun index=>if index<bound then 1 else 0)=min count bound := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [total_succ,ih]
    split <;> omega

theorem total_upper (count cutoff : Nat) : total count (fun index=>if cutoff≤index then 1 else 0)=count-min count cutoff := by
  have hh:=total_congr count (fun index=>(if index<cutoff then 1 else 0)+(if cutoff≤index then 1 else 0))
    (fun _=>1) (by intro index hi;by_cases h:index<cutoff <;> simp_all)
  rw [total_add,total_low,total_constant,Nat.mul_one] at hh
  omega

theorem total_window (count bound : Nat) :
    total count (fun index=>if index<bound ∨ count-bound≤index then 1 else 0)≤2*bound := by
  have hm:=total_mono count (fun index=>if index<bound ∨ count-bound≤index then 1 else 0)
    (fun index=>(if index<bound then 1 else 0)+(if count-bound≤index then 1 else 0)) (by
      intro index hi
      by_cases hl:index<bound <;> by_cases hr:count-bound≤index <;> simp [hl,hr])
  rw [total_add,total_low,total_upper] at hm
  omega

theorem permutation_sum (left right : List Nat) (hp : left.Perm right) : left.sum=right.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap _ _ _ => simp only [List.sum_cons];omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem shift_perm (count offset : Nat) (hn : 0<count) :
    ((List.range count).map (fun index=>(index+offset)%count)).Perm (List.range count) := by
  let f:=fun index=>(index+offset)%count
  have hb : ∀ index∈List.range count,f index<(List.range count).length:=by
    intro index hi;simpa only [List.length_range] using Nat.mod_lt (index+offset) hn
  have hi : ∀ left∈List.range count,∀ right∈List.range count,f left=f right → left=right:=by
    intro left hl right hr he
    have hd:=mod_difference count (left+offset) (right+offset) he
    have hd':=mod_difference count (right+offset) (left+offset) he.symm
    rw [Nat.add_sub_add_right] at hd hd'
    have hlb:=List.mem_range.mp hl
    have hrb:=List.mem_range.mp hr
    have hz:=Nat.mod_eq_zero_of_dvd hd
    have hz':=Nat.mod_eq_zero_of_dvd hd'
    rw [Nat.mod_eq_of_lt (by omega : left-right<count)] at hz
    rw [Nat.mod_eq_of_lt (by omega : right-left<count)] at hz'
    omega
  have hnodup:=WordHashDenseOccupancy.mapped_nodup (List.range count) f List.nodup_range hi
  apply (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr
  intro index
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨key,hk,rfl⟩
    exact List.mem_range.mpr (by simpa only [List.length_range] using hb key hk)
  · intro hm
    obtain ⟨key,hk,he⟩:=WordHashDenseOccupancy.finite_full (List.range count) f List.nodup_range hb hi index
      (by simpa only [List.length_range] using List.mem_range.mp hm)
    exact List.mem_map.mpr ⟨key,hk,he⟩

theorem total_shift (count offset : Nat) (cost : Nat → Nat) (hn : 0<count) :
    total count (fun index=>cost ((index+offset)%count))=total count cost := by
  simpa only [total,List.map_map,Function.comp_def] using permutation_sum _ _ ((shift_perm count offset hn).map cost)

theorem total_odd_affine (seed bits offset : Nat) (cost : Nat → Nat) :
    total (2^bits) (fun index=>cost (((2*seed+1)*index+offset)%(2^bits)))=total (2^bits) cost := by
  have hh:=odd_uniform_sum seed bits (fun value=>cost ((value+offset)%(2^bits)))
  have he : total (2^bits) (fun index=>cost (((2*seed+1)*index+offset)%(2^bits)))=
      total (2^bits) (fun index=>cost ((index+offset)%(2^bits))):=by
    simpa only [total,Nat.add_mod,Nat.mod_mod] using hh
  exact he.trans (total_shift (2^bits) offset cost (Nat.two_pow_pos bits))

end DynamicLexBFS.FiniteHashSums
