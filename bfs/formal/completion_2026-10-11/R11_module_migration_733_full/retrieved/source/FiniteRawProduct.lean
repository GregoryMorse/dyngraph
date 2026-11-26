module
public import WordHashSeedMetadata

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.FiniteRawProduct
open FiniteHashSums

-- Unnormalized counting measure on independent finite coordinates.
def total (alphabet : Nat) : Nat → (List Nat → Nat) → Nat
  | 0,cost => cost []
  | draws+1,cost => FiniteHashSums.total alphabet (fun head=>total alphabet draws (fun tail=>cost (head::tail)))

def Supported (alphabet draws : Nat) (world : List Nat) : Prop :=
  world.length=draws ∧ ∀ value∈world,value<alphabet

theorem congr (alphabet draws : Nat) (left right : List Nat → Nat)
    (he : ∀ world,Supported alphabet draws world → left world=right world) :
    total alphabet draws left=total alphabet draws right := by
  induction draws generalizing left right with
  | zero => exact he [] ⟨rfl,by intro value hv;cases hv⟩
  | succ draws ih =>
    unfold total
    apply total_congr
    intro head hh
    apply ih
    intro tail ht
    apply he
    refine ⟨by simp only [List.length_cons,ht.1],?_⟩
    intro value hv
    rcases List.mem_cons.mp hv with hv|hv
    · subst value;exact hh
    · exact ht.2 value hv

theorem constant (alphabet draws value : Nat) : total alphabet draws (fun _=>value)=alphabet^draws*value := by
  induction draws with
  | zero => simp only [total,Nat.pow_zero,Nat.one_mul]
  | succ draws ih =>
    simp only [total,ih,total_constant,Nat.pow_succ]
    simpa only [Nat.mul_assoc] using (Nat.mul_left_comm alphabet (alphabet^draws) value)

theorem scale (alphabet draws factor : Nat) (cost : List Nat → Nat) :
    total alphabet draws (fun world=>factor*cost world)=factor*total alphabet draws cost := by
  induction draws generalizing cost with
  | zero => rfl
  | succ draws ih => simp only [total,ih,total_scale]

theorem add (alphabet draws : Nat) (left right : List Nat → Nat) :
    total alphabet draws (fun world=>left world+right world)=total alphabet draws left+total alphabet draws right := by
  induction draws generalizing left right with
  | zero => rfl
  | succ draws ih => simp only [total,ih,total_add]

theorem mono (alphabet draws : Nat) (left right : List Nat → Nat)
    (he : ∀ world,Supported alphabet draws world → left world≤right world) :
    total alphabet draws left≤total alphabet draws right := by
  induction draws generalizing left right with
  | zero => exact he [] ⟨rfl,by intro value hv;cases hv⟩
  | succ draws ih =>
    unfold total
    apply total_mono
    intro head hh
    apply ih
    intro tail ht
    apply he
    refine ⟨by simp only [List.length_cons,ht.1],?_⟩
    intro value hv
    rcases List.mem_cons.mp hv with hv|hv
    · subst value;exact hh
    · exact ht.2 value hv

theorem halves (alphabet draws : Nat) (cost : List Nat → Nat) :
    total (2*alphabet) draws (fun world=>cost (world.map (fun value=>value/2)))=
      2^draws*total alphabet draws cost := by
  induction draws generalizing cost with
  | zero => simp only [total,List.map_nil,Nat.pow_zero,Nat.one_mul]
  | succ draws ih =>
    change FiniteHashSums.total (2*alphabet) (fun head=>total (2*alphabet) draws
      (fun tail=>cost (head/2::tail.map (fun value=>value/2))))=_
    calc
      _ = FiniteHashSums.total (2*alphabet) (fun head=>2^draws*total alphabet draws (fun tail=>cost (head/2::tail))) := by
        apply total_congr
        intro head hh
        exact ih (fun tail=>cost (head/2::tail))
      _ = _ := by
        rw [total_scale,WordHashSeedMetadata.total_double_half alphabet (fun head=>total alphabet draws (fun tail=>cost (head::tail)))]
        simp only [total,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm]

theorem prefix_halves (alphabet draws : Nat) (fixedPrefix : List Nat) (cost : List Nat → Nat) :
    total (2*alphabet) draws (fun suffix=>cost (fixedPrefix++suffix.map (fun value=>value/2)))=
      2^draws*total alphabet draws (fun suffix=>cost (fixedPrefix++suffix)) :=
  halves alphabet draws (fun suffix=>cost (fixedPrefix++suffix))

end DynamicLexBFS.FiniteRawProduct
