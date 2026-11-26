module
public import Std

@[expose] public section


/-! A finite weighted cost model. Local primitive mean bounds imply a
trace mean bound by addition; no independence or total-cost premise is used.
Instantiation with the executed update and its representation is separate. -/
namespace DynamicLexBFS.WeightedPrimitiveCost
variable {σ π : Type}

def mass (weight : σ → Nat) : List σ → Nat
  | [] => 0
  | seed::seeds => weight seed+mass weight seeds

def weighted (weight cost : σ → Nat) : List σ → Nat
  | [] => 0
  | seed::seeds => weight seed*cost seed+weighted weight cost seeds

def traceCost (cost : π → σ → Nat) : List π → σ → Nat
  | [], _ => 0
  | op::ops, seed => cost op seed+traceCost cost ops seed

theorem weighted_zero (weight : σ → Nat) (seeds : List σ) :
    weighted weight (fun _ => 0) seeds=0 := by
  induction seeds with
  | nil => rfl
  | cons seed seeds ih => simp only [weighted,Nat.mul_zero,Nat.zero_add,ih]

theorem weighted_add (weight first second : σ → Nat) (seeds : List σ) :
    weighted weight (fun seed => first seed+second seed) seeds=
      weighted weight first seeds+weighted weight second seeds := by
  induction seeds with
  | nil => rfl
  | cons seed seeds ih =>
    simp only [weighted,Nat.mul_add,ih]
    omega

theorem weighted_mono (weight first second : σ → Nat) (seeds : List σ)
    (h : ∀ seed ∈ seeds, first seed ≤ second seed) :
    weighted weight first seeds ≤ weighted weight second seeds := by
  induction seeds with
  | nil => exact Nat.le_refl 0
  | cons seed seeds ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left (weight seed) (h seed (by simp)))
      (ih (fun other ho => h other (List.mem_cons_of_mem seed ho)))

theorem weighted_constant (weight : σ → Nat) (seeds : List σ) (C : Nat) :
    weighted weight (fun _ => C) seeds=C*mass weight seeds := by
  induction seeds with
  | nil => simp only [weighted,mass,Nat.mul_zero]
  | cons seed seeds ih =>
    simp only [weighted,mass,ih,Nat.mul_add]
    rw [Nat.mul_comm (weight seed) C]

theorem trace_bound (weight : σ → Nat) (seeds : List σ) (cost : π → σ → Nat)
    (ops : List π) (C : Nat)
    (h : ∀ op ∈ ops, weighted weight (cost op) seeds ≤ C*mass weight seeds) :
    weighted weight (traceCost cost ops) seeds ≤ C*ops.length*mass weight seeds := by
  induction ops with
  | nil => simpa only [traceCost,weighted_zero,List.length_nil,Nat.mul_zero,Nat.zero_mul] using Nat.le_refl 0
  | cons op ops ih =>
    have hp := h op (by simp)
    have hr := ih (fun other ho => h other (List.mem_cons_of_mem op ho))
    calc
      weighted weight (traceCost cost (op::ops)) seeds=
          weighted weight (cost op) seeds+weighted weight (traceCost cost ops) seeds :=
        weighted_add weight (cost op) (traceCost cost ops) seeds
      _ ≤ C*mass weight seeds+C*ops.length*mass weight seeds := Nat.add_le_add hp hr
      _ = C*(op::ops).length*mass weight seeds := by
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul]
        omega

theorem count_lift (weight : σ → Nat) (seeds : List σ) (cost : π → σ → Nat)
    (ops : List π) (C budget : Nat)
    (h : ∀ op ∈ ops, weighted weight (cost op) seeds ≤ C*mass weight seeds)
    (hc : ops.length ≤ budget) :
    weighted weight (traceCost cost ops) seeds ≤ C*budget*mass weight seeds :=
  Nat.le_trans (trace_bound weight seeds cost ops C h)
    (Nat.mul_le_mul_right (mass weight seeds) (Nat.mul_le_mul_left C hc))

theorem positive_mass_lift (weight : σ → Nat) (seeds : List σ) (cost : π → σ → Nat)
    (ops : List π) (C budget : Nat) (hp : 0 < mass weight seeds)
    (h : ∀ op ∈ ops, weighted weight (cost op) seeds ≤ C*mass weight seeds)
    (hc : ops.length ≤ budget) :
    0 < mass weight seeds ∧ weighted weight (traceCost cost ops) seeds ≤ C*budget*mass weight seeds :=
  ⟨hp,count_lift weight seeds cost ops C budget h hc⟩

end DynamicLexBFS.WeightedPrimitiveCost
