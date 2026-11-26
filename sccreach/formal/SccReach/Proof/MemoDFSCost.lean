module

public import SccReach.Proof.MemoDFS
public import SccReach.Proof.AmortSums
public import SccReach.Basic.DAG

/-! X18: the number of operations of the memoised search `reachFrom` (cost of the released deletion and batch deletion).

`MSN` and `RunN` are `MS` and `Run` with the number of units: one per iteration of the `while` loop, plus the neighbours pushed
when a new vertex is allocated, plus the size of the set that `reachFrom[r] |= reachFrom[v]` copies (a skipped entry costs one).
`RunN.cost_init`: for `lr` the list of start vertices the total is at most `|lr| + n + (n + 3) * (sum over x of |nb x|)`.
The potential is `(n + 2) |stack|` plus, for every vertex `x` without an entry in the dict, `1 + (n + 3) |nb x|`. -/

namespace SccReach

public section

namespace MemoDFS

open Classical

variable {n : Nat}

/-- The units of one iteration of the `while` loop. -/
@[expose] noncomputable def stepCost (nb : Fin n → List (Fin n)) : Cfg n → Nat
  | ⟨[], _⟩ => 0
  | ⟨(r, v) :: _, rf⟩ =>
    match rf v with
    | none => 1 + (nb v).length
    | some Sv => if v ∈ Sx rf r then 1 else 1 + Sv.card

inductive MSN (nb : Fin n → List (Fin n)) (V : VSet n) : Cfg n → Cfg n → Nat → Prop
  | refl (c : Cfg n) : MSN nb V c c 0
  | step {c c' c'' : Cfg n} {k : Nat} : MemoDFS.step nb V c = some c' → MSN nb V c' c'' k →
      MSN nb V c c'' (stepCost nb c + k)

inductive RunN (nb : Fin n → List (Fin n)) (V : VSet n) : List (Fin n) → RF n → RF n → Nat → Prop
  | nil {rf : RF n} : RunN nb V [] rf rf 0
  | skip {r : Fin n} {rs : List (Fin n)} {rf rf' : RF n} {k : Nat} :
      rf r ≠ none → RunN nb V rs rf rf' k → RunN nb V (r :: rs) rf rf' (k + 1)
  | go {r : Fin n} {rs : List (Fin n)} {rf rf1 rf' : RF n} {k1 k2 : Nat} :
      rf r = none →
      MSN nb V ⟨(nb r).map (fun z => (r, z)), setRF rf r (some ∅)⟩ ⟨[], rf1⟩ k1 →
      RunN nb V rs rf1 rf' k2 → RunN nb V (r :: rs) rf rf' ((1 + (nb r).length) + k1 + k2)

variable {nb : Fin n → List (Fin n)} {V : VSet n}

theorem MSN.toMS {c c' : Cfg n} {k : Nat} (h : MSN nb V c c' k) : MS nb V c c' := by
  induction h with
  | refl c => exact MS.refl c
  | step hs _ ih => exact MS.step hs ih

theorem MS.toMSN {c c' : Cfg n} (h : MS nb V c c') : ∃ k, MSN nb V c c' k := by
  induction h with
  | refl c => exact ⟨0, MSN.refl c⟩
  | step hs _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨_, MSN.step hs hk⟩

theorem RunN.toRun {lr : List (Fin n)} {rf rf' : RF n} {k : Nat} (h : RunN nb V lr rf rf' k) : Run nb V lr rf rf' := by
  induction h with
  | nil => exact Run.nil
  | skip hr _ ih => exact Run.skip hr ih
  | go hr hm _ ih => exact Run.go hr hm.toMS ih

theorem Run.toRunN {lr : List (Fin n)} {rf rf' : RF n} (h : Run nb V lr rf rf') : ∃ k, RunN nb V lr rf rf' k := by
  induction h with
  | nil => exact ⟨0, RunN.nil⟩
  | skip hr _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨_, RunN.skip hr hk⟩
  | go hr hm _ ih =>
    obtain ⟨k1, h1⟩ := hm.toMSN
    obtain ⟨k2, h2⟩ := ih
    exact ⟨_, RunN.go hr h1 h2⟩

/-! ### The potential -/

/-- The weight of the vertices that have no entry in the dict yet. -/
@[expose] noncomputable def Upot (nb : Fin n → List (Fin n)) (rf : RF n) : Nat :=
  Amort.sumF fun x => if rf x = none then 1 + (n + 3) * (nb x).length else 0

@[expose] noncomputable def Ppot (nb : Fin n → List (Fin n)) (K : List (Fin n × Fin n)) (rf : RF n) : Nat :=
  (n + 2) * K.length + Upot nb rf

theorem Upot_setRF_le (nb : Fin n → List (Fin n)) (rf : RF n) (x : Fin n) (S : VSet n) :
    Upot nb (setRF rf x (some S)) ≤ Upot nb rf := by
  unfold Upot
  apply Amort.sumF_le
  intro y
  by_cases hy : y = x
  · subst hy
    rw [setRF_same]
    simp
  · rw [setRF_ne rf _ hy]
    exact Nat.le_refl _

theorem Upot_alloc (nb : Fin n → List (Fin n)) (rf : RF n) (v : Fin n) (hv : rf v = none) :
    Upot nb (setRF rf v (some ∅)) + (1 + (n + 3) * (nb v).length) = Upot nb rf := by
  unfold Upot
  rw [← Amort.sumF_single v (1 + (n + 3) * (nb v).length), ← Amort.sumF_add]
  apply Amort.sumF_congr
  intro y
  by_cases hy : y = v
  · subst hy
    rw [setRF_same, hv]
    simp
  · rw [setRF_ne rf _ hy]
    simp [hy]

theorem step_cost {c c' : Cfg n} (h : MemoDFS.step nb V c = some c') :
    stepCost nb c + Ppot nb c'.stack c'.rf ≤ Ppot nb c.stack c.rf := by
  rcases c with ⟨K, rf⟩
  cases K with
  | nil => simp [MemoDFS.step] at h
  | cons e K =>
    rcases e with ⟨r, v⟩
    cases hv : rf v with
    | none =>
      simp only [MemoDFS.step, hv] at h
      cases h
      have := Upot_alloc nb rf v hv
      simp only [stepCost, hv, Ppot, List.length_append, List.length_map, List.length_cons]
      have e1 : (n + 2) * ((nb v).length + (K.length + 1)) = (n + 2) * (nb v).length + (n + 2) * (K.length + 1) := Nat.mul_add _ _ _
      have e2 : (n + 3) * (nb v).length = (n + 2) * (nb v).length + (nb v).length := by simp only [Nat.add_mul]; omega
      omega
    | some Sv =>
      simp only [MemoDFS.step, hv] at h
      by_cases hm : v ∈ Sx rf r
      · rw [if_pos hm] at h
        cases h
        simp only [stepCost, hv, if_pos hm, Ppot, List.length_cons]
        have : (n + 2) * (K.length + 1) = (n + 2) * K.length + (n + 2) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · rw [if_neg hm] at h
        cases h
        have hU := Upot_setRF_le nb rf r (absorbSet V (Sx rf r) v Sv)
        have hc := VSet.card_le Sv
        simp only [stepCost, hv, if_neg hm, Ppot, List.length_cons]
        have : (n + 2) * (K.length + 1) = (n + 2) * K.length + (n + 2) := by rw [Nat.mul_add, Nat.mul_one]
        omega

theorem MSN.cost {c c' : Cfg n} {k : Nat} (h : MSN nb V c c' k) : k + Ppot nb c'.stack c'.rf ≤ Ppot nb c.stack c.rf := by
  induction h with
  | refl c => omega
  | step hs _ ih =>
    have := step_cost hs
    omega

/-- **Cost of the memoised search.** -/
theorem RunN.cost {lr : List (Fin n)} {rf rf' : RF n} {k : Nat} (h : RunN nb V lr rf rf' k) :
    k + Upot nb rf' ≤ lr.length + Upot nb rf := by
  induction h with
  | nil => omega
  | skip _ _ ih => simp only [List.length_cons]; omega
  | @go r rs rf rf1 rf' k1 k2 hr hm _ ih =>
    have h1 := hm.cost
    have h2 := Upot_alloc nb rf r hr
    simp only [Ppot, List.length_map, List.length_nil, Nat.mul_zero, Nat.zero_add] at h1
    simp only [List.length_cons]
    have e2 : (n + 3) * (nb r).length = (n + 2) * (nb r).length + (nb r).length := by simp only [Nat.add_mul]; omega
    omega

theorem Upot_init_le (nb : Fin n → List (Fin n)) :
    Upot nb (fun _ => none) ≤ n + (n + 3) * Amort.sumF (fun x => (nb x).length) := by
  unfold Upot
  have : Amort.sumF (fun x : Fin n => if (fun _ : Fin n => (none : Option (VSet n))) x = none then 1 + (n + 3) * (nb x).length else 0) =
      Amort.sumF (fun x => 1 + (n + 3) * (nb x).length) := by
    apply Amort.sumF_congr; intro x; simp
  rw [this, Amort.sumF_add]
  have h1 : Amort.sumF (fun _ : Fin n => 1) = n := by
    unfold Amort.sumF
    rw [Digraph.sum_const, List.length_finRange, Nat.mul_one]
  have h2 : Amort.sumF (fun x => (n + 3) * (nb x).length) = (n + 3) * Amort.sumF (fun x => (nb x).length) := by
    unfold Amort.sumF
    generalize List.finRange n = U
    induction U with
    | nil => simp
    | cons a U ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  omega

/-- From the empty dict: at most `|lr| + n + (n + 3) * sum_x |nb x|` units. -/
theorem RunN.cost_init {lr : List (Fin n)} {rf' : RF n} {k : Nat} (h : RunN nb V lr (fun _ => none) rf' k) :
    k ≤ lr.length + n + (n + 3) * Amort.sumF (fun x => (nb x).length) := by
  have := h.cost
  have := Upot_init_le nb
  omega

end MemoDFS

end

end SccReach
