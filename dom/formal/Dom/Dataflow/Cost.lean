module

public import Dom.Dataflow.Worklist

/-! Weighted cost of a chaotic-iteration run (round D07/D08, obligation 3).

`CRun κ μ` is `Run` with an accumulated cost: a pop of `w` costs `κ w` and a move of `w` costs an additional
`μ w`.  `Run.toCRun` says every run has such an accounting, `CRun.cost_le` that the cost is at most
`p·K + c·M` when `κ ≤ K` and `μ ≤ M` on the indices, and `run_cost` combines this with the pop bound
(`run_bound`) and the move bound (`run_moves`). -/

set_option linter.unusedSectionVars false

namespace Dom

namespace WL

public section

variable {I V : Type} [DecidableEq I]

/-- A run with the accumulated cost `k`: a pop of `w` costs `κ w`, a move of `w` costs `κ w + μ w`. -/
inductive CRun (le : V → V → Prop) (F : (I → V) → I → V) (idx : List I)
    (Rd : (I → V) → I → I → Prop) (κ μ : I → Nat) : St I V → Nat → Nat → Nat → St I V → Prop
  | nil (s : St I V) : CRun le F idx Rd κ μ s 0 0 0 s
  | idle {val : I → V} {wl : I → Prop} {w : I} {p c k : Nat} {s'' : St I V} :
      w ∈ idx → wl w → le (val w) (F val w) →
      CRun le F idx Rd κ μ ⟨val, fun i => wl i ∧ i ≠ w⟩ p c k s'' →
      CRun le F idx Rd κ μ ⟨val, wl⟩ (p + 1) c (k + κ w) s''
  | move {val : I → V} {wl : I → Prop} {w : I} {p c k : Nat} {s'' : St I V} :
      w ∈ idx → wl w → ¬ le (val w) (F val w) →
      CRun le F idx Rd κ μ ⟨upd val w (F val w), fun i => (wl i ∧ i ≠ w) ∨ Rd (upd val w (F val w)) w i⟩
        p c k s'' →
      CRun le F idx Rd κ μ ⟨val, wl⟩ (p + 1) (c + 1) (k + κ w + μ w) s''

variable {le : V → V → Prop} {F : (I → V) → I → V} {idx : List I} {Rd : (I → V) → I → I → Prop}
  {κ μ : I → Nat}

/-- Every run has a cost accounting. -/
theorem Run.toCRun {s s' : St I V} {p c : Nat} (r : Run le F idx Rd s p c s') :
    ∃ k, CRun le F idx Rd κ μ s p c k s' := by
  induction r with
  | nil s => exact ⟨0, CRun.nil s⟩
  | @cons s2 s3 s4 b p c st r ih =>
    obtain ⟨k, hk⟩ := ih
    cases st with
    | idle val wl w hw hwl hle =>
      have e0 : (if (false = true) then 1 else 0 : Nat) = 0 := by simp
      simp only [e0, Nat.add_zero]
      exact ⟨_, CRun.idle hw hwl hle hk⟩
    | move val wl w hw hwl hnle =>
      have e1 : (if (true = true) then 1 else 0 : Nat) = 1 := by simp
      simp only [e1]
      exact ⟨_, CRun.move hw hwl hnle hk⟩

/-- The cost of a run is at most `p·K + c·M` when pops cost at most `K` and moves at most `M` more. -/
theorem CRun.cost_le {K M : Nat} (hκ : ∀ w ∈ idx, κ w ≤ K) (hμ : ∀ w ∈ idx, μ w ≤ M)
    {s s' : St I V} {p c k : Nat} (r : CRun le F idx Rd κ μ s p c k s') : k ≤ p * K + c * M := by
  induction r with
  | nil => omega
  | @idle val wl w p c k s'' hw hwl hle r ih =>
    have := hκ w hw
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | @move val wl w p c k s'' hw hwl hnle r ih =>
    have h1 := hκ w hw
    have h2 := hμ w hw
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
    omega

/-- **Weighted cost.**  A run of a system with pop cost at most `K` and move cost at most `M` over the
indices costs at most `(Φ(start)(B+1) + |wl|)·K + Φ(start)·M`. -/
theorem run_cost {ρ : V → Nat} {B : Nat} (S : Sys le F idx Rd ρ B) {K M : Nat}
    (hκ : ∀ w ∈ idx, κ w ≤ K) (hμ : ∀ w ∈ idx, μ w ≤ M) {s s' : St I V} {p c : Nat}
    (hs : Good le F idx s) (r : Run le F idx Rd s p c s') :
    ∃ k, CRun le F idx Rd κ μ s p c k s' ∧
      k ≤ pot ρ B idx s * K + phi ρ idx s.val * M := by
  obtain ⟨k, hk⟩ := Run.toCRun (κ := κ) (μ := μ) r
  refine ⟨k, hk, ?_⟩
  have h1 := hk.cost_le hκ hμ
  have h2 := run_bound S hs r
  have h3 := run_moves S hs r
  have h4 : p * K ≤ pot ρ B idx s * K := Nat.mul_le_mul_right _ h2
  have h5 : c * M ≤ phi ρ idx s.val * M := Nat.mul_le_mul_right _ (by omega)
  omega

end

end WL

end Dom
