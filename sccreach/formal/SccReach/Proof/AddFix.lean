module

public import SccReach.Proof.AddCorrect

/-! The corrected Algorithm 1 (R22): with the root-based visited test at line 17 every root is processed at most once;
the printed and the corrected algorithm give identical query answers. -/

namespace SccReach

public section

open Classical

namespace PI

variable {n : Nat} {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 st : State n} {P V : VSet n}

/-- With the corrected test, pending and visited roots stay disjoint, so each selected root is visited for the first time. -/
theorem step_fixed_disj (hd : ∀ r, r ∈ P → r ∉ V) {v : Fin n} :
    ∀ r, r ∈ (P \ {v}) ∪ newPreds Variant.fixed (G0.insertEdge x y) st (V ∪ {v}) v → r ∉ V ∪ {v} := by
  intro r hr hr'
  rcases hr with hr | hr
  · rcases hr' with hr' | hr'
    · exact hd r hr.1 hr'
    · exact hr.2 hr'
  · obtain ⟨w, z, _, _, _, hfix, hzr⟩ := hr
    have hfix' : st.find z ∉ V ∪ {v} := hfix
    rw [hzr] at hfix'
    exact hfix' hr'

end PI

/-- With the corrected test every root is visited at most once: the number of visits plus the number of roots already
visited never exceeds `n` (COR-6, corrected). -/
theorem prop_fixed_visits {n : Nat} {G0 : Digraph n} {x y : Fin n} {R : VSet n} {st0 : State n}
    (hM : Mid G0 x y R st0) {P V : VSet n} {st st2 : State n} {c : Cost}
    (hrun : PropRun Variant.fixed (G0.insertEdge x y) R st P V st2 c) (hpi : PI G0 x y R st0 st P V)
    (hd : ∀ r, r ∈ P → r ∉ V) : c.visits + VSet.card V ≤ n := by
  induction hrun with
  | @done st' P' V' _ =>
    have h0 : (0 : Cost).visits = 0 := rfl
    have := VSet.card_le V'
    omega
  | @step st' st2' P' V' v c' hv _ ih =>
    have ih' := ih (hpi.step Variant.fixed hM hv) (PI.step_fixed_disj hd)
    have hlt : VSet.card V' < VSet.card (V' ∪ {v}) :=
      VSet.card_lt_of_ssubset (fun a ha => Or.inl ha) (Or.inr rfl) (hd v hv)
    show c'.visits + 1 + VSet.card V' ≤ n
    omega

/-- Algorithm 1 with the corrected line 17 visits at most `n` roots in total, each of them once. -/
theorem AddRun.fixed_visits_le {n : Nat} {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost}
    (h : Inv G0 st) (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) : c.visits ≤ n := by
  cases hrun with
  | loopNoRoot _ _ => exact Nat.zero_le _
  | loopRoot _ _ => exact Nat.zero_le _
  | same _ _ => exact Nat.zero_le _
  | noMerge hxy hne hn hprop =>
    have hM := h.noMerge_mid hxy hn
    have := prop_fixed_visits hM hprop (PI.init hM (P := {st.find x}) rfl)
      (fun r _ hr' => (VSet.mem_empty.1 hr'))
    show _ + 0 ≤ n
    omega
  | merge hxy hne hm hprop =>
    have hM := h.mergePhase_mid hne hm
    have := prop_fixed_visits hM hprop (PI.init hM (P := {st.find x}) (by rw [h.mergePhase_find_x hm]))
      (fun r _ hr' => (VSet.mem_empty.1 hr'))
    show _ + 0 ≤ n
    omega

/-- The printed and the corrected algorithm give the same query answers from the same valid state. -/
theorem AddRun.variants_agree {n : Nat} {G0 : Digraph n} {st s1 s2 : State n} {x y : Fin n} {c1 c2 : Cost}
    (h : Inv G0 st) (r1 : AddRun Variant.literal (G0.insertEdge x y) x y st s1 c1)
    (r2 : AddRun Variant.fixed (G0.insertEdge x y) x y st s2 c2) (a b : Fin n) :
    s1.query a b ↔ s2.query a b :=
  Inv.query_root_independent (AddRun.correct Variant.literal h r1) (AddRun.correct Variant.fixed h r2) a b

end

end SccReach
