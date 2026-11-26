module

public import SccReach.Proof.IncBatch7
public import SccReach.Complexity.InsertUpper

/-! X19, cost, part 1: the single-edge shortcut of the repaired `do_inc_batch_reach_scc` (the call of the released
`do_inc_reach_scc`, with the pruning of the ancestors that already reach `y_c`).

`PyPropC` and `IncRunC` are `PyProp` and `IncRun` with units: a pruned ancestor costs 1 (the test `yc in reach[v]`), a visited
one costs 1 (the test), 2 per adjacency entry of its component (the scan and the `find`) and `|r|` (the union `reach[v] |= r`);
the lines before the loop cost as in `AddRun`. The run is on the graph with the whole batch, `G`; the context of the proof of
correctness is that of `G1 + (p, q)`, and `Bridge.newPreds_eq` moves between the two.

`IncRunC.cost_le`: at most `2 m + 2 n^2 + 9 n + 6` units, `m` the edges of `G`. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- `PyProp` with units. -/
inductive PyPropC {n : Nat} (G : Digraph n) (yc : Fin n) (r : VSet n) :
    State n → VSet n → VSet n → State n → Nat → Prop
  | done {st : State n} {P V : VSet n} : (∀ v, v ∉ P) → PyPropC G yc r st P V st 0
  | prune {st st2 : State n} {P V : VSet n} {v : Fin n} {c : Nat} :
      v ∈ P → yc ∈ st.reach v → PyPropC G yc r st (P \ {v}) (V ∪ {v}) st2 c → PyPropC G yc r st P V st2 (c + 1)
  | step {st st2 : State n} {P V : VSet n} {v : Fin n} {c : Nat} :
      v ∈ P → yc ∉ st.reach v →
      PyPropC G yc r (st.setReach v (st.reach v ∪ r))
        ((P \ {v}) ∪ newPreds Variant.fixed G st (V ∪ {v}) v) (V ∪ {v}) st2 c →
      PyPropC G yc r st P V st2 (c + (1 + 2 * scanCount G st v + r.card))

theorem PyPropC.toPyProp {G : Digraph n} {yc : Fin n} {r : VSet n} {st st2 : State n} {P V : VSet n} {c : Nat}
    (h : PyPropC G yc r st P V st2 c) : PyProp G yc r st P V st2 := by
  induction h with
  | done hP => exact PyProp.done hP
  | prune hv hp _ ih => exact PyProp.prune hv hp ih
  | step hv hp _ ih => exact PyProp.step hv hp ih

/-- `IncRun` with units. -/
inductive IncRunC {n : Nat} (G : Digraph n) (x y : Fin n) : State n → State n → Nat → Prop
  | loopNoRoot {st : State n} : x = y → x ∉ st.dom → IncRunC G x y st st 0
  | loopRoot {st : State n} : x = y → x ∈ st.dom → IncRunC G x y st (st.setReach x (st.reach x ∪ {y})) 1
  | same {st : State n} : x ≠ y → st.find x = st.find y → IncRunC G x y st st 2
  | noMerge {st st2 : State n} {c : Nat} :
      x ≠ y → st.find x ≠ st.find y → st.find x ∉ st.reach (st.find y) →
      PyPropC G (st.find y) (pyIncr st (st.find x) (st.find y)) st {st.find x} ∅ st2 c →
      IncRunC G x y st st2 (c + 2 + (st.reach (st.find y) ∪ {st.find y}).card)
  | merge {st st2 : State n} {c : Nat} :
      x ≠ y → st.find x ≠ st.find y → st.find x ∈ st.reach (st.find y) →
      PyPropC G (st.find y) (pyIncr st (st.find x) (st.find y)) (mergePhase st (st.find x) (st.find y))
        (newPreds Variant.fixed G (mergePhase st (st.find x) (st.find y)) ∅ (st.find x)) ∅ st2 c →
      IncRunC G x y st st2
        (c + (3 + (st.reach (st.find y)).card) + ((st.reach (st.find x) ∪ {st.find x}).card +
          mergeUnion st (st.find x) (st.find y) +
          ((mergePhase st (st.find x) (st.find y)).reach (st.find x) ∪ {st.find x}).card))

theorem IncRunC.toIncRun {G : Digraph n} {x y : Fin n} {st st2 : State n} {c : Nat} (h : IncRunC G x y st st2 c) :
    IncRun G x y st st2 := by
  cases h with
  | loopNoRoot a b => exact IncRun.loopNoRoot a b
  | loopRoot a b => exact IncRun.loopRoot a b
  | same a b => exact IncRun.same a b
  | noMerge a b c' hp => exact IncRun.noMerge a b c' hp.toPyProp
  | merge a b c' hp => exact IncRun.merge a b c' hp.toPyProp

namespace Complexity

variable {G0 G : Digraph n} {x y yc : Fin n} {M : Prop} {r R : VSet n} {st0 : State n}

theorem scanPhi_le_gen (G : Digraph n) (st0 : State n) {V : VSet n} (hV : ∀ v, v ∈ V → v ∈ st0.dom)
    (hscc : ∀ r, r ∈ st0.dom → ∀ w, w ∈ st0.scc r ↔ st0.find w = r) : scanPhi G st0 V ≤ G.edgeCount := by
  have h := sumOver_partition st0 V (fun w => (G.pred w).card) hV hscc
  rw [sum_pred_card] at h
  exact h

/-- The cost of the pruned loop: every adjacency entry is scanned at most once, every visit or prune consumes a root. -/
theorem PyPropC.cost_le (c : PyCtx G0 x y yc M r R st0)
    (hnp : ∀ (s : State n) (V : VSet n) (v : Fin n), s.find = st0.find → s.scc = st0.scc → v ∈ st0.dom →
      newPreds Variant.fixed G s V v = newPreds Variant.fixed (G0.insertEdge x y) s V v)
    {P V : VSet n} {st st2 : State n} {cc : Nat} (h : PyPropC G yc r st P V st2 cc)
    (q : QI G0 x y yc M st0 st P V) :
    cc + 2 * scanPhi G st0 V + (r.card + 1) * V.card ≤ 2 * G.edgeCount + (r.card + 1) * n := by
  induction h with
  | @done st' P' V' hP =>
    have h1 := scanPhi_le_gen G st0 (V := V') (fun v hv => (q.aff v (Or.inr hv)).1) c.mid.scc_eq
    have h2 : (r.card + 1) * V'.card ≤ (r.card + 1) * n := Nat.mul_le_mul_left _ (VSet.card_le V')
    omega
  | @prune st' st2' P' V' v c' hv hp _ ih =>
    have hnv : v ∉ V' := q.disj v hv
    have ih' := ih (q.prune_step c hv hp)
    have hphi : scanPhi G st0 (V' ∪ {v}) = scanPhi G st0 V' + scanCount G st0 v := sumOver_insert V' v _ hnv
    have hlt : VSet.card V' < VSet.card (V' ∪ {v}) :=
      VSet.card_lt_of_ssubset (fun a ha => Or.inl ha) (Or.inr rfl) hnv
    have h3 : (r.card + 1) * (V'.card + 1) ≤ (r.card + 1) * (V' ∪ {v}).card := Nat.mul_le_mul_left _ hlt
    have h4 : (r.card + 1) * (V'.card + 1) = (r.card + 1) * V'.card + (r.card + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  | @step st' st2' P' V' v c' hv hp _ ih =>
    have hnv : v ∉ V' := q.disj v hv
    have hvd : v ∈ st0.dom := (q.aff v (Or.inl hv)).1
    have e := hnp st' (V' ∪ {v}) v q.find_eq q.scc_eq' hvd
    have ih' := ih (by rw [e]; exact q.step_step c hv hp)
    have hsc : scanCount G st' v = scanCount G st0 v := by
      unfold scanCount
      rw [q.scc_eq']
    have hphi : scanPhi G st0 (V' ∪ {v}) = scanPhi G st0 V' + scanCount G st0 v := sumOver_insert V' v _ hnv
    have hlt : VSet.card V' < VSet.card (V' ∪ {v}) :=
      VSet.card_lt_of_ssubset (fun a ha => Or.inl ha) (Or.inr rfl) hnv
    have h3 : (r.card + 1) * (V'.card + 1) ≤ (r.card + 1) * (V' ∪ {v}).card := Nat.mul_le_mul_left _ hlt
    have h4 : (r.card + 1) * (V'.card + 1) = (r.card + 1) * V'.card + (r.card + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hsc]
    omega

end Complexity

/-- **The released shortcut costs `O(m + n^2)`**, run on the graph with the whole batch. -/
theorem IncRunC.cost_le {G1 G : Digraph n} {st1 st2 : State n} {p q : Fin n} {c : Nat}
    (hb : Bridge G1 G st1 p q) (h : IncRunC G p q st1 st2 c) : c ≤ 2 * G.edgeCount + 2 * n * n + 9 * n + 6 := by
  have e1 : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
  have hn : 1 ≤ n := by have := p.isLt; omega
  cases h with
  | loopNoRoot a b => exact absurd a hb.ne
  | loopRoot a b => exact absurd a hb.ne
  | same _ _ => omega
  | noMerge hxy hne hn' hprop =>
    rename_i c'
    have C := hb.inv1.pyCtx_noMerge hxy hn'
    have i1 := Complexity.PyPropC.cost_le C
      (fun s V v hf hs hv => hb.newPreds_eq (s0 := st1) hb.inv1.scc_eq (fun u => by rw [hb.inv1.root_idem u]) s V v hf hs hv)
      hprop (QI.init_noMerge C)
    have hR : (st1.reach (st1.find q) ∪ {st1.find q}).card ≤ n := VSet.card_le _
    have hrr : ((pyIncr st1 (st1.find p) (st1.find q))).card ≤ n := VSet.card_le _
    have i2 : (pyIncr st1 (st1.find p) (st1.find q)).card + 1 ≤ n + 1 := by omega
    have i3 : ((pyIncr st1 (st1.find p) (st1.find q)).card + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right _ i2
    have i4 : (n + 1) * n = n * n + n := by rw [Nat.add_mul, Nat.one_mul]
    omega
  | merge hxy hne hm hprop =>
    rename_i c'
    have C := hb.inv1.pyCtx_merge hne hm
    have M := hb.inv1.mergePhase_mid hne hm
    have hdom : ∀ u, (mergePhase st1 (st1.find p) (st1.find q)).find u ∈
        (mergePhase st1 (st1.find p) (st1.find q)).dom := fun u => (M.dom_iff _).2 (M.root_idem u)
    have hnp := hb.newPreds_eq (s0 := mergePhase st1 (st1.find p) (st1.find q)) M.scc_eq (fun u => by
      rw [hb.inv1.mergePhase_find p q u, hb.inv1.mergePhase_find p q (st1.find u), hb.inv1.root_idem u])
    have hpd : st1.find p ∈ (mergePhase st1 (st1.find p) (st1.find q)).dom := by
      have := hdom p
      rwa [hb.inv1.mergePhase_find_x hm] at this
    have e := hnp (mergePhase st1 (st1.find p) (st1.find q)) ∅ (st1.find p) rfl rfl hpd
    rw [e] at hprop
    have i1 := Complexity.PyPropC.cost_le C (fun s V v a b c' => hnp s V v a b c') hprop
      (QI.init_merge C (hb.inv1.mergePhase_find_x hm).symm)
    have hmu := Complexity.mergeUnion_le hb.inv1 (st1.find p) (st1.find q)
    have hR1 : (st1.reach (st1.find p) ∪ {st1.find p}).card ≤ n := VSet.card_le _
    have hR2 : ((mergePhase st1 (st1.find p) (st1.find q)).reach (st1.find p) ∪ {st1.find p}).card ≤ n :=
      VSet.card_le _
    have hR3 : (st1.reach (st1.find q)).card ≤ n := VSet.card_le _
    have hrr : ((pyIncr st1 (st1.find p) (st1.find q))).card ≤ n := VSet.card_le _
    have i2 : (pyIncr st1 (st1.find p) (st1.find q)).card + 1 ≤ n + 1 := by omega
    have i3 : ((pyIncr st1 (st1.find p) (st1.find q)).card + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right _ i2
    have i4 : (n + 1) * n = n * n + n := by rw [Nat.add_mul, Nat.one_mul]
    omega

end

end SccReach
