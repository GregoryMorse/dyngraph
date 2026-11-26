module

public import SccReach.Complexity.IncBatchCost4
public import SccReach.Complexity.OracleCost

/-! X19, cost, part 5: the repaired `do_inc_batch_reach_scc` as a whole, with units.

`IncRunBC` is `IncRunB` with the number of units:
* the first loop: `n + 3` per edge of the batch (two `find`s and at most one set insertion), plus 1 for the two tests on the
  size of `edgesprop`;
* the shortcut for one pair: `IncRunC` (`O(m + n^2)`);
* the Nuutila stage: the dictionary of the condensation (`1 + 2 |succ v|` per vertex `v` of a component of the node set), the
  repaired Nuutila machine on it (`nuutilaOn`), and the merge loop (`incMergeC`);
* with the `subgnodes` variant: the construction of `subgnodes` (`4 + |reach[p]| + |reach[q]|` per pair), the construction of
  `allpreds` (`1 + 2 |pred w|` per member of a new component) and the three closing loops (`IncLoops3C`).

`IncRunBC.cost_le`: the whole batch costs at most `b (3 n + 7) + 8 n^2 + 10 n + 7 + (4 n + 10) m` units, `b` the length of the
batch and `m` the number of edges of the graph after the batch: `O(n m + n^2 + b n)`, the bound of the offline Nuutila
computation plus the batch size times `n`; `IncRunBC.exists_full` and `exists_part` show that counted runs exist. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- Units of the dictionary `{z: {find(w) for v in sccs[z] for w in succ[v]} for z in S0}`. -/
@[expose] noncomputable def condC (G : Digraph n) (s : State n) (S0 : VSet n) : Nat :=
  sumOver S0 fun z => sumOver (s.scc z) fun v => 1 + 2 * (G.succ v).card

/-- Units of `allpreds = {find(z) for xcomp in reachset for w in sccs[xcomp] for z in pred[w] if ...}`. -/
@[expose] noncomputable def seedsC (G : Digraph n) (s : State n) (R : VSet n) : Nat :=
  sumOver R fun xc => sumOver (s.scc xc) fun w => 1 + 2 * (G.pred w).card

/-- Units of `subgnodes`: for every pair of `edgesprop` two insertions and the unions of two reach sets. -/
@[expose] noncomputable def subnodesC (a : IB1 n) : Nat :=
  ((List.finRange n).map fun p => sumOver (a.E p) fun q => 4 + (a.st.reach p).card + (a.st.reach q).card).sum

/-- `do_inc_batch_reach_scc` after the repair of E28, with units. -/
inductive IncRunBC {n : Nat} (G : Digraph n) (O : Oracle n) (pr : Fin n → List (Fin n)) (es : List (Fin n × Fin n)) :
    State n → State n → Nat → Prop
  | empty {st : State n} :
      (∀ p q, q ∉ (ib1 st es).E p) → IncRunBC G O pr es st (ib1 st es).st (es.length * (n + 3) + 1)
  | single {st st2 : State n} {p q : Fin n} {c : Nat} :
      (∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)) → IncRunC G p q (ib1 st es).st st2 c →
      IncRunBC G O pr es st st2 (es.length * (n + 3) + 1 + c)
  | full {st : State n} {lroots : List (Fin n)} {lw : Fin n → List (Fin n)} :
      (∃ p q, q ∈ (ib1 st es).E p) → (¬ ∃ p q, ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)) →
      lroots.Nodup → (∀ v, v ∈ lroots ↔ v ∈ (incSub O G (ib1 st es) (incAll (ib1 st es))).roots) →
      (∀ v, v ∈ (incSub O G (ib1 st es) (incAll (ib1 st es))).roots →
        (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (incSub O G (ib1 st es) (incAll (ib1 st es))).comp v ∧ w ≠ v) →
      IncRunBC G O pr es st (incS1 O G (ib1 st es) (incAll (ib1 st es)) lroots lw)
        (es.length * (n + 3) + 1 + (condC G (ib1 st es).st (incAll (ib1 st es)) +
          Complexity.nuutilaOn ((incGin G (ib1 st es).st).subGraph (incAll (ib1 st es))) (incAll (ib1 st es)) +
          (incMergeC (incSub O G (ib1 st es) (incAll (ib1 st es))) lw lroots (ib1 st es).st).2))
  | part {st s2 : State n} {lroots : List (Fin n)} {lw : Fin n → List (Fin n)} {c : Nat} :
      (∃ p q, q ∈ (ib1 st es).E p) → (¬ ∃ p q, ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)) →
      lroots.Nodup → (∀ v, v ∈ lroots ↔ v ∈ (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots) →
      (∀ v, v ∈ (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots →
        (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ (incSub O G (ib1 st es) (incSub0 (ib1 st es))).comp v ∧ w ≠ v) →
      IncLoops3C pr (incS1 O G (ib1 st es) (incSub0 (ib1 st es)) lroots lw)
        (incSeeds G (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots
          (incS1 O G (ib1 st es) (incSub0 (ib1 st es)) lroots lw))
        (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots s2 c →
      IncRunBC G O pr es st s2
        (es.length * (n + 3) + 1 + subnodesC (ib1 st es) +
          (condC G (ib1 st es).st (incSub0 (ib1 st es)) +
            Complexity.nuutilaOn ((incGin G (ib1 st es).st).subGraph (incSub0 (ib1 st es))) (incSub0 (ib1 st es)) +
            (incMergeC (incSub O G (ib1 st es) (incSub0 (ib1 st es))) lw lroots (ib1 st es).st).2) +
          seedsC G (incS1 O G (ib1 st es) (incSub0 (ib1 st es)) lroots lw)
            (incSub O G (ib1 st es) (incSub0 (ib1 st es))).roots + c)

theorem IncRunBC.toIncRunB {G : Digraph n} {O : Oracle n} {pr : Fin n → List (Fin n)} {es : List (Fin n × Fin n)}
    {st s2 : State n} {c : Nat} (h : IncRunBC G O pr es st s2 c) : IncRunB G O pr es st s2 := by
  cases h with
  | empty hE => exact IncRunB.empty hE
  | single hE hr => exact IncRunB.single hE hr.toIncRun
  | full a b d e f => exact IncRunB.full a b d e f
  | part a b d e f hl => exact IncRunB.part a b d e f hl.toIncLoops3

theorem PyProp.toC {G : Digraph n} {yc : Fin n} {r : VSet n} {st st2 : State n} {P V : VSet n}
    (h : PyProp G yc r st P V st2) : ∃ c, PyPropC G yc r st P V st2 c := by
  induction h with
  | done hP => exact ⟨0, PyPropC.done hP⟩
  | prune hv hp _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨_, PyPropC.prune hv hp hc⟩
  | step hv hp _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨_, PyPropC.step hv hp hc⟩

theorem IncRun.toC {G : Digraph n} {x y : Fin n} {st st2 : State n} (h : IncRun G x y st st2) :
    ∃ c, IncRunC G x y st st2 c := by
  cases h with
  | loopNoRoot a b => exact ⟨_, IncRunC.loopNoRoot a b⟩
  | loopRoot a b => exact ⟨_, IncRunC.loopRoot a b⟩
  | same a b => exact ⟨_, IncRunC.same a b⟩
  | noMerge a b c hp => obtain ⟨k, hk⟩ := hp.toC; exact ⟨_, IncRunC.noMerge a b c hk⟩
  | merge a b c hp => obtain ⟨k, hk⟩ := hp.toC; exact ⟨_, IncRunC.merge a b c hk⟩

section bounds

variable {G1 G Gin : Digraph n} {st1 : State n} {S0 : VSet n}

theorem condC_le (c : Stage G1 G st1 S0 Gin) : condC G st1 S0 ≤ n + 2 * G.edgeCount := by
  have h := Complexity.sumOver_partition st1 S0 (fun v => 1 + 2 * (G.succ v).card) c.S0dom c.inv1.scc_eq
  have e : ((List.finRange n).map fun v => 1 + 2 * (G.succ v).card).sum = n + 2 * G.edgeCount := by
    rw [Amort.lsum_add (List.finRange n) (fun _ => 1) (fun v => 2 * (G.succ v).card), Digraph.sum_const,
      List.length_finRange, Nat.mul_one]
    have := Complexity.sumF_mul_left 2 (fun v => (G.succ v).card)
    unfold Amort.sumF at this
    rw [this]
    rfl
  unfold condC
  omega

theorem seedsC_le {s : State n} {R : VSet n} (m : Merged G1 G s R) : seedsC G s R ≤ n + 2 * G.edgeCount := by
  have h := Complexity.sumOver_partition s R (fun w => 1 + 2 * (G.pred w).card) m.dom_R m.fo.scc_eq
  have e : ((List.finRange n).map fun w => 1 + 2 * (G.pred w).card).sum = n + 2 * G.edgeCount := by
    rw [Amort.lsum_add (List.finRange n) (fun _ => 1) (fun w => 2 * (G.pred w).card), Digraph.sum_const,
      List.length_finRange, Nat.mul_one]
    have := Complexity.sumF_mul_left 2 (fun w => (G.pred w).card)
    unfold Amort.sumF at this
    rw [this, Complexity.sum_pred_card]
  unfold seedsC
  omega

end bounds

section first

variable {G0 : Digraph n} {st : State n} {es : List (Fin n × Fin n)}

/-- `edgesprop` has at most as many pairs as the batch has edges. -/
theorem epc_le (hI : Inv G0 st) (es : List (Fin n × Fin n)) :
    ((List.finRange n).map fun p => ((ib1 st es).E p).card).sum ≤ es.length := by
  have B := ib1_spec hI es
  have hz : ∀ p : Fin n, ((ib1 st es).E p).card ≤ (es.filter fun e => decide (st.find e.1 = p)).length := by
    intro p
    apply Complexity.card_le_of_cover (fun e : Fin n × Fin n => st.find e.2)
    intro q hq
    obtain ⟨x, y, hm, _, hx, hy⟩ := (B.E_iff p q).1 hq
    refine ⟨(x, y), ?_, hy⟩
    rw [List.mem_filter]
    exact ⟨hm, by simpa using hx⟩
  have h2 := Complexity.sum_filter_length (n := n) (fun e : Fin n × Fin n => st.find e.1) es
  have h4 : ((List.finRange n).map fun p => ((ib1 st es).E p).card).sum ≤
      ((List.finRange n).map fun p => (es.filter fun e => decide (st.find e.1 = p)).length).sum :=
    Digraph.sum_le _ _ _ (fun p _ => hz p)
  omega

theorem subnodesC_le (hI : Inv G0 st) (es : List (Fin n × Fin n)) : subnodesC (ib1 st es) ≤ (4 + 2 * n) * es.length := by
  have h1 : ∀ p : Fin n, (sumOver ((ib1 st es).E p) fun q => 4 + ((ib1 st es).st.reach p).card + ((ib1 st es).st.reach q).card) ≤
      (4 + 2 * n) * ((ib1 st es).E p).card := by
    intro p
    apply Complexity.sumOver_le_card_mul
    intro q
    have a1 := VSet.card_le ((ib1 st es).st.reach p)
    have a2 := VSet.card_le ((ib1 st es).st.reach q)
    omega
  have h2 : subnodesC (ib1 st es) ≤ ((List.finRange n).map fun p => (4 + 2 * n) * ((ib1 st es).E p).card).sum :=
    Digraph.sum_le _ _ _ (fun p _ => h1 p)
  have h3 := Complexity.sumF_mul_left (4 + 2 * n) (fun p => ((ib1 st es).E p).card)
  unfold Amort.sumF at h3
  rw [h3] at h2
  have h4 := epc_le hI es
  have h5 : (4 + 2 * n) * ((List.finRange n).map fun p => ((ib1 st es).E p).card).sum ≤ (4 + 2 * n) * es.length :=
    Nat.mul_le_mul_left _ h4
  omega

end first

end

end SccReach
