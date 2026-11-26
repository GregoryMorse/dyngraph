module

public import SccReach.Complexity.UfTime

/-! X13: the reverse reachability index (COR-26, Section 4 page 97).

The paper proposes to maintain, next to `reach`, the reverse map "which components reach `z`", updated whenever `reach` is
(``simply updated any time `reach` is''), at an insignificant additional time cost. Here the reverse map of a state is
`State.rev st z = {r in dom | z in reach r}`. The theorems:

* `rev_setReach`: an assignment `reach[r] <- S` changes the reverse sets of the vertices in the symmetric difference of the old
  and new set, and in each of them only the single element `r` (`rev_setReach_other`, `revChanged_setReach_le`); so at most
  `n` single-element insertions or deletions repair the index;
* `rev_deleteRoot`: the deletion `reach.delete(r)` removes only `r`, from the reverse sets of `reach[r]`;
* `AddRun.rops_le`, `RemoveRun.rops_le`: a run makes at most `visits + n + 1` (insertion) or `visits + 1` (deletion) assignments
  and deletions, the counter `Cost.rops`;
* `addEdgeFix_rev_cost`, `removeEdgeFix_rev_cost`: maintaining the index adds at most `n * rops` element updates, which is
  `O(n^2)` per update: the bounds of Section 4 (`O(m + n^2)` insertion, `O(n m + n^2)` deletion) are unchanged. -/

namespace SccReach

public section

open Classical

namespace State

variable {n : Nat}

/-- The reverse reachability index of a state: the roots whose `reach` contains `z`. -/
@[expose] def rev (st : State n) (z : Fin n) : VSet n := VSet.ofPred fun r => r ∈ st.dom ∧ z ∈ st.reach r

/-- The entries of the reverse index that differ between two states. -/
@[expose] def revChanged (st st' : State n) : VSet n :=
  VSet.ofPred fun z => ¬ ∀ q, q ∈ st.rev z ↔ q ∈ st'.rev z

end State

namespace Complexity

variable {n : Nat}

theorem mem_rev {st : State n} {z q : Fin n} : q ∈ st.rev z ↔ q ∈ st.dom ∧ z ∈ st.reach q := VSet.mem_ofPred

/-- `reach[r] <- S` changes the reverse set of `z` only by the element `r`. -/
theorem rev_setReach_other (st : State n) (r : Fin n) (S : VSet n) (z q : Fin n) (hq : q ≠ r) :
    q ∈ (st.setReach r S).rev z ↔ q ∈ st.rev z := by
  rw [mem_rev, mem_rev]
  show q ∈ st.dom ∧ z ∈ (if q = r then S else st.reach q) ↔ _
  rw [if_neg hq]

/-- ... and only for `z` in the symmetric difference of the old and the new set. -/
theorem rev_setReach_same (st : State n) (r : Fin n) (S : VSet n) (z : Fin n)
    (hz : z ∈ S ↔ z ∈ st.reach r) (q : Fin n) : q ∈ (st.setReach r S).rev z ↔ q ∈ st.rev z := by
  by_cases hq : q = r
  · subst hq
    rw [mem_rev, mem_rev]
    show q ∈ st.dom ∧ z ∈ (if q = q then S else st.reach q) ↔ _
    rw [if_pos rfl]
    exact and_congr Iff.rfl hz
  · exact rev_setReach_other st r S z q hq

theorem revChanged_setReach_sub (st : State n) (r : Fin n) (S : VSet n) :
    st.revChanged (st.setReach r S) ⊆ (st.reach r \ S) ∪ (S \ st.reach r) := by
  intro z hz
  have hz' : ¬ ∀ q, q ∈ st.rev z ↔ q ∈ (st.setReach r S).rev z := hz
  by_cases h1 : z ∈ st.reach r
  · by_cases h2 : z ∈ S
    · exact absurd (fun q => (rev_setReach_same st r S z ⟨fun _ => h1, fun _ => h2⟩ q).symm) hz'
    · exact VSet.mem_union.2 (Or.inl (VSet.mem_sdiff.2 ⟨h1, h2⟩))
  · by_cases h2 : z ∈ S
    · exact VSet.mem_union.2 (Or.inr (VSet.mem_sdiff.2 ⟨h2, h1⟩))
    · exact absurd (fun q => (rev_setReach_same st r S z ⟨fun h => absurd h h2, fun h => absurd h h1⟩ q).symm) hz'

/-- **An assignment to `reach` repairs the reverse index with at most `n` single-element updates.** -/
theorem revChanged_setReach_le (st : State n) (r : Fin n) (S : VSet n) : (st.revChanged (st.setReach r S)).card ≤ n :=
  VSet.card_le _

/-- `reach.delete(r)` removes only `r` from the reverse sets, and only where `r` was present. -/
theorem rev_deleteRoot (st : State n) (r z q : Fin n) :
    q ∈ (st.deleteRoot r).rev z ↔ q ∈ st.rev z ∧ q ≠ r := by
  rw [mem_rev, mem_rev]
  show (q ∈ st.dom \ {r}) ∧ z ∈ st.reach q ↔ _
  rw [VSet.mem_sdiff, VSet.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-! ### The number of reverse-index updates of a run -/

theorem Cost.add_rops (c d : Cost) : (c + d).rops = c.rops + d.rops := rfl

theorem PropRun.rops_eq {var : Variant} {G : Digraph n} {R : VSet n} {st st2 : State n} {P V : VSet n} {c : Cost}
    (h : PropRun var G R st P V st2 c) : c.rops = c.visits := by
  induction h with
  | done _ => rfl
  | step _ _ ih =>
    rw [Cost.add_rops, Cost.add_visits, ih]

theorem SubRun.rops_eq {rv : RVariant} {G : Digraph n} {R : VSet n} {st st2 : State n} {P V : VSet n} {c : Cost}
    (h : SubRun rv G R st P V st2 c) : c.rops = c.visits := by
  induction h with
  | done _ => rfl
  | step _ _ _ ih =>
    rw [Cost.add_rops, Cost.add_visits, ih]

theorem RebuildRun.rops_eq {rv : RVariant} {G : Digraph n} {sub : SubResult n} {s s2 : State n} {S Q : VSet n} {c : Cost}
    (h : RebuildRun rv G sub s S Q s2 c) : c.rops = c.visits := by
  induction h with
  | done _ => rfl
  | step _ _ ih =>
    rw [Cost.add_rops, Cost.add_visits, ih]

theorem seedCost_zero (rv : RVariant) (G : Digraph n) (S0 : VSet n) :
    (seedCost rv G S0).rops = 0 ∧ (seedCost rv G S0).visits = 0 := by
  unfold seedCost
  cases rv <;> exact ⟨rfl, rfl⟩

/-- Insertion: at most `visits + n + 1` assignments to `reach` and deletions of roots. -/
theorem AddRun.rops_le {var : Variant} {G : Digraph n} {x y : Fin n} {st st2 : State n} {c : Cost}
    (h : AddRun var G x y st st2 c) : c.rops ≤ c.visits + n + 1 := by
  cases h with
  | loopNoRoot _ _ => exact Nat.zero_le _
  | loopRoot _ _ => exact Nat.le_add_left _ _
  | same _ _ => exact Nat.zero_le _
  | noMerge _ _ _ hp =>
    have := PropRun.rops_eq hp
    simp only [Cost.add_rops, Cost.add_visits]
    omega
  | merge _ _ _ hp =>
    have := PropRun.rops_eq hp
    simp only [Cost.add_rops, Cost.add_visits]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_eq this) (Nat.succ_le_succ (mergeCount_le _ _ _))) (by omega)

/-- Deletion: at most `visits + 1`. -/
theorem RemoveRun.rops_le {rv : RVariant} {G : Digraph n} {O : Oracle n} {x y : Fin n} {st st2 : State n} {c : Cost}
    (h : RemoveRun rv G O x y st st2 c) : c.rops ≤ c.visits + 1 := by
  cases h with
  | loopTrivial _ _ _ => exact Nat.le_add_left _ _
  | loopOther _ _ => exact Nat.zero_le _
  | intact _ _ _ => exact Nat.zero_le _
  | split _ _ _ hreb hsub =>
    have h1 := RebuildRun.rops_eq hreb
    have h2 := SubRun.rops_eq hsub
    have h3 := seedCost_zero rv G (sccOfX st x)
    simp only [Cost.add_rops, Cost.add_visits]
    omega
  | nosplit _ _ hsub =>
    have h2 := SubRun.rops_eq hsub
    simp only [Cost.add_rops, Cost.add_visits]
    omega

/-- **COR-26 (insertion).** Maintaining the reverse index adds at most `n * rops <= n (2n + 1)` element updates to a
corrected insertion, so the bound `O(m + n^2)` of Section 4 is unchanged. -/
theorem addEdgeFix_rev_cost {G0 : Digraph n} {st st2 : State n} {x y : Fin n} {c : Cost} (h : Inv G0 st)
    (hrun : AddRun Variant.fixed (G0.insertEdge x y) x y st st2 c) :
    c.total + n * c.rops ≤ 8 * ((G0.insertEdge x y).edgeCount + n * n + n) + n * (n + n + 1) := by
  have h1 := (addEdgeFix_cost_le h hrun).1
  have h2 := AddRun.fixed_visits_le h hrun
  have h3 := AddRun.rops_le hrun
  have h4 : n * c.rops ≤ n * (n + n + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **COR-26 (deletion).** Likewise for the corrected deletion: at most `n * rops <= n (2n + 1)` element updates more. -/
theorem removeEdgeFix_rev_cost {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {st st2 : State n} {x y : Fin n}
    {c : Cost} (hI : Inv G0 st) (hG : G = G0.deleteEdge x y) (hE : G0.Edge x y)
    (h : RemoveRunFix G O x y st st2 c) :
    c.total + n * c.rops ≤ 16 * (n * G.edgeCount + n * n + n) + n * (2 * n + 1) := by
  obtain ⟨h1, h2⟩ := removeEdgeFix_cost_le hO hI hG hE h
  have h3 := RemoveRun.rops_le h
  have h4 : n * c.rops ≤ n * (2 * n + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

end Complexity

end

end SccReach
