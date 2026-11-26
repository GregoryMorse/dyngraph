module

public import SccReach.Proof.Worklist
public import SccReach.Complexity.DeleteLemmas
public import SccReach.Proof.AmortSums

/-! X14: the transitive closure by a depth-first (worklist) search from every node (REL-12, Section 2 page 91: ``a better
algorithm is the well known utilization of the DFS or BFS starting with every node in the graph which gives a time complexity
of O(n^2 + n m)'').

The search from `a` is the `visited` loop of X08 (`WL.Star`) seeded with the successors of `a`, counted: `StarN` charges one
unit per vertex popped plus the length of the successor list it scans. The theorems:

* `allSources_exists`: from every source a halting counted run exists and its visited set is exactly the set of vertices reachable
  from `a` by a path of length at least one (`Digraph.Reaches`);
* `allSources_cost`: a run from one source costs at most `n + m` (each vertex is popped at most once, its list is scanned once);
* `allSources_total`: the `n` searches together, with the seeds loaded, cost at most `n (n + m) + m = O(n^2 + n m)`. -/

namespace SccReach

public section

open Classical

namespace WL

variable {n : Nat}

/-- The counted worklist loop: a pop of `v` costs one unit plus the length of the list `up v` scanned. -/
inductive StarN (up : Fin n → List (Fin n)) : St n → St n → Nat → Prop
  | refl (s : St n) : StarN up s s 0
  | pop {W Vis : VSet n} {v : Fin n} {s2 : St n} {c : Nat} : v ∈ W →
      StarN up ⟨(W \ {v}) ∪ newV up Vis v, Vis ∪ {v}⟩ s2 c → StarN up ⟨W, Vis⟩ s2 (c + 1 + (up v).length)

theorem StarN.toStar {up : Fin n → List (Fin n)} {s s2 : St n} {c : Nat} (h : StarN up s s2 c) : Star up s s2 := by
  induction h with
  | refl s => exact Star.refl s
  | pop hv _ ih => exact Star.step (Step.pop hv) ih

theorem Star.toStarN {up : Fin n → List (Fin n)} {s s2 : St n} (h : Star up s s2) : ∃ c, StarN up s s2 c := by
  induction h with
  | refl s => exact ⟨0, StarN.refl s⟩
  | step hs _ ih =>
    cases hs with
    | pop hv =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨_, StarN.pop hv hc⟩

end WL

namespace Complexity

variable {n : Nat}

theorem sumOver_add_single (A : VSet n) (v : Fin n) (hv : v ∉ A) (f : Fin n → Nat) :
    sumOver (A ∪ {v}) f = sumOver A f + f v := by
  unfold sumOver
  have e : (List.finRange n).map (fun c => if c ∈ A ∪ {v} then f c else 0) =
      (List.finRange n).map (fun c => (if c ∈ A then f c else 0) + (if c = v then f v else 0)) := by
    apply List.map_congr_left
    intro c _
    by_cases hc : c = v
    · subst hc
      simp [VSet.mem_union, VSet.mem_singleton, hv]
    · by_cases hcA : c ∈ A
      · simp [VSet.mem_union, VSet.mem_singleton, hc, hcA]
      · simp [VSet.mem_union, VSet.mem_singleton, hc, hcA]
  rw [e, Amort.lsum_add, Amort.lsum_single _ (List.nodup_finRange n) v (List.mem_finRange v)]

/-- Every vertex is popped at most once and its list scanned once: the cost of a counted run is at most the total weight of the
vertices that it adds to the visited set. -/
theorem WL.StarN.cost_le {up : Fin n → List (Fin n)} {seeds : VSet n} {s s2 : WL.St n} {c : Nat}
    (hI : WL.VInv up seeds s) (h : WL.StarN up s s2 c) :
    c + sumOver s.Vis (fun v => 1 + (up v).length) ≤ sumOver s2.Vis (fun v => 1 + (up v).length) := by
  induction h with
  | refl s => exact Nat.le_of_eq (Nat.zero_add _)
  | @pop W Vis v s2' c' hv hrest ih =>
    have hvn : v ∉ Vis := hI.disj v hv
    have hI' := hI.step (WL.Step.pop hv)
    have := ih hI'
    rw [sumOver_add_single Vis v hvn] at this
    show c' + 1 + (up v).length + sumOver Vis (fun v => 1 + (up v).length) ≤ _
    omega

/-- The successors of `v` as a list. -/
@[expose] noncomputable def succL (G : Digraph n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun z => decide (z ∈ G.succ v)

theorem mem_succL {G : Digraph n} {v z : Fin n} : z ∈ succL G v ↔ G.Edge v z := by
  unfold succL
  rw [List.mem_filter]
  simp [List.mem_finRange]

theorem length_succL (G : Digraph n) (v : Fin n) : (succL G v).length = (G.succ v).card := rfl

/-- The closure of the successors of `a` under the successor lists is the set reachable from `a` by a path of length `>= 1`. -/
theorem clo_succL_iff (G : Digraph n) (a b : Fin n) : WL.Clo (succL G) (G.succ a) b ↔ G.Reaches a b := by
  constructor
  · intro h
    induction h with
    | seed hs => exact Digraph.Reaches.edge hs
    | up _ hz ih => exact ih.tail (mem_succL.1 hz)
  · intro h
    induction h with
    | edge e => exact WL.Clo.seed e
    | tail _ e ih => exact WL.Clo.up ih (mem_succL.2 e)

/-- **REL-12 (correctness).** The search from `a` halts, and its visited set is exactly the set reachable from `a`. -/
theorem allSources_exists (G : Digraph n) (a : Fin n) :
    ∃ (V : VSet n) (c : Nat), WL.StarN (succL G) ⟨G.succ a, ∅⟩ ⟨∅, V⟩ c ∧ ∀ b, b ∈ V ↔ G.Reaches a b := by
  obtain ⟨V, hV⟩ := WL.visited_halts (succL G) (G.succ a) _ ⟨G.succ a, ∅⟩ rfl (WL.VInv.init _ _)
  obtain ⟨c, hc⟩ := WL.Star.toStarN hV
  exact ⟨V, c, hc, fun b => (WL.visited_spec hV b).trans (clo_succL_iff G a b)⟩

theorem weight_total (G : Digraph n) :
    ((List.finRange n).map fun v => 1 + (succL G v).length).sum = n + G.edgeCount := by
  have := Amort.lsum_add (List.finRange n) (fun _ => 1) (fun v => (G.succ v).card)
  simp only [length_succL]
  rw [this, Digraph.sum_const, List.length_finRange, Nat.mul_one]
  rfl

theorem sumOver_empty' (f : Fin n → Nat) : sumOver (∅ : VSet n) f = 0 := by
  unfold sumOver
  apply Amort.lsum_zero
  intro x _
  simp

/-- **REL-12 (cost of one search).** At most `n + m` units: each vertex is popped at most once and its list scanned once. -/
theorem allSources_cost (G : Digraph n) (a : Fin n) {V : VSet n} {c : Nat}
    (h : WL.StarN (succL G) ⟨G.succ a, ∅⟩ ⟨∅, V⟩ c) : c ≤ n + G.edgeCount := by
  have h1 : c + sumOver (∅ : VSet n) (fun v => 1 + (succL G v).length) ≤ sumOver V (fun v => 1 + (succL G v).length) :=
    WL.StarN.cost_le (WL.VInv.init (succL G) (G.succ a)) h
  rw [sumOver_empty'] at h1
  have h2 := sumOver_le_total V (fun v => 1 + (succL G v).length)
  rw [weight_total] at h2
  omega

/-- **REL-12 (total cost).** The searches from all `n` sources, with the seeds (the successor lists of the sources) loaded, cost
at most `n (n + m) + m = O(n^2 + n m)`. -/
theorem allSources_total (G : Digraph n) (c : Fin n → Nat) (hc : ∀ a, c a ≤ n + G.edgeCount) :
    Amort.sumF (fun a => c a + (G.succ a).card) ≤ n * (n + G.edgeCount) + G.edgeCount := by
  rw [Amort.sumF_add]
  have h1 : Amort.sumF c ≤ Amort.sumF (fun _ => n + G.edgeCount) := Amort.sumF_le hc
  have h2 : Amort.sumF (fun _ : Fin n => n + G.edgeCount) = n * (n + G.edgeCount) := by
    unfold Amort.sumF
    rw [Digraph.sum_const, List.length_finRange]
  have h3 : Amort.sumF (fun a => (G.succ a).card) = G.edgeCount := rfl
  omega

end Complexity

end

end SccReach
