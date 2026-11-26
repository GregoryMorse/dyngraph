module

public import LNF.Irreducible.PropCostI

public section

/-! L04 second pass (paper claims: `prop:worst`, closure cost `X_rec`): the instrumented pop.

`popCostI` mirrors `popCost` (a pop's calls, run in order, each on the state the previous call left)
but charges each call the records actually stored at the call's entry vertex (`propCostI`), not a
free `scan`.  `propagate` writes only at the headers it visits; if none of them is a vertex `u`
(`hu`: `u` is not the start stage and is the header of no vertex), the records stored at `u` are
unchanged (`propagate_cnt`).  With that, a pop whose calls' entries satisfy `hu` and store at most
`R_max` records each costs at most `|L| · (fuel+1) · R_max`: the paper's per-claim term, with no free
`scan`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem cntAt_markIrr (verts : List Nat) (ms : MState) (h u : Nat) :
    cntAt verts (markIrr ms h) u = cntAt verts ms u := rfl

theorem cntAt_addRecs (verts : List Nat) (anc : Nat → Nat → Bool) (ms : MState) (h v w u : Nat)
    (ne : h ≠ u) : cntAt verts (addRecs anc ms (markIrr ms h) h v w) u = cntAt verts ms u :=
  by
    classical
    unfold cntAt
    congr 1
    funext p
    simp [addRecs, markIrr, ne.symm]

/-- `propagate` leaves the records stored at an untouched vertex `u` unchanged. -/
theorem propagate_cnt (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w u : Nat) (hu : ∀ k, hdr k ≠ some u) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), hh ≠ some u →
      cntAt verts (propagate anc hdr v w n hh ms).2 u = cntAt verts ms u := by
  intro n
  induction n with
  | zero => intro hh ms _; simp [propagate]
  | succ n ih =>
    intro hh ms hne
    cases hh with
    | none => simp [propagate]
    | some h =>
      have hh : h ≠ u := fun e => hne (by rw [e])
      unfold propagate
      by_cases a : anc h w = true
      · simp [a]
      · by_cases pr : ms.ent h v w
        · simp [a, pr, cntAt_markIrr]
        · simp only [a, pr, if_false, Bool.false_eq_true]
          rw [ih (hdr h) _ (hu h), cntAt_addRecs verts anc ms h v w u hh]

/-- A pop's work, charging the records stored at each call's entry. -/
@[expose] noncomputable def popCostI (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (head fuel : Nat) (L : List (Nat × Nat)) (ms : MState) : Nat :=
  (L.foldl (fun (acc : Nat × MState) c =>
    (acc.1 + propCostI verts anc hdr c.1 c.2 (fuel + 1) (some head) acc.2,
     (propagate anc hdr c.1 c.2 (fuel + 1) (some head) acc.2).2)) (0, ms)).1

theorem popCostI_le (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (head fuel Rmax : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState) (a : Nat),
      (∀ c ∈ L, c.1 ≠ head ∧ (∀ k, hdr k ≠ some c.1) ∧ cntAt verts ms c.1 ≤ Rmax) →
      (L.foldl (fun (acc : Nat × MState) c =>
        (acc.1 + propCostI verts anc hdr c.1 c.2 (fuel + 1) (some head) acc.2,
         (propagate anc hdr c.1 c.2 (fuel + 1) (some head) acc.2).2)) (a, ms)).1 ≤
        a + L.length * ((fuel + 1) * Rmax) := by
  intro L
  induction L with
  | nil => intro ms a _; simp
  | cons c L ih =>
    intro ms a H
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hne, hv, hR⟩ := H c (List.mem_cons_self ..)
    have h2 := propCostI_Rmax verts anc hdr c.1 c.2 hv (fuel + 1) (some head) ms
      (fun e => hne (Option.some.inj e).symm) Rmax hR
    have h1 := ih (propagate anc hdr c.1 c.2 (fuel + 1) (some head) ms).2
      (a + propCostI verts anc hdr c.1 c.2 (fuel + 1) (some head) ms) (by
        intro c' hc'
        obtain ⟨n', v', r'⟩ := H c' (List.mem_cons_of_mem _ hc')
        refine ⟨n', v', ?_⟩
        rw [propagate_cnt verts anc hdr c.1 c.2 c'.1 v' (fuel + 1) (some head) ms
          (fun e => n' (Option.some.inj e).symm)]
        exact r')
    rw [Nat.succ_mul]
    omega

theorem popCostI_bound (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (head fuel Rmax : Nat) (L : List (Nat × Nat)) (ms : MState)
    (H : ∀ c ∈ L, c.1 ≠ head ∧ (∀ k, hdr k ≠ some c.1) ∧ cntAt verts ms c.1 ≤ Rmax) :
    popCostI verts anc hdr head fuel L ms ≤ L.length * ((fuel + 1) * Rmax) := by
  have := popCostI_le verts anc hdr head fuel Rmax L ms 0 H
  unfold popCostI
  omega

end LNF.Irreducible
