module

import LNF.Irreducible.PopCostI
public import LNF.Irreducible.RescanCostI

public section

/-! L06 second pass (paper claims: `prop:rescan`, the rescan family; `X_rec = p·q`).

The instrumented pop `popCostI` run on the rescan shape: `p` calls `(v, w_j)` at a top-level head
(`hdr head = none`, `head` an ancestor of none of the `w_j`), all with the same entry vertex `v` (which may head
a loop) that
stores `q` records, distinct sources.  Each call writes the pair at `head` and the inherited copies
there, and nothing at `v`, so every call examines exactly `q` records: the pop costs exactly `p·q`.
This is the real loop (`popCostI` threads the state through the calls), not a filtered read list. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem propagate_top (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w head fuel : Nat)
    (ms : MState) (hn : hdr head = none) (na : anc head w = false) (ne : ¬ ms.ent head v w) :
    (propagate anc hdr v w (fuel + 1) (some head) ms).2 =
      addRecs anc ms (markIrr ms head) head v w := by
  classical
  unfold propagate
  rw [if_neg (by rw [na]; simp), if_neg ne]
  cases fuel <;> simp [propagate, hn]

/-- On the rescan shape the pop costs exactly `|L| · q`. -/
theorem popCostI_exact (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (head fuel v q : Nat) (hn : hdr head = none) (hvh : v ≠ head) :
    ∀ (L : List (Nat × Nat)) (ms : MState) (a : Nat),
      (∀ c ∈ L, c.1 = v ∧ anc head c.2 = false) → (L.map Prod.snd).Nodup →
      (∀ w ∈ L.map Prod.snd, ¬ ms.ent head v w) →
      (∀ e f, ms.ent v e f → e ≠ v) →
      cntAt verts ms v = q →
      (L.foldl (fun (acc : Nat × MState) c =>
        (acc.1 + propCostI verts anc hdr c.1 c.2 (fuel + 1) (some head) acc.2,
         (propagate anc hdr c.1 c.2 (fuel + 1) (some head) acc.2).2)) (a, ms)).1 =
        a + L.length * q := by
  intro L
  induction L with
  | nil => intro ms a _ _ _ _ _; simp
  | cons c L ih =>
    intro ms a H nd H0 Hv hq
    obtain ⟨cv, cw⟩ := c
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨c1, hanc⟩ := H (cv, cw) (List.mem_cons_self ..)
    simp only at c1 hanc
    subst c1
    have nd2 : (cw :: L.map Prod.snd).Nodup := nd
    have hne : ¬ ms.ent head cv cw := H0 cw (by simp)
    have hstate := propagate_top anc hdr cv cw head fuel ms hn hanc hne
    have hcost : propCostI verts anc hdr cv cw (fuel + 1) (some head) ms = q := by
      rw [propCostI_top verts anc hdr cv cw head fuel ms hn hanc hne, hq]
    have hnc := List.nodup_cons.mp nd2
    rw [hstate, hcost]
    have ih' := ih (addRecs anc ms (markIrr ms head) head cv cw) (a + q)
      (fun c' hc' => H c' (List.mem_cons_of_mem _ hc')) hnc.2
      (by
        intro w hw
        have hwc : w ≠ cw := fun e => hnc.1 (e ▸ hw)
        simp only [addRecs, markIrr]
        rintro (h | ⟨-, ⟨-, e⟩ | ⟨h, -⟩⟩)
        · exact H0 w (List.mem_cons_of_mem _ hw) h
        · exact hwc e
        · exact Hv _ _ h rfl)
      (by
        intro e f h
        have : ms.ent cv e f := by
          simp only [addRecs, markIrr] at h
          rcases h with h | ⟨hh, -⟩
          · exact h
          · exact absurd hh hvh
        exact Hv e f this)
      (by rw [cntAt_addRecs verts anc ms head cv cw cv hvh.symm, hq])
    rw [ih']
    rw [Nat.succ_mul]; omega

end LNF.Irreducible
