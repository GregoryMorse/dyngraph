module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase3Set

public section

/-! Deletion side of the normalized climb: the provenance of the dangling walk follows from body
shrinkage.  A vertex that is unclaimed keeps a pre-state chain entry (Phase-2 static target or
pre-state header); a claimed vertex's entry is a stage whose post-state body holds it, hence (bodies
only shrink under deletion) whose pre-state body holds it. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h x y : Nat}

theorem partial_hyps_phase3_del
    (D : P3Set C C' verts O Oc)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (All : Nat → Prop)
    (M : Nat → Option Nat) (corr body : Nat → Bool) (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hv : ∀ u p, M u = some p → p ∈ verts) (hdom : ∀ u p, M u = some p → u ∈ verts)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hcorr : ∀ p ∈ done, corr p = true ↔ All p)
    (hbody : ∀ u, body u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u ≠ none)
    (hA : ∀ u p, (Flow.ofConfiguration C' verts).anc h u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some p →
      (M u = some p ∧ (corr p = true → body u = true)) ∨
      (∃ p0, M u = some p0 ∧ (Flow.ofConfiguration C' verts).anc p0 h = false ∧ corr p0 = true ∧
        body u = false ∧ normLand M corr F (some p0) = some p ∧ p ≠ h ∧
        (Flow.ofConfiguration C' verts).anc h p = true))
    (hne : ∀ u p, M u = some p → p ≠ u)
    (hσ : ∀ x p, corr x = true → body x = false → M x = some p → ¬ All p)
    (P1 : ∀ u p, body u = false → M u = some p → Chain (KK C verts Oc) u p)
    (P2 : ∀ u p, body u = true → M u = some p → Chain (KK C' verts O) u p)
    (hC : ∀ u p, M u = some p → (Flow.ofConfiguration C' verts).anc p u = true) :
    PartialHyps (Flow.ofConfiguration C' verts) done h M corr body F := by
  refine partial_hyps_phase3 C D.edgeIn' D.parentIn' D.memOc D.sortc D.edgeIn D.parentIn c All M corr body F n
    hn hF hv hdom hcov hcorr hbody hA hne P1 (fun x' p _ bx e => P2 x' p bx e) ?_ hC
  intro x' p cx bf e
  have xO : x' ∈ O := (c.memO x').mpr (hdom x' p e)
  have pO : p ∈ O := (c.memO p).mpr (hv x' p e)
  exact chain_unchanged C D.edgeIn' D.parentIn' D.memOc D.sortc D.edgeIn D.parentIn D.memO D.sort
    ((c.memO x').mp xO) ((c.memO p).mp pO) (hcov p pO (hσ x' p cx bf e)) (P1 x' p bf e)

end

end LNF.Irreducible
