module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase3Del
public import LNF.Irreducible.DetachExact
import LNF.Irreducible.PrefixFacts

public section

/-! The Phase-3 mixed map, as a function of the processed stages (`irred:lem:normclimb`, `irred:thm:r4`).

After the candidate stages `done` have been rebuilt (each by `rebuild_exact`, writing the stage
header on exactly the construction's claimed vertices), the maintained map is determined: a vertex
claimed by a rebuilt (candidate) stage points to it; every other vertex holds its Phase-2 entry
(the static target for a candidate, the pre-state header for a non-candidate).  This module defines
that map and derives the entry/claim provenance facts the normalized climb needs, on the
same-jungle deletion side (`DelSet`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h x y : Nat}

/-- The Phase-2 entry of a vertex. -/
@[expose] noncomputable def baseMap (C : NConf Nat) (verts Oc : List Nat) (All : Nat → Prop)
    (sig : Nat → Option Nat) (u : Nat) : Option Nat :=
  open Classical in
  if All u then sig u else (KK C verts Oc).hdr u

/-- The maintained map after the stages `done`. -/
@[expose] noncomputable def mixMap (C C' : NConf Nat) (verts Oc done : List Nat)
    (All : Nat → Prop) (sig : Nat → Option Nat) (u : Nat) : Option Nat :=
  open Classical in
  match (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u with
  | some w => if All w then some w else baseMap C verts Oc All sig u
  | none => baseMap C verts Oc All sig u

/-- `loopBody`: vertices claimed by a rebuilt stage. -/
@[expose] noncomputable def bodyOf' (C' : NConf Nat) (verts done : List Nat)
    (All : Nat → Prop) (u : Nat) : Bool :=
  open Classical in
  decide (∃ w, (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some w ∧ All w)

/-- `corrected`: rebuilt stages. -/
@[expose] noncomputable def corrOf (done : List Nat) (All : Nat → Prop) (p : Nat) : Bool :=
  open Classical in
  decide (p ∈ done ∧ All p)

theorem corrOf_iff (done : List Nat) (All : Nat → Prop) : ∀ p ∈ done, corrOf done All p = true ↔ All p := by
  intro p pd
  unfold corrOf
  classical
  simp [pd]

theorem bodyOf'_true {C' : NConf Nat} {verts done : List Nat} {All : Nat → Prop} {u : Nat} :
    bodyOf' C' verts done All u = true ↔ ∃ w,
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some w ∧ All w := by
  unfold bodyOf'
  classical
  simp

theorem mix_claim {u w : Nat} {All : Nat → Prop} {sig : Nat → Option Nat}
    (hd : (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some w)
    (aw : All w) : mixMap C C' verts Oc done All sig u = some w := by
  unfold mixMap
  rw [hd]
  simp only [if_pos aw]

theorem mix_base {u : Nat} {All : Nat → Prop} {sig : Nat → Option Nat}
    (bf : bodyOf' C' verts done All u = false) :
    mixMap C C' verts Oc done All sig u = baseMap C verts Oc All sig u := by
  unfold mixMap
  cases hd : (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u with
  | none => rfl
  | some w =>
    by_cases aw : All w
    · exfalso
      have : bodyOf' C' verts done All u = true := bodyOf'_true.mpr ⟨w, hd, aw⟩
      rw [bf] at this; cases this
    · simp only [if_neg aw]

section
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
  (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)

include D hsig hsig0 in
/-- The pre-state chain entries: every unclaimed vertex's map entry lies on its pre-state chain. -/
theorem mix_P1 {u p : Nat} (bf : bodyOf' C' verts done All u = false)
    (e : mixMap C C' verts Oc done All sig u = some p) : Chain (KK C verts Oc) u p := by
  rw [mix_base bf] at e
  unfold baseMap at e
  classical
  by_cases au : All u
  · rw [if_pos au] at e
    cases hk : (KK C verts Oc).hdr u with
    | none => rw [hsig0 u hk] at e; cases e
    | some h1 =>
      obtain ⟨lam, nl⟩ := nca_existsO C'.jungle u h1
      have hs := hsig u h1 lam au hk nl
      rw [e] at hs
      exact Chain.step hk hs.1.1
  · rw [if_neg au] at e
    exact Chain.step e (Chain.refl p)

/-- Claimed vertices' entries are post-state chain members. -/
theorem mix_P2 (c : Ctx (Flow.ofConfiguration C' verts) O done h R') {u p : Nat}
    (bt : bodyOf' C' verts done All u = true)
    (e : mixMap C C' verts Oc done All sig u = some p) : Chain (KK C' verts O) u p := by
  obtain ⟨w, hd, aw⟩ := bodyOf'_true.mp bt
  rw [mix_claim (Oc := Oc) hd aw] at e
  cases e
  exact Chain.step (prefix_hdr_final c hd).1 (Chain.refl _)

theorem chain_mem_O {K : CState} {O : List Nat} (hO : ∀ v p, K.hdr v = some p → p ∈ O) :
    ∀ {a b : Nat}, Chain K a b → a ∈ O → b ∈ O := by
  intro a b ch
  induction ch with
  | refl _ => exact id
  | @step v p z e rest ih => exact fun _ => ih (hO v p e)

include D hsig hsig0 in
theorem mix_hne (c : Ctx (Flow.ofConfiguration C' verts) O done h R') {u p : Nat}
    (e : mixMap C C' verts Oc done All sig u = some p) : p ≠ u := by
  classical
  by_cases bt : bodyOf' C' verts done All u = true
  · obtain ⟨w, hd, aw⟩ := bodyOf'_true.mp bt
    rw [mix_claim (Oc := Oc) hd aw] at e
    cases e
    exact ((prefix_stage c).2.hdrAnc u _ hd).2
  · have bf : bodyOf' C' verts done All u = false := by simpa using bt
    have lamC := (laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc).1
    rw [mix_base bf] at e
    unfold baseMap at e
    by_cases au : All u
    · rw [if_pos au] at e
      cases hk : (KK C verts Oc).hdr u with
      | none => rw [hsig0 u hk] at e; cases e
      | some h1 =>
        obtain ⟨lam, nl⟩ := nca_existsO C'.jungle u h1
        have hs := hsig u h1 lam au hk nl
        rw [e] at hs
        intro eq
        subst eq
        exact collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc p h1 hk hs.1.1
    · rw [if_neg au] at e
      exact (lamC u p e).2.1

include D hsig hsig0 hBk in
theorem mix_hC (c : Ctx (Flow.ofConfiguration C' verts) O done h R') {u p : Nat}
    (e : mixMap C C' verts Oc done All sig u = some p) :
    (Flow.ofConfiguration C' verts).anc p u = true := by
  classical
  by_cases bt : bodyOf' C' verts done All u = true
  · obtain ⟨w, hd, aw⟩ := bodyOf'_true.mp bt
    rw [mix_claim (Oc := Oc) hd aw] at e
    cases e
    exact ((prefix_stage c).2.hdrAnc u _ hd).1
  · have bf : bodyOf' C' verts done All u = false := by simpa using bt
    have lamC := (laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc).1
    rw [mix_base bf] at e
    unfold baseMap at e
    by_cases au : All u
    · rw [if_pos au] at e
      cases hk : (KK C verts Oc).hdr u with
      | none => rw [hsig0 u hk] at e; cases e
      | some h1 =>
        obtain ⟨lam, nl⟩ := nca_existsO C'.jungle u h1
        have hs := hsig u h1 lam au hk nl
        rw [e] at hs
        exact (ofConfiguration_anc C' verts p u).mpr
          (ancO_some.mp (ancO_trans (hs.2 p rfl).1 nl.1))
    · rw [if_neg au] at e
      refine (ofConfiguration_anc C' verts p u).mpr ?_
      by_cases a : C'.jungle.Anc p u
      · exact a
      · exact absurd (hBk u p e a) au

include D hsig hsig0 in
theorem mix_hv (c : Ctx (Flow.ofConfiguration C' verts) O done h R') {u p : Nat}
    (e : mixMap C C' verts Oc done All sig u = some p) : p ∈ verts := by
  classical
  by_cases bt : bodyOf' C' verts done All u = true
  · obtain ⟨w, hd, aw⟩ := bodyOf'_true.mp bt
    rw [mix_claim (Oc := Oc) hd aw] at e
    cases e
    have wd := (prefix_hdr_final c hd).2
    have : p ∈ O := by rw [c.eq]; exact List.mem_append_left _ wd
    exact (D.memO p).mp this
  · have bf : bodyOf' C' verts done All u = false := by simpa using bt
    have lamC := (laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc).1
    have ch := mix_P1 D All sig hsig hsig0 (done := done) (Oc := Oc) bf e
    rw [mix_base bf] at e
    unfold baseMap at e
    by_cases au : All u
    · rw [if_pos au] at e
      cases hk : (KK C verts Oc).hdr u with
      | none => rw [hsig0 u hk] at e; cases e
      | some h1 =>
        have h1O : h1 ∈ Oc := (lamC u h1 hk).2.2
        have := chain_mem_O (fun v q e' => (lamC v q e').2.2) ch ((lamC u h1 hk).2.2 |> fun _ =>
          by exact (D.memOc u).mpr (by
            have := collapse_hdr_mem (ofConfiguration_good C verts D.edgeIn' D.parentIn') D.memOc D.sortc hk
            exact (D.memOc u).mp this))
        exact (D.memOc p).mp this
    · rw [if_neg au] at e
      exact (D.memOc p).mp (lamC u p e).2.2

include D hsig hsig0 in
theorem mix_hdom (c : Ctx (Flow.ofConfiguration C' verts) O done h R') {u p : Nat}
    (e : mixMap C C' verts Oc done All sig u = some p) : u ∈ verts := by
  classical
  by_cases bt : bodyOf' C' verts done All u = true
  · obtain ⟨w, hd, aw⟩ := bodyOf'_true.mp bt
    exact (D.memO u).mp (collapse_hdr_mem (ofConfiguration_good C' verts D.edgeIn D.parentIn)
      D.memO D.sort (prefix_hdr_final c hd).1)
  · have bf : bodyOf' C' verts done All u = false := by simpa using bt
    rw [mix_base bf] at e
    unfold baseMap at e
    by_cases au : All u
    · rw [if_pos au] at e
      cases hk : (KK C verts Oc).hdr u with
      | none => rw [hsig0 u hk] at e; cases e
      | some h1 =>
        exact (D.memOc u).mp (collapse_hdr_mem (ofConfiguration_good C verts D.edgeIn' D.parentIn')
          D.memOc D.sortc hk)
    · rw [if_neg au] at e
      exact (D.memOc u).mp (collapse_hdr_mem (ofConfiguration_good C verts D.edgeIn' D.parentIn')
        D.memOc D.sortc e)

include D hsig hsig0 in
/-- The entry of an unclaimed corrected stage is its static target, a non-candidate. -/
theorem mix_hsigma {x p : Nat} (cx : corrOf done All x = true)
    (bf : bodyOf' C' verts done All x = false)
    (e : mixMap C C' verts Oc done All sig x = some p) : ¬ All p := by
  classical
  have au : All x := by unfold corrOf at cx; simpa using (by simpa using cx : x ∈ done ∧ All x).2
  rw [mix_base bf] at e
  unfold baseMap at e
  rw [if_pos au] at e
  cases hk : (KK C verts Oc).hdr x with
  | none => rw [hsig0 x hk] at e; cases e
  | some h1 =>
    obtain ⟨lam, nl⟩ := nca_existsO C'.jungle x h1
    have hs := hsig x h1 lam au hk nl
    rw [e] at hs
    exact hs.2 p rfl |>.2

include D hsig hsig0 hBk in
/-- **Phase-3 lift agreement on the deletion side, with the mixed map determined by the processed
stages.**  Only coverage (unchanged stages have equal bodies), fuel, and clause A (the finished
stages' headers are visible to the normalized climb inside `T(h)`) remain as hypotheses. -/
theorem mix_hyps (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hA : ∀ u p, (Flow.ofConfiguration C' verts).anc h u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some p →
      (mixMap C C' verts Oc done All sig u = some p ∧
        (corrOf done All p = true → bodyOf' C' verts done All u = true)) ∨
      (∃ p0, mixMap C C' verts Oc done All sig u = some p0 ∧
        (Flow.ofConfiguration C' verts).anc p0 h = false ∧ corrOf done All p0 = true ∧
        bodyOf' C' verts done All u = false ∧
        normLand (mixMap C C' verts Oc done All sig) (corrOf done All) F (some p0) = some p ∧
        p ≠ h ∧ (Flow.ofConfiguration C' verts).anc h p = true)) :
    PartialHyps (Flow.ofConfiguration C' verts) done h (mixMap C C' verts Oc done All sig)
      (corrOf done All) (bodyOf' C' verts done All) F := by
  refine partial_hyps_phase3_del D c All (mixMap C C' verts Oc done All sig) (corrOf done All)
    (bodyOf' C' verts done All) F n hn hF (fun u p e => mix_hv D All sig hsig hsig0 c e)
    (fun u p e => mix_hdom D All sig hsig hsig0 c e) hcov (corrOf_iff done All) ?_ hA
    (fun u p e => mix_hne D All sig hsig hsig0 c e)
    (fun x p cx bf e => mix_hsigma D All sig hsig hsig0 cx (by simpa using bf) e)
    (fun u p bf e => mix_P1 D All sig hsig hsig0 (by simpa using bf) e)
    (fun u p bt e => mix_P2 All sig c (by simpa using bt) e)
    (fun u p e => mix_hC D All sig hsig hsig0 hBk c e)
  intro u bt
  obtain ⟨w, hd, _⟩ := bodyOf'_true.mp bt
  rw [hd]; exact fun e => by cases e

end

end

end LNF.Irreducible
