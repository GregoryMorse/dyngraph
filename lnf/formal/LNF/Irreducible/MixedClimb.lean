module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.FindLoopHead

public section

/-! `findLoopHead` against a *mixed* header map.

The maintained header map of an update dispatch is neither the pre-state map nor the final map of
the new graph: it agrees with the construction on the stages already processed and carries
arbitrary stop-compatible values elsewhere.  Climbing it still yields the construction's
representative (this is Lemma `lem:kappa`(i)-(ii) in relational form). -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- `findLoopHead` against a map that agrees with the prefix state on assigned headers and is
stop-compatible on unassigned ones. -/
theorem flh_eq_rho_mixed {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {w : Nat} (hw : w ∈ G.verts) (a : G.anc h w = true) (ne : w ≠ h)
    (M : Nat → Option Nat)
    (hA : ∀ u p, G.anc h u = true → (done.foldl (step G) CState.init).hdr u = some p → M u = some p)
    (hB : ∀ u, u ∈ G.verts → G.anc h u = true → (done.foldl (step G) CState.init).hdr u = none →
      ∀ p, M u = some p → G.anc p h = true) :
    ∀ n, G.rk w < n →
      flh G.anc M h n w = (done.foldl (step G) CState.init).rho w := by
  have s0 : Stage G O CState.init (done ++ h :: R') := by rw [← c.eq]; exact stage_init G O
  have hs0 : HStage G O CState.init (done ++ h :: R') := by rw [← c.eq]; exact hstage_init G O
  have pre := hstage_prefix c.good c.memO c.sort done [] (h :: R') CState.init
    (by simpa using c.eq) s0 hs0
  have S := pre.1
  have HS := pre.2
  obtain ⟨rdone, ridem, rancH⟩ := c.rep_facts S hw a ne
  generalize hst : done.foldl (step G) CState.init = st at S HS rdone ridem rancH hA hB ⊢
  generalize hr : st.rho w = r at rdone ridem rancH ⊢
  have rO : r ∈ O := by rw [c.eq]; simp [rdone]
  have hdrr : st.hdr r = none := (HS.hdr0 r rO).mpr ridem
  have stopr : ∀ p, M r = some p → G.anc p h = true := fun p e => hB r ((c.memO r).mp rO) rancH hdrr p e
  have main : ∀ n a', a' ∈ G.verts → G.rk a' < n → Chain st a' r → G.anc h a' = true →
      flh G.anc M h n a' = r := by
    intro n
    induction n with
    | zero => intro a' _ hlt; omega
    | succ n ih =>
      intro a' a'V hlt ch ancA
      cases ch with
      | refl _ =>
        simp only [flh]
        cases hk : M r with
        | none => rfl
        | some p => simp [stopr p hk]
      | @step _ p _ e rest =>
        have hk : M a' = some p := hA a' p ancA e
        obtain ⟨pO, pn⟩ := HS.hdrDone a' p e
        have pdone : p ∈ done := by
          rcases c.mem_split pO with d | m
          · exact d
          · exact absurd m pn
        have ltp := c.done_pre p pdone
        have pV : p ∈ G.verts := (c.memO p).mp pO
        obtain ⟨ancpa, pne⟩ := HS.hdrAnc a' p e
        have notanc : G.anc p h = false := by
          cases hb : G.anc p h
          · rfl
          · exfalso
            have := (G.anc_iff p h).mp hb
            omega
        have le := ((G.anc_iff p a').mp ancpa).1
        have ltpa : G.pre p < G.pre a' := by
          rcases Nat.lt_or_eq_of_le le with lt | eq
          · exact lt
          · exact absurd (c.good.preInj p pV a' a'V eq) pne
        have ancHp : G.anc h p = true := anc_of_common c.good c.h_mem pV a'V ltp ancpa ancA
        simp only [flh, hk, notanc]
        simpa using ih p pV (Nat.lt_of_lt_of_le (G.rk_lt pV ltpa) (Nat.le_of_lt_succ hlt)) rest ancHp
  exact fun n hn => main n w hw hn (hr ▸ HS.chain w ((c.memO w).mpr hw)) a

end LNF.Irreducible
