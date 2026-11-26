module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.DispatchHdr

public section

/-! The REAL insertion dispatch, seeded with the literal `loopPreds` collector instead of the
idealized singleton `[lf x]` (`irred:alg:inc-driver`'s gap (3), the ascending multi-level
worklist loop): `dfold` already proves the idealized dispatch computes the exact post-state
header map (`dispatch_headers`). This file transports that conclusion to the real seed, using
`loopPreds_seeding_redundant`'s closure-equivalence at every stage. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable (C C' : NConf Nat) (verts O : List Nat) (x y n : Nat)

open Classical in
/-- One stage of the REAL dispatch: seeded with `loopPreds`, not the idealized singleton. -/
@[expose] noncomputable def dstepReal (p : CState × (Nat → Option Nat)) (g : Nat) :
    CState × (Nat → Option Nat) :=
  (step (FlowOf C' verts) p.1 g, fun u =>
    if Aff C x y g ∧ Lfp
        (loopPreds (CollEnv.ofState (FlowOf C' verts) p.1 (flh (FlowOf C' verts).anc p.2 g n)) x g)
        (levelEmit (FlowOf C' verts) p.1 g (flh (FlowOf C' verts).anc p.2 g n)) u
    then some g else p.2 u)

/-- The REAL dispatch after the stages `done`. -/
@[expose] noncomputable def dfoldReal (done : List Nat) : CState × (Nat → Option Nat) :=
  done.foldl (dstepReal C C' verts x y n) (CState.init, (KK C verts O).hdr)

end

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

open Classical in
/-- The REAL dispatch maintains `Mf` after every prefix of the stages, exactly like the
idealized one -- the only change from `dfold_eq`'s proof is swapping in `loopPreds`'s
closure-equivalence (`loopPreds_seeding_redundant`'s underlying lemma,
`loopPreds_within_level_closure`, via `Lfp.seeds_equiv`) at the affected-stage step. -/
theorem dfoldReal_eq (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    ∀ k, k ≤ O.length →
      (dfoldReal C C' verts O x y n (O.take k)).1 =
          (O.take k).foldl (step (FlowOf C' verts)) CState.init ∧
        (dfoldReal C C' verts O x y n (O.take k)).2 = Mf C C' verts O (O.take k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.take_zero]
    exact ⟨rfl, mf_nil.symm⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hlt : k < O.length := by omega
    have eq : O = O.take k ++ O[k] :: O.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    have tk : O.take (k + 1) = O.take k ++ [O[k]] := by
      rw [List.take_succ, List.getElem?_eq_getElem hlt]; simp
    have c := S.ctx' eq
    have gnd : O[k] ∉ O.take k := fun d => c.done_not d List.mem_cons_self
    have unfold_ : dfoldReal C C' verts O x y n (O.take (k + 1)) =
        dstepReal C C' verts x y n (dfoldReal C C' verts O x y n (O.take k)) O[k] := by
      unfold dfoldReal; rw [tk, List.foldl_append]; rfl
    rw [unfold_]
    refine ⟨?_, ?_⟩
    · show step (FlowOf C' verts) _ _ = _
      rw [ih1, tk, List.foldl_append]; rfl
    · funext u
      show (if Aff C x y O[k] ∧ _ then some O[k] else _) = _
      rw [ih1, ih2, tk]
      by_cases ag : Aff C x y O[k]
      · have lh := level_exact S eq ag n hn
        have lx := (lh u).1
        have ly := (lh u).2
        have equiv := Lfp.seeds_equiv
          (seeds1 := [flh (FlowOf C' verts).anc (Mf C C' verts O (O.take k)) O[k] n x])
          (seeds2 := loopPreds (CollEnv.ofState (FlowOf C' verts)
            ((O.take k).foldl (step (FlowOf C' verts)) CState.init)
            (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take k)) O[k] n)) x O[k])
          (emit := levelEmit (FlowOf C' verts) ((O.take k).foldl (step (FlowOf C' verts)) CState.init)
            O[k] (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take k)) O[k] n))
          (h1 := loopPreds_within_level_closure S eq ag n hn)
          (h2 := fun t ht => by
            rw [List.mem_singleton] at ht
            subst ht
            exact Lfp.seed (by unfold loopPreds; exact List.mem_cons_self))
          (z := u)
        by_cases lf : Lfp
            (loopPreds (CollEnv.ofState (FlowOf C' verts)
              ((O.take k).foldl (step (FlowOf C' verts)) CState.init)
              (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take k)) O[k] n)) x O[k])
            (levelEmit (FlowOf C' verts) ((O.take k).foldl (step (FlowOf C' verts)) CState.init)
              O[k] (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take k)) O[k] n)) u
        · rw [if_pos ⟨ag, lf⟩]
          exact (lx (equiv.mpr lf)).symm
        · rw [if_neg (fun h => lf h.2)]
          exact (ly (fun hl => lf (equiv.mp hl))).symm
      · rw [if_neg (fun h => ag h.1)]
        exact (mf_step_unaff S gnd ag u).symm

/-- After all stages the REAL dispatch's maintained map is the post-state header map:
`irred:alg:inc-driver`'s gap (3), closed -- the ascending multi-level worklist loop, seeded with
the literal `loopPreds`, computes exactly the same thing the idealized singleton-seed dispatch
does (`dispatch_headers`). -/
theorem dispatch_headers_real (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    (dfoldReal C C' verts O x y n O).2 = (KK C' verts O).hdr := by
  have := (dfoldReal_eq S n hn O.length (Nat.le_refl _)).2
  rw [List.take_length] at this
  rw [this]; exact mf_final S

end

end LNF.Irreducible
