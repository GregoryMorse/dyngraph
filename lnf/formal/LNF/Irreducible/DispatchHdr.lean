module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.LevelStep
import LNF.Irreducible.PrefixFacts

public section

/-! The insertion dispatch, headers only.

`dfold` processes the stages in order: an affected stage runs the lifted worklist closure
seeded at the climb of `x` against the maintained map and assigns the stage to the popped
vertices; an unaffected stage is skipped. Starting from the pre-state header map, the maintained
map after any prefix of the stages is `Mf`, and after all of them it is the post-state map. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable (C C' : NConf Nat) (verts O : List Nat) (x y n : Nat)

open Classical in
/-- One stage of the dispatch: the construction state (for the stored entries) and the
maintained header map. -/
@[expose] noncomputable def dstep (p : CState × (Nat → Option Nat)) (g : Nat) :
    CState × (Nat → Option Nat) :=
  (step (FlowOf C' verts) p.1 g, fun u =>
    if Aff C x y g ∧ Lfp [flh (FlowOf C' verts).anc p.2 g n x]
        (levelEmit (FlowOf C' verts) p.1 g (flh (FlowOf C' verts).anc p.2 g n)) u
    then some g else p.2 u)

/-- The dispatch after the stages `done`. -/
@[expose] noncomputable def dfold (done : List Nat) : CState × (Nat → Option Nat) :=
  done.foldl (dstep C C' verts x y n) (CState.init, (KK C verts O).hdr)

end

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

theorem mf_nil : Mf C C' verts O [] = (KK C verts O).hdr :=
  funext fun _ => mf_notdone (fun _ _ => by simp)

theorem mf_step_unaff (S : InsSet C C' verts O x y) {done : List Nat} {g : Nat}
    (gnd : g ∉ done) (nq : ¬ Aff C x y g) (u : Nat) :
    Mf C C' verts O (done ++ [g]) u = Mf C C' verts O done u := by
  cases hk : (KK C' verts O).hdr u with
  | none =>
    rw [mf_notdone (fun p e => by rw [hk] at e; cases e),
      mf_notdone (fun p e => by rw [hk] at e; cases e)]
  | some p =>
    have uO : u ∈ O := collapse_hdr_mem (ofConfiguration_good C' verts S.edgeIn' S.parentIn')
      S.memO S.sort' hk
    by_cases pg : p = g
    · subst pg
      rw [mf_done hk (by simp), mf_notdone (fun q e => by rw [hk] at e; cases e; exact gnd)]
      exact (S.unaff_hdr nq uO hk).symm
    · by_cases pd : p ∈ done
      · rw [mf_done hk pd, mf_done hk (by simp [pd])]
      · rw [mf_notdone (fun q e => by rw [hk] at e; cases e; simp [pd, pg]),
          mf_notdone (fun q e => by rw [hk] at e; cases e; exact pd)]

open Classical in
/-- The dispatch maintains `Mf` after every prefix of the stages. -/
theorem dfold_eq (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    ∀ k, k ≤ O.length →
      (dfold C C' verts O x y n (O.take k)).1 =
          (O.take k).foldl (step (FlowOf C' verts)) CState.init ∧
        (dfold C C' verts O x y n (O.take k)).2 = Mf C C' verts O (O.take k) := by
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
    have unfold_ : dfold C C' verts O x y n (O.take (k + 1)) =
        dstep C C' verts x y n (dfold C C' verts O x y n (O.take k)) O[k] := by
      unfold dfold; rw [tk, List.foldl_append]; rfl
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
        by_cases lf : Lfp [flh (FlowOf C' verts).anc (Mf C C' verts O (O.take k)) O[k] n x]
            (levelEmit (FlowOf C' verts) ((O.take k).foldl (step (FlowOf C' verts)) CState.init)
              O[k] (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take k)) O[k] n)) u
        · rw [if_pos ⟨ag, lf⟩]; exact (lx lf).symm
        · rw [if_neg (fun h => lf h.2)]; exact (ly lf).symm
      · rw [if_neg (fun h => ag h.1)]; exact (mf_step_unaff S gnd ag u).symm


/-- After all stages the maintained map is the post-state header map. -/
theorem mf_final (S : InsSet C C' verts O x y) : Mf C C' verts O O = (KK C' verts O).hdr := by
  funext u
  cases hk : (KK C' verts O).hdr u with
  | some p =>
    exact mf_done hk (S.lam'.1 u p hk).2.2
  | none =>
    rw [mf_notdone (fun p e => by rw [hk] at e; cases e)]
    cases hq : (KK C verts O).hdr u with
    | none => rfl
    | some q =>
      exfalso
      have uO : u ∈ O := collapse_hdr_mem (ofConfiguration_good C verts S.edgeIn S.parentIn)
        S.memO S.sort hq
      obtain ⟨ch, qne, _⟩ := (S.chainId uO).2.2.1 q hq
      have qO : q ∈ O := (S.lam.1 u q hq).2.2
      exact ((S.chainId' uO).2.1.mp hk) q qO qne (S.chain_mono qO uO ch)

/-- Headers of the insertion dispatch (thm:o2o3, header part): the dispatch ends with the
post-state header map. -/
theorem dispatch_headers (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    (dfold C C' verts O x y n O).2 = (KK C' verts O).hdr := by
  have := (dfold_eq S n hn O.length (Nat.le_refl _)).2
  rw [List.take_length] at this
  rw [this]; exact mf_final S

end

end LNF.Irreducible
