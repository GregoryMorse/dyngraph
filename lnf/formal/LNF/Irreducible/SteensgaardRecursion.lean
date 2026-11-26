module

public import LNF.Irreducible.SteensgaardBody

public section

/-! Steensgaard's region recursion read off the maintained forest (`irred:inline:steensgaard_recursion`).

`SteenReg E r S0 A S` is Steensgaard's recursion started on the top-level region `S0` (a strongly connected
component of `E`): a region `S` reached with cut set `A` (the entry vertices removed at the enclosing
levels); a child is a nontrivial strongly connected component of the graph in which the in-edges of
`A ∪ entries(S)` are cut, where `entries(S)` are the vertices of `S` with a predecessor outside `S` (or the
procedure entry `r`).

For an outermost region `S0 = SCC(c0)` of a configuration whose headers (inside the region) store no re-entry
record (the region contains no irreducible header):

* `steen_sound`: every region the recursion produces is the maintained body `LocalBody h` of a header `h`
  of the region, and its cut set is exactly the set of headers enclosing `h`;
* `steen_complete`: conversely every nontrivial maintained loop of the region is produced;
* `steen_entries`: every region's entry set is the single maintained header `h`.

So on a purely reducible region the recursion reproduces the maintained subforest verbatim, with the
maintained header as Steensgaard's header: the maintained state can be copied and no graph work is needed.
`records_give_entry` is the converse used for confinement: a stored record at `h` is an extra entry of the
region of `h`, so the recursion has something to do only where some header carries a record. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### The recursion -/

inductive SteenReg (E : Nat → Nat → Prop) (r : Nat) (S0 : Nat → Prop) :
    (Nat → Prop) → (Nat → Prop) → Prop
  | top : SteenReg E r S0 (fun _ => False) S0
  | child {A S : Nat → Prop} {c : Nat} (S' : Nat → Prop) :
      SteenReg E r S0 A S → S c →
      (∀ v, S' v ↔ SccIn (cutE E (fun x => A x ∨ Entries (cutE E A) r S x)) c v) →
      Nontriv (cutE E (fun x => A x ∨ Entries (cutE E A) r S x)) S' →
      SteenReg E r S0 (fun x => A x ∨ Entries (cutE E A) r S x) S'

/-! ### Congruence -/

theorem entries_congr {E F : Nat → Nat → Prop} {S T : Nat → Prop} (r : Nat)
    (hE : ∀ a b, E a b ↔ F a b) (hS : ∀ v, S v ↔ T v) (v : Nat) :
    Entries E r S v ↔ Entries F r T v := by
  constructor
  · rintro ⟨sv, c⟩
    refine ⟨(hS v).mp sv, ?_⟩
    rcases c with e | ⟨f, nf, ef⟩
    · exact Or.inl e
    · exact Or.inr ⟨f, fun t => nf ((hS f).mpr t), (hE f v).mp ef⟩
  · rintro ⟨tv, c⟩
    refine ⟨(hS v).mpr tv, ?_⟩
    rcases c with e | ⟨f, nf, ef⟩
    · exact Or.inl e
    · exact Or.inr ⟨f, fun s => nf ((hS f).mp s), (hE f v).mpr ef⟩

theorem nontriv_congr {E F : Nat → Nat → Prop} {S T : Nat → Prop}
    (hE : ∀ a b, E a b ↔ F a b) (hS : ∀ v, S v ↔ T v) : Nontriv E S ↔ Nontriv F T := by
  constructor
  · rintro (⟨a, b, sa, sb, ne⟩ | ⟨a, sa, e⟩)
    · exact Or.inl ⟨a, b, (hS a).mp sa, (hS b).mp sb, ne⟩
    · exact Or.inr ⟨a, (hS a).mp sa, (hE a a).mp e⟩
  · rintro (⟨a, b, sa, sb, ne⟩ | ⟨a, sa, e⟩)
    · exact Or.inl ⟨a, b, (hS a).mpr sa, (hS b).mpr sb, ne⟩
    · exact Or.inr ⟨a, (hS a).mpr sa, (hE a a).mpr e⟩

/-! ### Nesting of bodies -/

theorem tree_reach_inside (C : NConf Nat) {q g h : Nat} (hqg : C.jungle.Anc q g)
    (hgh : C.jungle.Anc g h) : Reach (inside C.edge (C.jungle.Anc q)) g h := by
  induction hgh with
  | refl => exact Reach.refl
  | @tail a b ha step ih =>
    exact Reach.tail ih ⟨ancestor_trans' hqg ha, ancestor_trans' hqg (Reach.tail ha step),
      C.real_tree_edges a b step⟩

theorem body_nest (C : NConf Nat) {q g w : Nat} (hqg : LocalBody C.edge (C.jungle.Anc q) q g)
    (hgw : LocalBody C.edge (C.jungle.Anc g) g w) : LocalBody C.edge (C.jungle.Anc q) q w :=
  ⟨ancestor_trans' hqg.1 hgw.1,
   reach_trans (reach_mono (fun a b e => ⟨ancestor_trans' hqg.1 e.1, ancestor_trans' hqg.1 e.2.1, e.2.2⟩)
     hgw.2) hqg.2⟩

/-- The innermost enclosing header `g` of `h`: the enclosing set of `h` is that of `g` plus `g`. -/
theorem Aof_cons (C : NConf Nat) {h g : Nat} (hg : Aof C h g)
    (hmax : ∀ q, Aof C h q → C.jungle.pre (some q) ≤ C.jungle.pre (some g)) (q : Nat) :
    Aof C h q ↔ (Aof C g q ∨ q = g) := by
  constructor
  · intro hq
    by_cases e : q = g
    · exact Or.inr e
    · refine Or.inl ⟨e, ?_⟩
      rcases anc_comparable_nat C.jungle hq.2.1 hg.2.1 with a | a
      · exact ⟨a, reach_trans (tree_reach_inside C a hg.2.1) hq.2.2⟩
      · exfalso
        have lt := proper_ancestor_pre_lt' a (fun e' => e e'.symm)
        have := hmax q hq
        omega
  · rintro (⟨qg, lbq⟩ | e)
    · refine ⟨?_, body_nest C lbq hg.2⟩
      intro e
      subst e
      exact hg.1 (ancestor_antisymm' hg.2.1 lbq.1)
    · subst e
      exact hg

/-! ### Entries of a region -/

theorem entries_iff (C : NConf Nat) {r h : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (hh : C.jungle.Anc r h) (norec : ∀ w u, ¬ Records C.edge (C.jungle.Anc h) h w u)
    {A S : Nat → Prop} (hA : ∀ q, A q ↔ Aof C h q)
    (hS : ∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) (v : Nat) :
    Entries (cutE C.edge A) r S v ↔ v = h := by
  have hc : ∀ a b, cutE C.edge A a b ↔ cutE C.edge (Aof C h) a b := cut_congr hA
  rw [entries_congr r hc hS v]
  constructor
  · exact entries_single C hrr norec
  · rintro rfl
    exact entry_self C hh

/-- **The child step.**  From a region `LocalBody h` (cut set the enclosing headers), the cut set after removing
its single entry `h`, and a nontrivial component `S'` of the new graph, `S'` is the body of a header `c'`
nested in `h`, and the new cut set is exactly the enclosing set of `c'`. -/
theorem child_correspond (C : NConf Nat) {r h c : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (hh : C.jungle.Anc r h) (norec : ∀ w u, ¬ Records C.edge (C.jungle.Anc h) h w u)
    {A S S' : Nat → Prop} (hA : ∀ q, A q ↔ Aof C h q)
    (hS : ∀ v, S v ↔ LocalBody C.edge (C.jungle.Anc h) h v) (hc : S c)
    (hS' : ∀ v, S' v ↔ SccIn (cutE C.edge (fun x => A x ∨ Entries (cutE C.edge A) r S x)) c v)
    (nt : Nontriv (cutE C.edge (fun x => A x ∨ Entries (cutE C.edge A) r S x)) S') :
    ∃ c', c' ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h c' ∧
      (∀ v, S' v ↔ LocalBody C.edge (C.jungle.Anc c') c' v) ∧
      (∀ q, (A q ∨ Entries (cutE C.edge A) r S q) ↔ Aof C c' q) := by
  generalize hA'def : (fun x => A x ∨ Entries (cutE C.edge A) r S x) = A' at hS' nt ⊢
  have hA' : ∀ q, A' q ↔ (Aof C h q ∨ q = h) := by
    intro q
    rw [← hA'def]
    show (A q ∨ Entries (cutE C.edge A) r S q) ↔ _
    rw [hA q, entries_iff C hrr hh norec hA hS q]
  have sc : S' c := (hS' c).mpr (scc_refl _ c)
  -- minimal-preorder element of the component
  obtain ⟨c', hc'S, hmin⟩ := exists_min (fun s => C.jungle.pre (some s)) S' _ c sc rfl
  have sub1 : ∀ a b, cutE C.edge A' a b → cutE C.edge (Aof C h) a b :=
    fun a b e => cut_mono (fun q hq => (hA' q).mpr (Or.inl hq)) a b e
  have hSc : SccIn (cutE C.edge (Aof C h)) h c := (body_eq_cut_scc C h c).mp ((hS c).mp hc)
  have S'sub : ∀ v, S' v → LocalBody C.edge (C.jungle.Anc h) h v := by
    intro v hv
    exact (body_eq_cut_scc C h v).mpr (scc_trans hSc (scc_mono sub1 ((hS' v).mp hv)))
  have c'S : ∀ v, S' v → SccIn (cutE C.edge A') c' v := by
    intro v hv
    exact scc_trans (scc_symm ((hS' c').mp hc'S)) ((hS' v).mp hv)
  -- the component never contains `h`
  have noh : ∀ v, S' v → v ≠ h := by
    intro v hv e
    subst e
    have ch := (hS' v).mp hv
    have vv : SccIn (cutE C.edge A') c v := ch
    have hAv : A' v := (hA' v).mpr (Or.inr rfl)
    rcases cut_target vv.1 with e1 | n1
    · -- c = v = h: the component of `h` in a graph that cuts `h`'s in-edges is `{h}`
      subst e1
      rcases nt with ⟨a, b, sa, sb, ne⟩ | ⟨a, sa, ea⟩
      · have fa : a = v := by
          rcases cut_target ((hS' a).mp sa).2 with e2 | n2
          · exact e2.symm
          · exact absurd hAv n2
        have fb : b = v := by
          rcases cut_target ((hS' b).mp sb).2 with e2 | n2
          · exact e2.symm
          · exact absurd hAv n2
        exact ne (fa.trans fb.symm)
      · have fa : a = v := by
          rcases cut_target ((hS' a).mp sa).2 with e2 | n2
          · exact e2.symm
          · exact absurd hAv n2
        subst fa
        exact ea.2 hAv
    · exact n1 hAv
  have c'h : c' ≠ h := noh c' hc'S
  have hhc : LocalBody C.edge (C.jungle.Anc h) h c' := S'sub c' hc'S
  have hAc : ∀ q, A' q ↔ Aof C c' q := by
    intro q
    rw [hA' q]
    constructor
    · rintro (hq | e)
      · refine ⟨?_, body_nest C hq.2 hhc⟩
        intro e
        subst e
        exact hq.1 (ancestor_antisymm' hq.2.1 hhc.1)
      · subst e
        exact ⟨fun e' => c'h e'.symm, hhc⟩
    · rintro ⟨qc, lbq⟩
      by_cases e : q = h
      · exact Or.inr e
      · left
        refine ⟨e, ?_⟩
        rcases anc_comparable_nat C.jungle lbq.1 hhc.1 with a | a
        · exact ⟨a, reach_trans (tree_reach_inside C a hhc.1) lbq.2⟩
        · exfalso
          have hnot : ∀ x, C.jungle.Anc q x → ¬ A' x := by
            intro x hx ax
            rcases (hA' x).mp ax with ax | ax
            · exact ax.1 (ancestor_antisymm' ax.2.1 (ancestor_trans' a hx))
            · subst ax
              exact e (ancestor_antisymm' hx a)
          have p1 : Reach (cutE C.edge A') q c' := tree_path_cut C A' hnot c' lbq.1
          have p2 : Reach (cutE C.edge A') c' q :=
            reach_mono (fun a' b e' => ⟨e'.2.2, hnot b e'.2.1⟩) lbq.2
          have qS : S' q :=
            (hS' q).mpr (scc_trans ((hS' c').mp hc'S) (⟨p2, p1⟩ : SccIn (cutE C.edge A') c' q))
          have h1 := hmin q qS
          have h2 := proper_ancestor_pre_lt' lbq.1 qc
          omega
  have hAc' : ∀ q, (A q ∨ Entries (cutE C.edge A) r S q) ↔ Aof C c' q := by
    intro q
    have := hAc q
    rw [← hA'def] at this
    exact this
  refine ⟨c', c'h, hhc, fun v => ?_, hAc'⟩
  have ch' : SccIn (cutE C.edge A') c c' := (hS' c').mp hc'S
  rw [body_eq_cut_scc C c' v, scc_congr (cut_congr hAc) c' v |>.symm]
  constructor
  · intro hv
    exact c'S v hv
  · intro hv
    exact (hS' v).mpr (scc_trans ch' hv)

end LNF.Irreducible
