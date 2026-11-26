module

public import LNF.Irreducible.LnfDomFacts

public section

/-! Loop bodies as strongly connected components (`irred:inline:steensgaard_recursion`, part 1).

Steensgaard's loop forest is the recursion "take the SCC, cut the in-edges of its entry vertices, recurse".
The maintained forest stores, for every header `h`, the body `LocalBody h`.  This file relates the two on any
DFS configuration `C : NConf Nat`:

* `Aof C h` = the headers whose body strictly encloses `h` (`q ≠ h`, `h ∈ LocalBody q`);
* `cutE E A` = the edges of `E` that do not enter `A`;
* `body_eq_cut_scc`: **the body of `h` is exactly the strongly connected component of `h` in the graph in
  which the in-edges of all enclosing headers are cut.**  It holds for every vertex of every configuration
  (the white-path lemma plus minimality of the preorder number), with no reducibility or reachability
  hypothesis.
* `entries_single`: if no re-entry record is stored at `h`, the only vertex of the body that has a
  predecessor outside the body (or is the procedure entry) is `h` itself; so Steensgaard's header set for that
  region is the single maintained header. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The edges of `E` that do not enter the cut set `A`. -/
@[expose] def cutE (E : Nat → Nat → Prop) (A : Nat → Prop) (a b : Nat) : Prop := E a b ∧ ¬ A b

/-- Mutual reachability in `E`. -/
@[expose] def SccIn (E : Nat → Nat → Prop) (a b : Nat) : Prop := Reach E a b ∧ Reach E b a

/-- The headers whose body strictly encloses `h`. -/
@[expose] def Aof (C : NConf Nat) (h q : Nat) : Prop := q ≠ h ∧ LocalBody C.edge (C.jungle.Anc q) q h

/-- Entry vertices of a region `S` in the graph `E'`: a predecessor outside `S`, or the procedure entry. -/
@[expose] def Entries (E' : Nat → Nat → Prop) (r : Nat) (S : Nat → Prop) (v : Nat) : Prop :=
  S v ∧ (v = r ∨ ∃ f, ¬ S f ∧ E' f v)

/-- A region is nontrivial: two distinct vertices, or a self-loop. -/
@[expose] def Nontriv (E' : Nat → Nat → Prop) (S : Nat → Prop) : Prop :=
  (∃ a b, S a ∧ S b ∧ a ≠ b) ∨ ∃ a, S a ∧ E' a a

/-! ### Generalities -/

theorem scc_symm {E : Nat → Nat → Prop} {a b : Nat} (h : SccIn E a b) : SccIn E b a := ⟨h.2, h.1⟩

theorem scc_trans {E : Nat → Nat → Prop} {a b c : Nat} (h1 : SccIn E a b) (h2 : SccIn E b c) :
    SccIn E a c := ⟨reach_trans h1.1 h2.1, reach_trans h2.2 h1.2⟩

theorem scc_refl (E : Nat → Nat → Prop) (a : Nat) : SccIn E a a := ⟨Reach.refl, Reach.refl⟩

theorem scc_mono {E F : Nat → Nat → Prop} (sub : ∀ a b, E a b → F a b) {a b : Nat}
    (h : SccIn E a b) : SccIn F a b :=
  ⟨reach_mono sub h.1, reach_mono sub h.2⟩

theorem cut_sub (E : Nat → Nat → Prop) (A : Nat → Prop) : ∀ a b, cutE E A a b → E a b :=
  fun _ _ e => e.1

theorem cut_congr {E : Nat → Nat → Prop} {A B : Nat → Prop} (h : ∀ q, A q ↔ B q) (a b : Nat) :
    cutE E A a b ↔ cutE E B a b :=
  ⟨fun e => ⟨e.1, fun hb => e.2 ((h b).mpr hb)⟩, fun e => ⟨e.1, fun hb => e.2 ((h b).mp hb)⟩⟩

theorem cut_mono {E : Nat → Nat → Prop} {A B : Nat → Prop} (h : ∀ q, A q → B q) (a b : Nat) :
    cutE E B a b → cutE E A a b :=
  fun e => ⟨e.1, fun hb => e.2 (h b hb)⟩

theorem scc_congr {E F : Nat → Nat → Prop} (h : ∀ a b, E a b ↔ F a b) (a b : Nat) :
    SccIn E a b ↔ SccIn F a b :=
  ⟨scc_mono fun a b e => (h a b).mp e, scc_mono fun a b e => (h a b).mpr e⟩

theorem exists_min (g : Nat → Nat) (P : Nat → Prop) :
    ∀ n x, P x → g x = n → ∃ z, P z ∧ ∀ y, P y → g z ≤ g y := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ x, P x → g x = n →
    ∃ z, P z ∧ ∀ y, P y → g z ≤ g y) n ?_
  intro n ih x hx hn
  by_cases h : ∃ y, P y ∧ g y < g x
  · obtain ⟨y, hy, lt⟩ := h
    exact ih (g y) (by omega) y hy rfl
  · exact ⟨x, hx, fun y hy => by
      apply Classical.byContradiction
      intro c
      exact h ⟨y, hy, by omega⟩⟩

/-- A path whose every vertex satisfies `P` is a path of the graph restricted to `P`. -/
theorem reach_within {E' E : Nat → Nat → Prop} (sub : ∀ a b, E' a b → E a b) (P : Nat → Prop)
    {v : Nat} : ∀ c, Reach E' v c → (∀ x, Reach E' v x → Reach E' x c → P x) →
      Reach (inside E P) v c := by
  intro c r
  induction r with
  | refl => intro _; exact Reach.refl
  | @tail b c' hb e ih =>
    intro hP
    have ih' := ih (fun x hx hxb => hP x hx (reach_trans hxb (reach_edge e)))
    exact Reach.tail ih' ⟨hP b hb (reach_edge e), hP c' (Reach.tail hb e) Reach.refl, sub _ _ e⟩

/-- **White-path lemma for strongly connected sets.**  If `f` has the smallest preorder number in its
component, the whole component lies in `T(f)`. -/
theorem scc_subtree (C : NConf Nat) {E' : Nat → Nat → Prop} (sub : ∀ a b, E' a b → C.edge a b)
    {f : Nat} (hmin : ∀ s, SccIn E' f s → C.jungle.pre (some f) ≤ C.jungle.pre (some s)) :
    ∀ v, SccIn E' f v → C.jungle.Anc f v := by
  intro v hv
  have key : ∀ c, Reach E' f c → Reach E' c f → C.jungle.Anc f c := by
    intro c r
    induction r with
    | refl => intro _; exact ancestor_refl' _ f
    | @tail b c' hb e ih =>
      intro hc
      exact white_step' C (ih (reach_trans (reach_edge e) hc)) (sub _ _ e)
        (hmin c' ⟨Reach.tail hb e, hc⟩)
  exact key v hv.1 hv.2

theorem cut_target {E : Nat → Nat → Prop} {A : Nat → Prop} {a b : Nat} (r : Reach (cutE E A) a b) :
    b = a ∨ ¬ A b := by
  cases r with
  | refl => exact Or.inl rfl
  | tail _ e => exact Or.inr e.2

/-- Tree paths stay in the subtree, whose vertices are never enclosing headers of `h`. -/
theorem notA_of_anc (C : NConf Nat) {h b : Nat} (hb : C.jungle.Anc h b) : ¬ Aof C h b := by
  rintro ⟨bne, hbl⟩
  exact bne (ancestor_antisymm' hbl.1 hb)

theorem tree_path_cut (C : NConf Nat) {h : Nat} (A : Nat → Prop) (hA : ∀ b, C.jungle.Anc h b → ¬ A b) :
    ∀ b, C.jungle.Anc h b → Reach (cutE C.edge A) h b := by
  intro b hb
  induction hb with
  | refl => exact Reach.refl
  | @tail a b' ha step ih =>
    exact Reach.tail ih ⟨C.real_tree_edges a b' step, hA b' (Reach.tail ha step)⟩

/-! ### The body is the component -/

/-- **A loop body is a strongly connected component of the graph with the enclosing headers' in-edges
cut.** -/
theorem body_eq_cut_scc (C : NConf Nat) (h v : Nat) :
    LocalBody C.edge (C.jungle.Anc h) h v ↔ SccIn (cutE C.edge (Aof C h)) h v := by
  constructor
  · rintro ⟨hv, path⟩
    exact ⟨tree_path_cut C (Aof C h) (fun b hb => notA_of_anc C hb) v hv,
      reach_mono (fun a b e => ⟨e.2.2, notA_of_anc C e.2.1⟩) path⟩
  · rintro ⟨hhv, hvh⟩
    have exmin := exists_min (fun s => C.jungle.pre (some s)) (fun s => SccIn (cutE C.edge (Aof C h)) h s)
      _ h (scc_refl _ h) rfl
    obtain ⟨f, hfS, hmin⟩ := exmin
    have hmin' : ∀ s, SccIn (cutE C.edge (Aof C h)) f s → C.jungle.pre (some f) ≤ C.jungle.pre (some s) :=
      fun s hs => hmin s (scc_trans hfS hs)
    have anc := scc_subtree C (cut_sub C.edge (Aof C h)) hmin'
    have fh : f = h := by
      apply Classical.byContradiction
      intro hf
      have hfh : LocalBody C.edge (C.jungle.Anc f) f h := by
        refine ⟨anc h (scc_symm hfS), ?_⟩
        exact reach_within (cut_sub C.edge (Aof C h)) (C.jungle.Anc f) f hfS.1
          (fun x hx hxf => anc x ⟨reach_trans hfS.2 hx, hxf⟩)
      rcases cut_target hfS.1 with e | n
      · exact hf e
      · exact n ⟨hf, hfh⟩
    subst fh
    exact ⟨anc v ⟨hhv, hvh⟩, reach_within (cut_sub C.edge (Aof C f)) (C.jungle.Anc f) f hvh
      (fun x hvx hxf => anc x ⟨reach_trans hhv hvx, hxf⟩)⟩

/-! ### Entries -/

/-- **If `h` stores no re-entry record, `h` is the only entry of its region.** -/
theorem entries_single (C : NConf Nat) {r h : Nat} (hrr : ∀ y, C.jungle.Anc y r → y = r)
    (norec : ∀ w u, ¬ Records C.edge (C.jungle.Anc h) h w u) {v : Nat}
    (hv : Entries (cutE C.edge (Aof C h)) r (LocalBody C.edge (C.jungle.Anc h) h) v) : v = h := by
  obtain ⟨hvb, c⟩ := hv
  rcases c with e | ⟨f, nf, ef, _⟩
  · subst e
    exact (hrr h hvb.1).symm
  · apply Classical.byContradiction
    intro vne
    by_cases hf : C.jungle.Anc h f
    · exact nf ⟨hf, reach_trans (reach_edge ⟨hf, hvb.1, ef⟩) hvb.2⟩
    · exact norec f v ⟨hvb, vne, ef, hf⟩

/-- `h` is an entry of its own region when it is spanned from the procedure entry. -/
theorem entry_self (C : NConf Nat) {r h : Nat} (hh : C.jungle.Anc r h) :
    Entries (cutE C.edge (Aof C h)) r (LocalBody C.edge (C.jungle.Anc h) h) h := by
  refine ⟨⟨ancestor_refl' _ h, Reach.refl⟩, ?_⟩
  by_cases hr : h = r
  · exact Or.inl hr
  · obtain ⟨p0, _, e0, n0⟩ := parent_consulted C hh hr
    exact Or.inr ⟨p0, fun b => n0 b.1, ⟨e0, fun a => a.1 rfl⟩⟩

end LNF.Irreducible
