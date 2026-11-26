module

import LNF.Irreducible.SglReachUnder
public import LNF.Irreducible.ReducibleChar

public section

/-! Dominator levels, level subgraphs and natural loops (`irred:inline:sgl_conversion`, round M01).

This is §1 and §3 of `SGL_PROOF_PLAN.md`: the vocabulary of the closed-form SGL specification and the
graph lemmas both correctness proofs (direct SGL, Steensgaard-to-SGL converter) rest on.

* `lev v`: the number of strict dominators of `v` among `verts` (its depth in the dominator tree);
  `GE j v := j ≤ lev v` is the level subgraph and `SccJ j u v` mutual reachability inside it;
* `bj n m`: `m → n` is a back-J edge (`n` dominates `m`); `NL n v`: `v` reaches a back-J source of
  `n` without passing `n` (the natural loop body);
* D2 `dom_pred`, D3 `dom_of_reach_avoid`: dominance propagates backwards along edges and paths that
  avoid the dominator;
* D4 `lev_lt`, `same_level_not_dom`: strict dominance strictly increases the level;
* D5 `sccJ_uniform_dom`: vertices that are strongly connected inside `GE j` have the same dominators of
  level below `j`;
* `nl_dom`, `nl_level`, `nl_iff_natBody`: the natural loop is dominated by its header, lies strictly
  deeper, and coincides with `ReducibleChar.NatBody`;
* `sccJ_mono`, `sccJ_symm`, `sccJ_trans`: the level components form a laminar family.

All lemmas were checked on random graphs first (`lnf/audit/probe_sgl_semantics.py`). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Counting -/

/-- The number of positions of `l` satisfying `P`. -/
@[expose] noncomputable def countP (P : Nat → Prop) : List Nat → Nat
  | [] => 0
  | a :: l => (if P a then 1 else 0) + countP P l

theorem countP_mono {P Q : Nat → Prop} (h : ∀ x, P x → Q x) :
    ∀ l : List Nat, countP P l ≤ countP Q l := by
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    show (if P a then 1 else 0) + countP P l ≤ (if Q a then 1 else 0) + countP Q l
    by_cases pa : P a
    · have qa := h a pa
      simp only [pa, qa, ite_true]; omega
    · by_cases qa : Q a
      · simp only [pa, qa, ite_true, ite_false]; omega
      · simp only [pa, qa, ite_false]; omega

theorem countP_lt {P Q : Nat → Prop} (h : ∀ x, P x → Q x) {y : Nat} (hp : ¬ P y) (hq : Q y) :
    ∀ l : List Nat, y ∈ l → countP P l < countP Q l := by
  intro l
  induction l with
  | nil => intro m; cases m
  | cons a l ih =>
    intro m
    show (if P a then 1 else 0) + countP P l < (if Q a then 1 else 0) + countP Q l
    have mono := countP_mono h l
    by_cases ea : a = y
    · subst ea
      simp only [hp, hq, ite_true, ite_false]; omega
    · have m' : y ∈ l := by
        rcases List.mem_cons.mp m with e | e
        · exact absurd e.symm ea
        · exact e
      have := ih m'
      by_cases pa : P a
      · have qa := h a pa
        simp only [pa, qa, ite_true]; omega
      · by_cases qa : Q a
        · simp only [pa, qa, ite_true, ite_false]; omega
        · simp only [pa, qa, ite_false]; omega

theorem countP_congr {P Q : Nat → Prop} (h : ∀ x, P x ↔ Q x) :
    ∀ l : List Nat, countP P l = countP Q l := by
  intro l
  exact Nat.le_antisymm (countP_mono (fun x p => (h x).1 p) l) (countP_mono (fun x q => (h x).2 q) l)

/-! ### Definitions -/

section Defs
variable (E : Nat → Nat → Prop) (r : Nat) (verts : List Nat)

/-- Dominator level: the number of strict dominators of `v` listed in `verts`. -/
@[expose] noncomputable def lev (v : Nat) : Nat := countP (fun d => d ≠ v ∧ DomFrom r E d v) verts

/-- The level subgraph `G_{≥ j}`. -/
@[expose] def GE (j v : Nat) : Prop := j ≤ lev E r verts v

/-- `u` and `v` lie in the same strongly connected component of `G_{≥ j}`. -/
@[expose] def SccJ (j u v : Nat) : Prop :=
  GE E r verts j u ∧ GE E r verts j v ∧ SccIn (inside E (GE E r verts j)) u v

/-- `m → n` is a back-J edge: `n` dominates its source. -/
@[expose] def bj (n m : Nat) : Prop := E m n ∧ m ≠ n ∧ DomFrom r E n m

/-- The natural loop body of `n`: vertices other than `n` reaching a back-J source of `n` without
passing `n`. -/
@[expose] def NL (n v : Nat) : Prop := v ≠ n ∧ ∃ m, bj E r n m ∧ Reach (inside E (fun u => u ≠ n)) v m

end Defs

/-! ### D2, D3: dominance propagates backwards -/

/-- **D2.** A predecessor of a vertex strictly dominated by `d` is dominated by `d`. -/
theorem dom_pred {r : Nat} {E : Nat → Nat → Prop} {d p w : Nat} (e : E p w) (hw : DomFrom r E d w)
    (ne : w ≠ d) : DomFrom r E d p :=
  fun ap => hw (AvoidFrom.step ap e ne)

/-- **D3.** A vertex reaching a `d`-dominated vertex without passing `d` is dominated by `d`. -/
theorem dom_of_reach_avoid {r : Nat} {E : Nat → Nat → Prop} {d x y : Nat}
    (p : Reach (inside E (fun u => u ≠ d)) x y) (hy : DomFrom r E d y) : DomFrom r E d x := by
  induction p with
  | refl => exact hy
  | @tail b c _ e ih => exact ih (dom_pred e.2.2 hy e.2.1)

/-! ### D4: levels -/

section Levels
variable (C : NConf Nat) (r : Nat) (verts : List Nat)

/-- **D4.** Strict dominance strictly increases the level. -/
theorem lev_lt {d v : Nat} (ha : C.jungle.Anc r d) (hv : C.jungle.Anc r v) (dv : d ≠ v)
    (dom : DomFrom r C.edge d v) (mem : d ∈ verts) :
    lev C.edge r verts d < lev C.edge r verts v := by
  unfold lev
  refine countP_lt ?_ (fun h => h.1 rfl) ⟨dv, dom⟩ verts mem
  intro b ⟨bd, hb⟩
  refine ⟨?_, dom_trans hb dom⟩
  intro bv
  subst bv
  exact bd (dom_antisymm hv ha hb dom)

/-- Two distinct vertices of the same level do not dominate each other. -/
theorem same_level_not_dom {a b : Nat} (ha : C.jungle.Anc r a) (hb : C.jungle.Anc r b) (ne : a ≠ b)
    (mem : a ∈ verts) (eq : lev C.edge r verts a = lev C.edge r verts b) :
    ¬ DomFrom r C.edge a b := by
  intro d
  have := lev_lt C r verts ha hb ne d mem
  omega

/-- A dominator lies at a level no deeper than the dominated vertex. -/
theorem lev_le_of_dom {d v : Nat} (ha : C.jungle.Anc r d) (hv : C.jungle.Anc r v)
    (dom : DomFrom r C.edge d v) (mem : d ∈ verts) :
    lev C.edge r verts d ≤ lev C.edge r verts v := by
  by_cases e : d = v
  · rw [e]; exact Nat.le_refl _
  · exact Nat.le_of_lt (lev_lt C r verts ha hv e dom mem)

end Levels

/-! ### Level components -/

section Scc
variable {E : Nat → Nat → Prop} {r : Nat} {verts : List Nat}

theorem sccJ_symm {j u v : Nat} (h : SccJ E r verts j u v) : SccJ E r verts j v u :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem sccJ_trans {j u v w : Nat} (h1 : SccJ E r verts j u v) (h2 : SccJ E r verts j v w) :
    SccJ E r verts j u w :=
  ⟨h1.1, h2.2.1, reach_trans h1.2.2.1 h2.2.2.1, reach_trans h2.2.2.2 h1.2.2.2⟩

theorem sccJ_refl {j v : Nat} (h : GE E r verts j v) : SccJ E r verts j v v :=
  ⟨h, h, Reach.refl, Reach.refl⟩

/-- A component of a deeper level subgraph lies inside a component of a shallower one. -/
theorem sccJ_mono {i j u v : Nat} (hij : i ≤ j) (h : SccJ E r verts j u v) : SccJ E r verts i u v := by
  have sub : ∀ a b, inside E (GE E r verts j) a b → inside E (GE E r verts i) a b :=
    fun a b e => ⟨Nat.le_trans hij e.1, Nat.le_trans hij e.2.1, e.2.2⟩
  exact ⟨Nat.le_trans hij h.1, Nat.le_trans hij h.2.1, reach_mono sub h.2.2.1, reach_mono sub h.2.2.2⟩

/-- A path inside `GE j` avoids every vertex of level below `j`. -/
theorem reach_GE_avoid {j d x y : Nat} (hd : lev E r verts d < j)
    (p : Reach (inside E (GE E r verts j)) x y) : Reach (inside E (fun u => u ≠ d)) x y := by
  refine reach_mono ?_ p
  intro a b e
  refine ⟨?_, ?_, e.2.2⟩
  · intro ad; subst ad; have := e.1; unfold GE at this; omega
  · intro bd; subst bd; have := e.2.1; unfold GE at this; omega

/-- **D5.** Vertices in one component of `G_{≥ j}` have the same dominators of level below `j`. -/
theorem sccJ_uniform_dom {j d x v : Nat} (h : SccJ E r verts j x v) (hd : lev E r verts d < j) :
    DomFrom r E d x ↔ DomFrom r E d v :=
  ⟨fun dx => dom_of_reach_avoid (reach_GE_avoid hd h.2.2.2) dx,
   fun dv => dom_of_reach_avoid (reach_GE_avoid hd h.2.2.1) dv⟩

end Scc

/-! ### Natural loops -/

section Natural
variable {E : Nat → Nat → Prop} {r : Nat} {verts : List Nat}

/-- The natural loop of `n` is dominated by `n`. -/
theorem nl_dom {n v : Nat} (h : NL E r n v) : DomFrom r E n v := by
  obtain ⟨_, m, ⟨_, _, dm⟩, p⟩ := h
  exact dom_of_reach_avoid p dm

/-- Every vertex on a natural-loop path is in the natural loop. -/
theorem nl_of_reach {n v w : Nat} (hv : NL E r n v)
    (p : Reach (inside E (fun u => u ≠ n)) w v) (hw : w ≠ n) : NL E r n w := by
  obtain ⟨_, m, hm, q⟩ := hv
  exact ⟨hw, m, hm, reach_trans p q⟩

/-- First arrival at `h`: a path inside `P` either avoids `h` or reaches it by a last edge whose
prefix avoids `h`. -/
theorem reach_first_hit {P : Nat → Prop} {h x y : Nat} (_px : P x) (xh : x ≠ h)
    (p : Reach (inside E P) x y) :
    Reach (inside E (fun u => P u ∧ u ≠ h)) x y ∨
      ∃ m, Reach (inside E (fun u => P u ∧ u ≠ h)) x m ∧ E m h ∧ P m ∧ m ≠ h := by
  induction p with
  | refl => exact Or.inl Reach.refl
  | @tail b c _ e ih =>
    rcases ih with q | ⟨m, q, em, pm, mh⟩
    · by_cases ch : c = h
      · have bh : b ≠ h := by
          intro bh
          rcases q with _ | _
          · exact xh bh
          · rename_i hh; exact hh.2.1.2 bh
        exact Or.inr ⟨b, q, ch ▸ e.2.2, e.1, bh⟩
      · have bh : b ≠ h := by
          cases q with
          | refl => exact xh
          | tail _ hh => exact hh.2.1.2
        exact Or.inl (Reach.tail q ⟨⟨e.1, bh⟩, ⟨e.2.1, ch⟩, e.2.2⟩)
    · exact Or.inr ⟨m, q, em, pm, mh⟩

/-- **`NL` is the natural loop of `ReducibleChar`.** -/
theorem nl_iff_natBody {n v : Nat} (reach : Reach E r v) (vn : v ≠ n) :
    NL E r n v ↔ NatBody E r n v := by
  constructor
  · intro h
    obtain ⟨_, m, ⟨em, mn, dm⟩, p⟩ := h
    refine ⟨reach, nl_dom ⟨vn, m, ⟨em, mn, dm⟩, p⟩, ?_⟩
    -- the path to `m` stays among vertices dominated by `n`, then the back edge closes it
    have toM : Reach (inside E (fun y => DomFrom r E n y)) v m := by
      have key : ∀ y, Reach (inside E (fun u => u ≠ n)) v y → DomFrom r E n y →
          Reach (inside E (fun y => DomFrom r E n y)) v y := by
        intro y q
        induction q with
        | refl => intro _; exact Reach.refl
        | @tail b c q' e ih =>
          intro dc
          have db : DomFrom r E n b := dom_pred e.2.2 dc e.2.1
          exact Reach.tail (ih db) ⟨db, dc, e.2.2⟩
      exact key m p dm
    exact Reach.tail toM ⟨dm, dom_refl r E n, em⟩
  · rintro ⟨_, dv, p⟩
    rcases reach_first_hit dv vn p with q | ⟨m, q, em, pm, mn⟩
    · -- the path ends at `n` itself, so it must hit `n`: impossible for an `n`-avoiding path
      exfalso
      cases q with
      | refl => exact vn rfl
      | tail _ hh => exact hh.2.1.2 rfl
    · refine ⟨vn, m, ⟨em, mn, pm⟩, reach_mono ?_ q⟩
      intro a b e
      exact ⟨e.1.2, e.2.1.2, e.2.2⟩

end Natural

section NaturalLevels
variable (C : NConf Nat) (r : Nat) (verts : List Nat)

/-- A natural-loop vertex lies strictly deeper than its header. -/
theorem nl_level {n v : Nat} (hn : C.jungle.Anc r n) (hv : C.jungle.Anc r v) (mem : n ∈ verts)
    (h : NL C.edge r n v) : lev C.edge r verts n < lev C.edge r verts v :=
  lev_lt C r verts hn hv (fun e => h.1 e.symm) (nl_dom h) mem

end NaturalLevels

/-! ### Counting with membership -/

theorem countP_mono_mem {P Q : Nat → Prop} :
    ∀ l : List Nat, (∀ x ∈ l, P x → Q x) → countP P l ≤ countP Q l := by
  intro l
  induction l with
  | nil => intro _; exact Nat.le_refl _
  | cons a l ih =>
    intro h
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    show (if P a then 1 else 0) + countP P l ≤ (if Q a then 1 else 0) + countP Q l
    by_cases pa : P a
    · have qa := h a (List.mem_cons_self) pa
      simp only [pa, qa, ite_true]; omega
    · by_cases qa : Q a
      · simp only [pa, qa, ite_true, ite_false]; omega
      · simp only [pa, qa, ite_false]; omega

theorem countP_congr_mem {P Q : Nat → Prop} {l : List Nat} (h : ∀ x ∈ l, P x ↔ Q x) :
    countP P l = countP Q l :=
  Nat.le_antisymm (countP_mono_mem l (fun x hx p => (h x hx).1 p))
    (countP_mono_mem l (fun x hx q => (h x hx).2 q))

/-- Adding one listed element that does not satisfy `Q` adds exactly one. -/
theorem countP_or_single {Q : Nat → Prop} {d : Nat} :
    ∀ l : List Nat, l.Nodup → d ∈ l → ¬ Q d →
      countP (fun x => Q x ∨ x = d) l = countP Q l + 1 := by
  intro l
  induction l with
  | nil => intro _ m; cases m
  | cons a l ih =>
    intro nd md nq
    have nd' := List.nodup_cons.mp nd
    simp only [countP]
    by_cases ad : a = d
    · subst ad
      have nl : a ∉ l := nd'.1
      have c : countP (fun x => Q x ∨ x = a) l = countP Q l :=
        countP_congr_mem (fun x hx => ⟨fun h => h.elim id (fun e => absurd (e ▸ hx) nl),
          fun h => Or.inl h⟩)
      simp only [nq, ite_true, ite_false, or_true, c]; omega
    · have md' : d ∈ l := by
        rcases List.mem_cons.mp md with e | e
        · exact absurd e.symm ad
        · exact e
      have := ih nd'.2 md' nq
      by_cases qa : Q a
      · simp only [qa, true_or, ite_true]; omega
      · simp only [qa, ad, or_self, ite_false]; omega

theorem exists_max_list (f : Nat → Nat) {P : Nat → Prop} :
    ∀ l : List Nat, (∃ x ∈ l, P x) → ∃ t ∈ l, P t ∧ ∀ z ∈ l, P z → f z ≤ f t := by
  intro l
  induction l with
  | nil => intro ⟨x, m, _⟩; cases m
  | cons a l ih =>
    intro ⟨x, mx, px⟩
    by_cases ex : ∃ y ∈ l, P y
    · obtain ⟨t, mt, pt, ht⟩ := ih ex
      by_cases pa : P a
      · by_cases c : f t ≤ f a
        · refine ⟨a, List.mem_cons_self, pa, ?_⟩
          intro z mz pz
          rcases List.mem_cons.mp mz with e | e
          · subst e; exact Nat.le_refl _
          · exact Nat.le_trans (ht z e pz) c
        · refine ⟨t, List.mem_cons_of_mem a mt, pt, ?_⟩
          intro z mz pz
          rcases List.mem_cons.mp mz with e | e
          · subst e; omega
          · exact ht z e pz
      · refine ⟨t, List.mem_cons_of_mem a mt, pt, ?_⟩
        intro z mz pz
        rcases List.mem_cons.mp mz with e | e
        · subst e; exact absurd pz pa
        · exact ht z e pz
    · have pa : P a := by
        rcases List.mem_cons.mp mx with e | e
        · exact e ▸ px
        · exact absurd ⟨x, e, px⟩ ex
      refine ⟨a, List.mem_cons_self, pa, ?_⟩
      intro z mz pz
      rcases List.mem_cons.mp mz with e | e
      · subst e; exact Nat.le_refl _
      · exact absurd ⟨z, e, pz⟩ ex

theorem exists_of_countP_pos {P : Nat → Prop} :
    ∀ l : List Nat, 0 < countP P l → ∃ x ∈ l, P x := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (Nat.lt_irrefl _)
  | cons a l ih =>
    intro h
    by_cases pa : P a
    · exact ⟨a, List.mem_cons_self, pa⟩
    · have : 0 < countP P l := by
        have e : countP P (a :: l) = (if P a then 1 else 0) + countP P l := rfl
        simp only [pa, ite_false] at e; omega
      obtain ⟨x, m, px⟩ := ih this
      exact ⟨x, List.mem_cons_of_mem a m, px⟩

/-! ### Every level up to `lev u` is realized by a dominator of `u` -/

section LevelChain
variable (C : NConf Nat) (r : Nat) (verts : List Nat)

/-- **Level chain.** For each `j ≤ lev u` some listed dominator of `u` has level exactly `j`
(the dominators of a vertex form a chain of consecutive levels). -/
theorem exists_dom_at_level (hnd : verts.Nodup) (hall : ∀ x ∈ verts, C.jungle.Anc r x) :
    ∀ n u, lev C.edge r verts u = n → u ∈ verts → ∀ j, j ≤ n →
      ∃ d ∈ verts, DomFrom r C.edge d u ∧ lev C.edge r verts d = j := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro u hu hmem j hj
    by_cases jn : j = n
    · exact ⟨u, hmem, dom_refl r C.edge u, by rw [hu, jn]⟩
    · have pos : 0 < lev C.edge r verts u := by omega
      obtain ⟨x0, mx0, px0⟩ := exists_of_countP_pos (P := fun d => d ≠ u ∧ DomFrom r C.edge d u) verts pos
      obtain ⟨d, md, ⟨dne, ddom⟩, hmax⟩ := exists_max_list (fun d => lev C.edge r verts d)
        (P := fun d => d ≠ u ∧ DomFrom r C.edge d u) verts ⟨x0, mx0, px0⟩
      have lt1 : lev C.edge r verts d < lev C.edge r verts u :=
        lev_lt C r verts (hall d md) (hall u hmem) dne ddom md
      have ub : lev C.edge r verts u ≤ lev C.edge r verts d + 1 := by
        have step1 : lev C.edge r verts u ≤
            countP (fun x => (x ≠ d ∧ DomFrom r C.edge x d) ∨ x = d) verts := by
          unfold lev
          refine countP_mono_mem verts ?_
          intro x mx ⟨xne, xdom⟩
          by_cases xd : x = d
          · exact Or.inr xd
          · refine Or.inl ⟨xd, ?_⟩
            have ax : C.jungle.Anc x u := dom_anc (hall u hmem) xdom
            have ad : C.jungle.Anc d u := dom_anc (hall u hmem) ddom
            rcases anc_comparable_nat C.jungle ax ad with h | h
            · exact dom_of_anc_dom h ad xdom
            · exfalso
              have dd : DomFrom r C.edge d x := dom_of_anc_dom h ax ddom
              have := lev_lt C r verts (hall d md) (hall x mx) (fun e => xd e.symm) dd md
              have := hmax x mx ⟨xne, xdom⟩
              omega
        have step2 := countP_or_single (Q := fun x => x ≠ d ∧ DomFrom r C.edge x d) (d := d) verts hnd md
          (fun h => h.1 rfl)
        unfold lev at step1 ⊢
        omega
      have eq : lev C.edge r verts d + 1 = n := by omega
      obtain ⟨a, ma, adom, alev⟩ := ih (lev C.edge r verts d) (by omega) d rfl md j (by omega)
      exact ⟨a, ma, dom_trans adom ddom, alev⟩

end LevelChain

/-! ### D6: components and the preorder minimum -/

section Minpre
variable {E : Nat → Nat → Prop} {r : Nat} {verts : List Nat}

/-- Inside a component, the path between two members stays among the members. -/
theorem sccJ_path_inside {j x y : Nat} (hx : GE E r verts j x)
    (p : Reach (inside E (GE E r verts j)) x y) (q : Reach (inside E (GE E r verts j)) y x) :
    Reach (inside E (fun w => SccJ E r verts j x w)) x y := by
  have key : ∀ y, Reach (inside E (GE E r verts j)) x y → Reach (inside E (GE E r verts j)) y x →
      Reach (inside E (fun w => SccJ E r verts j x w)) x y := by
    intro y p
    induction p with
    | refl => intro _; exact Reach.refl
    | @tail b c p' e ih =>
      intro qc
      have qb : Reach (inside E (GE E r verts j)) b x := reach_trans (Reach.tail Reach.refl e) qc
      exact Reach.tail (ih qb) ⟨⟨hx, e.1, p', qb⟩, ⟨hx, e.2.1, Reach.tail p' e, qc⟩, e.2.2⟩
  exact key y p q

/-- **D6.** The preorder-minimal member of a level component is a DFS ancestor of every member. -/
theorem sccJ_minpre_anc (C : NConf Nat) (hE : C.edge = E) {j v m : Nat}
    (hm : SccJ E r verts j v m)
    (minimal : ∀ s, SccJ E r verts j v s → C.jungle.pre (some m) ≤ C.jungle.pre (some s)) :
    ∀ s, SccJ E r verts j v s → C.jungle.Anc m s := by
  subst hE
  refine scc_in_min_subtree' C (S := fun w => SccJ C.edge r verts j v w) ?_ hm minimal
  intro a b ha hb
  have ab : SccJ C.edge r verts j a b := sccJ_trans (sccJ_symm ha) hb
  exact reach_mono (fun x y e => ⟨sccJ_trans ha e.1, sccJ_trans ha e.2.1, e.2.2⟩)
    (sccJ_path_inside ab.1 ab.2.2.1 ab.2.2.2)

end Minpre

/-! ### D7, D8: top-level vertices and nested components -/

section Top
variable {E : Nat → Nat → Prop} {r : Nat} {verts : List Nat}

theorem reach_of_inside {P : Nat → Prop} {x y : Nat} (p : Reach (inside E P) x y) : Reach E x y :=
  reach_mono (fun _ _ e => e.2.2) p

/-- **D8.** A set that is strongly connected inside `G_{≥ j}` lies in one component. -/
theorem sccJ_of_strong {j a b : Nat} (ha : GE E r verts j a) (hb : GE E r verts j b)
    (p : Reach (inside E (GE E r verts j)) a b) (q : Reach (inside E (GE E r verts j)) b a) :
    SccJ E r verts j a b := ⟨ha, hb, p, q⟩

/-- A path avoiding `n` into a `n`-dominated vertex consists of `n`-dominated reachable vertices. -/
theorem reach_avoid_inside_dom {n x y : Nat} (hx : Reach E r x)
    (p : Reach (inside E (fun u => u ≠ n)) x y) (dy : DomFrom r E n y) :
    Reach (inside E (fun w => DomFrom r E n w ∧ Reach E r w)) x y := by
  have key : ∀ y, Reach (inside E (fun u => u ≠ n)) x y → DomFrom r E n y →
      Reach (inside E (fun w => DomFrom r E n w ∧ Reach E r w)) x y := by
    intro y q
    induction q with
    | refl => intro _; exact Reach.refl
    | @tail b c q' e ih =>
      intro dc
      have db : DomFrom r E n b := dom_pred e.2.2 dc e.2.1
      have rb : Reach E r b := reach_trans hx (reach_of_inside q')
      have rc : Reach E r c := Reach.tail rb e.2.2
      exact Reach.tail (ih db) ⟨⟨db, rb⟩, ⟨dc, rc⟩, e.2.2⟩
  exact key y p dy

/-- Every vertex dominated by `n` is reached from `n` through vertices dominated by `n`. -/
theorem reach_inside_dom {n y : Nat} (p : Reach E r y) (dy : DomFrom r E n y) :
    Reach (inside E (fun w => DomFrom r E n w ∧ Reach E r w)) n y := by
  have key : ∀ y, Reach E r y → DomFrom r E n y →
      Reach (inside E (fun w => DomFrom r E n w ∧ Reach E r w)) n y := by
    intro y q
    induction q with
    | refl => intro d; rw [dom_eq_of_root E d]; exact Reach.refl
    | @tail b c q' e ih =>
      intro dc
      by_cases cn : c = n
      · rw [cn]; exact Reach.refl
      · have db : DomFrom r E n b := dom_pred e dc cn
        exact Reach.tail (ih db) ⟨⟨db, q'⟩, ⟨dc, Reach.tail q' e⟩, e⟩
  exact key y p dy

/-- A path from `x` to `y` inside `P` either avoids `a` or passes through `a`. -/
theorem reach_through_or_avoid {P : Nat → Prop} {a x y : Nat} (p : Reach (inside E P) x y) :
    Reach (inside E (fun u => P u ∧ u ≠ a)) x y ∨
      (Reach (inside E P) x a ∧ Reach (inside E P) a y) := by
  induction p with
  | refl => exact Or.inl Reach.refl
  | @tail b c q e ih =>
    rcases ih with h | ⟨h1, h2⟩
    · by_cases ca : c = a
      · subst ca
        refine Or.inr ⟨Reach.tail (reach_mono (fun _ _ e' => ⟨e'.1.1, e'.2.1.1, e'.2.2⟩) h) e, Reach.refl⟩
      · by_cases ba : b = a
        · cases h with
          | refl => subst ba; exact Or.inr ⟨Reach.refl, Reach.tail Reach.refl e⟩
          | tail _ e' => exact absurd ba e'.2.1.2
        · exact Or.inl (Reach.tail h ⟨⟨e.1, ba⟩, ⟨e.2.1, ca⟩, e.2.2⟩)
    · exact Or.inr ⟨h1, Reach.tail h2 e⟩

end Top

section TopVertex
variable (C : NConf Nat) (r : Nat) (verts : List Nat)

/-- **D7 (`top_level_vertex`).** If `n` is the only level-`lev n` vertex of its level component `S`,
then `S = {n} ∪ NL n` (on the listed, i.e. reachable, vertices). -/
theorem sccJ_top (hnd : verts.Nodup) (hall : ∀ x ∈ verts, C.jungle.Anc r x)
    (hver : ∀ x, x ∈ verts ↔ Reach C.edge r x) {n v : Nat} (hn : n ∈ verts)
    (hvn : SccJ C.edge r verts (lev C.edge r verts n) v n)
    (uniq : ∀ w, SccJ C.edge r verts (lev C.edge r verts n) v w →
      lev C.edge r verts w = lev C.edge r verts n → w = n) :
    ∀ u ∈ verts, SccJ C.edge r verts (lev C.edge r verts n) v u ↔ (u = n ∨ NL C.edge r n u) := by
  intro u hu
  have geOf : ∀ w, DomFrom r C.edge n w ∧ Reach C.edge r w →
      GE C.edge r verts (lev C.edge r verts n) w := fun w hw =>
    lev_le_of_dom C r verts (hall n hn) (hall w ((hver w).2 hw.2)) hw.1 hn
  constructor
  · intro hS
    -- every member of the component is dominated by `n`
    have domAll : ∀ w ∈ verts, SccJ C.edge r verts (lev C.edge r verts n) v w → DomFrom r C.edge n w := by
      intro w mw hw
      have nw : SccJ C.edge r verts (lev C.edge r verts n) n w := sccJ_trans (sccJ_symm hvn) hw
      obtain ⟨a, ma, adom, alev⟩ := exists_dom_at_level C r verts hnd hall (lev C.edge r verts w) w rfl mw
        (lev C.edge r verts n) hw.2.1
      by_cases dan : DomFrom r C.edge a n
      · by_cases an : a = n
        · exact an ▸ adom
        · exfalso
          have := lev_lt C r verts (hall a ma) (hall n hn) an dan ma
          omega
      · exfalso
        have na : n ≠ a := fun e => dan (e ▸ dom_refl r C.edge n)
        rcases reach_through_or_avoid (a := a) nw.2.2.1 with h | ⟨h1, h2⟩
        · have av : AvoidFrom r C.edge a n := Classical.byContradiction dan
          have key : ∀ y, Reach (inside C.edge (fun u => GE C.edge r verts (lev C.edge r verts n) u ∧ u ≠ a)) n y →
              AvoidFrom r C.edge a y := by
            intro y q
            induction q with
            | refl => exact av
            | @tail b c _ e ih => exact AvoidFrom.step ih e.2.2 e.2.1.2
          exact adom (key w h)
        · have na' : SccJ C.edge r verts (lev C.edge r verts n) n a :=
            ⟨nw.1, by unfold GE; omega, h1, reach_trans h2 nw.2.2.2⟩
          exact na (uniq a (sccJ_trans hvn na') alev).symm
    by_cases un : u = n
    · exact Or.inl un
    · refine Or.inr ⟨un, ?_⟩
      have un' : SccJ C.edge r verts (lev C.edge r verts n) u n := sccJ_trans (sccJ_symm hS) hvn
      rcases reach_first_hit (P := GE C.edge r verts (lev C.edge r verts n)) (h := n) un'.1 un un'.2.2.1 with q | ⟨m, q, em, pm, mn⟩
      · exfalso
        cases q with
        | refl => exact un rfl
        | tail _ hh => exact hh.2.1.2 rfl
      · have um : SccJ C.edge r verts (lev C.edge r verts n) u m :=
          ⟨un'.1, pm, reach_mono (fun _ _ e => ⟨e.1.1, e.2.1.1, e.2.2⟩) q,
            reach_trans (Reach.tail Reach.refl ⟨pm, un'.2.1, em⟩) un'.2.2.2⟩
        have mS : SccJ C.edge r verts (lev C.edge r verts n) v m := sccJ_trans hS um
        have mmem : m ∈ verts := (hver m).2 (reach_trans ((hver u).1 hu) (reach_of_inside um.2.2.1))
        exact ⟨m, ⟨em, mn, domAll m mmem mS⟩, reach_mono (fun _ _ e => ⟨e.1.2, e.2.1.2, e.2.2⟩) q⟩
  · rintro (e | nl)
    · subst e; exact sccJ_trans hvn (sccJ_refl hvn.2.1)
    · have dn : DomFrom r C.edge n u := nl_dom nl
      have ru : Reach C.edge r u := (hver u).1 hu
      have fwd : Reach (inside C.edge (GE C.edge r verts (lev C.edge r verts n))) n u := reach_mono (fun a b e => ⟨geOf a ⟨e.1.1, e.1.2⟩, geOf b ⟨e.2.1.1, e.2.1.2⟩, e.2.2⟩)
        (reach_inside_dom ru dn)
      obtain ⟨_, m, ⟨em, mn, dm⟩, pm⟩ := nl
      have bwd0 := reach_avoid_inside_dom ru pm dm
      have rm : Reach C.edge r m := reach_trans ru (reach_of_inside pm)
      have bwd : Reach (inside C.edge (GE C.edge r verts (lev C.edge r verts n))) u n := Reach.tail (reach_mono (fun a b e => ⟨geOf a ⟨e.1.1, e.1.2⟩, geOf b ⟨e.2.1.1, e.2.1.2⟩, e.2.2⟩) bwd0)
        ⟨geOf m ⟨dm, rm⟩, geOf n ⟨dom_refl r C.edge n, (hver n).1 hn⟩, em⟩
      have nu : SccJ C.edge r verts (lev C.edge r verts n) n u :=
        ⟨geOf n ⟨dom_refl r C.edge n, (hver n).1 hn⟩, geOf u ⟨dn, ru⟩, fwd, bwd⟩
      exact sccJ_trans hvn nu

end TopVertex

end LNF.Irreducible
