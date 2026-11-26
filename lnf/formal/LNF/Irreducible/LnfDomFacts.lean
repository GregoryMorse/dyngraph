module

public import LNF.Irreducible.LoopEntryDriver

public section

/-! Facts for the LNF-driven decremental dominator update (`irred:inline:dominator_procedure`).

Everything is relative to a post-update configuration `C : NConf Nat` whose DFS tree is rooted at `r` and spans
the vertices considered (`Anc r v`), and to dominance `DomFrom r C.edge`.

* `dom_trans`, `dom_refl`: dominance is a preorder; `dom_anc`: a dominator of `v` is a DFS ancestor of `v`;
  hence `dom_antisymm`.
* `nonback_post`, `record_post`: a non-back predecessor of `w`, and the source of a re-entry record of `w`,
  finish after `w`.  This is why decreasing finish time orders the consulted predecessors before `w`.
* `consult_dom`: for `d ≠ w`, `d` dominates `w` iff it dominates every non-back predecessor of `w` and every
  recorded re-entry predecessor, so the nearest common dominator of that *consulted set* is the immediate
  dominator of `w`, with no use of the back-edge predecessors. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Dominance is a preorder -/

theorem dom_refl (r : Nat) (E : Nat → Nat → Prop) (v : Nat) : DomFrom r E v v := by
  intro av
  cases av with
  | root h => exact h rfl
  | step _ _ ne => exact ne rfl

/-- Walks avoiding both `a` and `b`. -/
inductive AvoidTwo (r : Nat) (E : Nat → Nat → Prop) (a b : Nat) : Nat → Prop
  | root : a ≠ r → b ≠ r → AvoidTwo r E a b r
  | step {x y : Nat} : AvoidTwo r E a b x → E x y → y ≠ a → y ≠ b → AvoidTwo r E a b y

theorem AvoidTwo.left {r : Nat} {E : Nat → Nat → Prop} {a b y : Nat} (h : AvoidTwo r E a b y) :
    AvoidFrom r E a y := by
  induction h with
  | root ha _ => exact AvoidFrom.root ha
  | step _ e ha _ ih => exact AvoidFrom.step ih e ha

theorem AvoidTwo.right {r : Nat} {E : Nat → Nat → Prop} {a b y : Nat} (h : AvoidTwo r E a b y) :
    AvoidFrom r E b y := by
  induction h with
  | root _ hb => exact AvoidFrom.root hb
  | step _ e _ hb ih => exact AvoidFrom.step ih e hb

/-- A walk avoiding `a` either also avoids `b`, or reaches `b` avoiding `a`. -/
theorem avoid_split {r : Nat} {E : Nat → Nat → Prop} {a b y : Nat} (h : AvoidFrom r E a y) :
    AvoidTwo r E a b y ∨ AvoidFrom r E a b := by
  induction h with
  | root ha =>
    by_cases hb : b = r
    · subst hb; exact Or.inr (AvoidFrom.root ha)
    · exact Or.inl (AvoidTwo.root ha hb)
  | @step x y' hx e ne ih =>
    rcases ih with ih | ih
    · by_cases hb : y' = b
      · subst hb; exact Or.inr (AvoidFrom.step ih.left e ne)
      · exact Or.inl (AvoidTwo.step ih e ne hb)
    · exact Or.inr ih

theorem dom_trans {r : Nat} {E : Nat → Nat → Prop} {a b c : Nat} (hab : DomFrom r E a b)
    (hbc : DomFrom r E b c) : DomFrom r E a c := by
  intro av
  rcases avoid_split (b := b) av with h | h
  · exact hbc h.right
  · exact hab h

/-! ### Dominators are DFS ancestors -/

theorem dom_anc {C : NConf Nat} {r d v : Nat} (hv : C.jungle.Anc r v)
    (dom : DomFrom r C.edge d v) : C.jungle.Anc d v := by
  apply Classical.byContradiction
  intro hna
  have key : ∀ x, C.jungle.Anc r x → C.jungle.Anc x v → AvoidFrom r C.edge d x := by
    intro x hx
    induction hx with
    | refl =>
      intro _
      exact AvoidFrom.root (fun e => hna (e ▸ hv))
    | @tail p q hp step ih =>
      intro hqv
      have hpq : C.jungle.Anc p q := Reach.tail Reach.refl step
      refine AvoidFrom.step (ih (ancestor_trans' hpq hqv)) (C.real_tree_edges p q step) ?_
      intro e
      exact hna (e ▸ hqv)
  exact dom (key v hv Reach.refl)

theorem dom_antisymm {C : NConf Nat} {r a b : Nat} (ha : C.jungle.Anc r a) (hb : C.jungle.Anc r b)
    (hab : DomFrom r C.edge a b) (hba : DomFrom r C.edge b a) : a = b :=
  ancestor_antisymm' (dom_anc hb hab) (dom_anc ha hba)

/-! ### Finishing times -/

theorem anc_post_lt (J : NJungle Nat) {a b : Nat} (h : J.Anc a b) (ne : a ≠ b) :
    J.post (some b) < J.post (some a) := by
  have iv := (ancestor_iff_interval' J a b).mp h
  have neq : J.post (some b) ≠ J.post (some a) := by
    intro e
    exact ne (Option.some.inj (J.post_injective _ _ e)).symm
  omega

theorem anc_iff_reach (J : NJungle Nat) (a b : Nat) :
    Reach (parentEdge J.parent) (some a) (some b) ↔ J.Anc a b :=
  (J.ancestry_real a b).trans (ancestor_iff_interval' J a b).symm

/-- A non-back predecessor finishes after its successor. -/
theorem nonback_post (C : NConf Nat) {p w : Nat} (e : C.edge p w) (nb : ¬ C.jungle.Anc w p) :
    C.jungle.post (some w) < C.jungle.post (some p) := by
  have valid := C.dfs_valid (some p) (some w) (Or.inl ⟨p, w, rfl, rfl, e⟩)
  have ivp := C.jungle.interval_valid (some p)
  rcases valid with down | up | cross
  · have a := (anc_iff_reach C.jungle p w).mp down
    have hne : p ≠ w := fun h => nb (h ▸ ancestor_refl' _ p)
    exact anc_post_lt C.jungle a hne
  · exact absurd ((anc_iff_reach C.jungle w p).mp up) nb
  · omega

/-- The source of a re-entry edge into `T(w)` finishes after `w`. -/
theorem record_post (C : NConf Nat) {w e f : Nat} (he : C.jungle.Anc w e) (ef : C.edge f e)
    (nf : ¬ C.jungle.Anc w f) : C.jungle.post (some w) < C.jungle.post (some f) := by
  have valid := C.dfs_valid (some f) (some e) (Or.inl ⟨f, e, rfl, rfl, ef⟩)
  have ivf := C.jungle.interval_valid (some f)
  have ive := C.jungle.interval_valid (some e)
  have ivw := C.jungle.interval_valid (some w)
  have hwe := (ancestor_iff_interval' C.jungle w e).mp he
  have hne : f ≠ w := fun h => nf (h ▸ ancestor_refl' _ f)
  have lam := C.jungle.interval_laminar (some f) (some w)
  have notAncWF := fun h => nf ((ancestor_iff_interval' C.jungle w f).mpr h)
  rcases valid with down | up | cross
  · have a := (anc_iff_reach C.jungle f e).mp down
    have hfe := (ancestor_iff_interval' C.jungle f e).mp a
    rcases lam with l | l | l | l
    · have a2 : C.jungle.Anc f w := (ancestor_iff_interval' C.jungle f w).mpr l
      exact anc_post_lt C.jungle a2 hne
    · exact absurd l notAncWF
    · omega
    · omega
  · have a := (anc_iff_reach C.jungle e f).mp up
    exact absurd (ancestor_trans' he a) nf
  · rcases lam with l | l | l | l
    · have a2 : C.jungle.Anc f w := (ancestor_iff_interval' C.jungle f w).mpr l
      exact anc_post_lt C.jungle a2 hne
    · exact absurd l notAncWF
    · omega
    · omega

/-! ### The consulted predecessor set -/

/-- The predecessors the LNF-driven update consults for `w`: the non-back predecessors and the stored
re-entry predecessors. -/
@[expose] def ConsultSet (C : NConf Nat) (ent : Nat → Nat → Nat → Prop) (w p : Nat) : Prop :=
  (C.edge p w ∧ ¬ C.jungle.Anc w p) ∨ ∃ e, ent w e p

/-- The tree parent of a non-root vertex is a consulted, non-back predecessor. -/
theorem parent_consulted (C : NConf Nat) {r w : Nat} (hw : C.jungle.Anc r w) (ne : w ≠ r) :
    ∃ p0, C.jungle.Anc r p0 ∧ C.edge p0 w ∧ ¬ C.jungle.Anc w p0 := by
  cases hw with
  | refl => exact absurd rfl ne
  | @tail p _ hp step =>
    have hpq : C.jungle.Anc p w := Reach.tail Reach.refl step
    refine ⟨p, hp, C.real_tree_edges p w step, fun h => ?_⟩
    have same := ancestor_antisymm' h hpq
    have := C.jungle.parent_strict w
    rw [show C.jungle.parent w = some p from step] at this
    subst same
    omega

/-- **The consulted set determines the strict dominators.**  For `d ≠ w` (`w` a non-root vertex of the tree
spanned from `r`), `d` dominates `w` iff it dominates every consulted predecessor. -/
theorem consult_dom (C : NConf Nat) (ent : Nat → Nat → Nat → Prop) {r w : Nat}
    (hw : C.jungle.Anc r w) (ne : w ≠ r)
    (I3 : ∀ e f, ent w e f ↔
      (e ≠ w ∧ LocalBody C.edge (C.jungle.Anc w) w e ∧ C.edge f e ∧ ¬ C.jungle.Anc w f))
    {d : Nat} (hd : d ≠ w) :
    DomFrom r C.edge d w ↔ ∀ p, ConsultSet C ent w p → DomFrom r C.edge d p := by
  obtain ⟨p0, hp0r, hp0e, hp0n⟩ := parent_consulted C hw ne
  have p0S : ConsultSet C ent w p0 := Or.inl ⟨hp0e, hp0n⟩
  have hroot : ¬ C.jungle.Anc w r := fun h => ne (ancestor_antisymm' h hw)
  by_cases hT : C.jungle.Anc w d
  · constructor
    · intro dom
      exact absurd (ancestor_antisymm' (dom_anc hw dom) hT) hd
    · intro all
      exfalso
      exact hp0n (ancestor_trans' hT (dom_anc hp0r (all p0 p0S)))
  · have hd' : ¬ LocalBody C.edge (C.jungle.Anc w) w d := fun h => hT h.1
    have hv : LocalBody C.edge (C.jungle.Anc w) w w := ⟨ancestor_refl' _ w, Reach.refl⟩
    have main := records_dominance_rel C (r := r) (h := w) (d := d) (v := w) hroot hd' hv
      (ent w) I3
    rw [main]
    constructor
    · rintro ⟨h1, h2⟩ p hp
      rcases hp with ⟨ep, np⟩ | ⟨e, hpe⟩
      · exact h1 p ep np
      · exact h2 e p hpe
    · intro all
      exact ⟨fun f ef nf => all f (Or.inl ⟨ef, nf⟩), fun e f hf => all f (Or.inr ⟨e, hf⟩)⟩

/-- The header itself dominates no consulted predecessor set: some consulted predecessor is not dominated
by `w`. -/
theorem consult_not_self (C : NConf Nat) (ent : Nat → Nat → Nat → Prop) {r w : Nat}
    (hw : C.jungle.Anc r w) (ne : w ≠ r) :
    ¬ ∀ p, ConsultSet C ent w p → DomFrom r C.edge w p := by
  obtain ⟨p0, hp0r, hp0e, hp0n⟩ := parent_consulted C hw ne
  intro all
  exact hp0n (dom_anc hp0r (all p0 (Or.inl ⟨hp0e, hp0n⟩)))

/-! ### Immediate dominators as meets -/

/-- `c` is the immediate dominator of `w`: a strict dominator dominated by every strict dominator. -/
@[expose] def IsIdom (r : Nat) (E : Nat → Nat → Prop) (c w : Nat) : Prop :=
  c ≠ w ∧ DomFrom r E c w ∧ ∀ d, d ≠ w → DomFrom r E d w → DomFrom r E d c

/-- `c` is a greatest common dominator of the set `S`. -/
@[expose] def IsMeet (r : Nat) (E : Nat → Nat → Prop) (S : Nat → Prop) (c : Nat) : Prop :=
  (∀ p, S p → DomFrom r E c p) ∧ ∀ d, (∀ p, S p → DomFrom r E d p) → DomFrom r E d c

theorem domFrom_root (r : Nat) (E : Nat → Nat → Prop) (v : Nat) : DomFrom r E r v := by
  intro av
  have key : ∀ y, AvoidFrom r E r y → False := by
    intro y ay
    induction ay with
    | root h => exact h rfl
    | step _ _ _ ih => exact ih
  exact key v av

theorem dom_eq_of_root {r d : Nat} (E : Nat → Nat → Prop) (h : DomFrom r E d r) : d = r := by
  apply Classical.byContradiction
  intro ne
  exact h (AvoidFrom.root ne)

/-- A tree ancestor of `v` that dominates `v` dominates every tree vertex between them. -/
theorem dom_of_anc_dom {C : NConf Nat} {r d c v : Nat} (hdc : C.jungle.Anc d c)
    (hcv : C.jungle.Anc c v) (hdv : DomFrom r C.edge d v) : DomFrom r C.edge d c := by
  intro av
  have path : ∀ y, C.jungle.Anc c y → AvoidFrom r C.edge d y := by
    intro y hy
    induction hy with
    | refl => exact av
    | @tail a b hca step ih =>
      refine AvoidFrom.step ih (C.real_tree_edges a b step) ?_
      intro eb
      have h1 : C.jungle.Anc d a := ancestor_trans' hdc hca
      have h2 := ((ancestor_iff_interval' C.jungle d a).mp h1).1
      have h3 := C.jungle.parent_strict b
      rw [show C.jungle.parent b = some a from step, eb] at h3
      omega
  exact hdv (path v hcv)

/-- Two ancestors of the same vertex are comparable. -/
theorem anc_comparable_nat (J : NJungle Nat) {d c v : Nat} (hd : J.Anc d v) (hc : J.Anc c v) :
    J.Anc d c ∨ J.Anc c d := by
  have id' := (ancestor_iff_interval' J d v).mp hd
  have ic := (ancestor_iff_interval' J c v).mp hc
  have vv := J.interval_valid (some v)
  rcases J.interval_laminar (some d) (some c) with l | l | l | l
  · exact Or.inl ((ancestor_iff_interval' J d c).mpr l)
  · exact Or.inr ((ancestor_iff_interval' J c d).mpr l)
  · omega
  · omega

/-- Dominators of a vertex spanned from the tree root `r` are themselves spanned from `r`. -/
theorem anc_root_of_dom {C : NConf Nat} {r d v : Nat} (hrr : ∀ x, C.jungle.Anc x r → x = r)
    (hv : C.jungle.Anc r v) (dom : DomFrom r C.edge d v) : C.jungle.Anc r d := by
  rcases anc_comparable_nat C.jungle hv (dom_anc hv dom) with h | h
  · exact h
  · rw [hrr d h]; exact ancestor_refl' _ r

theorem nat_max (Q : Nat → Prop) : ∀ B : Nat, (∃ n, Q n) → (∀ n, Q n → n ≤ B) →
    ∃ n, Q n ∧ ∀ m, Q m → m ≤ n := by
  intro B
  induction B with
  | zero =>
    rintro ⟨n, hn⟩ b
    have : n = 0 := Nat.le_zero.mp (b n hn)
    exact ⟨n, hn, fun m hm => by have := b m hm; omega⟩
  | succ B ih =>
    intro ex b
    by_cases h : ∃ n, Q n ∧ n = B + 1
    · obtain ⟨n, hn, rfl⟩ := h
      exact ⟨_, hn, fun m hm => b m hm⟩
    · refine ih ex fun n hn => ?_
      have := b n hn
      by_cases e : n = B + 1
      · exact absurd ⟨n, hn, e⟩ h
      · omega

/-- A set of vertices spanned from a tree root has a meet; in particular every non-root vertex has an
immediate dominator once its consulted predecessors are spanned. -/
theorem meet_exists (C : NConf Nat) {r p0 : Nat} (S : Nat → Prop) (hp0 : S p0)
    (hS : ∀ p, S p → C.jungle.Anc r p) : ∃ c, IsMeet r C.edge S c := by
  classical
  let Q : Nat → Prop := fun n => ∃ d, (∀ p, S p → DomFrom r C.edge d p) ∧ C.jungle.pre (some d) = n
  have hQ0 : Q (C.jungle.pre (some r)) := ⟨r, fun p _ => domFrom_root r C.edge p, rfl⟩
  have hb : C.jungle.pre (some r) ≤ C.jungle.pre (some p0) :=
    ((ancestor_iff_interval' C.jungle r p0).mp (hS p0 hp0)).1
  -- bound: every common dominator is an ancestor of `p0`
  have bound : ∀ n, Q n → n ≤ C.jungle.pre (some p0) := by
    rintro n ⟨d, hd, rfl⟩
    exact ((ancestor_iff_interval' C.jungle d p0).mp (dom_anc (hS p0 hp0) (hd p0 hp0))).1
  obtain ⟨n0, ⟨c, hc, hcn⟩, hmax⟩ := nat_max Q (C.jungle.pre (some p0)) ⟨_, hQ0⟩ bound
  refine ⟨c, hc, fun d hd => ?_⟩
  have ac : C.jungle.Anc c p0 := dom_anc (hS p0 hp0) (hc p0 hp0)
  have ad : C.jungle.Anc d p0 := dom_anc (hS p0 hp0) (hd p0 hp0)
  rcases anc_comparable_nat C.jungle ad ac with h | h
  · exact dom_of_anc_dom h ac (hd p0 hp0)
  · have hle : C.jungle.pre (some c) ≤ C.jungle.pre (some d) :=
      ((ancestor_iff_interval' C.jungle c d).mp h).1
    have hdn : C.jungle.pre (some d) ≤ C.jungle.pre (some p0) := bound _ ⟨d, hd, rfl⟩
    by_cases heq : C.jungle.pre (some d) = C.jungle.pre (some c)
    · have : d = c := Option.some.inj (C.jungle.pre_injective _ _ heq)
      subst this
      exact dom_refl r C.edge d
    · exfalso
      have hlt : C.jungle.pre (some c) < C.jungle.pre (some d) := by omega
      have := hmax _ ⟨d, hd, rfl⟩
      omega

/-- **The immediate dominator is the meet of the consulted predecessors.** -/
theorem idom_iff_meet (C : NConf Nat) (ent : Nat → Nat → Nat → Prop) {r w : Nat}
    (hw : C.jungle.Anc r w) (ne : w ≠ r)
    (I3 : ∀ e f, ent w e f ↔
      (e ≠ w ∧ LocalBody C.edge (C.jungle.Anc w) w e ∧ C.edge f e ∧ ¬ C.jungle.Anc w f))
    (c : Nat) :
    IsIdom r C.edge c w ↔ IsMeet r C.edge (ConsultSet C ent w) c := by
  have cd : ∀ {d : Nat}, d ≠ w → (DomFrom r C.edge d w ↔ ∀ p, ConsultSet C ent w p → DomFrom r C.edge d p) :=
    fun {d} hd => consult_dom C ent hw ne I3 hd
  have nself := consult_not_self C ent hw ne
  constructor
  · rintro ⟨hcw, hdom, hmax⟩
    refine ⟨(cd hcw).mp hdom, fun d hd => ?_⟩
    have hdw : d ≠ w := by
      rintro rfl
      exact nself hd
    exact hmax d hdw ((cd hdw).mpr hd)
  · rintro ⟨hall, hmax⟩
    have hcw : c ≠ w := by
      rintro rfl
      exact nself hall
    refine ⟨hcw, (cd hcw).mpr hall, fun d hdw hd => hmax d ((cd hdw).mp hd)⟩

/-- **Existence and uniqueness of the immediate dominator** of a non-root tree vertex. -/
theorem idom_exists_unique (C : NConf Nat) (ent : Nat → Nat → Nat → Prop) {r w : Nat}
    (hw : C.jungle.Anc r w) (ne : w ≠ r)
    (I3 : ∀ e f, ent w e f ↔
      (e ≠ w ∧ LocalBody C.edge (C.jungle.Anc w) w e ∧ C.edge f e ∧ ¬ C.jungle.Anc w f))
    (hrr : ∀ x, C.jungle.Anc x r → x = r)
    (hspan : ∀ p, ConsultSet C ent w p → C.jungle.Anc r p) :
    ∃ c, IsIdom r C.edge c w ∧ ∀ c', IsIdom r C.edge c' w → c' = c := by
  obtain ⟨p0, hp0r, hp0e, hp0n⟩ := parent_consulted C hw ne
  obtain ⟨c, hc⟩ := meet_exists C (ConsultSet C ent w) (p0 := p0) (Or.inl ⟨hp0e, hp0n⟩) hspan
  refine ⟨c, (idom_iff_meet C ent hw ne I3 c).mpr hc, fun c' h' => ?_⟩
  have m' := (idom_iff_meet C ent hw ne I3 c').mp h'
  have a := m'.2 c hc.1
  have b := hc.2 c' m'.1
  have ac : C.jungle.Anc r c := anc_root_of_dom hrr hp0r (hc.1 p0 (Or.inl ⟨hp0e, hp0n⟩))
  have ac' : C.jungle.Anc r c' := anc_root_of_dom hrr hp0r (m'.1 p0 (Or.inl ⟨hp0e, hp0n⟩))
  exact dom_antisymm ac' ac b a

end LNF.Irreducible
