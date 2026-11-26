module

public import LNF.Irreducible.NJungle
public import LNF.Reducible.Input

public section

/-! L09 closure (paper claims `irred:inline:finite_graph`, `irred:inline:reducible_delegation`):
the irreducible configuration of a reducible input over a finite carrier, read through a code.

The DFS backend works over a jungle `Jungle V` of a finite carrier `V`; the irreducible driver works
over `NConf Nat`.  Given a code `enc : V → Nat` with a left inverse `dec`, `encJungle` is the
`NJungle Nat` of a `Jungle V`: a code `enc v` keeps the interval of `v` shifted by two, the virtual
root takes `[0, 1]` (to the left of every real interval, `root_left`), and every natural that is not
a code is an isolated root with an interval beyond the root's old right end.  `encConf` is the
configuration of a valid input: edges are the input's edges between codes.

The ancestry of codes is the carrier's ancestry (`encJungle_anc_iff`), a non-code has no proper
descendant or ancestor (`ePar_reach_nimg_left`/`_right`), and a tree path from a code ends at a code
(`ePar_reach_enc`).  These are the transport facts that let the DFS backend's contracts be read as
the irreducible backend premises (`DfsDriver`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

universe u

theorem par_reach_some {W : Type u} (par : W → Option W) {x y : W} :
    Reach (parentEdge par) (some x) (some y) ↔ Reach (fun a b => par b = some a) x y := by
  constructor
  · intro path
    have project : ∀ {b}, Reach (parentEdge par) (some x) b →
        ∃ v, b = some v ∧ Reach (fun a b => par b = some a) x v := by
      intro b walk
      induction walk with
      | refl => exact ⟨x, rfl, Reach.refl⟩
      | @tail a b _ edge ih =>
        rcases ih with ⟨p, rfl, earlier⟩
        rcases edge with ⟨q, rfl, step⟩
        exact ⟨q, rfl, Reach.tail earlier step⟩
    rcases project path with ⟨v, same, walk⟩
    cases same
    exact walk
  · intro path
    induction path with
    | refl => exact Reach.refl
    | @tail a b _ edge ih => exact Reach.tail ih ⟨b, rfl, edge⟩

section
variable {V : Type u} (enc : V → Nat) (dec : Nat → V)

/-- Interval starts: codes keep their (shifted) start, non-codes lie beyond the old root. -/
@[expose] def ePre (J : Jungle V) : Option Nat → Nat
  | none => 0
  | some a => if enc (dec a) = a then J.pre (some (dec a)) + 2 else J.post none + 3 + 2 * a

/-- Interval ends. -/
@[expose] def ePost (J : Jungle V) : Option Nat → Nat
  | none => 1
  | some a => if enc (dec a) = a then J.post (some (dec a)) + 2 else J.post none + 4 + 2 * a

/-- Parents: a code's parent is the code of its parent; non-codes are roots. -/
@[expose] def ePar (J : Jungle V) (a : Nat) : Option Nat :=
  if enc (dec a) = a then (J.parent (dec a)).map enc else none

variable {enc dec}

theorem ePre_none (J : Jungle V) : ePre enc dec J none = 0 := rfl

theorem ePost_none (J : Jungle V) : ePost enc dec J none = 1 := rfl

theorem jungle_bound (J : Jungle V) (v : V) :
    J.pre none ≤ J.pre (some v) ∧ J.post (some v) ≤ J.post none :=
  (J.ancestry_intervals none (some v)).mp (J.spans v)

/-- The stamps of a natural: a code's or a non-code's. -/
theorem stamp_cases (J : Jungle V) (a : Nat) :
    (enc (dec a) = a ∧ ePre enc dec J (some a) = J.pre (some (dec a)) + 2 ∧
      ePost enc dec J (some a) = J.post (some (dec a)) + 2 ∧
      J.pre (some (dec a)) < J.post (some (dec a)) ∧ J.post (some (dec a)) ≤ J.post none) ∨
    (¬ enc (dec a) = a ∧ ePre enc dec J (some a) = J.post none + 3 + 2 * a ∧
      ePost enc dec J (some a) = J.post none + 4 + 2 * a) := by
  by_cases h : enc (dec a) = a
  · exact Or.inl ⟨h, by simp [ePre, h], by simp [ePost, h], J.interval_valid _,
      (jungle_bound J (dec a)).2⟩
  · exact Or.inr ⟨h, by simp [ePre, h], by simp [ePost, h]⟩

theorem ePre_enc (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (v : V) :
    ePre enc dec J (some (enc v)) = J.pre (some v) + 2 := by simp [ePre, hdec]

theorem ePost_enc (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (v : V) :
    ePost enc dec J (some (enc v)) = J.post (some v) + 2 := by simp [ePost, hdec]

theorem ePar_enc (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (v : V) :
    ePar enc dec J (enc v) = (J.parent v).map enc := by simp [ePar, hdec]

theorem ePar_nimg (J : Jungle V) {a : Nat} (h : ¬ enc (dec a) = a) : ePar enc dec J a = none := by
  simp [ePar, h]

/-- A parent link of the coded jungle is a coded parent link. -/
theorem ePar_some (J : Jungle V) {a c : Nat}
    (h : ePar enc dec J a = some c) :
    enc (dec a) = a ∧ ∃ p, J.parent (dec a) = some p ∧ c = enc p := by
  by_cases ha : enc (dec a) = a
  · refine ⟨ha, ?_⟩
    simp only [ePar, ha, ite_true] at h
    cases e : J.parent (dec a) with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      exact ⟨p, rfl, (Option.some.inj h).symm⟩
  · rw [ePar_nimg J ha] at h; cases h

theorem code_inj (hdec : ∀ v, dec (enc v) = v) {a b : V} (h : enc a = enc b) : a = b := by
  rw [← hdec a, ← hdec b, h]

/-! ### Tree paths of the coded jungle -/

theorem ePar_reach_of (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) {u w : V}
    (h : Reach (fun a b => J.parent b = some a) u w) :
    Reach (fun a b => ePar enc dec J b = some a) (enc u) (enc w) := by
  induction h with
  | refl => exact Reach.refl
  | @tail m w _ e ih => exact Reach.tail ih (by rw [ePar_enc hdec, e]; rfl)

theorem ePar_reach_enc (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (u : V) {b : Nat}
    (h : Reach (fun a b => ePar enc dec J b = some a) (enc u) b) :
    ∃ w, b = enc w ∧ Reach (fun a b => J.parent b = some a) u w := by
  induction h with
  | refl => exact ⟨u, rfl, Reach.refl⟩
  | @tail c b _ e ih =>
    obtain ⟨m, rfl, hm⟩ := ih
    obtain ⟨hb, p, hp, hc⟩ := ePar_some J e
    have pm : p = m := (code_inj hdec hc).symm
    subst pm
    exact ⟨dec b, hb.symm, Reach.tail hm hp⟩

theorem ePar_reach_nimg_left (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) {a b : Nat}
    (ha : ¬ enc (dec a) = a) (h : Reach (fun a b => ePar enc dec J b = some a) a b) : a = b := by
  induction h with
  | refl => rfl
  | @tail c b _ e ih =>
    subst ih
    obtain ⟨_, p, _, hc⟩ := ePar_some J e
    exact absurd (by rw [hc, hdec]) ha

theorem ePar_reach_nimg_right (J : Jungle V) {a b : Nat}
    (hb : ¬ enc (dec b) = b) (h : Reach (fun a b => ePar enc dec J b = some a) a b) : a = b := by
  cases h with
  | refl => rfl
  | tail _ e => exact absurd (ePar_some J e).1 hb

/-! ### The coded jungle -/

/-- The `NJungle Nat` of a carrier jungle, read through the code `enc`. -/
@[expose] def encJungle (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) : NJungle Nat where
  parent := ePar enc dec J
  pre := ePre enc dec J
  post := ePost enc dec J
  interval_valid := by
    intro v
    cases v with
    | none => simp [ePre, ePost]
    | some a => rcases stamp_cases (enc := enc) (dec := dec) J a with h | h <;> omega
  pre_injective := by
    intro a b e
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => rcases stamp_cases (enc := enc) (dec := dec) J b with h | h <;> rw [ePre_none] at e <;> omega
    | some a =>
      cases b with
      | none => rcases stamp_cases (enc := enc) (dec := dec) J a with h | h <;> rw [ePre_none] at e <;> omega
      | some b =>
        rcases stamp_cases (enc := enc) (dec := dec) J a with ha | ha <;>
          rcases stamp_cases (enc := enc) (dec := dec) J b with hb | hb
        · have : J.pre (some (dec a)) = J.pre (some (dec b)) := by omega
          have d := Option.some.inj (J.pre_injective _ _ this)
          rw [← ha.1, ← hb.1, d]
        · omega
        · omega
        · have : a = b := by omega
          rw [this]
  post_injective := by
    intro a b e
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        rcases stamp_cases (enc := enc) (dec := dec) J b with h | h <;> rw [ePost_none] at e
        · have := J.interval_valid (some (dec b)); omega
        · omega
    | some a =>
      cases b with
      | none =>
        rcases stamp_cases (enc := enc) (dec := dec) J a with h | h <;> rw [ePost_none] at e
        · have := J.interval_valid (some (dec a)); omega
        · omega
      | some b =>
        rcases stamp_cases (enc := enc) (dec := dec) J a with ha | ha <;>
          rcases stamp_cases (enc := enc) (dec := dec) J b with hb | hb
        · have : J.post (some (dec a)) = J.post (some (dec b)) := by omega
          have d := Option.some.inj (J.post_injective _ _ this)
          rw [← ha.1, ← hb.1, d]
        · omega
        · omega
        · have : a = b := by omega
          rw [this]
  interval_laminar := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
      | some b =>
        refine Or.inr (Or.inr (Or.inl ?_))
        rcases stamp_cases (enc := enc) (dec := dec) J b with h | h <;> rw [ePost_none] <;> omega
    | some a =>
      cases b with
      | none =>
        refine Or.inr (Or.inr (Or.inr ?_))
        rcases stamp_cases (enc := enc) (dec := dec) J a with h | h <;> rw [ePost_none] <;> omega
      | some b =>
        rcases stamp_cases (enc := enc) (dec := dec) J a with ha | ha <;>
          rcases stamp_cases (enc := enc) (dec := dec) J b with hb | hb
        · rcases J.interval_laminar (some (dec a)) (some (dec b)) with l | l | l | l
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · by_cases e : a = b
          · subst e; exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
          · by_cases lt : a < b
            · exact Or.inr (Or.inr (Or.inl (by omega)))
            · exact Or.inr (Or.inr (Or.inr (by omega)))
  events_distinct := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => simp [ePre, ePost]
      | some b =>
        rcases stamp_cases (enc := enc) (dec := dec) J b with h | h <;> rw [ePre_none] <;> omega
    | some a =>
      cases b with
      | none =>
        rcases stamp_cases (enc := enc) (dec := dec) J a with h | h <;> rw [ePost_none] <;> omega
      | some b =>
        rcases stamp_cases (enc := enc) (dec := dec) J a with ha | ha <;>
          rcases stamp_cases (enc := enc) (dec := dec) J b with hb | hb
        · have := J.events_distinct (some (dec a)) (some (dec b)); omega
        · omega
        · omega
        · omega
  parent_strict := by
    intro v
    rcases stamp_cases (enc := enc) (dec := dec) J v with h | h
    · cases e : ePar enc dec J v with
      | none => rw [ePre_none]; omega
      | some c =>
        obtain ⟨_, p, hp, rfl⟩ := ePar_some J e
        rw [ePre_enc hdec, h.2.1]
        have := J.parent_strict (dec v)
        rw [hp] at this
        omega
    · rw [ePar_nimg J h.1, ePre_none]; omega
  root_left := by
    intro v
    rcases stamp_cases (enc := enc) (dec := dec) J v with h | h <;> rw [ePost_none] <;> omega
  ancestry_real := by
    intro a b
    rw [par_reach_some]
    rcases stamp_cases (enc := enc) (dec := dec) J a with ha | ha <;>
      rcases stamp_cases (enc := enc) (dec := dec) J b with hb | hb
    · rw [ha.2.1, ha.2.2.1, hb.2.1, hb.2.2.1]
      have key : Reach (fun a b => ePar enc dec J b = some a) a b ↔
          J.pre (some (dec a)) ≤ J.pre (some (dec b)) ∧ J.post (some (dec b)) ≤ J.post (some (dec a)) := by
        rw [← ancestor_iff_interval]
        constructor
        · intro r
          rw [← ha.1] at r
          obtain ⟨w, ew, hw⟩ := ePar_reach_enc hdec J (dec a) r
          have : dec b = w := by rw [ew, hdec]
          rw [this]; exact hw
        · intro r
          have := ePar_reach_of hdec J r
          rw [ha.1, hb.1] at this
          exact this
      rw [key]
      omega
    · constructor
      · intro r
        have := ePar_reach_nimg_right J hb.1 r
        subst this; exact absurd ha.1 hb.1
      · intro h; omega
    · constructor
      · intro r
        have := ePar_reach_nimg_left hdec J ha.1 r
        subst this; exact absurd hb.1 ha.1
      · intro h; omega
    · constructor
      · intro r
        have := ePar_reach_nimg_left hdec J ha.1 r
        subst this; omega
      · intro h
        have : a = b := by omega
        subst this; exact Reach.refl

theorem encJungle_anc_iff (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (u w : V) :
    (encJungle hdec J).Anc (enc u) (enc w) ↔ J.Anc u w := by
  constructor
  · intro r
    obtain ⟨w', e, hw⟩ := ePar_reach_enc hdec J u r
    rw [code_inj hdec e]; exact hw
  · intro r
    exact ePar_reach_of hdec J r

theorem encJungle_anc_enc (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (u : V) {b : Nat}
    (h : (encJungle hdec J).Anc (enc u) b) : ∃ w, b = enc w ∧ J.Anc u w :=
  ePar_reach_enc hdec J u h

theorem encJungle_anc_nimg (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) {a b : Nat}
    (h : (encJungle hdec J).Anc a b) (ha : ¬ enc (dec a) = a) : a = b :=
  ePar_reach_nimg_left hdec J ha h

theorem encJungle_parent (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (a : Nat) :
    (encJungle hdec J).parent a = ePar enc dec J a := rfl

theorem encJungle_pre (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (v : V) :
    (encJungle hdec J).pre (some (enc v)) = J.pre (some v) + 2 := ePre_enc hdec J v

theorem encJungle_post (hdec : ∀ v, dec (enc v) = v) (J : Jungle V) (v : V) :
    (encJungle hdec J).post (some (enc v)) = J.post (some v) + 2 := ePost_enc hdec J v

/-! ### The coded configuration -/

/-- The irreducible configuration of a valid reducible input: its edges between codes. -/
@[expose] def encConf (hdec : ∀ v, dec (enc v) = v) (I : LNF.Reducible.CollapseInputs V)
    (valid : LNF.Reducible.ValidInput I) : NConf Nat where
  edge := fun a b => enc (dec a) = a ∧ enc (dec b) = b ∧ I.edge (dec a) (dec b) = true
  jungle := encJungle hdec I.jungle
  real_tree_edges := by
    intro a b h
    obtain ⟨hb, p, hp, rfl⟩ := ePar_some I.jungle h
    exact ⟨by rw [hdec], hb, by rw [hdec]; exact valid.realTree p (dec b) hp⟩
  dfs_valid := by
    intro a b h
    rcases h with ⟨x, y, rfl, rfl, hx, hy, he⟩ | ⟨rfl, y, rfl, hp⟩
    · have d := valid.dfs (some (dec x)) (some (dec y)) (Or.inl ⟨_, _, rfl, rfl, he⟩)
      have px := ePre_enc hdec I.jungle (dec x)
      have py := ePre_enc hdec I.jungle (dec y)
      have qx := ePost_enc hdec I.jungle (dec x)
      have qy := ePost_enc hdec I.jungle (dec y)
      rw [hx] at px qx
      rw [hy] at py qy
      have anc : ∀ u w : Nat, enc (dec u) = u → enc (dec w) = w →
          Reach (parentEdge I.jungle.parent) (some (dec u)) (some (dec w)) →
          Reach (parentEdge (encJungle hdec I.jungle).parent) (some u) (some w) := by
        intro u w hu hw r
        rw [par_reach_some] at r ⊢
        have := ePar_reach_of hdec I.jungle r
        rw [hu, hw] at this
        exact this
      rcases d with r | r | r
      · exact Or.inl (anc x y hx hy r)
      · exact Or.inr (Or.inl (anc y x hy hx r))
      · refine Or.inr (Or.inr ?_)
        show ePost enc dec I.jungle (some y) < ePre enc dec I.jungle (some x)
        omega
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, hp⟩)

theorem encConf_edge (hdec : ∀ v, dec (enc v) = v) (I : LNF.Reducible.CollapseInputs V)
    (valid : LNF.Reducible.ValidInput I) (a b : V) :
    (encConf hdec I valid).edge (enc a) (enc b) ↔ I.edge a b = true := by
  simp [encConf, hdec]

end

end LNF.Irreducible
