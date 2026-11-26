module

public import LNF.Reducible.DfsDeletionSimDefs

public section

/-! Derived facts about the target: parents and kids, nesting, siblings, the W-top, between-blocks
    times, and NEXT (W's next block root is the pending trigger). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

namespace Tgt
variable (T : Tgt c I)

theorem kid_ne_root (v w : W) (h : w ∈ T.kids v) : w ≠ c.root := ((T.kids_iff v w).mp h).1

theorem par_of_kid (v w : W) (h : w ∈ T.kids v) : T.par w = v := ((T.kids_iff v w).mp h).2

theorem kid_par (w : W) (hw : w ≠ c.root) : w ∈ T.kids (T.par w) := (T.kids_iff _ _).mpr ⟨hw, rfl⟩

theorem par_in (w : W) (hw : w ≠ c.root) : T.p (T.par w) < T.p w ∧ T.q w < T.q (T.par w) :=
  T.kid_in _ _ (T.kid_par w hw)

include T in
theorem C_ne_root (z : W) (hz : inCW I z = true) : z ≠ c.root := by
  intro e; rw [e, T.root_P] at hz; exact absurd hz (by simp)

/-- an interval starting strictly inside another ends inside it -/
theorem inside (v w : W) (h1 : T.p v < T.p w) (h2 : T.p w < T.q v) : T.q w < T.q v := by
  have hw := T.p_lt_q w
  rcases T.lam v w with h | h | h | h
  · rcases Nat.lt_or_eq_of_le h.2 with h' | h'
    · exact h'
    · have := T.q_inj _ _ h'
      rw [this] at h1; exact absurd h1 (Nat.lt_irrefl _)
  · omega
  · omega
  · omega

/-- a vertex open at the entry of `u` contains `u` strictly -/
theorem act_entry (u v : W) (h : T.act (T.p u) v) : T.p v < T.p u ∧ T.q u < T.q v := by
  obtain ⟨h1, h2⟩ := h
  have h2' : T.p u < T.q v := Nat.lt_of_le_of_ne h2 (T.p_ne_q u v)
  exact ⟨h1, T.inside v u h1 h2'⟩

theorem act_nest (t : Nat) (v w : W) (hv : T.act t v) (hw : T.act t w) :
    (T.p v ≤ T.p w ∧ T.q w ≤ T.q v) ∨ (T.p w ≤ T.p v ∧ T.q v ≤ T.q w) := by
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨h3, h4⟩ := hw
  rcases T.lam v w with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · omega
  · omega

/-- a proper descendant: strict containment -/
theorem strict_of_le (v w : W) (h : T.p v ≤ T.p w ∧ T.q w ≤ T.q v) (hne : v ≠ w) :
    T.p v < T.p w ∧ T.q w < T.q v :=
  ⟨Nat.lt_of_le_of_ne h.1 (fun e => hne (T.p_inj _ _ e)),
   Nat.lt_of_le_of_ne h.2 (fun e => hne (T.q_inj _ _ e).symm)⟩

/-- `v` is the W-top at `t`: open, and no kid of `v` is open -/
@[expose] def isTop (t : Nat) (v : W) : Prop := T.act t v ∧ ∀ w ∈ T.kids v, ¬ T.act t w

theorem top_unique (t : Nat) (v w : W) (hv : T.isTop t v) (hw : T.isTop t w) : v = w := by
  by_cases e : v = w
  · exact e
  exfalso
  rcases T.act_nest t v w hv.1 hw.1 with h | h
  · obtain ⟨h1, h2⟩ := T.strict_of_le v w h e
    obtain ⟨k, hk, hk1, hk2⟩ := T.desc_kid v w h1 h2
    exact hv.2 k hk ⟨by have := hw.1.1; omega, by have := hw.1.2; omega⟩
  · obtain ⟨h1, h2⟩ := T.strict_of_le w v h (Ne.symm e)
    obtain ⟨k, hk, hk1, hk2⟩ := T.desc_kid w v h1 h2
    exact hw.2 k hk ⟨by have := hv.1.1; omega, by have := hv.1.2; omega⟩

/-- the entry time of a `P`-vertex is between blocks -/
theorem BB_entryP (u : W) (hu : inCW I u = false) : T.BB (T.p u) := by
  intro z hz hact
  obtain ⟨h1, h2⟩ := T.act_entry u z hact
  have := T.C_sub z u hz (Nat.le_of_lt h1) (Nat.le_of_lt h2)
  rw [hu] at this; exact absurd this (by simp)

/-- the entry time of a block root is between blocks -/
theorem BB_entry (u : W) (hu : u ≠ c.root) (hpar : inCW I (T.par u) = false) : T.BB (T.p u) := by
  intro z hz hact
  obtain ⟨h1, h2⟩ := T.act_entry u z hact
  have := T.anc_par z u hu h1 h2
  have := T.C_sub z (T.par u) hz this.1 this.2
  rw [hpar] at this; exact absurd this (by simp)

/-- when a `P`-vertex is the W-top, the time is between blocks -/
theorem BB_top (t : Nat) (u : W) (hu : inCW I u = false) (ht : T.isTop t u) : T.BB t := by
  intro z hz hact
  rcases T.act_nest t u z ht.1 hact with h | h
  · by_cases e : u = z
    · rw [← e, hu] at hz; exact absurd hz (by simp)
    · obtain ⟨h1, h2⟩ := T.strict_of_le u z h e
      obtain ⟨k, hk, hk1, hk2⟩ := T.desc_kid u z h1 h2
      exact ht.2 k hk ⟨by have := hact.1; omega, by have := hact.2; omega⟩
  · have := T.C_sub z u hz h.1 h.2; rw [hu] at this; exact absurd this (by simp)

/-- distinct kids of one vertex have disjoint intervals -/
theorem sib (v w1 w2 : W) (h1 : w1 ∈ T.kids v) (h2 : w2 ∈ T.kids v) (hlt : T.p w1 < T.p w2) :
    T.q w1 < T.p w2 := by
  have hw2 := T.p_lt_q w2
  rcases T.lam w1 w2 with h | h | h | h
  · have hq : T.q w2 < T.q w1 := Nat.lt_of_le_of_ne h.2 (fun e => by
      have := T.q_inj _ _ e; rw [this] at hlt; exact absurd hlt (Nat.lt_irrefl _))
    have := T.anc_par w1 w2 (T.kid_ne_root v w2 h2) hlt hq
    rw [T.par_of_kid v w2 h2] at this
    have := T.kid_in v w1 h1; omega
  · omega
  · exact h
  · omega

/-- the kids of a vertex, in order -/
theorem kids_get_lt (v : W) (j j' : Nat) (w w' : W) (hj : (T.kids v)[j]? = some w) (hj' : (T.kids v)[j']? = some w')
    (h : j < j') : T.p w < T.p w' := by
  have hs := T.kids_sorted v
  rw [List.pairwise_iff_getElem] at hs
  obtain ⟨hjl, hjw⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hjl', hjw'⟩ := List.getElem?_eq_some_iff.mp hj'
  have := hs j j' hjl hjl' h
  rw [hjw, hjw'] at this; exact this

/-- a kid open at `t` is unique -/
theorem act_kid_unique (v w1 w2 : W) (t : Nat) (h1 : w1 ∈ T.kids v) (h2 : w2 ∈ T.kids v)
    (a1 : T.act t w1) (a2 : T.act t w2) : w1 = w2 := by
  by_cases e : w1 = w2
  · exact e
  exfalso
  have hne : T.p w1 ≠ T.p w2 := fun h => e (T.p_inj _ _ h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := T.sib v w1 w2 h1 h2 h; have := a1.2; have := a2.1; omega
  · have := T.sib v w2 w1 h2 h1 h; have := a2.2; have := a1.1; omega

end Tgt

/-- NEXT: if W's next event is the entry of a block root, it is the pending trigger -/
theorem next_pending (T : Tgt c I) (s : DS W) (H : GI T s) (hok : TrigOK T s) (t : W)
    (htC : inCW I t = true) (htP : inCW I (T.par t) = false) (hp : T.p t = s.ts) :
    s.trig = some t ∧ t ∈ s.vc := by
  have hbb : T.BB s.ts := hp ▸ T.BB_entry t (T.C_ne_root t htC) htP
  have htv : t ∈ s.vc := (H.vc t).mpr ⟨htC, by omega⟩
  have hne : s.vc ≠ [] := fun e => by rw [e] at htv; simp at htv
  obtain ⟨t', ht', ht'v⟩ := hok hbb hne
  have h1 := H.trigMin t' ht' ht'v t htv
  have h2 := ((H.vc t').mp ht'v).2
  have : t' = t := T.p_inj _ _ (by omega)
  subst this
  exact ⟨ht', ht'v⟩

/-- the pending trigger is the least `vc` vertex, hence entered no earlier than `ts` -/
theorem pending_ge (T : Tgt c I) (s : DS W) (H : GI T s) (t : W) (ht : t ∈ s.vc) : s.ts ≤ T.p t :=
  ((H.vc t).mp ht).2

theorem C_of_vc (T : Tgt c I) (s : DS W) (H : GI T s) (t : W) (ht : t ∈ s.vc) : inCW I t = true :=
  ((H.vc t).mp ht).1

/-- an entered `C`-vertex is before every `vc` vertex; entered `C`-vertices end in the window -/
theorem C_le_c1 (T : Tgt c I) (z : W) (hz : inCW I z = true) : T.p z < T.c1 := by
  have := T.C_win z hz; have := T.p_lt_q z; omega

/-- a `P`-vertex starting before `c0` is early: its entry time is old -/
theorem early_P (T : Tgt c I) (v : W) (hv : T.p v < I.a c.y) : inCW I v = false := by
  cases h : inCW I v with
  | false => rfl
  | true => have := (T.C_win v h).1; omega

end LNF.Reducible.DfsDel
