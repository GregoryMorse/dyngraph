module

public import LNF.Irreducible.SpaceRecords
import LNF.Irreducible.ForestInvariants

public section

/-! Record churn on the tightness family (`irred:inline:record_churn_lower_bound`).

Inserting the one edge `(v_k, s_1) = (d+k, d+k+1)` into the family of `prop:space` is a
forward-cross insertion (`churn_forward_cross`), so the backend adopts `s_1` under `v_k`, and
adoption plus parent preservation outside `T'(s_1)` (exactly what `dfsInsert_fwd` delivers) force
the whole post-state jungle: the chain `0 → h_1 → … → h_d → v_1 → … → v_k → s_1 → … → s_k`
(`churn_parent_forced`; `gConf` realizes it).  Every source then lies inside every `T'(h_ℓ)`, so all
`d·k²` pre-state records are stale.  Two readings of "a branch the DFS discovers after the loop
branch" give different post-states:

* Branch hanging from the root `0` (the edge `0 → s_1`, as in `SpaceFamily`): the post-state is
  **not** record-free.  The old tree edge `0 → s_1` becomes a forward edge into the body of each of
  the `d + k` headers `h_ℓ, v_j`, so each records the re-entry `(0, s_1)` (`churn_post_records`),
  the loops stay irreducible (`churn_post_irreducible`), and `R` goes from `d·k²` to `d + k` with
  disjoint record sets: the symmetric difference is `d·k² + d + k` (`churn_delta`).
* Branch hanging from the virtual root (a multi-source state, `hConf`): no real edge enters `s_1`,
  all `d·k²` records are deleted and none created (`churnv_delta`), and no stage stays irreducible
  (`churnv_post_reducible`) -- the manuscript's "the repair deletes them and the loops become
  reducible" holds exactly in this reading only.

Either way, maintenance by single-incidence record writes performs at least `d·k²` writes
(`churn_write_lower_bound`, `churnv_write_lower_bound`, from the generic `write_lower_bound`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The family's edges after inserting `(v_k, s_1)`. -/
@[expose] def fE2 (d k a b : Nat) : Prop := fE d k a b ∨ (a = d + k ∧ b = d + k + 1)

/-- Post-state preorder: the chain `0..d+2k`, then the extra roots. -/
@[expose] def gpre (d k : Nat) : Option Nat → Nat
  | none => 0
  | some u => if u ≤ d + 2 * k then u + 2 else 2 * d + 4 * k + 4 + 2 * (u - d - 2 * k - 1)

@[expose] def gpost (d k : Nat) : Option Nat → Nat
  | none => 1
  | some u =>
    if u ≤ d + 2 * k then 2 * d + 4 * k + 3 - u
    else 2 * d + 4 * k + 4 + 2 * (u - d - 2 * k - 1) + 1

/-- Post-state parents: the source branch hangs below `v_k`. -/
@[expose] def gpar (d k : Nat) (u : Nat) : Option Nat :=
  if u = 0 then none
  else if u ≤ d + 2 * k then some (u - 1)
  else none

section
variable (d k : Nat)

theorem g_valid (v : Option Nat) : gpre d k v < gpost d k v := by
  cases v with
  | none => simp [gpre, gpost]
  | some u => simp only [gpre, gpost]; splom

theorem g_pre_inj (a b : Option Nat) (h : gpre d k a = gpre d k b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [gpre]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [gpre]; splom
    | some b =>
      have : a = b := by revert h; simp only [gpre]; splom
      rw [this]

theorem g_post_inj (a b : Option Nat) (h : gpost d k a = gpost d k b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [gpost]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [gpost]; splom
    | some b =>
      have : a = b := by revert h; simp only [gpost]; splom
      rw [this]

theorem g_laminar (a b : Option Nat) :
    (gpre d k a ≤ gpre d k b ∧ gpost d k b ≤ gpost d k a) ∨
    (gpre d k b ≤ gpre d k a ∧ gpost d k a ≤ gpost d k b) ∨
    gpost d k a < gpre d k b ∨ gpost d k b < gpre d k a := by
  cases a with
  | none =>
    cases b with
    | none => simp [gpre, gpost]
    | some b => simp only [gpre, gpost]; splom
  | some a =>
    cases b with
    | none => simp only [gpre, gpost]; splom
    | some b => simp only [gpre, gpost]; splom

theorem g_events (a b : Option Nat) : gpre d k a ≠ gpost d k b := by
  cases a with
  | none =>
    cases b with
    | none => simp [gpre, gpost]
    | some b => simp only [gpre, gpost]; splom
  | some a =>
    cases b with
    | none => simp only [gpre, gpost]; splom
    | some b => simp only [gpre, gpost]; splom

theorem g_parent_strict (v : Nat) : gpre d k (gpar d k v) < gpre d k (some v) := by
  simp only [gpar]
  (repeat' split) <;> (simp only [gpre]; splom)

theorem g_root_left (v : Nat) : gpost d k none < gpre d k (some v) := by
  simp only [gpre, gpost]; splom

/-- Interval containment among real vertices of the post-state. -/
def GI (a b : Nat) : Prop :=
  gpre d k (some a) ≤ gpre d k (some b) ∧ gpost d k (some b) ≤ gpost d k (some a)

theorem g_step (b p : Nat) (h : gpar d k b = some p) : GI d k p b := by
  revert h
  simp only [gpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; unfold GI; simp only [gpre, gpost]; splom)
    | (intro h; cases h)

theorem g_up (a b p : Nat) (h : gpar d k b = some p) (ne : a ≠ b) (I : GI d k a b) : GI d k a p := by
  revert h I
  unfold GI
  simp only [gpar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [gpre, gpost] at I ⊢; revert I; splom)
    | (intro h I; cases h)

theorem g_root (a b : Nat) (h : gpar d k b = none) (I : GI d k a b) : a = b := by
  revert h I
  unfold GI
  simp only [gpar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [gpre, gpost] at I ⊢; revert I; splom)
    | (intro h; cases h)

theorem g_anc (a b : Nat) :
    Reach (parentEdge (gpar d k)) (some a) (some b) ↔
      gpre d k (some a) ≤ gpre d k (some b) ∧ gpost d k (some b) ≤ gpost d k (some a) := by
  show _ ↔ GI d k a b
  constructor
  · intro r
    have key : ∀ {c : Option Nat}, Reach (parentEdge (gpar d k)) (some a) c →
        ∃ q, c = some q ∧ GI d k a q := by
      intro c w
      induction w with
      | refl => exact ⟨a, rfl, Nat.le_refl _, Nat.le_refl _⟩
      | @tail p q _ e ih =>
        obtain ⟨p', rfl, I⟩ := ih
        obtain ⟨v, rfl, h⟩ := e
        have st := g_step d k v p' h
        exact ⟨v, rfl, Nat.le_trans I.1 st.1, Nat.le_trans st.2 I.2⟩
    obtain ⟨q, hq, I⟩ := key r
    have : q = b := (Option.some.inj hq).symm
    subst this
    exact I
  · intro I
    have main : ∀ n b, gpre d k (some b) = n → ∀ a, GI d k a b →
        Reach (parentEdge (gpar d k)) (some a) (some b) := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro b hn a I
        by_cases ab : a = b
        · subst ab; exact Reach.refl
        · cases hp : gpar d k b with
          | none => exact absurd (g_root d k a b hp I) ab
          | some p =>
            have up := g_up d k a b p hp ab I
            have lt : gpre d k (some p) < gpre d k (some b) := by
              have := g_parent_strict d k b
              rw [hp] at this
              exact this
            have rp := ih (gpre d k (some p)) (by omega) p rfl a up
            exact Reach.tail rp ⟨b, rfl, hp⟩
    exact main _ b rfl a I

/-- The post-insertion jungle. -/
@[expose] def gJungle : NJungle Nat where
  parent := gpar d k
  pre := gpre d k
  post := gpost d k
  interval_valid := g_valid d k
  pre_injective := g_pre_inj d k
  post_injective := g_post_inj d k
  interval_laminar := g_laminar d k
  events_distinct := g_events d k
  parent_strict := g_parent_strict d k
  root_left := g_root_left d k
  ancestry_real := g_anc d k

theorem g_tree_edge (a b : Nat) (h : gpar d k b = some a) : fE2 d k a b := by
  revert h
  simp only [gpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; unfold fE2 fE; omega)
    | (intro h; cases h)

theorem g_edge_ok (hd : 1 ≤ d) (hk : 1 ≤ k) (x y : Nat) (e : fE2 d k x y) :
    GI d k x y ∨ GI d k y x ∨ gpost d k (some y) < gpre d k (some x) := by
  have hx : x ≤ d + 2 * k := by unfold fE2 fE at e; omega
  have hy : y ≤ d + 2 * k := by unfold fE2 fE at e; omega
  unfold GI
  simp only [gpre, gpost, hx, hy, ↓reduceIte]
  omega

/-- The post-insertion configuration. -/
@[expose] def gConf (hd : 1 ≤ d) (hk : 1 ≤ k) : NConf Nat where
  edge := fE2 d k
  jungle := gJungle d k
  real_tree_edges := fun a b h => g_tree_edge d k a b h
  dfs_valid := fun a b h => by
    rcases h with ⟨x, y, rfl, rfl, e⟩ | ⟨rfl, y, rfl, p⟩
    · rcases g_edge_ok d k hd hk x y e with i | i | c
      · exact Or.inl ((g_anc d k x y).mpr i)
      · exact Or.inr (Or.inl ((g_anc d k y x).mpr i))
      · exact Or.inr (Or.inr c)
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, p⟩)

theorem g_anc_char (hd : 1 ≤ d) (hk : 1 ≤ k) (h u : Nat) :
    (gConf d k hd hk).jungle.Anc h u ↔
      ((h ≤ d + 2 * k ∧ h ≤ u ∧ u ≤ d + 2 * k) ∨ (d + 2 * k < h ∧ u = h)) := by
  show (gJungle d k).Anc h u ↔ _
  rw [ancestor_iff_interval']
  show (gpre d k (some h) ≤ gpre d k (some u) ∧ gpost d k (some u) ≤ gpost d k (some h)) ↔ _
  simp only [gpre, gpost]
  splom

end

/-- `splom` for goals that also equate `Option` values. -/
macro "splom2" : tactic =>
  `(tactic| ((repeat' split) <;>
    first
    | omega
    | (simp only [Option.some.injEq]; omega)
    | (simp at *; done)
    | (simp at *; omega)))

/-! ### The backend's rehang is forced -/

section
variable (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k)

include hd hk in
/-- The inserted edge is forward-cross in the pre-state jungle: `v_k` finishes before `s_1` is
entered, so the backend must restructure (`dfsInsert_fwd`: it adopts `s_1` under `v_k`). -/
theorem churn_forward_cross :
    (famConf d k hd hk).jungle.post (some (d + k)) <
      (famConf d k hd hk).jungle.pre (some (d + k + 1)) := by
  show fpost d k (some (d + k)) < fpre d k (some (d + k + 1))
  simp only [fpre, fpost]
  splom2

theorem churn_edges (a b : Nat) :
    (gConf d k hd hk).edge a b ↔ insertEdge (famConf d k hd hk).edge (d + k) (d + k + 1) a b :=
  Iff.rfl

include hk in
/-- The concrete post-state adopts `s_1` under `v_k` ... -/
theorem churn_adopt : (gConf d k hd hk).jungle.parent (d + k + 1) = some (d + k) := by
  show gpar d k (d + k + 1) = some (d + k)
  simp only [gpar]
  splom2

/-- ... and keeps every parent outside `T'(s_1)` (the D3' clause). -/
theorem churn_keep (v : Nat) (nv : ¬ (gConf d k hd hk).jungle.Anc (d + k + 1) v) :
    (gConf d k hd hk).jungle.parent v = fpar d k v := by
  rw [g_anc_char] at nv
  show gpar d k v = fpar d k v
  simp only [gpar, fpar]
  splom2

include hd hk in
/-- **The rehang is forced.**  Any configuration of the inserted graph whose jungle adopts `s_1`
under `v_k` and keeps every parent outside `T'(s_1)` -- the clauses `dfsInsert_fwd` delivers for
a forward-cross insertion -- has exactly the parents of `gConf`: the source branch hangs below
`v_k` as the chain `s_1 → … → s_k`. -/
theorem churn_parent_forced (C' : NConf Nat)
    (hE : ∀ a b, C'.edge a b → fE2 d k a b)
    (adopt : C'.jungle.parent (d + k + 1) = some (d + k))
    (keep : ∀ v, v ≠ d + k + 1 → ¬ C'.jungle.Anc (d + k + 1) v → C'.jungle.parent v = fpar d k v) :
    ∀ v, C'.jungle.parent v = gpar d k v := by
  -- the vertices up to `v_k` are ancestors of `v_k`, hence outside `T'(s_1)`
  have below : ∀ n, n ≤ d + k →
      C'.jungle.Anc (d + k - n) (d + k) ∧ ¬ C'.jungle.Anc (d + k + 1) (d + k - n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      refine ⟨ancestor_refl' C'.jungle (d + k), fun a => ?_⟩
      have b : C'.jungle.Anc (d + k) (d + k + 1) := Reach.tail Reach.refl adopt
      have := ancestor_antisymm' a b
      omega
    | succ n ih =>
      intro hn
      obtain ⟨anc, nA⟩ := ih (by omega)
      have hp : C'.jungle.parent (d + k - n) = some (d + k - (n + 1)) := by
        rw [keep _ (by omega) nA]
        simp only [fpar]
        splom2
      have a1 : C'.jungle.Anc (d + k - (n + 1)) (d + k - n) := Reach.tail Reach.refl hp
      exact ⟨ancestor_trans' a1 anc, fun a => nA (ancestor_trans' a a1)⟩
  -- every source lies in `T'(s_1)`
  have srcIn : ∀ i, i < k → C'.jungle.Anc (d + k + 1) (d + k + 1 + i) := by
    intro i
    induction i with
    | zero => intro _; exact ancestor_refl' C'.jungle _
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      refine Classical.byContradiction fun n => n ?_
      have hp : C'.jungle.parent (d + k + 1 + (i + 1)) = some (d + k + 1 + i) := by
        rw [keep _ (by omega) n]
        simp only [fpar]
        splom2
      exact ancestor_trans' prev (Reach.tail Reach.refl hp)
  -- a proper descendant has a parent, reached by a real edge
  have hasPar : ∀ a b, C'.jungle.Anc a b → a ≠ b → ∃ p, C'.jungle.parent b = some p := by
    intro a b r ne
    cases r with
    | refl => exact absurd rfl ne
    | tail _ e => exact ⟨_, e⟩
  intro v
  by_cases v1 : v ≤ d + k
  · have nA := (below (d + k - v) (by omega)).2
    have ev : d + k - (d + k - v) = v := by omega
    rw [ev] at nA
    rw [keep v (by omega) nA]
    simp only [fpar, gpar]
    splom2
  · by_cases v2 : v = d + k + 1
    · subst v2
      rw [adopt]
      simp only [gpar]
      splom2
    · by_cases v3 : v ≤ d + 2 * k
      · have inS := srcIn (v - (d + k + 1)) (by omega)
        have ev : d + k + 1 + (v - (d + k + 1)) = v := by omega
        rw [ev] at inS
        obtain ⟨p, hp⟩ := hasPar _ _ inS (by omega)
        have e := hE p v (C'.real_tree_edges p v hp)
        have pv : p = v - 1 := by unfold fE2 fE at e; omega
        rw [hp, pv]
        simp only [gpar]
        splom2
      · have nA : ¬ C'.jungle.Anc (d + k + 1) v := by
          intro a
          obtain ⟨p, hp⟩ := hasPar _ _ a (by omega)
          have e := hE p v (C'.real_tree_edges p v hp)
          unfold fE2 fE at e
          omega
        rw [keep v (by omega) nA]
        simp only [fpar, gpar]
        splom2

include hd hk in
/-- Hence the forced post-state has the ancestry of `gConf`. -/
theorem churn_anc_forced (C' : NConf Nat)
    (hE : ∀ a b, C'.edge a b → fE2 d k a b)
    (adopt : C'.jungle.parent (d + k + 1) = some (d + k))
    (keep : ∀ v, v ≠ d + k + 1 → ¬ C'.jungle.Anc (d + k + 1) v → C'.jungle.parent v = fpar d k v) (a b : Nat) :
    C'.jungle.Anc a b ↔ (gConf d k hd hk).jungle.Anc a b := by
  have hp := churn_parent_forced d k hd hk C' hE adopt keep
  have : C'.jungle.realTreeEdge = (gConf d k hd hk).jungle.realTreeEdge := by
    funext a b
    unfold NJungle.realTreeEdge
    rw [hp b]
    rfl
  unfold NJungle.Anc
  rw [this]

/-! ### The post-state records -/

/-- **The post-state records**: exactly the re-entry `(0, s_1)`, at each of the `d + k` headers
`h_1..h_d, v_1..v_k`.  The old tree edge `0 → s_1` is now a forward edge into every loop body. -/
theorem churn_post_records (h w u : Nat) :
    (u ≠ h ∧ LocalBody (gConf d k hd hk).edge ((gConf d k hd hk).jungle.Anc h) h u ∧
      (gConf d k hd hk).edge w u ∧ ¬ (gConf d k hd hk).jungle.Anc h w) ↔
    (1 ≤ h ∧ h ≤ d + k ∧ u = d + k + 1 ∧ w = 0) := by
  constructor
  · rintro ⟨ne, lb, e, nw⟩
    have hu := (g_anc_char d k hd hk h u).mp lb.1
    have hw : ¬ ((h ≤ d + 2 * k ∧ h ≤ w ∧ w ≤ d + 2 * k) ∨ (d + 2 * k < h ∧ w = h)) :=
      fun c => nw ((g_anc_char d k hd hk h w).mpr c)
    have e' : fE2 d k w u := e
    unfold fE2 fE at e'
    omega
  · rintro ⟨h1, h2, rfl, rfl⟩
    have inT : ∀ z, h ≤ z → z ≤ d + 2 * k → (gConf d k hd hk).jungle.Anc h z := fun z a b =>
      (g_anc_char d k hd hk h z).mpr (Or.inl ⟨by omega, a, b⟩)
    refine ⟨by omega, ⟨inT _ (by omega) (by omega), ?_⟩, Or.inl (by unfold fE; omega), ?_⟩
    · by_cases hh : h ≤ d
      · -- `s_1 → v_k → h_ℓ`
        have e1 : inside (gConf d k hd hk).edge ((gConf d k hd hk).jungle.Anc h) (d + k + 1) (d + k) :=
          ⟨inT _ (by omega) (by omega), inT _ (by omega) (by omega), Or.inl (by unfold fE; omega)⟩
        have e2 : inside (gConf d k hd hk).edge ((gConf d k hd hk).jungle.Anc h) (d + k) h :=
          ⟨inT _ (by omega) (by omega), inT _ (Nat.le_refl _) (by omega), Or.inl (by unfold fE; omega)⟩
        exact Reach.tail (Reach.tail Reach.refl e1) e2
      · -- `s_1 → v_j`
        have e1 : inside (gConf d k hd hk).edge ((gConf d k hd hk).jungle.Anc h) (d + k + 1) h :=
          ⟨inT _ (by omega) (by omega), inT _ (Nat.le_refl _) (by omega), Or.inl (by unfold fE; omega)⟩
        exact Reach.tail Reach.refl e1
    · intro a
      have := (g_anc_char d k hd hk h 0).mp a
      omega

include hd hk in
/-- The same records for every forced post-state. -/
theorem churn_post_records_forced (C' : NConf Nat)
    (hE : ∀ a b, C'.edge a b ↔ fE2 d k a b)
    (adopt : C'.jungle.parent (d + k + 1) = some (d + k))
    (keep : ∀ v, v ≠ d + k + 1 → ¬ C'.jungle.Anc (d + k + 1) v → C'.jungle.parent v = fpar d k v) (h w u : Nat) :
    (u ≠ h ∧ LocalBody C'.edge (C'.jungle.Anc h) h u ∧ C'.edge w u ∧ ¬ C'.jungle.Anc h w) ↔
    (1 ≤ h ∧ h ≤ d + k ∧ u = d + k + 1 ∧ w = 0) := by
  have hA : C'.jungle.Anc = (gConf d k hd hk).jungle.Anc := by
    funext a b
    exact propext (churn_anc_forced d k hd hk C' (fun a b e => (hE a b).mp e) adopt keep a b)
  have hE' : C'.edge = (gConf d k hd hk).edge := by
    funext a b
    exact propext (hE a b)
  rw [hA, hE']
  exact churn_post_records d k hd hk h w u

/-! ### Record counts on the actual collapses -/

include hd hk in
theorem g_edgeIn (a b : Nat) (e : (gConf d k hd hk).edge a b) : a ∈ fverts d k ∧ b ∈ fverts d k := by
  unfold fverts
  simp only [List.mem_range]
  have e' : fE2 d k a b := e
  unfold fE2 fE at e'
  omega

include hd hk in
theorem g_parentIn (y p : Nat) (_ : y ∈ fverts d k)
    (h : (gConf d k hd hk).jungle.parent y = some p) : p ∈ fverts d k :=
  (g_edgeIn d k hd hk p y (g_tree_edge d k p y h)).1

theorem g_sort : (fO d k).Pairwise
    (fun a b => (gConf d k hd hk).jungle.pre (some b) < (gConf d k hd hk).jungle.pre (some a)) := by
  unfold fO fverts
  rw [List.pairwise_reverse]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range)
  intro a b ha hb lt
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  show gpre d k (some a) < gpre d k (some b)
  simp only [gpre]
  splom2

/-- The post-state collapse. -/
noncomputable abbrev Kpost : CState := KK (gConf d k hd hk) (fverts d k) (fO d k)

/-- The pre-state collapse. -/
noncomputable abbrev Kpre : CState := KK (famConf d k hd hk) (fverts d k) (fO d k)

include hd hk in
theorem churn_post_ent (h : Nat) (hO : h ∈ fO d k) (w u : Nat) :
    (w, u) ∈ (Kpost d k hd hk).ent h ↔ (1 ≤ h ∧ h ≤ d + k ∧ u = d + k + 1 ∧ w = 0) := by
  rw [← churn_post_records d k hd hk h w u]
  exact (records_exact (gConf d k hd hk) (fverts d k) (g_edgeIn d k hd hk) (g_parentIn d k hd hk)
    (fam_memO d k) (g_sort d k hd hk) hO).1 w u

include hd hk in
/-- **The loops stay irreducible**: every header `h_ℓ, v_j` of the post-state records `(0, s_1)`. -/
theorem churn_post_irreducible (h : Nat) (h1 : 1 ≤ h) (h2 : h ≤ d + k) :
    (Kpost d k hd hk).typ h = .irreducible := by
  have hO : h ∈ fO d k := (fam_memO d k h).mpr (by simp [fverts]; omega)
  rw [collapse_typ_irreducible_iff_ent]
  exact List.ne_nil_of_mem ((churn_post_ent d k hd hk h hO 0 (d + k + 1)).mpr ⟨h1, h2, rfl, rfl⟩)

include hd hk in
/-- Every pre-state record has a source `s_i`, every post-state record the source `0`. -/
theorem churn_pre_source (h : Nat) (hO : h ∈ fO d k) (w u : Nat)
    (m : (w, u) ∈ (Kpre d k hd hk).ent h) : d + k < w := by
  have hv : h ≤ d + 2 * k := by
    have := (fam_memO d k h).mp hO
    simp [fverts] at this
    omega
  have r := ((records_exact (famConf d k hd hk) (fverts d k) (fam_edgeIn d k hd hk)
    (fam_parentIn d k hd hk) (fam_memO d k) (fam_sort d k hd hk) hO).1 w u).mp m
  by_cases c : 1 ≤ h ∧ h ≤ d
  · rw [fam_anc_nested d k hd hk h c.1 c.2] at r
    have := (fam_records d k h u w c.1 c.2).mp ⟨r.2.1, r.1, r.2.2.1, r.2.2.2⟩
    omega
  · exact absurd r (fam_no_rec d k hd hk h w u hv (by omega))

theorem countP_range_eq (c : Nat) :
    ∀ N, (List.range N).countP (fun x => decide (x = c)) = if c < N then 1 else 0 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : c < N
    · have h' : c < N + 1 := by omega
      have hne : N ≠ c := by omega
      simp [h, h', hne]
    · by_cases hc : c = N
      · subst hc
        simp
      · have h' : ¬ c < N + 1 := by omega
        have hne : N ≠ c := fun e => hc e.symm
        simp [h, h', hne]

open Classical in
include hd hk in
theorem churn_recCount_post (h : Nat) (hv : h ≤ d + 2 * k) :
    recCount (Kpost d k hd hk) (fverts d k) h = if 1 ≤ h ∧ h ≤ d + k then 1 else 0 := by
  have hO : h ∈ fO d k := (fam_memO d k h).mpr (by simp [fverts]; omega)
  have ent := churn_post_ent d k hd hk h hO
  unfold recCount
  by_cases c : 1 ≤ h ∧ h ≤ d + k
  · rw [if_pos c]
    have eq : (pairs (fverts d k)).countP (fun p => decide (p ∈ (Kpost d k hd hk).ent h)) =
        (pairs (fverts d k)).countP (fun p => decide (p.1 = 0) && decide (p.2 = d + k + 1)) := by
      apply List.countP_congr
      intro p _
      have key : p ∈ (Kpost d k hd hk).ent h ↔ p.1 = 0 ∧ p.2 = d + k + 1 := by
        rw [show p = (p.1, p.2) from rfl, ent p.1 p.2]
        constructor
        · rintro ⟨_, _, a, b⟩; exact ⟨b, a⟩
        · rintro ⟨a, b⟩; exact ⟨c.1, c.2, b, a⟩
      simp only [decide_eq_true_eq, Bool.and_eq_true, key]
    rw [eq]
    unfold pairs
    rw [countP_pairs_prod (fun x => decide (x = 0)) (fun x => decide (x = d + k + 1))]
    unfold fverts
    rw [countP_range_eq 0, countP_range_eq (d + k + 1)]
    have a1 : 0 < d + 2 * k + 1 := by omega
    have a2 : d + k + 1 < d + 2 * k + 1 := by omega
    simp [a1, a2]
  · rw [if_neg c]
    rw [List.countP_eq_zero]
    intro p _ m
    have m' : p ∈ (Kpost d k hd hk).ent h := of_decide_eq_true m
    rw [show p = (p.1, p.2) from rfl, ent p.1 p.2] at m'
    exact c ⟨m'.1, m'.2.1⟩

include hd hk in
/-- **`R` after the insertion is `d + k`.** -/
theorem churn_recSize_post :
    recSize (Kpost d k hd hk) (fverts d k) (fO d k) = d + k := by
  unfold recSize fO
  rw [List.map_reverse, List.sum_reverse]
  have each : ∀ h ∈ fverts d k,
      recCount (Kpost d k hd hk) (fverts d k) h = (if 1 ≤ h ∧ h ≤ d + k then 1 else 0) := by
    intro h hm
    have hv : h ≤ d + 2 * k := by simp [fverts] at hm; omega
    exact churn_recCount_post d k hd hk h hv
  rw [List.map_congr_left each]
  unfold fverts
  rw [sum_range_ite (d + k) 1 (d + 2 * k + 1)]
  omega

end

/-! ### Explicit record writes -/

/-- Record incidences `(h, (w, u))` over the stages `O` and the vertex pairs of `verts`. -/
def incid (O verts : List Nat) : List (Nat × (Nat × Nat)) :=
  O.flatMap fun h => (pairs verts).map fun p => (h, p)

/-- A record store: the indicator of the recorded incidences. -/
abbrev RecStore := Nat × (Nat × Nat) → Bool

open Classical in
/-- The store of a collapse state. -/
noncomputable def storeOf (K : CState) : RecStore := fun t => decide (t.2 ∈ K.ent t.1)

/-- One explicit write: set the bit of a single incidence. -/
def recWrite (S : RecStore) (w : (Nat × (Nat × Nat)) × Bool) : RecStore :=
  fun t => if t = w.1 then w.2 else S t

def recWrites (S : RecStore) (ws : List ((Nat × (Nat × Nat)) × Bool)) : RecStore :=
  ws.foldl recWrite S

/-- Number of incidences of `U` on which two stores differ. -/
def storeDiff (U : List (Nat × (Nat × Nat))) (S T : RecStore) : Nat :=
  U.countP fun t => S t != T t

theorem storeDiff_write (U : List (Nat × (Nat × Nat))) (S T : RecStore)
    (w : (Nat × (Nat × Nat)) × Bool) :
    storeDiff U S (recWrite T w) ≤ storeDiff U S T + U.countP (fun t => decide (t = w.1)) := by
  unfold storeDiff
  induction U with
  | nil => simp
  | cons a U ih =>
    simp only [List.countP_cons]
    by_cases h : a = w.1
    · have hl : (if (S a != recWrite T w a) = true then 1 else 0) ≤ 1 := by split <;> omega
      have hr : (if decide (a = w.1) = true then 1 else 0) = 1 := by simp [h]
      have hm : 0 ≤ (if (S a != T a) = true then 1 else 0) := Nat.zero_le _
      omega
    · have e : recWrite T w a = T a := by simp [recWrite, h]
      have hr : (if decide (a = w.1) = true then 1 else 0) = 0 := by simp [h]
      rw [e]
      omega

theorem storeDiff_writes (U : List (Nat × (Nat × Nat))) (S : RecStore)
    (hU : ∀ t, U.countP (fun x => decide (x = t)) ≤ 1) :
    ∀ (ws : List ((Nat × (Nat × Nat)) × Bool)) (T : RecStore),
      storeDiff U S (recWrites T ws) ≤ storeDiff U S T + ws.length := by
  intro ws
  induction ws with
  | nil => intro T; simp [recWrites]
  | cons w ws ih =>
    intro T
    show storeDiff U S (recWrites (recWrite T w) ws) ≤ _
    have a := ih (recWrite T w)
    have b := storeDiff_write U S T w
    have c := hU w.1
    simp only [List.length_cons]
    omega

theorem storeDiff_self (U : List (Nat × (Nat × Nat))) (S : RecStore) : storeDiff U S S = 0 := by
  unfold storeDiff
  rw [List.countP_eq_zero]
  intro t _
  simp

/-- **Explicit-write lower bound.**  A sequence of single-incidence writes turning the store `S`
into `S'` (on a duplicate-free universe) has at least as many writes as incidences on which `S`
and `S'` differ. -/
theorem write_lower_bound (U : List (Nat × (Nat × Nat))) (S S' : RecStore)
    (hU : ∀ t, U.countP (fun x => decide (x = t)) ≤ 1)
    (ws : List ((Nat × (Nat × Nat)) × Bool)) (agree : ∀ t ∈ U, recWrites S ws t = S' t) :
    storeDiff U S S' ≤ ws.length := by
  have e : storeDiff U S S' = storeDiff U S (recWrites S ws) := by
    unfold storeDiff
    apply List.countP_congr
    intro t ht
    rw [agree t ht]
  rw [e]
  have := storeDiff_writes U S hU ws S
  rw [storeDiff_self] at this
  omega

theorem countP_prod_gen {α β : Type} (A : α → Bool) (B : β → Bool) (L1 : List α) (L2 : List β) :
    (L1.flatMap fun a => L2.map fun b => (a, b)).countP (fun p => A p.1 && B p.2) =
      L1.countP A * L2.countP B := by
  induction L1 with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map]
    have : (List.countP ((fun p : α × β => A p.1 && B p.2) ∘ fun b => (a, b)) L2) =
        if A a = true then L2.countP B else 0 := by
      by_cases ha : A a = true
      · rw [if_pos ha]
        apply List.countP_congr
        intro b _; simp [ha]
      · rw [if_neg ha, List.countP_eq_zero]
        intro b _; simp [ha]
    rw [this, List.countP_cons]
    by_cases ha : A a = true
    · simp [ha, Nat.add_mul]; omega
    · simp [ha]

theorem countP_eq_le_one_of_nodup {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (t : α) :
    L.countP (fun x => decide (x = t)) ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.countP_cons]
    by_cases h : a = t
    · subst h
      have : L.countP (fun x => decide (x = a)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp only [decide_eq_true_eq]
        intro e
        subst e
        exact hL.1 hx
      rw [this]
      simp
    · have := ih hL.2
      simp [h]
      omega

theorem incid_count_le (O verts : List Nat) (hO : O.Nodup) (hv : verts.Nodup)
    (t : Nat × (Nat × Nat)) : (incid O verts).countP (fun x => decide (x = t)) ≤ 1 := by
  have e1 : (incid O verts).countP (fun x => decide (x = t)) =
      (incid O verts).countP (fun x => decide (x.1 = t.1) && decide (x.2 = t.2)) := by
    apply List.countP_congr
    intro x _
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun ⟨a, b⟩ => Prod.ext a b⟩
  have e2 : (pairs verts).countP (fun p => decide (p = t.2)) =
      (pairs verts).countP (fun p => decide (p.1 = t.2.1) && decide (p.2 = t.2.2)) := by
    apply List.countP_congr
    intro x _
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun ⟨a, b⟩ => Prod.ext a b⟩
  rw [e1]
  unfold incid
  rw [countP_prod_gen (fun h => decide (h = t.1)) (fun p => decide (p = t.2))]
  have a := countP_eq_le_one_of_nodup O hO t.1
  have b : (pairs verts).countP (fun p => decide (p = t.2)) ≤ 1 := by
    rw [e2]
    unfold pairs
    rw [countP_pairs_prod (fun x => decide (x = t.2.1)) (fun x => decide (x = t.2.2))]
    have b1 := countP_eq_le_one_of_nodup verts hv t.2.1
    have b2 := countP_eq_le_one_of_nodup verts hv t.2.2
    exact Nat.le_trans (Nat.mul_le_mul b1 b2) (by decide)
  exact Nat.le_trans (Nat.mul_le_mul a b) (by decide)

theorem storeDiff_incid (O verts : List Nat) (S T : RecStore) :
    storeDiff (incid O verts) S T =
      (O.map fun h => (pairs verts).countP fun p => S (h, p) != T (h, p)).sum := by
  unfold storeDiff incid
  induction O with
  | nil => simp
  | cons a O ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map]
    rfl

theorem countP_bne_disjoint {α : Type} (L : List α) (A B : α → Bool)
    (h : ∀ x ∈ L, ¬ (A x = true ∧ B x = true)) :
    L.countP (fun x => A x != B x) = L.countP A + L.countP B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have ha := h a List.mem_cons_self
    cases hA : A a <;> cases hB : B a <;> simp_all <;> omega

theorem sum_map_add (L : List Nat) (f g : Nat → Nat) :
    (L.map fun h => f h + g h).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; omega

section
variable (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k)

include hd hk in
/-- **The record delta**: the pre- and post-state record sets are disjoint (sources `s_i` versus
`0`), so they differ on exactly `d·k² + d + k` incidences. -/
theorem churn_delta :
    storeDiff (incid (fO d k) (fverts d k)) (storeOf (Kpre d k hd hk)) (storeOf (Kpost d k hd hk)) =
      d * (k * k) + (d + k) := by
  rw [storeDiff_incid]
  have each : ∀ h ∈ fO d k,
      ((pairs (fverts d k)).countP fun p =>
        storeOf (Kpre d k hd hk) (h, p) != storeOf (Kpost d k hd hk) (h, p)) =
      recCount (Kpre d k hd hk) (fverts d k) h + recCount (Kpost d k hd hk) (fverts d k) h := by
    intro h hO
    unfold recCount storeOf
    apply countP_bne_disjoint
    intro p _ ⟨a, b⟩
    have pa : p ∈ (Kpre d k hd hk).ent h := of_decide_eq_true a
    have pb : p ∈ (Kpost d k hd hk).ent h := of_decide_eq_true b
    have s1 := churn_pre_source d k hd hk h hO p.1 p.2 pa
    have s2 := ((churn_post_ent d k hd hk h hO p.1 p.2).mp pb).2.2.2
    omega
  rw [List.map_congr_left each, sum_map_add]
  have pre := fam_recSize d k hd hk
  have post := churn_recSize_post d k hd hk
  unfold recSize at pre post
  rw [pre, post]

include hd hk in
/-- **Explicit-write lower bound on the family.**  Any maintenance of the record store by
single-incidence writes performs at least `d·k² + d + k` writes on this one insertion. -/
theorem churn_write_lower_bound (ws : List ((Nat × (Nat × Nat)) × Bool))
    (agree : ∀ t ∈ incid (fO d k) (fverts d k),
      recWrites (storeOf (Kpre d k hd hk)) ws t = storeOf (Kpost d k hd hk) t) :
    d * (k * k) + (d + k) ≤ ws.length := by
  have hO : (fO d k).Nodup := by
    unfold fO fverts List.Nodup
    rw [List.pairwise_reverse]
    exact (List.nodup_range).imp (fun h => Ne.symm h)
  have hv : (fverts d k).Nodup := by
    unfold fverts
    exact List.nodup_range
  have := write_lower_bound (incid (fO d k) (fverts d k)) _ _
    (incid_count_le (fO d k) (fverts d k) hO hv) ws agree
  rw [churn_delta d k hd hk] at this
  exact this

end

open Classical in
/-- Crude edge bound `m ≤ n²`. -/
theorem edgeCount_le_sq (C : NConf Nat) (verts : List Nat) :
    edgeCount C verts ≤ verts.length * verts.length := by
  unfold edgeCount
  refine Nat.le_trans List.countP_le_length ?_
  unfold pairs
  rw [List.length_flatMap]
  have : ∀ L : List Nat, (L.map fun a => (verts.map fun b => (a, b)).length).sum =
      L.length * verts.length := by
    intro L
    simp only [List.length_map]
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
      omega
  exact Nat.le_of_eq (this verts)

/-- **`Ω(n·m)` on the family** (at `d = k`): the delta, hence the number of explicit writes,
is at least `n·m / 64`. -/
theorem churn_omega_nm (k : Nat) (hk : 1 ≤ k) (ws : List ((Nat × (Nat × Nat)) × Bool))
    (agree : ∀ t ∈ incid (fO k k) (fverts k k),
      recWrites (storeOf (Kpre k k hk hk)) ws t = storeOf (Kpost k k hk hk) t) :
    (fverts k k).length * edgeCount (famConf k k hk hk) (fverts k k) ≤ 64 * ws.length := by
  have lb := churn_write_lower_bound k k hk hk ws agree
  have hm := edgeCount_le_sq (famConf k k hk hk) (fverts k k)
  have hn : (fverts k k).length = k + 2 * k + 1 := List.length_range
  have h4 : (fverts k k).length ≤ 4 * k := by omega
  have h1 := Nat.mul_le_mul_left (fverts k k).length hm
  have h2 := Nat.mul_le_mul h4 (Nat.mul_le_mul h4 h4)
  have e : 4 * k * (4 * k * (4 * k)) = 64 * (k * (k * k)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm k 4]
    omega
  have h3 : 64 * (k * (k * k)) ≤ 64 * ws.length := Nat.mul_le_mul_left 64 (by omega)
  omega

/-! ### The virtual-root reading

If the source branch is instead a separate component hanging from the virtual root (a
multi-source state: no real edge enters `s_1`), the insertion leaves no re-entry at all: the
manuscript's "the repair deletes them and the loops become reducible" holds exactly. -/

/-- Variant edges: no real edge from the root to the source branch. -/
def fEv (d k a b : Nat) : Prop := fE d k a b ∧ ¬ (a = 0 ∧ b = d + k + 1)

/-- Variant edges after inserting `(v_k, s_1)`. -/
def fE2v (d k a b : Nat) : Prop := fEv d k a b ∨ (a = d + k ∧ b = d + k + 1)

/-- Variant pre-state: the main tree `0 → h_* → v_*`, then the source chain as its own tree. -/
def hpre (d k : Nat) : Option Nat → Nat
  | none => 0
  | some u =>
    if u ≤ d + k then u + 2
    else if u ≤ d + 2 * k then d + k + 3 + u
    else 2 * d + 4 * k + 4 + 2 * (u - d - 2 * k - 1)

def hpost (d k : Nat) : Option Nat → Nat
  | none => 1
  | some u =>
    if u ≤ d + k then 2 * d + 2 * k + 3 - u
    else if u ≤ d + 2 * k then 3 * d + 5 * k + 4 - u
    else 2 * d + 4 * k + 4 + 2 * (u - d - 2 * k - 1) + 1

def hpar (d k : Nat) (u : Nat) : Option Nat :=
  if u = 0 then none
  else if u ≤ d + k then some (u - 1)
  else if u = d + k + 1 then none
  else if u ≤ d + 2 * k then some (u - 1)
  else none

section
variable (d k : Nat)

theorem h_valid (v : Option Nat) : hpre d k v < hpost d k v := by
  cases v with
  | none => simp [hpre, hpost]
  | some u => simp only [hpre, hpost]; splom

theorem h_pre_inj (a b : Option Nat) (h : hpre d k a = hpre d k b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [hpre]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [hpre]; splom
    | some b =>
      have : a = b := by revert h; simp only [hpre]; splom
      rw [this]

theorem h_post_inj (a b : Option Nat) (h : hpost d k a = hpost d k b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [hpost]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [hpost]; splom
    | some b =>
      have : a = b := by revert h; simp only [hpost]; splom
      rw [this]

theorem h_laminar (a b : Option Nat) :
    (hpre d k a ≤ hpre d k b ∧ hpost d k b ≤ hpost d k a) ∨
    (hpre d k b ≤ hpre d k a ∧ hpost d k a ≤ hpost d k b) ∨
    hpost d k a < hpre d k b ∨ hpost d k b < hpre d k a := by
  cases a with
  | none =>
    cases b with
    | none => simp [hpre, hpost]
    | some b => simp only [hpre, hpost]; splom
  | some a =>
    cases b with
    | none => simp only [hpre, hpost]; splom
    | some b => simp only [hpre, hpost]; splom

theorem h_events (a b : Option Nat) : hpre d k a ≠ hpost d k b := by
  cases a with
  | none =>
    cases b with
    | none => simp [hpre, hpost]
    | some b => simp only [hpre, hpost]; splom
  | some a =>
    cases b with
    | none => simp only [hpre, hpost]; splom
    | some b => simp only [hpre, hpost]; splom

theorem h_parent_strict (v : Nat) : hpre d k (hpar d k v) < hpre d k (some v) := by
  simp only [hpar]
  (repeat' split) <;> (simp only [hpre]; splom)

theorem h_root_left (v : Nat) : hpost d k none < hpre d k (some v) := by
  simp only [hpre, hpost]; splom

def HI (a b : Nat) : Prop :=
  hpre d k (some a) ≤ hpre d k (some b) ∧ hpost d k (some b) ≤ hpost d k (some a)

theorem h_step (b p : Nat) (h : hpar d k b = some p) : HI d k p b := by
  revert h
  simp only [hpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; unfold HI; simp only [hpre, hpost]; splom)
    | (intro h; cases h)

theorem h_up (a b p : Nat) (h : hpar d k b = some p) (ne : a ≠ b) (I : HI d k a b) : HI d k a p := by
  revert h I
  unfold HI
  simp only [hpar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [hpre, hpost] at I ⊢; revert I; splom)
    | (intro h I; cases h)

theorem h_root (a b : Nat) (h : hpar d k b = none) (I : HI d k a b) : a = b := by
  revert h I
  unfold HI
  simp only [hpar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [hpre, hpost] at I ⊢; revert I; splom)
    | (intro h; cases h)

theorem h_anc (a b : Nat) :
    Reach (parentEdge (hpar d k)) (some a) (some b) ↔
      hpre d k (some a) ≤ hpre d k (some b) ∧ hpost d k (some b) ≤ hpost d k (some a) := by
  show _ ↔ HI d k a b
  constructor
  · intro r
    have key : ∀ {c : Option Nat}, Reach (parentEdge (hpar d k)) (some a) c →
        ∃ q, c = some q ∧ HI d k a q := by
      intro c w
      induction w with
      | refl => exact ⟨a, rfl, Nat.le_refl _, Nat.le_refl _⟩
      | @tail p q _ e ih =>
        obtain ⟨p', rfl, I⟩ := ih
        obtain ⟨v, rfl, h⟩ := e
        have st := h_step d k v p' h
        exact ⟨v, rfl, Nat.le_trans I.1 st.1, Nat.le_trans st.2 I.2⟩
    obtain ⟨q, hq, I⟩ := key r
    have : q = b := (Option.some.inj hq).symm
    subst this
    exact I
  · intro I
    have main : ∀ n b, hpre d k (some b) = n → ∀ a, HI d k a b →
        Reach (parentEdge (hpar d k)) (some a) (some b) := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro b hn a I
        by_cases ab : a = b
        · subst ab; exact Reach.refl
        · cases hp : hpar d k b with
          | none => exact absurd (h_root d k a b hp I) ab
          | some p =>
            have up := h_up d k a b p hp ab I
            have lt : hpre d k (some p) < hpre d k (some b) := by
              have := h_parent_strict d k b
              rw [hp] at this
              exact this
            have rp := ih (hpre d k (some p)) (by omega) p rfl a up
            exact Reach.tail rp ⟨b, rfl, hp⟩
    exact main _ b rfl a I

def hJungle : NJungle Nat where
  parent := hpar d k
  pre := hpre d k
  post := hpost d k
  interval_valid := h_valid d k
  pre_injective := h_pre_inj d k
  post_injective := h_post_inj d k
  interval_laminar := h_laminar d k
  events_distinct := h_events d k
  parent_strict := h_parent_strict d k
  root_left := h_root_left d k
  ancestry_real := h_anc d k

theorem h_tree_edge (a b : Nat) (h : hpar d k b = some a) : fEv d k a b := by
  revert h
  simp only [hpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; unfold fEv fE; omega)
    | (intro h; cases h)

theorem h_edge_ok (hd : 1 ≤ d) (hk : 1 ≤ k) (x y : Nat) (e : fEv d k x y) :
    HI d k x y ∨ HI d k y x ∨ hpost d k (some y) < hpre d k (some x) := by
  unfold HI
  obtain ⟨e, _⟩ := e
  unfold fE at e
  rcases e with ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
    (simp only [hpre, hpost]; splom)

/-- The variant pre-state configuration. -/
def hConf (hd : 1 ≤ d) (hk : 1 ≤ k) : NConf Nat where
  edge := fEv d k
  jungle := hJungle d k
  real_tree_edges := fun a b h => h_tree_edge d k a b h
  dfs_valid := fun a b h => by
    rcases h with ⟨x, y, rfl, rfl, e⟩ | ⟨rfl, y, rfl, p⟩
    · rcases h_edge_ok d k hd hk x y e with i | i | c
      · exact Or.inl ((h_anc d k x y).mpr i)
      · exact Or.inr (Or.inl ((h_anc d k y x).mpr i))
      · exact Or.inr (Or.inr c)
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, p⟩)

theorem h_anc_char (hd : 1 ≤ d) (hk : 1 ≤ k) (h u : Nat) :
    (hConf d k hd hk).jungle.Anc h u ↔
      ((h ≤ d + k ∧ h ≤ u ∧ u ≤ d + k) ∨ (d + k < h ∧ h ≤ d + 2 * k ∧ h ≤ u ∧ u ≤ d + 2 * k) ∨
        (d + 2 * k < h ∧ u = h)) := by
  show (hJungle d k).Anc h u ↔ _
  rw [ancestor_iff_interval']
  show (hpre d k (some h) ≤ hpre d k (some u) ∧ hpost d k (some u) ≤ hpost d k (some h)) ↔ _
  simp only [hpre, hpost]
  splom

end

section
variable (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k)

include hk in
/-- Variant: the inserted edge is still forward-cross. -/
theorem churnv_forward_cross :
    (hConf d k hd hk).jungle.post (some (d + k)) < (hConf d k hd hk).jungle.pre (some (d + k + 1)) := by
  show hpost d k (some (d + k)) < hpre d k (some (d + k + 1))
  simp only [hpre, hpost]
  splom

/-- Variant: away from `s_1` the variant's parents are the family's. -/
theorem hpar_eq_fpar (v : Nat) (hv : v ≠ d + k + 1) : hpar d k v = fpar d k v := by
  simp only [hpar, fpar]
  splom2

/-- Inside edges of a subtree rooted above the nested headers increase the vertex number. -/
theorem h_inside_mono (h a b : Nat) (hh : d < h) (e : fEv d k a b)
    (ha : (hConf d k hd hk).jungle.Anc h a) (hb : (hConf d k hd hk).jungle.Anc h b) : a ≤ b := by
  rw [h_anc_char d k hd hk] at ha hb
  obtain ⟨e, _⟩ := e
  unfold fE at e
  omega

theorem h_reach_mono (h : Nat) (hh : d < h) {u x : Nat}
    (r : Reach (inside (hConf d k hd hk).edge ((hConf d k hd hk).jungle.Anc h)) u x) : u ≤ x := by
  induction r with
  | refl => exact Nat.le_refl _
  | @tail b c _ e ih =>
    exact Nat.le_trans ih (h_inside_mono d k hd hk h b c hh e.2.2 e.1 e.2.1)

include hk in
/-- **Variant pre-state records**: exactly the `d·k²` triples `(h_ℓ, v_j, s_i)`. -/
theorem churnv_pre_records (h w u : Nat) :
    (u ≠ h ∧ LocalBody (hConf d k hd hk).edge ((hConf d k hd hk).jungle.Anc h) h u ∧
      (hConf d k hd hk).edge w u ∧ ¬ (hConf d k hd hk).jungle.Anc h w) ↔
    (1 ≤ h ∧ h ≤ d ∧ d < u ∧ u ≤ d + k ∧ d + k < w ∧ w ≤ d + 2 * k) := by
  constructor
  · rintro ⟨ne, lb, e, nw⟩
    have hu := (h_anc_char d k hd hk h u).mp lb.1
    have hw : ¬ ((h ≤ d + k ∧ h ≤ w ∧ w ≤ d + k) ∨
        (d + k < h ∧ h ≤ d + 2 * k ∧ h ≤ w ∧ w ≤ d + 2 * k) ∨ (d + 2 * k < h ∧ w = h)) :=
      fun c => nw ((h_anc_char d k hd hk h w).mpr c)
    have e' : fEv d k w u := e
    by_cases h0 : h = 0
    · -- nothing reaches the root: it has no incoming edge
      subst h0
      have : u = 0 := by
        cases lb.2 with
        | refl => rfl
        | tail _ f =>
          have f' : fEv d k _ 0 := f.2.2
          unfold fEv fE at f'
          omega
      exact absurd this ne
    · by_cases hh : d < h
      · have := h_reach_mono d k hd hk h hh lb.2
        omega
      · unfold fEv fE at e'
        omega
  · rintro ⟨h1, h2, u1, u2, w1, w2⟩
    have anc : ∀ z, (hConf d k hd hk).jungle.Anc h z ↔ fP d k h z := by
      intro z
      rw [h_anc_char d k hd hk]
      unfold fP
      omega
    refine ⟨by omega, ⟨(anc u).mpr ⟨by omega, u2⟩, ?_⟩, ⟨Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨w1, w2, u1, u2⟩))))), by omega⟩, fun a => by have := (anc w).mp a; unfold fP at this; omega⟩
    have r := fam_reach d k h u h1 h2 u1 u2
    refine reach_mono ?_ r
    intro a b ⟨pa, pb, e⟩
    refine ⟨(anc a).mpr pa, (anc b).mpr pb, e, ?_⟩
    unfold fP at pa
    omega

include hk in
theorem h_edgeIn (a b : Nat) (e : (hConf d k hd hk).edge a b) : a ∈ fverts d k ∧ b ∈ fverts d k := by
  unfold fverts
  simp only [List.mem_range]
  have e' : fEv d k a b := e
  unfold fEv fE at e'
  omega

include hk in
theorem h_parentIn (y p : Nat) (_ : y ∈ fverts d k)
    (h : (hConf d k hd hk).jungle.parent y = some p) : p ∈ fverts d k :=
  (h_edgeIn d k hd hk p y (h_tree_edge d k p y h)).1

theorem h_sort : (fO d k).Pairwise
    (fun a b => (hConf d k hd hk).jungle.pre (some b) < (hConf d k hd hk).jungle.pre (some a)) := by
  unfold fO fverts
  rw [List.pairwise_reverse]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range)
  intro a b ha hb lt
  show hpre d k (some a) < hpre d k (some b)
  simp only [hpre]
  splom

/-- The variant pre-state collapse. -/
noncomputable abbrev KpreV : CState := KK (hConf d k hd hk) (fverts d k) (fO d k)

include hk in
theorem churnv_pre_ent (h : Nat) (hO : h ∈ fO d k) (w u : Nat) :
    (w, u) ∈ (KpreV d k hd hk).ent h ↔
      (1 ≤ h ∧ h ≤ d ∧ d < u ∧ u ≤ d + k ∧ d + k < w ∧ w ≤ d + 2 * k) := by
  rw [← churnv_pre_records d k hd hk h w u]
  exact (records_exact (hConf d k hd hk) (fverts d k) (h_edgeIn d k hd hk) (h_parentIn d k hd hk)
    (fam_memO d k) (h_sort d k hd hk) hO).1 w u

open Classical in
include hk in
theorem churnv_recCount_pre (h : Nat) (hv : h ≤ d + 2 * k) :
    recCount (KpreV d k hd hk) (fverts d k) h = if 1 ≤ h ∧ h ≤ d then k * k else 0 := by
  have hO : h ∈ fO d k := (fam_memO d k h).mpr (by simp [fverts]; omega)
  have ent := churnv_pre_ent d k hd hk h hO
  unfold recCount
  by_cases c : 1 ≤ h ∧ h ≤ d
  · rw [if_pos c]
    have eq : (pairs (fverts d k)).countP (fun p => decide (p ∈ (KpreV d k hd hk).ent h)) =
        (pairs (fverts d k)).countP
          (fun p => decide (d + k < p.1 ∧ p.1 ≤ d + 2 * k) && decide (d < p.2 ∧ p.2 ≤ d + k)) := by
      apply List.countP_congr
      intro p _
      have key : p ∈ (KpreV d k hd hk).ent h ↔
          (d + k < p.1 ∧ p.1 ≤ d + 2 * k) ∧ (d < p.2 ∧ p.2 ≤ d + k) := by
        rw [show p = (p.1, p.2) from rfl, ent p.1 p.2]
        omega
      simp only [decide_eq_true_eq, Bool.and_eq_true, key]
    rw [eq]
    unfold pairs
    rw [countP_pairs_prod (fun x => decide (d + k < x ∧ x ≤ d + 2 * k))
      (fun x => decide (d < x ∧ x ≤ d + k))]
    unfold fverts
    rw [countP_range_interval (d + k) (d + 2 * k), countP_range_interval d (d + k)]
    have a1 : min (d + 2 * k + 1) (d + 2 * k + 1) - min (d + 2 * k + 1) (d + k + 1) = k := by omega
    have a2 : min (d + 2 * k + 1) (d + k + 1) - min (d + 2 * k + 1) (d + 1) = k := by omega
    rw [a1, a2]
  · rw [if_neg c]
    rw [List.countP_eq_zero]
    intro p _ m
    have m' : p ∈ (KpreV d k hd hk).ent h := of_decide_eq_true m
    rw [show p = (p.1, p.2) from rfl, ent p.1 p.2] at m'
    exact c ⟨m'.1, m'.2.1⟩

include hk in
/-- **Variant `R` before the insertion is `d·k²`.** -/
theorem churnv_recSize_pre :
    recSize (KpreV d k hd hk) (fverts d k) (fO d k) = d * (k * k) := by
  unfold recSize fO
  rw [List.map_reverse, List.sum_reverse]
  have each : ∀ h ∈ fverts d k,
      recCount (KpreV d k hd hk) (fverts d k) h = (if 1 ≤ h ∧ h ≤ d then k * k else 0) := by
    intro h hm
    have hv : h ≤ d + 2 * k := by simp [fverts] at hm; omega
    exact churnv_recCount_pre d k hd hk h hv
  rw [List.map_congr_left each]
  unfold fverts
  rw [sum_range_ite d (k * k) (d + 2 * k + 1)]
  have a1 : min (d + 2 * k + 1) (d + 1) - min (d + 2 * k + 1) 1 = d := by omega
  rw [a1]

theorem gv_tree_edge (a b : Nat) (h : gpar d k b = some a) : fE2v d k a b := by
  revert h
  simp only [gpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; unfold fE2v fEv fE; omega)
    | (intro h; cases h)

/-- The variant post-state: the same chain jungle, without the root edge into the sources. -/
def gvConf : NConf Nat where
  edge := fE2v d k
  jungle := gJungle d k
  real_tree_edges := fun a b h => gv_tree_edge d k a b h
  dfs_valid := fun a b h => by
    rcases h with ⟨x, y, rfl, rfl, e⟩ | ⟨rfl, y, rfl, p⟩
    · have e2 : fE2 d k x y := by
        rcases e with ⟨e, _⟩ | e
        · exact Or.inl e
        · exact Or.inr e
      rcases g_edge_ok d k hd hk x y e2 with i | i | c
      · exact Or.inl ((g_anc d k x y).mpr i)
      · exact Or.inr (Or.inl ((g_anc d k y x).mpr i))
      · exact Or.inr (Or.inr c)
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, p⟩)

/-- **Variant post-state: no records at all.**  Every record of the variant would be one of the
full family, whose only post-state records use the absent root edge `0 → s_1`. -/
theorem churnv_post_no_records (h w u : Nat) :
    ¬ (u ≠ h ∧ LocalBody (gvConf d k hd hk).edge ((gvConf d k hd hk).jungle.Anc h) h u ∧
      (gvConf d k hd hk).edge w u ∧ ¬ (gvConf d k hd hk).jungle.Anc h w) := by
  rintro ⟨ne, lb, e, nw⟩
  have sub : ∀ a b, fE2v d k a b → fE2 d k a b := by
    intro a b e
    rcases e with ⟨e, _⟩ | e
    · exact Or.inl e
    · exact Or.inr e
  have lb' : LocalBody (gConf d k hd hk).edge ((gConf d k hd hk).jungle.Anc h) h u :=
    ⟨lb.1, reach_mono (fun a b ⟨pa, pb, e⟩ => ⟨pa, pb, sub a b e⟩) lb.2⟩
  have := (churn_post_records d k hd hk h w u).mp ⟨ne, lb', sub w u e, nw⟩
  obtain ⟨_, _, rfl, rfl⟩ := this
  rcases (e : fE2v d k 0 (d + k + 1)) with ⟨_, n⟩ | ⟨a, _⟩
  · exact n ⟨rfl, rfl⟩
  · omega

theorem gv_edgeIn (a b : Nat) (e : (gvConf d k hd hk).edge a b) : a ∈ fverts d k ∧ b ∈ fverts d k := by
  unfold fverts
  simp only [List.mem_range]
  have e' : fE2v d k a b := e
  unfold fE2v fEv fE at e'
  omega

theorem gv_parentIn (y p : Nat) (_ : y ∈ fverts d k)
    (h : (gvConf d k hd hk).jungle.parent y = some p) : p ∈ fverts d k :=
  (gv_edgeIn d k hd hk p y (gv_tree_edge d k p y h)).1

/-- The variant post-state collapse. -/
noncomputable abbrev KpostV : CState := KK (gvConf d k hd hk) (fverts d k) (fO d k)

theorem churnv_post_ent (h : Nat) (hO : h ∈ fO d k) : (KpostV d k hd hk).ent h = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p m
  have r := ((records_exact (gvConf d k hd hk) (fverts d k) (gv_edgeIn d k hd hk)
    (gv_parentIn d k hd hk) (fam_memO d k) (g_sort d k hd hk) hO).1 p.1 p.2).mp m
  exact churnv_post_no_records d k hd hk h p.1 p.2 r

/-- **Variant: the loops become reducible** -- no stage of the post-state is irreducible. -/
theorem churnv_post_reducible (h : Nat) (hO : h ∈ fO d k) :
    (KpostV d k hd hk).typ h ≠ .irreducible := by
  rw [Ne, collapse_typ_irreducible_iff_ent]
  exact fun n => n (churnv_post_ent d k hd hk h hO)

/-- **Variant: the loops become reducible**, positively: every `h_ℓ` and `v_j` still heads a loop
(`s_1` returns to it inside its subtree) and its type is `REDUCIBLE`. -/
theorem churnv_post_headers_reducible (h : Nat) (h1 : 1 ≤ h) (h2 : h ≤ d + k) :
    (KpostV d k hd hk).typ h = .reducible := by
  have hO : h ∈ fO d k := (fam_memO d k h).mpr (by simp [fverts]; omega)
  obtain ⟨done, R', eq⟩ := List.append_of_mem hO
  have inT : ∀ z, h ≤ z → z ≤ d + 2 * k → (gvConf d k hd hk).jungle.Anc h z := fun z a b =>
    (g_anc_char d k hd hk h z).mpr (Or.inl ⟨by omega, a, b⟩)
  have body : LocalBody (gvConf d k hd hk).edge ((gvConf d k hd hk).jungle.Anc h) h (d + k + 1) := by
    refine ⟨inT _ (by omega) (by omega), ?_⟩
    have sv : ∀ j, d < j → j ≤ d + k → fE2v d k (d + k + 1) j := fun j a b =>
      Or.inl ⟨by unfold fE; omega, by omega⟩
    by_cases hh : h ≤ d
    · have e1 : inside (gvConf d k hd hk).edge ((gvConf d k hd hk).jungle.Anc h) (d + k + 1) (d + k) :=
        ⟨inT _ (by omega) (by omega), inT _ (by omega) (by omega), sv _ (by omega) (Nat.le_refl _)⟩
      have e2 : inside (gvConf d k hd hk).edge ((gvConf d k hd hk).jungle.Anc h) (d + k) h :=
        ⟨inT _ (by omega) (by omega), inT _ (Nat.le_refl _) (by omega),
          Or.inl ⟨by unfold fE; omega, by omega⟩⟩
      exact Reach.tail (Reach.tail Reach.refl e1) e2
    · have e1 : inside (gvConf d k hd hk).edge ((gvConf d k hd hk).jungle.Anc h) (d + k + 1) h :=
        ⟨inT _ (by omega) (by omega), inT _ (Nat.le_refl _) (by omega), sv _ (by omega) h2⟩
      exact Reach.tail Reach.refl e1
  have hdr := (header_iff_configuration (gvConf d k hd hk) (fverts d k) (gv_edgeIn d k hd hk)
    (gv_parentIn d k hd hk) (fam_memO d k) (g_sort d k hd hk) eq).mpr ⟨d + k + 1, by omega, body⟩
  rcases hdr with r | i
  · exact r
  · exact absurd i (churnv_post_reducible d k hd hk h hO)

theorem churnv_recSize_post : recSize (KpostV d k hd hk) (fverts d k) (fO d k) = 0 := by
  unfold recSize
  have each : ∀ h ∈ fO d k, recCount (KpostV d k hd hk) (fverts d k) h = 0 := by
    intro h hO
    unfold recCount
    rw [List.countP_eq_zero]
    intro p _ m
    have m' : p ∈ (KpostV d k hd hk).ent h := of_decide_eq_true m
    rw [churnv_post_ent d k hd hk h hO] at m'
    cases m'
  rw [List.map_congr_left each]
  generalize fO d k = L
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]

/-- **Variant record delta**: all `d·k²` records are deleted and none are created. -/
theorem churnv_delta :
    storeDiff (incid (fO d k) (fverts d k)) (storeOf (KpreV d k hd hk)) (storeOf (KpostV d k hd hk)) =
      d * (k * k) := by
  rw [storeDiff_incid]
  have each : ∀ h ∈ fO d k,
      ((pairs (fverts d k)).countP fun p =>
        storeOf (KpreV d k hd hk) (h, p) != storeOf (KpostV d k hd hk) (h, p)) =
      recCount (KpreV d k hd hk) (fverts d k) h + recCount (KpostV d k hd hk) (fverts d k) h := by
    intro h hO
    unfold recCount storeOf
    apply countP_bne_disjoint
    intro p _ ⟨_, b⟩
    have pb : p ∈ (KpostV d k hd hk).ent h := of_decide_eq_true b
    rw [churnv_post_ent d k hd hk h hO] at pb
    cases pb
  rw [List.map_congr_left each, sum_map_add]
  have pre := churnv_recSize_pre d k hd hk
  have post := churnv_recSize_post d k hd hk
  unfold recSize at pre post
  rw [pre, post, Nat.add_zero]

/-- **Variant explicit-write lower bound**: at least `d·k²` single-incidence writes. -/
theorem churnv_write_lower_bound (ws : List ((Nat × (Nat × Nat)) × Bool))
    (agree : ∀ t ∈ incid (fO d k) (fverts d k),
      recWrites (storeOf (KpreV d k hd hk)) ws t = storeOf (KpostV d k hd hk) t) :
    d * (k * k) ≤ ws.length := by
  have hO : (fO d k).Nodup := by
    unfold fO fverts List.Nodup
    rw [List.pairwise_reverse]
    exact (List.nodup_range).imp (fun h => Ne.symm h)
  have hv : (fverts d k).Nodup := by
    unfold fverts
    exact List.nodup_range
  have := write_lower_bound (incid (fO d k) (fverts d k)) _ _
    (incid_count_le (fO d k) (fverts d k) hO hv) ws agree
  rw [churnv_delta d k hd hk] at this
  exact this

include hd hk in
/-- The variant's rehang is forced too: its pre-state parents agree with the family's away from
`s_1`, so `churn_parent_forced` applies verbatim. -/
theorem churnv_parent_forced (C' : NConf Nat)
    (hE : ∀ a b, C'.edge a b → fE2v d k a b)
    (adopt : C'.jungle.parent (d + k + 1) = some (d + k))
    (keep : ∀ v, ¬ C'.jungle.Anc (d + k + 1) v → C'.jungle.parent v = hpar d k v) :
    ∀ v, C'.jungle.parent v = gpar d k v := by
  refine churn_parent_forced d k hd hk C' ?_ adopt ?_
  · intro a b e
    rcases hE a b e with ⟨e, _⟩ | e
    · exact Or.inl e
    · exact Or.inr e
  · intro v hv nA
    rw [keep v nA, hpar_eq_fpar d k v hv]

end

/-- **`Ω(n·m)` in the virtual-root reading** (at `d = k`). -/
theorem churnv_omega_nm (k : Nat) (hk : 1 ≤ k) (ws : List ((Nat × (Nat × Nat)) × Bool))
    (agree : ∀ t ∈ incid (fO k k) (fverts k k),
      recWrites (storeOf (KpreV k k hk hk)) ws t = storeOf (KpostV k k hk hk) t) :
    (fverts k k).length * edgeCount (hConf k k hk hk) (fverts k k) ≤ 64 * ws.length := by
  have lb := churnv_write_lower_bound k k hk hk ws agree
  have hm := edgeCount_le_sq (hConf k k hk hk) (fverts k k)
  have hn : (fverts k k).length = k + 2 * k + 1 := List.length_range
  have h4 : (fverts k k).length ≤ 4 * k := by omega
  have h1 := Nat.mul_le_mul_left (fverts k k).length hm
  have h2 := Nat.mul_le_mul h4 (Nat.mul_le_mul h4 h4)
  have e : 4 * k * (4 * k * (4 * k)) = 64 * (k * (k * k)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm k 4]
    omega
  have h3 : 64 * (k * (k * k)) ≤ 64 * ws.length := Nat.mul_le_mul_left 64 lb
  omega

end LNF.Irreducible
