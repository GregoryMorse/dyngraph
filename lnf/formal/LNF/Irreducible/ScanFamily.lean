module

import LNF.Irreducible.SpaceJungle
import LNF.Irreducible.ForestInvariants
public import LNF.Irreducible.Phase1Collect
import LNF.Irreducible.Candint
import LNF.Irreducible.PrefixFacts

public section

/-! The dead-code-elimination adversary of the scan ablation (`irred:inline:scan_ablation`).

The benchmark family (`lnf_bench.py`, `bench_leaf_removal`, labels shifted down by one): root `0`,
the irreducible region `0 → 1 → 2 → 3 → 2` with the second entry `1 → 3` (loop `{2,3}` headed by
`2`, re-entered from `1`), and a star of `n` leaves `0 → 4, …, 0 → n+3`.  The update deletes the
tree edge of the last leaf `L = n+3`.  One parametric jungle `sJ m` serves both states: leaves
`4..m` hang below `0` and every larger natural is an isolated extra root, so the pre-state is
`m = n+3` and the post-state, in which `L` has become an isolated root, is `m = n+2`.

The repair locus is the virtual root (`s_top`, forced by `s_top_unique`).  The full scan of
`T'(top)` touches all `n+4` vertices (`s_full_count`), the reduced scan `moved ∪ dom loopEntries`
exactly two, `L` and the header `2` (`s_reduced_count`), and both collect exactly the header `2`
(`s_full_collects`, `s_reduced_collects`). -/

set_option autoImplicit false

/-- `splom`, also closing goals between `some` values. -/
macro "splomO" : tactic =>
  `(tactic| ((repeat' split) <;>
    first
    | omega
    | (simp only [Option.some.injEq]; omega)
    | (simp at *; done)
    | (simp at *; omega)))

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

@[expose] def spre (m : Nat) : Option Nat → Nat
  | none => 0
  | some u => if u ≤ 3 then u + 2 else if u ≤ m then 2 * u + 1 else 2 * u + 2

@[expose] def spost (m : Nat) : Option Nat → Nat
  | none => 1
  | some u =>
    if u = 0 then 2 * m + 3 else if u ≤ 3 then 9 - u else if u ≤ m then 2 * u + 2 else 2 * u + 3

@[expose] def spar (m : Nat) (u : Nat) : Option Nat :=
  if u = 0 then none else if u ≤ 3 then some (u - 1) else if u ≤ m then some 0 else none

/-- The edges: the region `0 → 1 → 2 ⇄ 3`, `1 → 3`, and the star `0 → 4..m`. -/
@[expose] def sE (m : Nat) (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
    (a = 0 ∧ 4 ≤ b ∧ b ≤ m)

section
variable (m : Nat) (hm : 3 ≤ m)

include hm in
theorem s_valid (v : Option Nat) : spre m v < spost m v := by
  cases v with
  | none => simp [spre, spost]
  | some u => simp only [spre, spost]; splom

include hm in
theorem s_pre_inj (a b : Option Nat) (h : spre m a = spre m b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [spre]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [spre]; splom
    | some b =>
      have : a = b := by revert h; simp only [spre]; splom
      rw [this]

include hm in
theorem s_post_inj (a b : Option Nat) (h : spost m a = spost m b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [spost]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [spost]; splom
    | some b =>
      have : a = b := by revert h; simp only [spost]; splom
      rw [this]

include hm in
theorem s_laminar (a b : Option Nat) :
    (spre m a ≤ spre m b ∧ spost m b ≤ spost m a) ∨
    (spre m b ≤ spre m a ∧ spost m a ≤ spost m b) ∨
    spost m a < spre m b ∨ spost m b < spre m a := by
  cases a with
  | none =>
    cases b with
    | none => simp [spre, spost]
    | some b => simp only [spre, spost]; splom
  | some a =>
    cases b with
    | none => simp only [spre, spost]; splom
    | some b => simp only [spre, spost]; splom

include hm in
theorem s_events (a b : Option Nat) : spre m a ≠ spost m b := by
  cases a with
  | none =>
    cases b with
    | none => simp [spre, spost]
    | some b => simp only [spre, spost]; splom
  | some a =>
    cases b with
    | none => simp only [spre, spost]; splom
    | some b => simp only [spre, spost]; splom

include hm in
theorem s_parent_strict (v : Nat) : spre m (spar m v) < spre m (some v) := by
  simp only [spar]
  (repeat' split) <;> (simp only [spre]; splom)

include hm in
theorem s_root_left (v : Nat) : spost m none < spre m (some v) := by
  simp only [spre, spost]; splom

include hm in
theorem s_step (b p : Nat) (h : spar m b = some p) :
    spre m (some p) ≤ spre m (some b) ∧ spost m (some b) ≤ spost m (some p) := by
  revert h
  simp only [spar]
  (repeat' split) <;>
    first
    | (intro h; cases h; simp only [spre, spost]; splom)
    | (intro h; cases h)

include hm in
theorem s_up (a b p : Nat) (h : spar m b = some p) (ne : a ≠ b)
    (I : spre m (some a) ≤ spre m (some b) ∧ spost m (some b) ≤ spost m (some a)) :
    spre m (some a) ≤ spre m (some p) ∧ spost m (some p) ≤ spost m (some a) := by
  revert h I
  simp only [spar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [spre, spost] at I ⊢; revert I; splom)
    | (intro h I; cases h)

include hm in
theorem s_root (a b : Nat) (h : spar m b = none)
    (I : spre m (some a) ≤ spre m (some b) ∧ spost m (some b) ≤ spost m (some a)) :
    a = b := by
  revert h I
  simp only [spar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [spre, spost] at I ⊢; revert I; splom)
    | (intro h; cases h)

/-- Interval containment among real vertices. -/
@[expose] def SI (m a b : Nat) : Prop :=
  spre m (some a) ≤ spre m (some b) ∧ spost m (some b) ≤ spost m (some a)

include hm in
theorem s_anc (a b : Nat) :
    Reach (parentEdge (spar m)) (some a) (some b) ↔ SI m a b := by
  constructor
  · intro r
    have key : ∀ {c : Option Nat}, Reach (parentEdge (spar m)) (some a) c →
        ∃ q, c = some q ∧ SI m a q := by
      intro c w
      induction w with
      | refl => exact ⟨a, rfl, Nat.le_refl _, Nat.le_refl _⟩
      | @tail p q _ e ih =>
        obtain ⟨p', rfl, I⟩ := ih
        obtain ⟨v, rfl, h⟩ := e
        have st := s_step m hm v p' h
        exact ⟨v, rfl, Nat.le_trans I.1 st.1, Nat.le_trans st.2 I.2⟩
    obtain ⟨q, hq, I⟩ := key r
    have : q = b := (Option.some.inj hq).symm
    subst this
    exact I
  · intro I
    have main : ∀ n b, spre m (some b) = n → ∀ a, SI m a b →
        Reach (parentEdge (spar m)) (some a) (some b) := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro b hn a I
        by_cases ab : a = b
        · subst ab; exact Reach.refl
        · cases hp : spar m b with
          | none => exact absurd (s_root m hm a b hp I) ab
          | some p =>
            have up := s_up m hm a b p hp ab I
            have lt : spre m (some p) < spre m (some b) := by
              have := s_parent_strict m hm b
              rw [hp] at this
              exact this
            have rp := ih (spre m (some p)) (by omega) p rfl a up
            exact Reach.tail rp ⟨b, rfl, hp⟩
    exact main _ b rfl a I

/-- The family jungle. -/
@[expose] def sJ (m : Nat) (hm : 3 ≤ m) : NJungle Nat where
  parent := spar m
  pre := spre m
  post := spost m
  interval_valid := s_valid m hm
  pre_injective := s_pre_inj m hm
  post_injective := s_post_inj m hm
  interval_laminar := s_laminar m hm
  events_distinct := s_events m hm
  parent_strict := s_parent_strict m hm
  root_left := s_root_left m hm
  ancestry_real := s_anc m hm

include hm in
theorem s_tree_edge (a b : Nat) (h : spar m b = some a) : sE m a b := by
  revert h
  simp only [spar]
  (repeat' split) <;>
    first
    | (intro h; cases h; unfold sE; omega)
    | (intro h; cases h)

include hm in
theorem s_edge_ok (x y : Nat) (e : sE m x y) :
    SI m x y ∨ SI m y x ∨ spost m (some y) < spre m (some x) := by
  unfold SI
  unfold sE at e
  simp only [spre, spost]
  revert e
  splom

/-- The family configuration. -/
@[expose] def sConf (m : Nat) (hm : 3 ≤ m) : NConf Nat where
  edge := sE m
  jungle := sJ m hm
  real_tree_edges := fun a b h => s_tree_edge m hm a b h
  dfs_valid := fun a b h => by
    rcases h with ⟨x, y, rfl, rfl, e⟩ | ⟨rfl, y, rfl, p⟩
    · rcases s_edge_ok m hm x y e with i | i | c
      · exact Or.inl ((s_anc m hm x y).mpr i)
      · exact Or.inr (Or.inl ((s_anc m hm y x).mpr i))
      · exact Or.inr (Or.inr c)
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, p⟩)

theorem s_anc_char (h u : Nat) :
    (sConf m hm).jungle.Anc h u ↔
      (h = 0 ∧ u ≤ m) ∨ (1 ≤ h ∧ h ≤ 3 ∧ h ≤ u ∧ u ≤ 3) ∨ (4 ≤ h ∧ u = h) := by
  show (sJ m hm).Anc h u ↔ _
  rw [ancestor_iff_interval']
  show (spre m (some h) ≤ spre m (some u) ∧ spost m (some u) ≤ spost m (some h)) ↔ _
  simp only [spre, spost]
  splom

/-- The only loop body: `3` in the loop of `2`. -/
theorem s_lb (h u : Nat) (ne : u ≠ h) :
    LocalBody (sConf m hm).edge ((sConf m hm).jungle.Anc h) h u ↔ h = 2 ∧ u = 3 := by
  constructor
  · rintro ⟨pu, r⟩
    cases r with
    | refl => exact absurd rfl ne
    | tail _ e =>
      obtain ⟨pw, _, ewh⟩ := e
      have e' : sE m _ h := ewh
      rw [s_anc_char m hm] at pw pu
      unfold sE at e'
      omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨(s_anc_char m hm 2 3).mpr (by omega), Reach.tail Reach.refl ⟨?_, ?_, ?_⟩⟩
    · exact (s_anc_char m hm 2 3).mpr (by omega)
    · exact (s_anc_char m hm 2 2).mpr (by omega)
    · show sE m 3 2
      unfold sE
      omega

/-- The only record: the re-entry `1 → 3` into the loop of `2`. -/
theorem s_records (h w u : Nat) :
    (u ≠ h ∧ LocalBody (sConf m hm).edge ((sConf m hm).jungle.Anc h) h u ∧ (sConf m hm).edge w u ∧
      ¬ (sConf m hm).jungle.Anc h w) ↔ (h = 2 ∧ u = 3 ∧ w = 1) := by
  constructor
  · rintro ⟨ne, lb, e, nw⟩
    obtain ⟨rfl, rfl⟩ := (s_lb m hm h u ne).mp lb
    have e' : sE m w 3 := e
    rw [s_anc_char m hm] at nw
    unfold sE at e'
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by omega, (s_lb m hm 2 3 (by omega)).mpr ⟨rfl, rfl⟩, ?_, ?_⟩
    · show sE m 1 3
      unfold sE
      omega
    · rw [s_anc_char m hm]
      omega

/-! ### The collapse of the family -/

@[expose] def sverts (n : Nat) : List Nat := List.range (n + 4)

@[expose] def sO (n : Nat) : List Nat := (sverts n).reverse

variable (n : Nat) (hmn : m ≤ n + 3)

include hmn in
theorem s_edgeIn (a b : Nat) (e : (sConf m hm).edge a b) : a ∈ sverts n ∧ b ∈ sverts n := by
  have e' : sE m a b := e
  unfold sverts
  simp only [List.mem_range]
  unfold sE at e'
  omega

include hmn in
theorem s_parentIn (y p : Nat) (_ : y ∈ sverts n) (h : (sConf m hm).jungle.parent y = some p) :
    p ∈ sverts n :=
  (s_edgeIn m hm n hmn p y ((sConf m hm).real_tree_edges p y h)).1

theorem s_memO (v : Nat) : v ∈ sO n ↔ v ∈ sverts n := by
  unfold sO; simp

theorem s_sort : (sO n).Pairwise
    (fun a b => (sConf m hm).jungle.pre (some b) < (sConf m hm).jungle.pre (some a)) := by
  unfold sO sverts
  rw [List.pairwise_reverse]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range)
  intro a b _ _ lt
  show spre m (some a) < spre m (some b)
  simp only [spre]
  splom

include hmn in
/-- The records of the collapse. -/
theorem s_ent_mem (k w v : Nat) :
    (w, v) ∈ (KK (sConf m hm) (sverts n) (sO n)).ent k ↔ (k = 2 ∧ v = 3 ∧ w = 1) := by
  by_cases kO : k ∈ sO n
  · rw [(records_exact (sConf m hm) (sverts n) (s_edgeIn m hm n hmn) (s_parentIn m hm n hmn)
      (s_memO n) (s_sort m hm n) kO).1 w v]
    exact s_records m hm k w v
  · rw [collapse_ent_outside (Flow.ofConfiguration (sConf m hm) (sverts n)) (sO n) k kO]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨rfl, -, -⟩
    exact kO ((s_memO n 2).mpr (by simp [sverts]))

include hmn in
theorem s_ent (k : Nat) : (KK (sConf m hm) (sverts n) (sO n)).ent k ≠ [] ↔ k = 2 := by
  constructor
  · intro ne
    obtain ⟨⟨w, v⟩, mem⟩ := List.exists_mem_of_ne_nil _ ne
    exact ((s_ent_mem m hm n hmn k w v).mp mem).1
  · rintro rfl
    exact List.ne_nil_of_mem ((s_ent_mem m hm n hmn 2 1 3).mpr ⟨rfl, rfl, rfl⟩)

include hmn in
/-- The only header link: `3 → 2`. -/
theorem s_hdr (k p : Nat) (e : (KK (sConf m hm) (sverts n) (sO n)).hdr k = some p) :
    k = 3 ∧ p = 2 := by
  have edgeIn := s_edgeIn m hm n hmn
  have parentIn := s_parentIn m hm n hmn
  have good := ofConfiguration_good (sConf m hm) (sverts n) edgeIn parentIn
  have kO := collapse_hdr_mem good (s_memO n) (s_sort m hm n) e
  have lam := (laminarity (sConf m hm) (sverts n) edgeIn parentIn (s_memO n) (s_sort m hm n)).1 k p e
  have ch : Chain (KK (sConf m hm) (sverts n) (sO n)) k p := Chain.step e (Chain.refl p)
  have lb := (transitive_body_configuration (sConf m hm) (sverts n) edgeIn parentIn (s_memO n)
    (s_sort m hm n) lam.2.2 kO).mp ch
  obtain ⟨h1, h2⟩ := (s_lb m hm p k (Ne.symm lam.2.1)).mp lb
  exact ⟨h2, h1⟩

end

/-! ### The update and the two scans -/

/-- The pre-state: all `n` leaves attached. -/
abbrev sPre (n : Nat) : NConf Nat := sConf (n + 3) (Nat.le_add_left 3 n)

/-- The post-state: the last leaf `n+3` detached. -/
abbrev sPost (n : Nat) (hn : 1 ≤ n) : NConf Nat := sConf (n + 2) (by omega)

/-- The pre-state collapse. -/
noncomputable abbrev sK (n : Nat) : CState := KK (sPre n) (sverts n) (sO n)

/-- The moved set of the deletion: the pre-state subtree of the detached leaf. -/
abbrev sMoved (n : Nat) : Nat → Prop := (sPre n).jungle.Anc (n + 3)

section
variable (n : Nat) (hn : 1 ≤ n)

include hn in
/-- **The update is the deletion of the tree edge `0 → n+3`.** -/
theorem s_update : DelUpdate (sPre n) (sPost n hn) 0 (n + 3) where
  tree := by
    show spar (n + 3) (n + 3) = some 0
    simp only [spar]
    splomO
  edge' := by
    intro a b
    show sE (n + 2) a b ↔ sE (n + 3) a b ∧ ¬ (a = 0 ∧ b = n + 3)
    unfold sE
    omega
  d3 := by
    intro u nu
    rw [s_anc_char] at nu
    show spar (n + 2) u = spar (n + 3) u
    simp only [spar]
    splomO

include hn in
/-- **The repair locus is the virtual root**: the nearest common ancestor of `0` and `n+3` in the
post-state jungle. -/
theorem s_top : NcaO (sPost n hn).jungle none 0 (n + 3) := by
  refine ⟨ancO_none _ _, ancO_none _ _, fun d h0 hL => ?_⟩
  cases d with
  | none => exact Or.inl rfl
  | some a =>
    have a0 := (s_anc_char (n + 2) (by omega) a 0).mp (ancO_some.mp h0)
    have aL := (s_anc_char (n + 2) (by omega) a (n + 3)).mp (ancO_some.mp hL)
    omega

include hn in
theorem s_top_unique (c : Option Nat) (hc : NcaO (sPost n hn).jungle c 0 (n + 3)) : c = none :=
  nca_unique _ hc (s_top n hn)

/-- The moved set is the single detached leaf. -/
theorem s_moved (k : Nat) : sMoved n k ↔ k = n + 3 := by
  show (sConf (n + 3) (Nat.le_add_left 3 n)).jungle.Anc (n + 3) k ↔ _
  rw [s_anc_char]
  omega

include hn in
/-- **No stage's value changes**: every loop body and every record set is the same before and
after the deletion; the only change is the leaf leaving the tree. -/
theorem s_no_differs (p : Nat) : ¬ Differs (sPre n) (sPost n hn) p := by
  have hR : ∀ m (hm : 3 ≤ m) (w u : Nat),
      Records (sConf m hm).edge ((sConf m hm).jungle.Anc p) p w u ↔ (p = 2 ∧ u = 3 ∧ w = 1) :=
    fun m hm w u => ⟨fun ⟨a, b, c, d⟩ => (s_records m hm p w u).mp ⟨b, a, c, d⟩,
      fun h => let ⟨b, a, c, d⟩ := (s_records m hm p w u).mpr h; ⟨a, b, c, d⟩⟩
  rintro (⟨v, nv⟩ | ⟨w, u, nr⟩)
  · apply nv
    by_cases e : v = p
    · subst e
      exact ⟨fun _ => ⟨ancestor_refl' _ _, Reach.refl⟩, fun _ => ⟨ancestor_refl' _ _, Reach.refl⟩⟩
    · exact (s_lb (n + 3) (Nat.le_add_left 3 n) p v e).trans (s_lb (n + 2) (by omega) p v e).symm
  · exact nr ((hR (n + 3) (Nat.le_add_left 3 n) w u).trans (hR (n + 2) (by omega) w u).symm)

include hn in
/-- The Phase-1 symptoms at a scanned vertex `k` collect `h` exactly when `k = h = 2`. -/
theorem s_symptoms (k h : Nat) :
    (((sK n).ent k ≠ [] ∧ h = k) ∨
      (∃ w v, (w, v) ∈ (sK n).ent k ∧ (sPost n hn).jungle.Anc k w ∧ h = w) ∨
      (∃ w v, (w, v) ∈ (sK n).ent k ∧ ¬ (sPost n hn).jungle.Anc k v ∧
        ∃ c, NcaO (sPost n hn).jungle c k v ∧
          (h = k ∨ h = v ∨ OnPath (sPost n hn).jungle c k h ∨ OnPath (sPost n hn).jungle c v h)) ∨
      (∃ p, (sK n).hdr k = some p ∧ ¬ (sPost n hn).jungle.Anc p k ∧
        ∃ c, NcaO (sPost n hn).jungle c k p ∧
          (h = k ∨ h = p ∨ OnPath (sPost n hn).jungle c k h ∨ OnPath (sPost n hn).jungle c p h))) ↔
    (k = 2 ∧ h = 2) := by
  have hE : ∀ k w v, (w, v) ∈ (sK n).ent k ↔ (k = 2 ∧ v = 3 ∧ w = 1) :=
    s_ent_mem (n + 3) (Nat.le_add_left 3 n) n (Nat.le_refl _)
  have hN : ∀ k, (sK n).ent k ≠ [] ↔ k = 2 := s_ent (n + 3) (Nat.le_add_left 3 n) n (Nat.le_refl _)
  have hA : ∀ a b, (sPost n hn).jungle.Anc a b ↔
      (a = 0 ∧ b ≤ n + 2) ∨ (1 ≤ a ∧ a ≤ 3 ∧ a ≤ b ∧ b ≤ 3) ∨ (4 ≤ a ∧ b = a) :=
    s_anc_char (n + 2) (by omega)
  have a23 : (sPost n hn).jungle.Anc 2 3 := (hA 2 3).mpr (by omega)
  constructor
  · rintro (⟨ne, e⟩ | ⟨w, v, mem, a, -⟩ | ⟨w, v, mem, na, -⟩ | ⟨p, hp, na, -⟩)
    · have := (hN k).mp ne
      exact ⟨this, e.trans this⟩
    · obtain ⟨k2, -, w1⟩ := (hE k w v).mp mem
      subst k2 w1
      rw [hA] at a
      omega
    · obtain ⟨k2, v3, -⟩ := (hE k w v).mp mem
      subst k2 v3
      exact absurd a23 na
    · obtain ⟨k3, p2⟩ := s_hdr (n + 3) (Nat.le_add_left 3 n) n (Nat.le_refl _) k p hp
      subst k3 p2
      exact absurd a23 na
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨(hN 2).mpr rfl, rfl⟩

include hn in
/-- **The reduced scan** `(moved ∪ dom loopEntries) ∩ T'(top)` is `{2, n+3}`. -/
theorem s_reduced_scan (k : Nat) :
    (AncO (sPost n hn).jungle none (some k) ∧ (sMoved n k ∨ (sK n).ent k ≠ [])) ↔
      (k = 2 ∨ k = n + 3) := by
  have hN : (sK n).ent k ≠ [] ↔ k = 2 := s_ent (n + 3) (Nat.le_add_left 3 n) n (Nat.le_refl _) k
  have hM : sMoved n k ↔ k = n + 3 := by
    show (sConf (n + 3) (Nat.le_add_left 3 n)).jungle.Anc (n + 3) k ↔ _
    rw [s_anc_char]
    omega
  rw [hM, hN]
  constructor
  · rintro ⟨-, e | e⟩
    · exact Or.inr e
    · exact Or.inl e
  · intro e
    exact ⟨ancO_none _ _, e.elim Or.inr Or.inl⟩

include hn in
/-- **The reduced scan collects exactly the header `2`.** -/
theorem s_reduced_collects (h : Nat) :
    Phase1All (sK n) (sPost n hn).jungle none (sMoved n) h ↔ h = 2 := by
  unfold Phase1All Phase1AllOn
  constructor
  · rintro ⟨k, _, sy⟩
    exact ((s_symptoms n hn k h).mp sy).2
  · rintro rfl
    exact ⟨2, (s_reduced_scan n hn 2).mpr (Or.inl rfl), (s_symptoms n hn 2 2).mpr ⟨rfl, rfl⟩⟩

include hn in
/-- **The full scan of `T'(top)` collects the same: exactly the header `2`.** -/
theorem s_full_collects (h : Nat) :
    Phase1AllFull (sK n) (sPost n hn).jungle none h ↔ h = 2 := by
  unfold Phase1AllFull Phase1AllOn
  constructor
  · rintro ⟨k, _, sy⟩
    exact ((s_symptoms n hn k h).mp sy).2
  · rintro rfl
    exact ⟨2, ancO_none _ _, (s_symptoms n hn 2 2).mpr ⟨rfl, rfl⟩⟩

include hn in
/-- The candidate set is the single header `2` (`T'(top)` has no real ancestors to add). -/
theorem s_candset (h : Nat) :
    CandSet (sK n) (sPost n hn).jungle none (sMoved n) h ↔ h = 2 := by
  unfold CandSet
  rw [s_reduced_collects n hn h]
  constructor
  · rintro (e | ⟨e | ⟨l1, _⟩⟩)
    · exact e
    · cases e
    · have := (sPost n hn).jungle.root_left h
      have := (sPost n hn).jungle.interval_valid none
      omega
  · exact fun e => Or.inl e

theorem s_countP_pair (a b : Nat) (hab : a ≠ b) : ∀ N,
    (List.range N).countP (fun k => decide (k = a ∨ k = b)) =
      (if a < N then 1 else 0) + (if b < N then 1 else 0) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    splom

open Classical in
include hn in
/-- **The full scan touches all `n + 4` vertices.** -/
theorem s_full_count :
    (sverts n).countP (fun k => decide (AncO (sPost n hn).jungle none (some k))) = n + 4 := by
  rw [List.countP_eq_length.mpr (fun k _ => decide_eq_true (ancO_none _ k))]
  exact List.length_range

open Classical in
include hn in
/-- **The reduced scan touches exactly two vertices.** -/
theorem s_reduced_count :
    (sverts n).countP (fun k =>
      decide (AncO (sPost n hn).jungle none (some k) ∧ (sMoved n k ∨ (sK n).ent k ≠ []))) = 2 := by
  rw [List.countP_congr (q := fun k => decide (k = 2 ∨ k = n + 3))
    (fun k _ => by simp only [decide_eq_true_eq]; exact s_reduced_scan n hn k)]
  unfold sverts
  rw [s_countP_pair 2 (n + 3) (by omega) (n + 4)]
  splom

end

end LNF.Irreducible
