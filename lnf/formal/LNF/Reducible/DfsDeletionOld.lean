module

public import LNF.Reducible.DfsDeletionBook

public section

/-! The old DFS structure the deletion starts from (`OldD`): well-formed tree lists whose children
    are sorted, nested strictly inside their parent and pairwise disjoint, with injective stamps.
    Main result: `Tree.subTree(y)` (`subT` with enough fuel) is exactly the interval descendants. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

structure OldD (c : Cfg W) (T : TreeS W) (a b : W → Nat) : Prop where
  twf : TWF c T
  ab : ∀ v, a v < b v
  ainj : ∀ v w, a v = a w → v = w
  binj : ∀ v w, b v = b w → v = w
  lam : ∀ v w, (a v ≤ a w ∧ b w ≤ b v) ∨ (a w ≤ a v ∧ b v ≤ b w) ∨ b v < a w ∨ b w < a v
  kidIn : ∀ p v, v ∈ kidsOf c T p → a p < a v ∧ b v < b p
  sorted : ∀ p, (kidsOf c T p).Pairwise (fun v w => a v < a w)
  /-- a strict container of a vertex contains its parent -/
  attached : ∀ v q, T.pred v = some q → v ∈ kidsOf c T q
  rootAll : ∀ v, a c.root ≤ a v ∧ b v ≤ b c.root
  inner : ∀ w q z, T.pred w = some q → z ≠ w → a z ≤ a w → b w ≤ b z → a z ≤ a q ∧ b q ≤ b z

@[expose] def Desc (a b : W → Nat) (y w : W) : Prop := a y ≤ a w ∧ b w ≤ b y

@[expose] def sz (a b : W → Nat) (v : W) : Nat := b v - a v + 1

def lsum : List Nat → Nat
  | [] => 0
  | n :: l => n + lsum l

/-- consecutive sorted siblings are disjoint -/
theorem kids_disj (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (p v w : W)
    (hv : v ∈ kidsOf c T p) (hw : w ∈ kidsOf c T p) (h : a v < a w) : b v < a w := by
  have hbw := O.ab w
  rcases O.lam v w with h1 | h1 | h1 | h1
  · have hne : w ≠ v := fun e => by subst e; omega
    have hp := O.twf.pred p w hw
    have := O.inner w p v hp (Ne.symm hne) h1.1 h1.2
    have := (O.kidIn p v hv).1
    omega
  · obtain ⟨_, _⟩ := h1; omega
  · exact h1
  · omega

theorem sum_sorted (a b : W → Nat) (hab : ∀ v, a v < b v) :
    ∀ (l : List W) (lo hi : Nat), lo ≤ hi + 1 → l.Pairwise (fun v w => a v < a w) →
      (∀ v ∈ l, lo ≤ a v ∧ b v ≤ hi) →
      (∀ v w, v ∈ l → w ∈ l → a v < a w → b v < a w) →
      lsum (l.map (sz a b)) + lo ≤ hi + 1 := by
  intro l
  induction l with
  | nil => intro lo hi h0 _ _ _; simp [lsum]; omega
  | cons v l ih =>
    intro lo hi h0 hp hr hd
    have hp' := List.pairwise_cons.mp hp
    simp only [List.map_cons, lsum]
    have h1 := hr v List.mem_cons_self
    have h2 := ih (b v + 1) hi (by omega) hp'.2 (fun w hw => by
      have := hr w (List.mem_cons_of_mem _ hw)
      have h3 := hd v w List.mem_cons_self (List.mem_cons_of_mem _ hw) (hp'.1 w hw)
      omega) (fun x y hx hy => hd x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))
    have h4 := hab v
    have e : sz a b v = b v - a v + 1 := rfl
    rw [e]
    omega

theorem kids_size (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (p : W) :
    lsum ((kidsOf c T p).map (sz a b)) < sz a b p := by
  have hp := O.ab p
  have := sum_sorted a b O.ab (kidsOf c T p) (a p + 1) (b p - 1) (by omega) (O.sorted p)
    (fun v hv => by have := O.kidIn p v hv; omega)
    (fun v w hv hw h => kids_disj c T a b O p v w hv hw h)
  have e : sz a b p = b p - a p + 1 := rfl
  rw [e]
  omega

theorem kid_nonroot (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (p v : W)
    (h : v ∈ kidsOf c T p) : v ≠ c.root := by
  intro e
  have := (O.kidIn p v h).1
  have := (O.rootAll p).1
  subst e
  omega

/-- a strict interval descendant lies under a child -/
theorem desc_kid (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (z : W) :
    ∀ (n w : Nat) (w' : W), a w' = w → w ≤ n → w' ≠ z → Desc a b z w' →
      ∃ k, k ∈ kidsOf c T z ∧ Desc a b k w' := by
  intro n
  induction n with
  | zero =>
    intro w w' hw hn hne hd
    have hz : a z = 0 := by have := hd.1; omega
    have : a w' = a z := by omega
    exact absurd (O.ainj _ _ this) hne
  | succ n ih =>
    intro w w' hw hn hne hd
    have hw'r : w' ≠ c.root := by
      intro e
      subst e
      have := (O.rootAll z).1
      have := hd.1
      have : a z = a c.root := by omega
      exact hne (O.ainj _ _ this.symm)
    obtain ⟨q, hq⟩ := O.twf.tot w' hw'r
    have hm := O.attached w' q hq
    have hin := O.inner w' q z hq (Ne.symm hne) hd.1 hd.2
    have hk := O.kidIn q w' hm
    by_cases hqz : q = z
    · subst hqz
      exact ⟨w', hm, Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨k, hk1, hk2⟩ := ih (a q) q rfl (by omega) hqz hin
      exact ⟨k, hk1, by have := hk2.1; have := hk2.2; unfold Desc; omega⟩

theorem subT_sound (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (y : W) :
    ∀ (n : Nat) (st acc : List W), (∀ w ∈ st, Desc a b y w ∧ w ≠ c.root) → (∀ w ∈ acc, Desc a b y w) →
      ∀ w ∈ subT T n st acc, Desc a b y w := by
  intro n
  induction n with
  | zero => intro st acc _ ha w hw; exact ha w hw
  | succ n ih =>
    intro st acc hs ha w hw
    cases st with
    | nil => exact ha w hw
    | cons v rest =>
      simp only [subT] at hw
      refine ih _ _ ?_ ?_ w hw
      · intro z hz
        rcases List.mem_append.mp hz with m | m
        · have hv := hs v List.mem_cons_self
          have hm : z ∈ kidsOf c T v := by simpa [kidsOf, hv.2] using m
          have hk := O.kidIn v z hm
          exact ⟨⟨by have := hv.1.1; omega, by have := hv.1.2; omega⟩, kid_nonroot c T a b O v z hm⟩
        · exact hs z (List.mem_cons_of_mem _ m)
      · intro z hz
        rcases List.mem_cons.mp hz with e | m
        · exact e ▸ (hs v List.mem_cons_self).1
        · exact ha z m

theorem subT_complete (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) :
    ∀ (n : Nat) (st acc : List W), (∀ w ∈ st, w ≠ c.root) → lsum (st.map (sz a b)) ≤ n →
      ∀ w, (w ∈ acc ∨ ∃ z ∈ st, Desc a b z w) → w ∈ subT T n st acc := by
  intro n
  induction n with
  | zero =>
    intro st acc hs hp w hw
    cases st with
    | nil =>
      rcases hw with h | ⟨z, hz, _⟩
      · exact h
      · exact absurd hz (by simp)
    | cons v rest =>
      simp only [List.map_cons, lsum] at hp
      have : sz a b v ≥ 1 := by unfold sz; omega
      omega
  | succ n ih =>
    intro st acc hs hp w hw
    cases st with
    | nil =>
      rcases hw with h | ⟨z, hz, _⟩
      · exact h
      · exact absurd hz (by simp)
    | cons v rest =>
      simp only [subT]
      have hv := hs v List.mem_cons_self
      have hkn : ∀ k ∈ T.succ v, k ≠ c.root := fun k hk => kid_nonroot c T a b O v k (by simpa [kidsOf, hv] using hk)
      have hks := kids_size c T a b O v
      have hkv : kidsOf c T v = T.succ v := by simp [kidsOf, hv]
      rw [hkv] at hks
      refine ih _ _ ?_ ?_ w ?_
      · intro z hz
        rcases List.mem_append.mp hz with m | m
        · exact hkn z m
        · exact hs z (List.mem_cons_of_mem _ m)
      · have : lsum ((T.succ v ++ rest).map (sz a b)) = lsum ((T.succ v).map (sz a b)) + lsum (rest.map (sz a b)) := by
          generalize T.succ v = l
          induction l with
          | nil => simp [lsum]
          | cons k l ihl => simp only [List.cons_append, List.map_cons, lsum, ihl]; omega
        simp only [List.map_cons, lsum] at hp
        omega
      · rcases hw with h | ⟨z, hz, hd⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp hz with e | m
          · subst e
            by_cases hwz : w = z
            · exact Or.inl (hwz ▸ List.mem_cons_self)
            · obtain ⟨k, hk1, hk2⟩ := desc_kid c T a b O z (a w) (a w) w rfl (Nat.le_refl _) hwz hd
              exact Or.inr ⟨k, List.mem_append_left _ (hkv ▸ hk1), hk2⟩
          · exact Or.inr ⟨z, List.mem_append_right _ m, hd⟩

/-- `Tree.subTree(y)` is exactly the interval descendants of `y` (given enough walk budget) -/
theorem subTree_iff (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (y : W)
    (hy : y ≠ c.root) (hb : sz a b y ≤ c.wbud) (w : W) :
    w ∈ subTree c T y ↔ Desc a b y w := by
  unfold subTree
  constructor
  · intro h
    exact subT_sound c T a b O y c.wbud [y] [] (fun z hz => by
      have : z = y := List.mem_singleton.mp hz
      subst this
      exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, hy⟩) (fun z hz => absurd hz (by simp)) w h
  · intro h
    refine subT_complete c T a b O c.wbud [y] [] (fun z hz => by
      have : z = y := List.mem_singleton.mp hz
      exact this ▸ hy) (by simp [lsum]; exact hb) w (Or.inr ⟨y, List.mem_singleton.mpr rfl, h⟩)

end LNF.Reducible.DfsDel
