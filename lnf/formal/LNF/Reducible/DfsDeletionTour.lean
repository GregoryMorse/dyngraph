module

public import LNF.Reducible.DfsDeletionWalkP
public import LNF.Reducible.DfsDeletionDense

public section

/-! The old numbering is the Euler tour of the old tree (`DFS_DELETION_PROOF.md` L2 / N2): from `OldD`
    (sorted, nested, disjoint kids) and `Dense` (every number in the root's range is an event), the tour
    `otour q` lists its events at the consecutive times `a q, a q + 1, ..., b q`.  Key step `dense_kid`:
    a number strictly inside `q`'s interval belongs to the interval of one of `q`'s kids. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- old time of an event -/
@[expose] def timeOf (a b : W → Nat) (e : W × Bool) : Nat := if e.2 then b e.1 else a e.1

/-- the old Euler tour of `q` (kids in list order) -/
@[expose] def otour (c : Cfg W) (T : TreeS W) : Nat → W → List (W × Bool)
  | 0, _ => []
  | n + 1, q => (q, false) :: (catL (otour c T n) (kidsOf c T q) ++ [(q, true)])

/-- a number strictly inside `q`'s interval lies in the interval of a kid of `q` -/
theorem dense_kid (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (hd : Dense c a b)
    (q : W) (m : Nat) (h1 : a q < m) (h2 : m < b q) : ∃ k ∈ kidsOf c T q, a k ≤ m ∧ m ≤ b k := by
  have hr := O.rootAll q
  obtain ⟨w, hw⟩ := hd m (by omega) (by omega)
  have hab := O.ab w
  have hwq : w ≠ q := by
    intro e; subst e; rcases hw with h | h <;> omega
  have hdesc : Desc a b q w := by
    rcases O.lam q w with h | h | h | h
    · exact h
    · rcases hw with e | e <;> omega
    · rcases hw with e | e <;> omega
    · rcases hw with e | e <;> omega
  obtain ⟨k, hk, hkd⟩ := desc_kid c T a b O q (a w) (a w) w rfl (Nat.le_refl _) hwq hdesc
  refine ⟨k, hk, ?_, ?_⟩
  · rcases hw with e | e <;> (have := hkd.1; omega)
  · rcases hw with e | e <;> (have := hkd.2; omega)

theorem rng_cons_eq (s n : Nat) : List.range' s (n + 1) = s :: List.range' (s + 1) n := rfl

theorem rng_app (m : Nat) : ∀ (s n : Nat), List.range' s m ++ List.range' (s + m) n = List.range' s (m + n) := by
  induction m with
  | zero => intro s n; simp [List.range']
  | succ m ih =>
    intro s n
    rw [rng_cons_eq, show m + 1 + n = (m + n) + 1 by omega, rng_cons_eq, List.cons_append]
    rw [show s + (m + 1) = (s + 1) + m by omega, ih]

theorem rng_snoc (s n : Nat) : List.range' s n ++ [s + n] = List.range' s (n + 1) := by
  have := rng_app n s 1
  simpa [List.range'] using this

/-- concatenate number lists over a vertex list -/
def catN (h : W → List Nat) : List W → List Nat
  | [] => []
  | v :: l => h v ++ catN h l

theorem map_catL (f : W → List (W × Bool)) (g : W × Bool → Nat) (L : List W) :
    (catL f L).map g = catN (fun v => (f v).map g) L := by
  induction L with
  | nil => rfl
  | cons v L ih => simp only [catL, List.map_append, ih, catN]

/-- the kids' ranges tile the inside of the parent's interval, from any start `s` -/
theorem kids_tile (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (q : W)
    (f : W → List Nat) (hf : ∀ k ∈ kidsOf c T q, f k = List.range' (a k) (b k - a k + 1)) :
    ∀ (L : List W) (s : Nat), (∀ k ∈ L, k ∈ kidsOf c T q) → L.Pairwise (fun v w => a v < a w) →
      (∀ k ∈ L, s ≤ a k) → (∀ m, s ≤ m → m < b q → ∃ k ∈ L, a k ≤ m ∧ m ≤ b k) →
      catN f L = List.range' s (b q - s) := by
  intro L
  induction L with
  | nil =>
    intro s _ _ _ hcov
    have : b q ≤ s := by
      refine Classical.byContradiction fun hlt => ?_
      obtain ⟨k, hk, _⟩ := hcov s (Nat.le_refl _) (by omega)
      exact absurd hk (by simp)
    simp [catN, show b q - s = 0 by omega]
  | cons k L ih =>
    intro s hkids hsort hge hcov
    have hk := hkids k List.mem_cons_self
    have hkin := O.kidIn q k hk
    have hkab := O.ab k
    have hsq : s < b q := by
      have := hge k List.mem_cons_self; omega
    obtain ⟨k', hk', hk'1, _⟩ := hcov s (Nat.le_refl _) hsq
    have hks : a k = s := by
      rcases List.mem_cons.mp hk' with e | e
      · subst e; have := hge k' List.mem_cons_self; omega
      · have h1 := (List.pairwise_cons.mp hsort).1 k' e
        have := hge k List.mem_cons_self
        omega
    have hsort' := (List.pairwise_cons.mp hsort)
    have hrest := ih (b k + 1) (fun v hv => hkids v (List.mem_cons_of_mem _ hv)) hsort'.2
      (fun v hv => by
        have h1 := hsort'.1 v hv
        have := kids_disj c T a b O q k v hk (hkids v (List.mem_cons_of_mem _ hv)) h1
        omega)
      (fun m hm1 hm2 => by
        obtain ⟨k'', hk'', h1, h2⟩ := hcov m (by omega) hm2
        rcases List.mem_cons.mp hk'' with e | e
        · subst e; omega
        · exact ⟨k'', e, h1, h2⟩)
    simp only [catN]
    rw [hf k hk, hrest, hks]
    have e3 : b k + 1 = s + (b k - s + 1) := by omega
    have e4 : b k - s + 1 + (b q - (b k + 1)) = b q - s := by omega
    rw [e3, rng_app, ← e3, e4]

/-- the old tour of `q` lists the consecutive times `a q .. b q` -/
theorem otour_times (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (hd : Dense c a b) :
    ∀ (n : Nat) (q : W), b q - a q < n →
      (otour c T n q).map (timeOf a b) = List.range' (a q) (b q - a q + 1) := by
  intro n
  induction n with
  | zero => intro q h; omega
  | succ n ih =>
    intro q hn
    have hab := O.ab q
    have hkids : ∀ k ∈ kidsOf c T q, (otour c T n k).map (timeOf a b) = List.range' (a k) (b k - a k + 1) := by
      intro k hk
      have := O.kidIn q k hk
      exact ih k (by omega)
    have hin := kids_tile c T a b O q (fun k => (otour c T n k).map (timeOf a b)) hkids (kidsOf c T q) (a q + 1)
      (fun k hk => hk) (O.sorted q) (fun k hk => by have := O.kidIn q k hk; omega)
      (fun m hm1 hm2 => dense_kid c T a b O hd q m (by omega) hm2)
    simp only [otour, List.map_cons, List.map_append, map_catL, hin, List.map_nil]
    simp only [timeOf, Bool.false_eq_true, if_false, if_true]
    have e1 : b q - a q + 1 = (b q - (a q + 1) + 1) + 1 := by omega
    have e2 : a q + 1 + (b q - (a q + 1)) = b q := by omega
    rw [e1, rng_cons_eq, ← rng_snoc, e2]

end LNF.Reducible.DfsDel
