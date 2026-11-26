module

public import LNF.Irreducible.CollapseJungle

public section

/-! Preorder rank: the climb measure of the fuel arguments (`irred:prop:worst`, round M16).

The walks and climbs of the irreducible algorithms ascend strictly along tree ancestry, so their
fuel arguments need only a measure that decreases along proper ancestry.  Earlier revisions used
the jungle's preorder timestamp itself; a timestamp is an arbitrary natural number (the model's
DFS clock is shared with the postorder numbers, and order-maintenance labels may be sparse), so
fuel bounds stated in timestamps are not bounds in `n`.  The *preorder rank* of `w` among the
vertex list, the number of listed vertices with a smaller preorder number, decreases along proper
ancestry within the list and is always below `n = |verts|`.

* `Flow.rk` / `prk`: the rank, for a `Flow` and for a jungle with a vertex list;
  `Flow.ofConfiguration_rk` identifies them.
* `Flow.rk_lt`, `prk_lt`: strictly smaller preorder number (for a listed vertex) gives strictly
  smaller rank.
* `Flow.rk_lt_length`, `prk_lt_length`: the rank of a listed vertex is below `|verts|`.
* `Flow.rk_le_pre`, `prk_le_pre`: the rank never exceeds the timestamp, so every timestamp-form fuel
  bound implies the rank form. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The number of vertices of `G` with a smaller preorder number than `w`. -/
@[expose] def Flow.rk (G : Flow) (w : Nat) : Nat :=
  (G.verts.filter fun v => decide (G.pre v < G.pre w)).length

/-- The number of vertices of `verts` with a smaller `J`-preorder number than `w`. -/
@[expose] def prk (J : NJungle Nat) (verts : List Nat) (w : Nat) : Nat :=
  (verts.filter fun v => decide (J.pre (some v) < J.pre (some w))).length

theorem Flow.ofConfiguration_rk (C : NConf Nat) (verts : List Nat) (w : Nat) :
    (Flow.ofConfiguration C verts).rk w = prk C.jungle verts w := rfl

/-- A filter by a weaker predicate is strictly longer when some element separates them. -/
theorem filter_length_lt {α : Type} (P Q : α → Bool) :
    ∀ (l : List α), (∀ v ∈ l, P v = true → Q v = true) → (∃ v ∈ l, Q v = true ∧ P v = false) →
      (l.filter P).length < (l.filter Q).length := by
  intro l
  induction l with
  | nil => intro _ h; obtain ⟨v, hv, _⟩ := h; cases hv
  | cons a l ih =>
    intro hPQ hex
    have mono : (l.filter P).length ≤ (l.filter Q).length := by
      have : ∀ (l : List α), (∀ v ∈ l, P v = true → Q v = true) →
          (l.filter P).length ≤ (l.filter Q).length := by
        intro l
        induction l with
        | nil => intro _; exact Nat.le_refl _
        | cons b l ih2 =>
          intro h
          have r := ih2 (fun v hv => h v (List.mem_cons_of_mem _ hv))
          by_cases pb : P b = true
          · have qb := h b List.mem_cons_self pb
            simp [List.filter_cons, pb, qb]; omega
          · by_cases qb : Q b = true
            · simp [List.filter_cons, pb, qb]; omega
            · simp [List.filter_cons, pb, qb]; omega
      exact this l (fun v hv => hPQ v (List.mem_cons_of_mem _ hv))
    obtain ⟨v, hv, qv, pv⟩ := hex
    rcases List.mem_cons.mp hv with e | m
    · subst e
      simp only [List.filter_cons, pv, qv]
      simp
      omega
    · have r := ih (fun u hu => hPQ u (List.mem_cons_of_mem _ hu)) ⟨v, m, qv, pv⟩
      by_cases pa : P a = true
      · have qa := hPQ a List.mem_cons_self pa
        simp [List.filter_cons, pa, qa]; omega
      · by_cases qa : Q a = true
        · simp [List.filter_cons, pa, qa]; omega
        · simp [List.filter_cons, pa, qa]; omega

/-- A filter is no longer than its list, and strictly shorter when it drops a listed element. -/
theorem filter_length_lt_length {α : Type} (P : α → Bool) :
    ∀ (l : List α) (v : α), v ∈ l → P v = false → (l.filter P).length < l.length := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons a l ih =>
    intro v hv pv
    have le : (l.filter P).length ≤ l.length := List.length_filter_le _ _
    rcases List.mem_cons.mp hv with e | m
    · subst e
      simp [List.filter_cons, pv]
      omega
    · have r := ih v m pv
      by_cases pa : P a = true
      · rw [List.filter_cons]; simp only [pa, ite_true, List.length_cons]; omega
      · rw [List.filter_cons]; simp only [pa, List.length_cons]; simp; omega

/-- Distinct values below a bound number at most the bound. -/
theorem nodup_sub_length (L : List Nat) : ∀ (U : List Nat), L.Nodup → (∀ v ∈ L, v ∈ U) →
    L.length ≤ U.length := by
  induction L with
  | nil => intro U _ _; simp
  | cons a L ih =>
    intro U nd sub
    have ha : a ∈ U := sub a (List.mem_cons_self)
    have nd' := List.nodup_cons.mp nd
    have sub' : ∀ v ∈ L, v ∈ U.erase a := fun v hv =>
      (List.mem_erase_of_ne (fun e => nd'.1 (by rw [← e]; exact hv))).mpr (sub v (List.mem_cons_of_mem _ hv))
    have := ih (U.erase a) nd'.2 sub'
    rw [List.length_erase_of_mem ha] at this
    have : 0 < U.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem nodup_lt_length (l : List Nat) (b : Nat) (nd : l.Nodup) (hl : ∀ x ∈ l, x < b) :
    l.length ≤ b := by
  have := nodup_sub_length l (List.range b) nd (fun x hx => List.mem_range.mpr (hl x hx))
  simpa using this

section
variable (G : Flow)

theorem Flow.rk_lt {p a : Nat} (pv : p ∈ G.verts) (lt : G.pre p < G.pre a) : G.rk p < G.rk a := by
  unfold Flow.rk
  refine filter_length_lt _ _ G.verts (fun v _ h => ?_) ⟨p, pv, ?_, ?_⟩
  · have := of_decide_eq_true h
    exact decide_eq_true (Nat.lt_trans this lt)
  · exact decide_eq_true lt
  · exact decide_eq_false (Nat.lt_irrefl _)

theorem Flow.rk_lt_length {w : Nat} (wv : w ∈ G.verts) : G.rk w < G.verts.length :=
  filter_length_lt_length _ G.verts w wv (decide_eq_false (Nat.lt_irrefl _))

theorem Flow.rk_le_length (w : Nat) : G.rk w ≤ G.verts.length := List.length_filter_le _ _

theorem Flow.rk_le_pre (nd : G.verts.Nodup)
    (inj : ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.pre u = G.pre v → u = v) (w : Nat) :
    G.rk w ≤ G.pre w := by
  unfold Flow.rk
  have nd' : ((G.verts.filter fun v => decide (G.pre v < G.pre w)).map G.pre).Nodup := by
    have ndf := nd.filter (fun v => decide (G.pre v < G.pre w))
    refine List.Pairwise.map G.pre (fun _ _ h => h) (List.Pairwise.imp_of_mem (fun {u v} hu hv hne e =>
      hne (inj u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 e)) ndf)
  have := nodup_lt_length _ (G.pre w) nd' (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true (List.mem_filter.mp hv).2)
  simpa using this

end

section
variable (J : NJungle Nat) (verts : List Nat)

theorem prk_lt {p a : Nat} (pv : p ∈ verts) (lt : J.pre (some p) < J.pre (some a)) :
    prk J verts p < prk J verts a := by
  unfold prk
  refine filter_length_lt _ _ verts (fun v _ h => ?_) ⟨p, pv, ?_, ?_⟩
  · have := of_decide_eq_true h
    exact decide_eq_true (Nat.lt_trans this lt)
  · exact decide_eq_true lt
  · exact decide_eq_false (Nat.lt_irrefl _)

theorem prk_lt_length {w : Nat} (wv : w ∈ verts) : prk J verts w < verts.length :=
  filter_length_lt_length _ verts w wv (decide_eq_false (Nat.lt_irrefl _))

theorem prk_le_length (w : Nat) : prk J verts w ≤ verts.length := List.length_filter_le _ _

theorem prk_le_pre (nd : verts.Nodup) (w : Nat) : prk J verts w ≤ J.pre (some w) := by
  unfold prk
  have nd' : ((verts.filter fun v => decide (J.pre (some v) < J.pre (some w))).map
      fun v => J.pre (some v)).Nodup := by
    exact List.Pairwise.map (fun v => J.pre (some v))
      (fun a b hab e => hab (Option.some.inj (J.pre_injective _ _ e))) (List.Pairwise.filter _ nd)
  have := nodup_lt_length _ (J.pre (some w)) nd' (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true (List.mem_filter.mp hv).2)
  simpa using this

/-- A proper ancestor of a listed vertex, itself listed, has a smaller rank. -/
theorem prk_anc_lt {p a : Nat} (pv : p ∈ verts) (anc : J.Anc p a) (ne : p ≠ a) :
    prk J verts p < prk J verts a :=
  prk_lt J verts pv (proper_ancestor_pre_lt' anc ne)

/-- Ranks of listed vertices are injective. -/
theorem prk_inj {u v : Nat} (uv : u ∈ verts) (vv : v ∈ verts) (e : prk J verts u = prk J verts v) :
    u = v := by
  rcases Nat.lt_trichotomy (J.pre (some u)) (J.pre (some v)) with lt | eq | gt
  · have := prk_lt J verts uv lt; omega
  · exact Option.some.inj (J.pre_injective _ _ eq)
  · have := prk_lt J verts vv gt; omega

end

end LNF.Irreducible
