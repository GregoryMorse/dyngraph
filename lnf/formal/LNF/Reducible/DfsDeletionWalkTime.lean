module

public import LNF.Reducible.DfsDeletionTour
public import LNF.Reducible.DfsDeletionWalkOld

public section

/-! Positions versus old times (`DFS_DELETION_PROOF.md` W1-W3 groundwork):
    * every event of `otour q` belongs to a descendant of `q`;
    * deleting the `C`-events from the old tour gives the pruned tour `ptour`, hence (`walkW_proj_of`)
      the walk and the old tour have the same `P`-events in the same order;
    * in the old tour the event at index `i` has old time `a root + i`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem catL_mem (rec : W → List (W × Bool)) (L : List W) (e : W × Bool) (h : e ∈ catL rec L) :
    ∃ v ∈ L, e ∈ rec v := by
  induction L with
  | nil => exact absurd h (by simp [catL])
  | cons v L ih =>
    simp only [catL] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨v, List.mem_cons_self, h⟩
    · obtain ⟨w, hw, he⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

/-- events of the old tour of `q` are events of descendants of `q` -/
theorem otour_desc (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) :
    ∀ (n : Nat) (q : W), ∀ e ∈ otour c T n q, Desc a b q e.1 := by
  intro n
  induction n with
  | zero => intro q e he; simp [otour] at he
  | succ n ih =>
    intro q e he
    simp only [otour] at he
    rcases List.mem_cons.mp he with h | h
    · rw [h]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨k, hk, hke⟩ := catL_mem _ _ _ h
        have h1 := ih k e hke
        have h2 := O.kidIn q k hk
        exact ⟨by have := h1.1; omega, by have := h1.2; omega⟩
      · simp at h; rw [h]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem filter_catL (rec : W → List (W × Bool)) (p : W × Bool → Bool) (L : List W) :
    (catL rec L).filter p = catL (fun v => (rec v).filter p) L := by
  induction L with
  | nil => rfl
  | cons v L ih => simp only [catL, List.filter_append, ih]

theorem catL_congr (f g : W → List (W × Bool)) (L : List W) (h : ∀ v ∈ L, f v = g v) :
    catL f L = catL g L := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    simp only [catL]
    rw [h v List.mem_cons_self, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

/-- deleting the `C`-events from the old tour of a non-`C` vertex gives the pruned tour -/
theorem otour_filter (c : Cfg W) (I : WIn W) (H : WHyp c I) :
    ∀ (n : Nat) (q : W), inCW I q = false → (otour c I.T0 n q).filter (notCEv I) = ptour c I n q := by
  intro n
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    have hq1 : notCEv I (q, false) = true := by simp [notCEv, hq]
    have hq2 : notCEv I (q, true) = true := by simp [notCEv, hq]
    simp only [otour, ptour, List.filter_cons, List.filter_append, List.filter_nil, hq1, hq2, if_true,
      filter_catL]
    congr 2
    -- the kid `y` contributes nothing; every other kid is outside `C`
    have key : ∀ (L : List W), (∀ k ∈ L, k ∈ kidsOf c I.T0 q) →
        catL (fun v => (otour c I.T0 n v).filter (notCEv I)) L =
          catL (ptour c I n) (L.filter (fun k => decide (k ≠ c.y))) := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons v L ihL =>
        intro hL
        have hv := hL v List.mem_cons_self
        have hrest := ihL (fun k hk => hL k (List.mem_cons_of_mem _ hk))
        by_cases hvy : v = c.y
        · subst hvy
          have hnil : (otour c I.T0 n c.y).filter (notCEv I) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he
            have hd := otour_desc c I.T0 I.a I.b H.old n c.y e he
            have := (inCW_iff c I H e.1).mpr hd
            simp [notCEv, this]
          simp only [catL, hnil, List.nil_append, List.filter_cons, ne_eq, not_true_eq_false,
            decide_false, Bool.false_eq_true, if_false]
          exact hrest
        · have hvC := kid_notC c I H q hq v hv hvy
          simp only [catL, List.filter_cons, ne_eq, hvy, not_false_eq_true, decide_true, if_true]
          rw [ih v hvC, hrest]
    exact key _ (fun k hk => hk)

/-- in the old tour the event at index `i` has old time `a q + i` -/
theorem otour_get (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (hd : Dense c a b)
    (n : Nat) (q : W) (hn : b q - a q < n) (i : Nat) (e : W × Bool) (h : (otour c T n q)[i]? = some e) :
    timeOf a b e = a q + i := by
  have ht := otour_times c T a b O hd n q hn
  have h2 : ((otour c T n q).map (timeOf a b))[i]? = some (timeOf a b e) := by
    rw [List.getElem?_map, h]; rfl
  rw [ht] at h2
  obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp h2
  rw [List.getElem_range'] at hget
  omega

theorem nodup_of_map {α β : Type _} (f : α → β) : ∀ (l : List α), (l.map f).Nodup → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x l ih =>
    intro h
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

/-- the old tour has no repeated event -/
theorem otour_nodup (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b) (hd : Dense c a b)
    (n : Nat) (q : W) (hn : b q - a q < n) : (otour c T n q).Nodup := by
  have ht := otour_times c T a b O hd n q hn
  apply nodup_of_map (timeOf a b)
  rw [ht]
  exact List.nodup_range'

end LNF.Reducible.DfsDel
