module
public import Partition

@[expose] public section


/-! Reachable-set coverage, the stop condition, earliest parents and BFS
distance. Natural numbers are order positions, with the root at zero.
`ExactReach` is the manuscript's necessary hypothesis that the order covers
exactly the root-reachable set; the four-point law alone does not imply it.
-/
namespace DynamicLexBFS.Reachability

abbrev Reachable (E : Nat → Nat → Bool) (v : Nat) :=
  DynamicLexBFS.Reach (fun u w => E u w = true) 0 v

def ExactReach (E : Nat → Nat → Bool) (n : Nat) := ∀ v, Reachable E v ↔ v < n

theorem path_crosses_cut (E : Nat → Nat → Bool) (b v : Nat)
    (hb : 0 < b) (hr : Reachable E v) (hv : b ≤ v) :
    ∃ c w, c < b ∧ b ≤ w ∧ Reachable E w ∧ E c w = true := by
  induction hr with
  | root => omega
  | @step u v hu euv ih =>
    by_cases hc : u < b
    · exact ⟨u, v, hc, hv, .step hu euv, euv⟩
    · exact ih (by omega)

/-- A front-valid root-first reachable order cannot stop prematurely. -/
theorem prefix_predecessor (E : Nat → Nat → Bool) (n b : Nat)
    (hr : ExactReach E n) (hl : Order.LabelValid E n) (hb : 0 < b) (hbn : b < n) :
    ∃ c, c < b ∧ E c b = true := by
  obtain ⟨c, w, hcb, hbw, hrw, hcw⟩ := path_crosses_cut E b b hb ((hr b).mpr hbn) (Nat.le_refl b)
  by_cases he : w = b
  · subst w; exact ⟨c, hcb, hcw⟩
  · have hmax := (Order.not_better_iff_protected b _ _).mp (hl b w (by omega) ((hr w).mp hrw))
    cases h : E c b with
    | true => exact ⟨c, hcb, h⟩
    | false =>
      obtain ⟨d, hd, hdb, _⟩ := hmax c hcb hcw h
      exact ⟨d, by omega, hdb⟩

def RootedReplay (E : Nat → Nat → Bool) (n : Nat) : Prop :=
  Partition.ReplayFront E n ∧ ∀ b, 0 < b → b < n → ∃ c, c < b ∧ E c b = true

theorem rooted_replay_iff_four_point (E : Nat → Nat → Bool) (n : Nat) (hr : ExactReach E n) :
    RootedReplay E n ↔ Order.FourPoint E n := by
  constructor
  · intro h; exact (Partition.front_replay_iff_four_point E n).mp h.1
  · intro h
    have hl := (Order.label_valid_iff_four_point E n).mpr h
    exact ⟨(Partition.front_replay_iff_labels E n).mpr hl,
      fun b h0 hn => prefix_predecessor E n b hr hl h0 hn⟩

theorem exists_first (A : Nat → Bool) (n : Nat) (hit : ∃ p, p < n ∧ A p = true) :
    ∃ p, p < n ∧ A p = true ∧ ∀ q, q < p → A q = false := by
  classical
  induction n with
  | zero => obtain ⟨p, hp, _⟩ := hit; omega
  | succ n ih =>
    by_cases old : ∃ p, p < n ∧ A p = true
    · obtain ⟨p, hp, ha, hn⟩ := ih old
      exact ⟨p, by omega, ha, hn⟩
    · obtain ⟨p, hp, ha⟩ := hit
      have he : p = n := by
        by_cases h : p < n
        · exact False.elim (old ⟨p, h, ha⟩)
        · omega
      subst p
      refine ⟨n, by omega, ha, ?_⟩
      intro q hq
      cases h : A q with
      | false => rfl
      | true => exact False.elim (old ⟨q, hq, h⟩)

def Earliest (E : Nat → Nat → Bool) (n : Nat) (parent : Nat → Nat) :=
  ∀ v, 0 < v → v < n → parent v < v ∧ E (parent v) v = true ∧
    ∀ q, q < parent v → E q v = false

theorem earliest_exists (E : Nat → Nat → Bool) (n : Nat)
    (hr : ExactReach E n) (hl : Order.LabelValid E n) : ∃ parent, Earliest E n parent := by
  classical
  have hh : ∀ v, ∃ p, 0 < v → v < n →
      p < v ∧ E p v = true ∧ ∀ q, q < p → E q v = false := by
    intro v
    by_cases hv : 0 < v ∧ v < n
    · obtain ⟨p, hp⟩ := exists_first (fun q => E q v) v (prefix_predecessor E n v hr hl hv.1 hv.2)
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨0, fun h0 hn => False.elim (hv ⟨h0, hn⟩)⟩
  exact ⟨fun v => Classical.choose (hh v), fun v => Classical.choose_spec (hh v)⟩

theorem parents_monotone (E : Nat → Nat → Bool) (n : Nat) (p : Nat → Nat)
    (hl : Order.LabelValid E n) (hp : Earliest E n p) (b a : Nat)
    (hb : 0 < b) (hba : b ≤ a) (han : a < n) : p b ≤ p a := by
  by_cases he : b = a
  · subst b; exact Nat.le_refl _
  · have hpb := hp b hb (by omega)
    have hpa := hp a (by omega) han
    by_cases hbad : p a < p b
    · have hmax := (Order.not_better_iff_protected b _ _).mp (hl b a (by omega) han)
      obtain ⟨d, hd, hdb, _⟩ := hmax (p a) (by omega) hpa.2.1 (hpb.2.2 _ hbad)
      have hdf := hpb.2.2 d (by omega)
      simp [hdf] at hdb
    · omega

def LevelRecurrence (n : Nat) (p level : Nat → Nat) :=
  level 0 = 0 ∧ ∀ v, 0 < v → v < n → level v = level (p v) + 1

theorem levels_monotone (E : Nat → Nat → Bool) (n : Nat) (p level : Nat → Nat)
    (hl : Order.LabelValid E n) (hp : Earliest E n p) (hd : LevelRecurrence n p level)
    (b a : Nat) (hba : b ≤ a) (han : a < n) : level b ≤ level a := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases hb : b = 0
    · subst b; rw [hd.1]; exact Nat.zero_le _
    · have hpos : 0 < b := by omega
      have hpa := (hp a (by omega) han).1
      have hpbpa := parents_monotone E n p hl hp b a hpos hba han
      have hlev := ih (p a) hpa (p b) hpbpa (by omega)
      rw [hd.2 b hpos (by omega), hd.2 a (by omega) han]
      omega

inductive Walk (E : Nat → Nat → Bool) : Nat → Nat → Prop where
  | root : Walk E 0 0
  | step {u v k} : Walk E u k → E u v = true → Walk E v (k+1)

theorem walk_reachable (E : Nat → Nat → Bool) {v k : Nat} (h : Walk E v k) : Reachable E v := by
  induction h with
  | root => exact .root
  | step _ he ih => exact .step ih he

theorem level_realized (E : Nat → Nat → Bool) (n : Nat) (p level : Nat → Nat)
    (hp : Earliest E n p) (hd : LevelRecurrence n p level) (v : Nat) (hv : v < n) :
    Walk E v (level v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases he : v = 0
    · subst v; rw [hd.1]; exact .root
    · have hpos : 0 < v := by omega
      have hpar := hp v hpos hv
      rw [hd.2 v hpos hv]
      exact .step (ih (p v) hpar.1 (by omega)) hpar.2.1

theorem edge_level_bound (E : Nat → Nat → Bool) (n : Nat) (p level : Nat → Nat)
    (hl : Order.LabelValid E n) (hp : Earliest E n p) (hd : LevelRecurrence n p level)
    (u v : Nat) (hu : u < n) (hv : v < n) (he : E u v = true) : level v ≤ level u + 1 := by
  by_cases hz : v = 0
  · subst v; rw [hd.1]; omega
  · have hpos : 0 < v := by omega
    have hpar := hp v hpos hv
    have hpu : p v ≤ u := by
      by_cases h : u < p v
      · have hf := hpar.2.2 u h; simp [hf] at he
      · omega
    have hm := levels_monotone E n p level hl hp hd (p v) u hpu hu
    rw [hd.2 v hpos hv]
    omega

theorem level_shortest (E : Nat → Nat → Bool) (n : Nat) (p level : Nat → Nat)
    (hr : ExactReach E n) (hl : Order.LabelValid E n)
    (hp : Earliest E n p) (hd : LevelRecurrence n p level) {v k : Nat}
    (hw : Walk E v k) : level v ≤ k := by
  induction hw with
  | root => rw [hd.1]; exact Nat.le_refl 0
  | @step u v k hwu he ih =>
    have hu := (hr u).mp (walk_reachable E hwu)
    have hv := (hr v).mp (walk_reachable E (.step hwu he))
    have hb := edge_level_bound E n p level hl hp hd u v hu hv he
    omega

/-- An earliest-predecessor parent array and its local depth recurrence give
actual shortest-path distances, not just some rooted tree depths. -/
theorem bfs_parent_and_distance (E : Nat → Nat → Bool) (n : Nat) (p level : Nat → Nat)
    (hr : ExactReach E n) (hl : Order.LabelValid E n)
    (hp : Earliest E n p) (hd : LevelRecurrence n p level) :
    (∀ b a, b ≤ a → a < n → level b ≤ level a) ∧
    (∀ v, v < n → Walk E v (level v) ∧ ∀ k, Walk E v k → level v ≤ k) := by
  exact ⟨levels_monotone E n p level hl hp hd,
    fun v hv => ⟨level_realized E n p level hp hd v hv,
      fun _ hw => level_shortest E n p level hr hl hp hd hw⟩⟩

/-- An executable depth recurrence, terminating because every parent is earlier. -/
def parentDepth (n : Nat) (p : Nat → Nat)
    (earlier : ∀ v, 0 < v → v < n → p v < v) (v : Nat) : Nat :=
  if hz : v = 0 then 0
  else if hv : v < n then parentDepth n p earlier (p v) + 1 else 0
termination_by v
decreasing_by exact earlier v (by omega) hv

theorem parentDepth_recurrence (n : Nat) (p : Nat → Nat)
    (earlier : ∀ v, 0 < v → v < n → p v < v) :
    LevelRecurrence n p (parentDepth n p earlier) := by
  constructor
  · rw [parentDepth]; simp
  · intro v h0 hn
    rw [parentDepth]
    simp only [dite_eq_right (by omega : v ≠ 0), dite_eq_left hn]

/-- Existence as well as correctness: no correct BFS levels are assumed. -/
theorem bfs_structure_exists (E : Nat → Nat → Bool) (n : Nat)
    (hr : ExactReach E n) (hl : Order.LabelValid E n) :
    ∃ p level, Earliest E n p ∧ LevelRecurrence n p level ∧
      (∀ b a, b ≤ a → a < n → level b ≤ level a) ∧
      (∀ v, v < n → Walk E v (level v) ∧ ∀ k, Walk E v k → level v ≤ k) := by
  obtain ⟨p, hp⟩ := earliest_exists E n hr hl
  let earlier := fun v h0 hn => (hp v h0 hn).1
  let level := parentDepth n p earlier
  have hd := parentDepth_recurrence n p earlier
  exact ⟨p, level, hp, hd, bfs_parent_and_distance E n p level hr hl hp hd⟩

theorem level_blocks_contiguous (E : Nat → Nat → Bool) (n : Nat) (p level : Nat → Nat)
    (hl : Order.LabelValid E n) (hp : Earliest E n p) (hd : LevelRecurrence n p level)
    (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < n) (he : level a = level c) :
    level b = level a := by
  have hab' := levels_monotone E n p level hl hp hd a b hab (by omega)
  have hbc' := levels_monotone E n p level hl hp hd b c hbc hc
  omega

theorem earliest_prefix_equal (E E' : Nat → Nat → Bool) (n n' : Nat) (p p' : Nat → Nat)
    (hp : Earliest E n p) (hp' : Earliest E' n' p') (v : Nat)
    (hv : 0 < v) (hn : v < n) (hn' : v < n')
    (same : ∀ q, q < v → E q v = E' q v) : p v = p' v := by
  have h := hp v hv hn
  have h' := hp' v hv hn'
  by_cases hlo : p v < p' v
  · have hf := h'.2.2 (p v) hlo
    have ht := h.2.1
    rw [same (p v) h.1, hf] at ht
    contradiction
  · by_cases hhi : p' v < p v
    · have hf := h.2.2 (p' v) hhi
      have ht := h'.2.1
      rw [← same (p' v) h'.1, hf] at ht
      contradiction
    · omega

theorem levels_prefix_equal (E E' : Nat → Nat → Bool) (n n' T : Nat)
    (p p' level level' : Nat → Nat) (hp : Earliest E n p) (hp' : Earliest E' n' p')
    (hd : LevelRecurrence n p level) (hd' : LevelRecurrence n' p' level')
    (hT : T < n) (hT' : T < n')
    (same : ∀ v, v ≤ T → ∀ q, q < v → E q v = E' q v) :
    ∀ v, v ≤ T → level v = level' v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hvT
    by_cases hz : v = 0
    · subst v; rw [hd.1, hd'.1]
    · have hv : 0 < v := by omega
      have hn : v < n := by omega
      have hn' : v < n' := by omega
      have he := earliest_prefix_equal E E' n n' p p' hp hp' v hv hn hn' (same v hvT)
      have hpar := (hp v hv hn).1
      rw [hd.2 v hv hn, hd'.2 v hv hn', ← he, ih (p v) hpar (by omega)]

end DynamicLexBFS.Reachability
