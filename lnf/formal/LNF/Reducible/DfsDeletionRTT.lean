module

public import LNF.Reducible.DfsDeletionRoseFacts

public section

/-! The ordered tree of a duplicate-free spanning rose tree: each label names one subtree, which gives
    kids, a parent and entry/exit times (`base +` tour position).  Every tree field of the simulation
    target `Tgt` holds: injective stamps, laminarity, sorted duplicate-free kids, kids strictly inside,
    a proper descendant lies inside a kid, Euler adjacency, the root outermost, and a proper container
    contains the parent. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem idxOf_inj_mem2 {α : Type _} [DecidableEq α] (l : List α) (a b : α) (ha : a ∈ l) (hb : b ∈ l)
    (h : l.idxOf a = l.idxOf b) : a = b := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  simp only [h] at h1
  rw [← h1, h2]

theorem not_mem_pre {α : Type _} (l A B : List α) (x : α) (h : l = A ++ x :: B) (hnd : l.Nodup) : x ∉ A := by
  intro m; subst h; exact (List.nodup_append.mp hnd).2.2 x m x List.mem_cons_self rfl

/-- positions of a subtree's entry and exit, read off any split of the tour -/
theorem RT.pos_split {t s : RT W} (hnd : t.euler.Nodup) (A B : List (W × Bool))
    (h : t.euler = A ++ s.euler ++ B) :
    t.pos (s.lab, false) = A.length ∧ t.pos (s.lab, true) = A.length + s.euler.length - 1 := by
  obtain ⟨body, hb⟩ := RT.euler_lab s
  have e1 : t.euler = A ++ (s.lab, false) :: (body ++ [(s.lab, true)] ++ B) := by rw [h, hb]; simp
  have e2 : t.euler = (A ++ (s.lab, false) :: body) ++ (s.lab, true) :: B := by rw [h, hb]; simp
  have hl : s.euler.length = body.length + 2 := by rw [hb]; simp
  unfold RT.pos
  constructor
  · rw [e1]; exact idxOf_mid _ A _ (not_mem_pre _ A _ _ e1 hnd)
  · rw [e2, idxOf_mid _ _ B (not_mem_pre _ _ B _ e2 hnd)]
    simp only [List.length_append, List.length_cons]
    omega

theorem RT.sub_kid {s k : RT W} (hk : k ∈ s.kids) : RT.Sub k s := by
  rw [RT.node_kids s]; exact RT.Sub.child k s.lab s.kids k hk (RT.Sub.refl k)

omit [DecidableEq W] in
theorem RT.euler_eq (s : RT W) : s.euler = (s.lab, false) :: (RT.eulerL s.kids ++ [(s.lab, true)]) := by
  cases s with
  | node v ks => rw [RT.euler_node]; rfl

omit [DecidableEq W] in
theorem RT.sub_len {s t : RT W} (h : RT.Sub s t) : s.euler.length ≤ t.euler.length := by
  obtain ⟨A, B, hAB⟩ := RT.sub_infix h
  rw [hAB]; simp only [List.length_append]; omega

theorem RT.sub_len_lt {s k : RT W} (hk : k ∈ s.kids) : k.euler.length < s.euler.length := by
  obtain ⟨X, Y, hXY⟩ := RT.eulerL_mem k s.kids hk
  rw [RT.node_kids s, RT.euler_node, hXY]
  simp only [List.length_cons, List.length_append]
  omega

theorem RT.sub_down {s r : RT W} (h : RT.Sub s r) (hne : s ≠ r) : ∃ k ∈ r.kids, RT.Sub s k := by
  rw [RT.node_kids r] at h hne
  cases h with
  | refl => exact absurd rfl hne
  | child _ _ k hk hs => exact ⟨k, hk, hs⟩

/-- two subtrees are nested or have disjoint tours -/
theorem RT.lam2 {s1 t : RT W} (h1 : RT.Sub s1 t) : ∀ s2, RT.Sub s2 t →
    RT.Sub s1 s2 ∨ RT.Sub s2 s1 ∨ (∃ X Y Z, t.euler = X ++ s1.euler ++ Y ++ s2.euler ++ Z) ∨
      (∃ X Y Z, t.euler = X ++ s2.euler ++ Y ++ s1.euler ++ Z) := by
  induction h1 with
  | refl => intro s2 h2; exact Or.inr (Or.inl h2)
  | child v ks k hk hsk ih =>
    intro s2 h2
    by_cases e2 : s2 = RT.node v ks
    · subst e2; exact Or.inl (RT.Sub.child s1 v ks k hk hsk)
    obtain ⟨k', hk', hs2⟩ := RT.sub_down h2 e2
    simp only [RT.kids] at hk'
    by_cases ekk : k = k'
    · subst ekk
      obtain ⟨A, B, hAB⟩ := RT.eulerL_mem k ks hk
      rcases ih s2 hs2 with h | h | ⟨X, Y, Z, hX⟩ | ⟨X, Y, Z, hX⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr (Or.inl ⟨(v, false) :: (A ++ X), Y, Z ++ (B ++ [(v, true)]), ?_⟩))
        rw [RT.euler_node, hAB, hX]; simp [List.append_assoc]
      · refine Or.inr (Or.inr (Or.inr ⟨(v, false) :: (A ++ X), Y, Z ++ (B ++ [(v, true)]), ?_⟩))
        rw [RT.euler_node, hAB, hX]; simp [List.append_assoc]
    · obtain ⟨A1, B1, h1⟩ := RT.sub_infix hsk
      obtain ⟨A2, B2, h2'⟩ := RT.sub_infix hs2
      have hpw : ks.Pairwise (fun _ _ => True) :=
        List.Pairwise.imp (fun _ => trivial) (List.pairwise_of_forall (fun _ _ => True.intro))
      rcases list_two k k' ekk ks hk hk' with ho | ho
      · obtain ⟨X, Y, Z, hE⟩ := RT.eulerL_two k k' ks hpw ho
        refine Or.inr (Or.inr (Or.inl ⟨(v, false) :: (X ++ A1), B1 ++ Y ++ A2, B2 ++ Z ++ [(v, true)], ?_⟩))
        rw [RT.euler_node, hE, h1, h2']; simp [List.append_assoc]
      · obtain ⟨X, Y, Z, hE⟩ := RT.eulerL_two k' k ks hpw ho
        refine Or.inr (Or.inr (Or.inr ⟨(v, false) :: (X ++ A2), B2 ++ Y ++ A1, B1 ++ Z ++ [(v, true)], ?_⟩))
        rw [RT.euler_node, hE, h1, h2']; simp [List.append_assoc]

omit [DecidableEq W] in
/-- the position of a child list's event: inside one child's tour -/
theorem RT.eulerL_at : ∀ (L : List (RT W)) (j : Nat), j < (RT.eulerL L).length →
    ∃ X k Y, L = X ++ k :: Y ∧ (RT.eulerL X).length ≤ j ∧ j < (RT.eulerL X).length + k.euler.length := by
  intro L
  induction L with
  | nil => intro j h; rw [RT.eulerL_nil] at h; simp at h
  | cons k L ih =>
    intro j h
    rw [RT.eulerL_cons, List.length_append] at h
    by_cases hj : j < k.euler.length
    · exact ⟨[], k, L, rfl, by rw [RT.eulerL_nil]; simp, by rw [RT.eulerL_nil]; simpa using hj⟩
    · obtain ⟨X, k', Y, hL, h1, h2⟩ := ih (j - k.euler.length) (by omega)
      refine ⟨k :: X, k', Y, by rw [hL]; rfl, ?_, ?_⟩
      · rw [RT.eulerL_cons, List.length_append]; omega
      · rw [RT.eulerL_cons, List.length_append]; omega

/-- the subtree labelled `v` -/
@[expose] noncomputable def RT.at (t : RT W) (v : W) : RT W :=
  open Classical in if h : ∃ s, RT.Sub s t ∧ s.lab = v then Classical.choose h else t

/-- the kids of `v`, in order -/
@[expose] noncomputable def RT.kidsAt (t : RT W) (v : W) : List W := (t.at v).kids.map RT.lab

/-- the parent of `v` (the root label for the root) -/
@[expose] noncomputable def RT.parAt (t : RT W) (v : W) : W :=
  open Classical in if h : ∃ p, t.ParentRel p v then Classical.choose h else t.lab

/-- entry and exit times -/
@[expose] def RT.tp (t : RT W) (base : Nat) (v : W) : Nat := base + t.pos (v, false)
@[expose] def RT.tq (t : RT W) (base : Nat) (v : W) : Nat := base + t.pos (v, true)

section
variable (t : RT W) (base : Nat) (hnd : t.euler.Nodup) (hsp : ∀ v, ∃ s, RT.Sub s t ∧ s.lab = v)

omit [DecidableEq W] in
include hsp in
theorem RT.at_spec (v : W) : RT.Sub (t.at v) t ∧ (t.at v).lab = v := by
  unfold RT.at
  rw [dite_eq_left_of_eq_true (eq_true (hsp v))]
  exact Classical.choose_spec (hsp v)

include hnd hsp in
theorem RT.at_eq {s : RT W} (hs : RT.Sub s t) : t.at s.lab = s :=
  RT.sub_unique (RT.at_spec t hsp s.lab).1 hs (RT.at_spec t hsp s.lab).2 hnd

include hnd hsp in
theorem RT.at_root : t.at t.lab = t := RT.at_eq t hnd hsp (RT.Sub.refl t)

include hnd in
/-- positions of `v` from a split of the tour around its subtree -/
theorem RT.tp_split (v : W) (s : RT W) (hl : s.lab = v) (A B : List (W × Bool)) (h : t.euler = A ++ s.euler ++ B) :
    t.tp base v = base + A.length ∧ t.tq base v = base + A.length + s.euler.length - 1 := by
  obtain ⟨h1, h2⟩ := RT.pos_split hnd A B h
  rw [hl] at h1 h2
  unfold RT.tp RT.tq
  constructor
  · omega
  · have := RT.euler_ne_nil s
    have : s.euler.length ≠ 0 := fun e => this (List.eq_nil_of_length_eq_zero e)
    omega

include hnd in
/-- a subtree's interval lies inside its container's -/
theorem RT.sub_le {s1 s2 : RT W} (h12 : RT.Sub s1 s2) (h2 : RT.Sub s2 t) :
    t.tp base s2.lab ≤ t.tp base s1.lab ∧ t.tq base s1.lab ≤ t.tq base s2.lab := by
  obtain ⟨A, B, hAB⟩ := RT.sub_infix h2
  obtain ⟨C, D, hCD⟩ := RT.sub_infix h12
  have e : t.euler = (A ++ C) ++ s1.euler ++ (D ++ B) := by rw [hAB, hCD]; simp [List.append_assoc]
  obtain ⟨a1, a2⟩ := RT.tp_split t base hnd s2.lab s2 rfl A B hAB
  obtain ⟨b1, b2⟩ := RT.tp_split t base hnd s1.lab s1 rfl _ _ e
  have hl : s2.euler.length = C.length + s1.euler.length + D.length := by rw [hCD]; simp; omega
  have := RT.euler_ne_nil s1
  have : s1.euler.length ≠ 0 := fun e => this (List.eq_nil_of_length_eq_zero e)
  simp only [List.length_append] at b1 b2
  omega

include hnd in
/-- disjoint tours: the earlier one exits before the later one enters -/
theorem RT.disj_lt {s1 s2 : RT W} (X Y Z : List (W × Bool)) (h : t.euler = X ++ s1.euler ++ Y ++ s2.euler ++ Z) :
    t.tq base s1.lab < t.tp base s2.lab := by
  have e1 : t.euler = X ++ s1.euler ++ (Y ++ s2.euler ++ Z) := by rw [h]; simp [List.append_assoc]
  have e2 : t.euler = (X ++ s1.euler ++ Y) ++ s2.euler ++ Z := by rw [h]
  obtain ⟨_, a2⟩ := RT.tp_split t base hnd s1.lab s1 rfl _ _ e1
  obtain ⟨b1, _⟩ := RT.tp_split t base hnd s2.lab s2 rfl _ _ e2
  simp only [List.length_append] at b1
  have := RT.euler_ne_nil s1
  have : s1.euler.length ≠ 0 := fun e => this (List.eq_nil_of_length_eq_zero e)
  omega

include hnd in
theorem RT.tp_lt_tq {s : RT W} (h : RT.Sub s t) : t.tp base s.lab < t.tq base s.lab := by
  have := RT.pos_in_out h hnd
  unfold RT.tp RT.tq; omega

include hnd in
/-- a child lies strictly inside -/
theorem RT.kid_strict {s k : RT W} (hs : RT.Sub s t) (hk : k ∈ s.kids) :
    t.tp base s.lab < t.tp base k.lab ∧ t.tq base k.lab < t.tq base s.lab := by
  have := RT.pos_parent ⟨s, k, hs, rfl, hk, rfl⟩ hnd
  unfold RT.tp RT.tq; omega

include hnd in
/-- a proper subtree lies strictly inside -/
theorem RT.sub_strict {s1 s2 : RT W} (h12 : RT.Sub s1 s2) (h2 : RT.Sub s2 t) (hne : s1 ≠ s2) :
    t.tp base s2.lab < t.tp base s1.lab ∧ t.tq base s1.lab < t.tq base s2.lab := by
  obtain ⟨k, hk, hs1⟩ := RT.sub_down h12 hne
  have := RT.kid_strict t base hnd h2 hk
  have := RT.sub_le t base hnd hs1 (RT.sub_trans (RT.sub_kid hk) h2)
  omega

include hsp in
theorem RT.tp_inj (v w : W) (h : t.tp base v = t.tp base w) : v = w := by
  obtain ⟨hv, lv⟩ := RT.at_spec t hsp v
  obtain ⟨hw, lw⟩ := RT.at_spec t hsp w
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hv
  obtain ⟨C, D, hCD⟩ := RT.sub_infix hw
  obtain ⟨b1, b2⟩ := RT.euler_lab (t.at v)
  obtain ⟨c1, c2⟩ := RT.euler_lab (t.at w)
  have mv : (v, false) ∈ t.euler := by rw [hAB, b2, lv]; simp
  have mw : (w, false) ∈ t.euler := by rw [hCD, c2, lw]; simp
  have : t.euler.idxOf (v, false) = t.euler.idxOf (w, false) := by unfold RT.tp RT.pos at h; omega
  exact (Prod.mk.inj (idxOf_inj_mem2 _ _ _ mv mw this)).1

include hsp in
theorem RT.tq_inj (v w : W) (h : t.tq base v = t.tq base w) : v = w := by
  obtain ⟨hv, lv⟩ := RT.at_spec t hsp v
  obtain ⟨hw, lw⟩ := RT.at_spec t hsp w
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hv
  obtain ⟨C, D, hCD⟩ := RT.sub_infix hw
  obtain ⟨b1, b2⟩ := RT.euler_lab (t.at v)
  obtain ⟨c1, c2⟩ := RT.euler_lab (t.at w)
  have mv : (v, true) ∈ t.euler := by rw [hAB, b2, lv]; simp
  have mw : (w, true) ∈ t.euler := by rw [hCD, c2, lw]; simp
  have : t.euler.idxOf (v, true) = t.euler.idxOf (w, true) := by unfold RT.tq RT.pos at h; omega
  exact (Prod.mk.inj (idxOf_inj_mem2 _ _ _ mv mw this)).1

include hsp in
theorem RT.tp_ne_tq (v w : W) : t.tp base v ≠ t.tq base w := by
  intro h
  obtain ⟨hv, lv⟩ := RT.at_spec t hsp v
  obtain ⟨hw, lw⟩ := RT.at_spec t hsp w
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hv
  obtain ⟨C, D, hCD⟩ := RT.sub_infix hw
  obtain ⟨b1, b2⟩ := RT.euler_lab (t.at v)
  obtain ⟨c1, c2⟩ := RT.euler_lab (t.at w)
  have mv : (v, false) ∈ t.euler := by rw [hAB, b2, lv]; simp
  have mw : (w, true) ∈ t.euler := by rw [hCD, c2, lw]; simp
  have : t.euler.idxOf (v, false) = t.euler.idxOf (w, true) := by unfold RT.tp RT.tq RT.pos at h; omega
  have := (Prod.mk.inj (idxOf_inj_mem2 _ _ _ mv mw this)).2
  cases this

include hnd hsp in
theorem RT.tp_lt (v : W) : t.tp base v < t.tq base v := by
  have := RT.tp_lt_tq t base hnd (RT.at_spec t hsp v).1
  rw [(RT.at_spec t hsp v).2] at this; exact this

include hnd hsp in
/-- laminarity -/
theorem RT.lam (v w : W) :
    (t.tp base v ≤ t.tp base w ∧ t.tq base w ≤ t.tq base v) ∨
    (t.tp base w ≤ t.tp base v ∧ t.tq base v ≤ t.tq base w) ∨
    t.tq base v < t.tp base w ∨ t.tq base w < t.tp base v := by
  obtain ⟨hv, lv⟩ := RT.at_spec t hsp v
  obtain ⟨hw, lw⟩ := RT.at_spec t hsp w
  rcases RT.lam2 hv (t.at w) hw with h | h | ⟨X, Y, Z, h⟩ | ⟨X, Y, Z, h⟩
  · have := RT.sub_le t base hnd h hw; rw [lv, lw] at this; exact Or.inr (Or.inl this)
  · have := RT.sub_le t base hnd h hv; rw [lv, lw] at this; exact Or.inl this
  · have := RT.disj_lt t base hnd X Y Z h; rw [lv, lw] at this; exact Or.inr (Or.inr (Or.inl this))
  · have := RT.disj_lt t base hnd X Y Z h; rw [lv, lw] at this; exact Or.inr (Or.inr (Or.inr this))

include hnd hsp in
theorem RT.mem_kidsAt (v w : W) : w ∈ t.kidsAt v ↔ t.ParentRel v w := by
  unfold RT.kidsAt
  constructor
  · intro h
    obtain ⟨k, hk, hl⟩ := List.mem_map.mp h
    exact ⟨t.at v, k, (RT.at_spec t hsp v).1, (RT.at_spec t hsp v).2, hk, hl⟩
  · intro ⟨s, k, hs, hsl, hk, hkl⟩
    have : t.at v = s := by rw [← hsl]; exact RT.at_eq t hnd hsp hs
    rw [this]
    exact List.mem_map.mpr ⟨k, hk, hkl⟩

include hnd hsp in
/-- a kid lies strictly inside -/
theorem RT.kidsAt_in (v w : W) (h : w ∈ t.kidsAt v) :
    t.tp base v < t.tp base w ∧ t.tq base w < t.tq base v := by
  obtain ⟨s, k, hs, hsl, hk, hkl⟩ := (RT.mem_kidsAt t hnd hsp v w).mp h
  have := RT.kid_strict t base hnd hs hk
  rw [hsl, hkl] at this; exact this

include hnd hsp in
/-- kids are sorted by entry time -/
theorem RT.kidsAt_sorted (v : W) : (t.kidsAt v).Pairwise (fun x z => t.tp base x < t.tp base z) := by
  unfold RT.kidsAt
  have hv := (RT.at_spec t hsp v).1
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hv
  have key : ∀ (L X : List (RT W)), (t.at v).kids = X ++ L →
      (L.map RT.lab).Pairwise (fun x z => t.tp base x < t.tp base z) := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons k L ih =>
      intro X hX
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih (X ++ [k]) (by rw [hX]; simp)⟩
      obtain ⟨k', hk', hl'⟩ := List.mem_map.mp hz
      have hpw : (t.at v).kids.Pairwise (fun _ _ => True) :=
        List.Pairwise.imp (fun _ => trivial) (List.pairwise_of_forall (fun _ _ => True.intro))
      obtain ⟨P, Q, R, hE⟩ := RT.eulerL_two k k' (t.at v).kids hpw ⟨X, L, hX, hk'⟩
      have e : t.euler = (A ++ ((t.at v).lab, false) :: P) ++ k.euler ++ Q ++
          k'.euler ++ (R ++ [((t.at v).lab, true)] ++ B) := by
        rw [hAB, RT.euler_eq (t.at v), hE]; simp [List.append_assoc]
      have := RT.disj_lt t base hnd _ _ _ e
      have := RT.tp_lt_tq t base hnd (RT.sub_trans (RT.sub_kid (show k ∈ (t.at v).kids by rw [hX]; simp)) hv)
      rw [← hl']
      omega
  exact key _ [] rfl

include hnd hsp in
theorem RT.kidsAt_nodup (v : W) : (t.kidsAt v).Nodup :=
  List.Pairwise.imp (fun h e => by rw [e] at h; exact Nat.lt_irrefl _ h) (RT.kidsAt_sorted t 0 hnd hsp v)

include hnd in
/-- the parent is unique -/
theorem RT.parent_unique (p1 p2 w : W) (h1 : t.ParentRel p1 w) (h2 : t.ParentRel p2 w) : p1 = p2 := by
  obtain ⟨s1, k1, hs1, hl1, hk1, hkl1⟩ := h1
  obtain ⟨s2, k2, hs2, hl2, hk2, hkl2⟩ := h2
  have hk1t := RT.sub_trans (RT.sub_kid hk1) hs1
  have hk2t := RT.sub_trans (RT.sub_kid hk2) hs2
  have hkk : k1 = k2 := RT.sub_unique hk1t hk2t (by rw [hkl1, hkl2]) hnd
  subst hkk
  have i1 := RT.kid_strict t 0 hnd hs1 hk1
  have i2 := RT.kid_strict t 0 hnd hs2 hk2
  have i3 := RT.tp_lt_tq t 0 hnd hk1t
  -- a container strictly between a parent and its kid is impossible
  have between : ∀ (sa sb : RT W), RT.Sub sa t → RT.Sub sb t → k1 ∈ sa.kids → k1 ∈ sb.kids →
      RT.Sub sa sb → sa ≠ sb → False := by
    intro sa sb ha hb hka hkb hab hne
    obtain ⟨k', hk', hsa⟩ := RT.sub_down hab hne
    have ia := RT.kid_strict t 0 hnd ha hka
    have hk't := RT.sub_trans (RT.sub_kid hk') hb
    have := RT.sub_le t 0 hnd hsa hk't
    by_cases e : k' = k1
    · subst e
      have := RT.sub_le t 0 hnd hsa hk't
      omega
    · have hlab : k'.lab ≠ k1.lab := fun el => e (RT.sub_unique hk't (RT.sub_trans (RT.sub_kid hka) ha) el hnd)
      have := RT.pos_siblings ⟨sb, k', hb, rfl, hk', rfl⟩ ⟨sb, k1, hb, rfl, hkb, rfl⟩ hlab hnd
      have := RT.tp_lt_tq t 0 hnd (RT.sub_trans (RT.sub_kid hka) ha)
      unfold RT.tp RT.tq at *
      omega
  rcases RT.lam2 hs1 s2 hs2 with h | h | ⟨X, Y, Z, h⟩ | ⟨X, Y, Z, h⟩
  · by_cases e : s1 = s2
    · rw [← hl1, ← hl2, e]
    · exact (between s1 s2 hs1 hs2 hk1 hk2 h e).elim
  · by_cases e : s2 = s1
    · rw [← hl1, ← hl2, e]
    · exact (between s2 s1 hs2 hs1 hk2 hk1 h e).elim
  · have := RT.disj_lt t 0 hnd X Y Z h; omega
  · have := RT.disj_lt t 0 hnd X Y Z h; omega

include hsp in
theorem RT.parAt_spec (w : W) (hw : w ≠ t.lab) : t.ParentRel (t.parAt w) w := by
  have hne : t.at w ≠ t := fun e => hw (by rw [← (RT.at_spec t hsp w).2, e])
  obtain ⟨s', hs', hm⟩ := RT.sub_parent (RT.at_spec t hsp w).1 hne
  have h : ∃ p, t.ParentRel p w := ⟨s'.lab, s', t.at w, hs', rfl, hm, (RT.at_spec t hsp w).2⟩
  unfold RT.parAt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

include hnd hsp in
theorem RT.kidsAt_iff (v w : W) : w ∈ t.kidsAt v ↔ (w ≠ t.lab ∧ t.parAt w = v) := by
  constructor
  · intro h
    have hp := (RT.mem_kidsAt t hnd hsp v w).mp h
    have hwr : w ≠ t.lab := by
      intro e
      obtain ⟨s, k, hs, _, hk, hkl⟩ := hp
      have hkt := RT.sub_trans (RT.sub_kid hk) hs
      have : k = t := by rw [← RT.at_eq t hnd hsp hkt, hkl, e, RT.at_root t hnd hsp]
      have h1 := RT.sub_len_lt hk
      have h2 := RT.sub_len hs
      rw [this] at h1
      omega
    exact ⟨hwr, RT.parent_unique t hnd _ _ w (RT.parAt_spec t hsp w hwr) hp⟩
  · intro ⟨hw, hp⟩
    rw [← hp]
    exact (RT.mem_kidsAt t hnd hsp _ w).mpr (RT.parAt_spec t hsp w hw)

include hnd hsp in
/-- a proper descendant lies inside a kid -/
theorem RT.desc_kidAt (v w : W) (h1 : t.tp base v < t.tp base w) (h2 : t.tq base w < t.tq base v) :
    ∃ k ∈ t.kidsAt v, t.tp base k ≤ t.tp base w ∧ t.tq base w ≤ t.tq base k := by
  obtain ⟨hv, lv⟩ := RT.at_spec t hsp v
  obtain ⟨hw, lw⟩ := RT.at_spec t hsp w
  rcases RT.lam2 hw (t.at v) hv with h | h | ⟨X, Y, Z, h⟩ | ⟨X, Y, Z, h⟩
  · have hne : t.at w ≠ t.at v := fun e => by rw [← lv, ← lw, e] at h1; omega
    obtain ⟨k, hk, hs⟩ := RT.sub_down h hne
    have := RT.sub_le t base hnd hs (RT.sub_trans (RT.sub_kid hk) hv)
    rw [lw] at this
    refine ⟨k.lab, ?_, this⟩
    unfold RT.kidsAt
    exact List.mem_map.mpr ⟨k, hk, rfl⟩
  · have := RT.sub_le t base hnd h hw; rw [lv, lw] at this; omega
  · have := RT.disj_lt t base hnd X Y Z h; rw [lv, lw] at this
    have := RT.tp_lt t base hnd hsp w; omega
  · have := RT.disj_lt t base hnd X Y Z h; rw [lv, lw] at this
    have := RT.tp_lt t base hnd hsp w; omega

include hnd hsp in
/-- Euler adjacency: with no kid open at `T` inside `v`, the event at `T` is a kid's entry or `v`'s exit -/
theorem RT.topAt (v : W) (T : Nat) (h1 : t.tp base v < T) (h2 : T ≤ t.tq base v)
    (hno : ∀ w ∈ t.kidsAt v, ¬ (t.tp base w < T ∧ T ≤ t.tq base w)) :
    (∃ w ∈ t.kidsAt v, t.tp base w = T) ∨ t.tq base v = T := by
  obtain ⟨hv, lv⟩ := RT.at_spec t hsp v
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hv
  obtain ⟨a1, a2⟩ := RT.tp_split t base hnd v (t.at v) lv A B hAB
  have hlen : (t.at v).euler.length = (RT.eulerL (t.at v).kids).length + 2 := by
    rw [RT.euler_eq (t.at v)]; simp
  by_cases hT : T = t.tq base v
  · exact Or.inr hT.symm
  left
  obtain ⟨X, k, Y, hL, hx1, hx2⟩ := RT.eulerL_at (t.at v).kids (T - base - A.length - 1) (by omega)
  have e : t.euler = (A ++ (v, false) :: RT.eulerL X) ++ k.euler ++ (RT.eulerL Y ++ [(v, true)] ++ B) := by
    rw [hAB, RT.euler_eq (t.at v), hL, RT.eulerL_append, RT.eulerL_cons, lv]
    simp [List.append_assoc]
  obtain ⟨b1, b2⟩ := RT.tp_split t base hnd k.lab k rfl _ _ e
  simp only [List.length_append, List.length_cons] at b1 b2
  have hkm : k.lab ∈ t.kidsAt v := by
    unfold RT.kidsAt; rw [hL]; simp
  by_cases hj : T - base - A.length - 1 = (RT.eulerL X).length
  · exact ⟨k.lab, hkm, by omega⟩
  · exact absurd ⟨by omega, by omega⟩ (hno k.lab hkm)

include hnd hsp in
/-- the root is outermost -/
theorem RT.root_outAt (v : W) : t.tp base t.lab ≤ t.tp base v ∧ t.tq base v ≤ t.tq base t.lab := by
  have := RT.sub_le t base hnd (RT.at_spec t hsp v).1 (RT.Sub.refl t)
  rw [(RT.at_spec t hsp v).2] at this; exact this

include hnd hsp in
/-- a proper interval-ancestor contains the parent -/
theorem RT.anc_parAt (v w : W) (hw : w ≠ t.lab) (h1 : t.tp base v < t.tp base w)
    (h2 : t.tq base w < t.tq base v) :
    t.tp base v ≤ t.tp base (t.parAt w) ∧ t.tq base (t.parAt w) ≤ t.tq base v := by
  obtain ⟨k, hk, hk1, hk2⟩ := RT.desc_kidAt t base hnd hsp v w h1 h2
  obtain ⟨s, k', hs, hsl, hk', hkl⟩ := RT.parAt_spec t hsp w hw
  obtain ⟨hv, lv⟩ := RT.at_spec t hsp v
  have hk't := RT.sub_trans (RT.sub_kid hk') hs
  have ik := RT.kid_strict t base hnd hs hk'
  rw [hsl, hkl] at ik
  have hwl := RT.tp_lt t base hnd hsp w
  rcases RT.lam2 hs (t.at v) hv with h | h | ⟨X, Y, Z, h⟩ | ⟨X, Y, Z, h⟩
  · have := RT.sub_le t base hnd h hv; rw [lv, hsl] at this; exact this
  · by_cases e : t.at v = s
    · rw [← hsl, ← e, lv]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · -- `v` inside a kid `k''` of the parent; `w` is that kid or a sibling of it
      obtain ⟨k'', hk'', hvk⟩ := RT.sub_down h e
      have hk''t := RT.sub_trans (RT.sub_kid hk'') hs
      have hin := RT.sub_le t base hnd hvk hk''t
      rw [lv] at hin
      by_cases e2 : k'' = k'
      · rw [e2, hkl] at hin; exfalso; omega
      · have hlab : k''.lab ≠ k'.lab := fun el => e2 (RT.sub_unique hk''t hk't el hnd)
        have hsib := RT.pos_siblings ⟨s, k'', hs, rfl, hk'', rfl⟩ ⟨s, k', hs, rfl, hk', rfl⟩ hlab hnd
        rw [hkl] at hsib
        have hw' := RT.tp_lt t base hnd hsp w
        exfalso
        unfold RT.tp RT.tq at *
        omega
  · have := RT.disj_lt t base hnd X Y Z h; rw [lv, hsl] at this; omega
  · have := RT.disj_lt t base hnd X Y Z h; rw [lv, hsl] at this; omega

end

end LNF.Reducible.DfsDel
