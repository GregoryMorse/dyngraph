module

public import LNF.Reducible.DfsDeletionRose

public section

/-! Rose trees with duplicate-free Euler tours: the tour determines the tree (`eulerL_inj`), each label
    names exactly one subtree (`sub_unique`), and positions nest: a child's events lie strictly inside
    its parent's, and earlier siblings finish before later ones start. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem RT.euler_ne_nil (t : RT W) : t.euler ≠ [] := by
  cases t with
  | node v ks => rw [RT.euler_node]; simp

theorem prefix_eq_of_idx {α : Type _} [DecidableEq α] (x : α) (A A' B B' : List α)
    (hA : x ∉ A) (hA' : x ∉ A') (h : A ++ x :: B = A' ++ x :: B') : A = A' ∧ B = B' := by
  have h1 := idxOf_mid x A B hA
  have h2 := idxOf_mid x A' B' hA'
  rw [h] at h1
  have hl : A.length = A'.length := by rw [← h1, h2]
  have := List.append_inj h hl
  exact ⟨this.1, List.cons.inj this.2 |>.2⟩

/-- a duplicate-free tour determines the list of trees -/
theorem RT.eulerL_inj : ∀ (n : Nat) (L1 L2 : List (RT W)), (RT.eulerL L1).length ≤ n →
    RT.eulerL L1 = RT.eulerL L2 → (RT.eulerL L1).Nodup → L1 = L2 := by
  intro n
  induction n with
  | zero =>
    intro L1 L2 hn heq _
    cases L1 with
    | nil =>
      cases L2 with
      | nil => rfl
      | cons t2 L2 =>
        rw [RT.eulerL_nil, RT.eulerL_cons] at heq
        exact absurd heq.symm (by simp [RT.euler_ne_nil])
    | cons t1 L1 =>
      rw [RT.eulerL_cons, List.length_append] at hn
      have : t1.euler.length ≠ 0 := fun h0 => RT.euler_ne_nil t1 (List.eq_nil_of_length_eq_zero h0)
      omega
  | succ n ih =>
    intro L1 L2 hn heq hnd
    cases L1 with
    | nil =>
      cases L2 with
      | nil => rfl
      | cons t2 L2 =>
        rw [RT.eulerL_nil, RT.eulerL_cons] at heq
        exact absurd heq.symm (by simp [RT.euler_ne_nil])
    | cons t1 L1 =>
      cases L2 with
      | nil =>
        rw [RT.eulerL_nil, RT.eulerL_cons] at heq
        exact absurd heq (by simp [RT.euler_ne_nil])
      | cons t2 L2 =>
        cases t1 with
        | node p ks1 =>
        cases t2 with
        | node p2 ks2 =>
        rw [RT.eulerL_cons, RT.eulerL_cons, RT.euler_node, RT.euler_node] at heq
        have hp : p = p2 := by
          have := congrArg List.head? heq
          simp at this
          exact this
        subst hp
        rw [RT.eulerL_cons, RT.euler_node] at hnd hn
        -- split at the unique exit event of `p`
        have e1 : (p, false) :: (RT.eulerL ks1 ++ [(p, true)]) ++ RT.eulerL L1 =
            ((p, false) :: RT.eulerL ks1) ++ (p, true) :: RT.eulerL L1 := by simp
        have e2 : (p, false) :: (RT.eulerL ks2 ++ [(p, true)]) ++ RT.eulerL L2 =
            ((p, false) :: RT.eulerL ks2) ++ (p, true) :: RT.eulerL L2 := by simp
        rw [e1, e2] at heq
        rw [e1] at hnd hn
        have hnot : ∀ (X Y : List (W × Bool)), (X ++ (p, true) :: Y).Nodup → (p, true) ∉ X := by
          intro X Y h hm
          exact (List.nodup_append.mp h).2.2 _ hm _ List.mem_cons_self rfl
        have hnd2 : (((p, false) :: RT.eulerL ks2) ++ (p, true) :: RT.eulerL L2).Nodup := by
          rw [← heq]; exact hnd
        obtain ⟨hA, hB⟩ := prefix_eq_of_idx (p, true) _ _ _ _ (hnot _ _ hnd) (hnot _ _ hnd2) heq
        have hks : RT.eulerL ks1 = RT.eulerL ks2 := (List.cons.inj hA).2
        have hnd' := (List.nodup_append.mp hnd)
        have hks1 : (RT.eulerL ks1).Nodup := (List.nodup_cons.mp hnd'.1).2
        have hL1 : (RT.eulerL L1).Nodup := (List.nodup_cons.mp hnd'.2.1).2
        simp only [List.length_append, List.length_cons] at hn
        rw [ih ks1 ks2 (by omega) hks hks1, ih L1 L2 (by omega) hB hL1]

omit [DecidableEq W] in
theorem RT.sub_nodup {s t : RT W} (h : RT.Sub s t) (hnd : t.euler.Nodup) : s.euler.Nodup := by
  obtain ⟨A, B, hAB⟩ := RT.sub_infix h
  rw [hAB] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

/-- in a duplicate-free tree each label names one subtree -/
theorem RT.sub_unique {s1 s2 t : RT W} (h1 : RT.Sub s1 t) (h2 : RT.Sub s2 t) (hl : s1.lab = s2.lab)
    (hnd : t.euler.Nodup) : s1 = s2 := by
  obtain ⟨A1, B1, e1⟩ := RT.sub_infix h1
  obtain ⟨A2, B2, e2⟩ := RT.sub_infix h2
  obtain ⟨body1, hb1⟩ := RT.euler_lab s1
  obtain ⟨body2, hb2⟩ := RT.euler_lab s2
  rw [hl] at hb1
  generalize s2.lab = p at hb1 hb2
  -- equal starting position of `(p,false)`
  have f1 : t.euler = A1 ++ (p, false) :: (body1 ++ [(p, true)] ++ B1) := by rw [e1, hb1]; simp
  have f2 : t.euler = A2 ++ (p, false) :: (body2 ++ [(p, true)] ++ B2) := by rw [e2, hb2]; simp
  have hn1 : (p, false) ∉ A1 := by
    intro m; rw [f1] at hnd; exact (List.nodup_append.mp hnd).2.2 _ m _ List.mem_cons_self rfl
  have hn2 : (p, false) ∉ A2 := by
    intro m; rw [f2] at hnd; exact (List.nodup_append.mp hnd).2.2 _ m _ List.mem_cons_self rfl
  have hAA := prefix_eq_of_idx (p, false) A1 A2 _ _ hn1 hn2 (f1.symm.trans f2)
  -- equal ending position of `(p,true)`
  have g1 : body1 ++ [(p, true)] ++ B1 = body1 ++ (p, true) :: B1 := by simp
  have g2 : body2 ++ [(p, true)] ++ B2 = body2 ++ (p, true) :: B2 := by simp
  have hrest := hAA.2
  rw [g1, g2] at hrest
  have hnd' : (body1 ++ (p, true) :: B1).Nodup := by
    rw [f1, g1] at hnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
  have hnd2 : (body2 ++ (p, true) :: B2).Nodup := by rw [← hrest]; exact hnd'
  have hm1 : (p, true) ∉ body1 := fun m => (List.nodup_append.mp hnd').2.2 _ m _ List.mem_cons_self rfl
  have hm2 : (p, true) ∉ body2 := fun m => (List.nodup_append.mp hnd2).2.2 _ m _ List.mem_cons_self rfl
  have hbb := prefix_eq_of_idx (p, true) body1 body2 B1 B2 hm1 hm2 hrest
  have heu : s1.euler = s2.euler := by rw [hb1, hb2, hbb.1]
  have hs := RT.sub_nodup h1 hnd
  have := RT.eulerL_inj (s1.euler.length) [s1] [s2]
    (by rw [RT.eulerL_cons, RT.eulerL_nil]; simp)
    (by simp only [RT.eulerL_cons, RT.eulerL_nil, heu])
    (by rw [RT.eulerL_cons, RT.eulerL_nil, List.append_nil]; exact hs)
  exact List.cons.inj this |>.1

/-- `u` is a child of `p` in `t` -/
@[expose] def RT.ParentRel (t : RT W) (p u : W) : Prop :=
  ∃ s k, RT.Sub s t ∧ s.lab = p ∧ k ∈ s.kids ∧ k.lab = u

/-- position of an event in the tour of `t` -/
@[expose] def RT.pos (t : RT W) (e : W × Bool) : Nat := t.euler.idxOf e

theorem RT.node_kids (s : RT W) : s = RT.node s.lab s.kids := by
  cases s; rfl

/-- a node's entry precedes its exit -/
theorem RT.pos_in_out {s t : RT W} (h : RT.Sub s t) (hnd : t.euler.Nodup) :
    t.pos (s.lab, false) < t.pos (s.lab, true) := by
  obtain ⟨A, B, hAB⟩ := RT.sub_infix h
  obtain ⟨body, hb⟩ := RT.euler_lab s
  unfold RT.pos
  apply idxOf_lt_of_split t.euler hnd _ _ A (body ++ (s.lab, true) :: B)
  · rw [hAB, hb]; simp
  · simp

/-- a child lies strictly inside its parent -/
theorem RT.pos_parent {t : RT W} {p u : W} (h : t.ParentRel p u) (hnd : t.euler.Nodup) :
    t.pos (p, false) < t.pos (u, false) ∧ t.pos (u, true) < t.pos (p, true) := by
  obtain ⟨s, k, hs, hsl, hk, hkl⟩ := h
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hs
  obtain ⟨X, Y, hXY⟩ := RT.eulerL_mem k s.kids hk
  obtain ⟨body, hb⟩ := RT.euler_lab k
  have he : t.euler = A ++ (p, false) :: (X ++ (u, false) :: (body ++ (u, true) :: (Y ++ (p, true) :: B))) := by
    rw [hAB, RT.node_kids s, RT.euler_node, hXY, hb, hsl, hkl]; simp
  unfold RT.pos
  constructor
  · exact idxOf_lt_of_split t.euler hnd _ _ A _ he (by simp)
  · apply idxOf_lt_of_split t.euler hnd _ _ (A ++ (p, false) :: (X ++ (u, false) :: body))
      (Y ++ (p, true) :: B)
    · rw [he]; simp
    · simp

/-- of two distinct members of a list, one comes first -/
theorem list_two {α : Type _} (a b : α) (hab : a ≠ b) : ∀ (l : List α), a ∈ l → b ∈ l →
    (∃ X Y, l = X ++ a :: Y ∧ b ∈ Y) ∨ (∃ X Y, l = X ++ b :: Y ∧ a ∈ Y) := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp)
  | cons x l ih =>
    intro ha hb
    rcases List.mem_cons.mp ha with e | e
    · subst e
      rcases List.mem_cons.mp hb with e2 | e2
      · exact absurd e2.symm hab
      · exact Or.inl ⟨[], l, rfl, e2⟩
    · rcases List.mem_cons.mp hb with e2 | e2
      · subst e2; exact Or.inr ⟨[], l, rfl, e⟩
      · rcases ih e e2 with ⟨X, Y, h1, h2⟩ | ⟨X, Y, h1, h2⟩
        · exact Or.inl ⟨x :: X, Y, by rw [h1]; rfl, h2⟩
        · exact Or.inr ⟨x :: X, Y, by rw [h1]; rfl, h2⟩

/-- two distinct children of the same parent have disjoint intervals -/
theorem RT.pos_siblings {t : RT W} {p u w : W} (hu : t.ParentRel p u) (hw : t.ParentRel p w) (huw : u ≠ w)
    (hnd : t.euler.Nodup) :
    t.pos (u, true) < t.pos (w, false) ∨ t.pos (w, true) < t.pos (u, false) := by
  obtain ⟨s, ku, hs, hsl, hku, hkul⟩ := hu
  obtain ⟨s', kw, hs', hsl', hkw, hkwl⟩ := hw
  have hss : s = s' := RT.sub_unique hs hs' (by rw [hsl, hsl']) hnd
  subst hss
  have hne : ku ≠ kw := fun e => huw (by rw [← hkul, ← hkwl, e])
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hs
  have key : ∀ (k1 k2 : RT W) (v1 v2 : W), k1.lab = v1 → k2.lab = v2 →
      (∃ X Y, s.kids = X ++ k1 :: Y ∧ k2 ∈ Y) → t.pos (v1, true) < t.pos (v2, false) := by
    intro k1 k2 v1 v2 h1 h2 hord
    obtain ⟨X', Y', Z', hE⟩ := RT.eulerL_two k1 k2 s.kids (List.Pairwise.imp (fun _ => trivial)
      (List.pairwise_of_forall (fun _ _ => True.intro))) hord
    obtain ⟨b1, hb1⟩ := RT.euler_lab k1
    obtain ⟨b2, hb2⟩ := RT.euler_lab k2
    have he : t.euler = (A ++ (s.lab, false) :: (X' ++ (v1, false) :: b1)) ++ (v1, true) ::
        (Y' ++ (v2, false) :: (b2 ++ (v2, true) :: (Z' ++ (s.lab, true) :: B))) := by
      rw [hAB, RT.node_kids s, RT.euler_node, hE, hb1, hb2, h1, h2]; simp [RT.lab]
    unfold RT.pos
    exact idxOf_lt_of_split t.euler hnd _ _ _ _ he (by simp)
  rcases list_two ku kw hne s.kids hku hkw with h | h
  · exact Or.inl (key ku kw u w hkul hkwl h)
  · exact Or.inr (key kw ku w u hkwl hkul h)

/-- every entry event of a tour belongs to a subtree with that label -/
theorem RT.sub_of_mem : ∀ (n : Nat) (t : RT W), t.euler.length ≤ n → ∀ v, (v, false) ∈ t.euler →
    ∃ s, RT.Sub s t ∧ s.lab = v := by
  intro n
  induction n with
  | zero =>
    intro t hn v _
    have : t.euler.length ≠ 0 := fun h0 => RT.euler_ne_nil t (List.eq_nil_of_length_eq_zero h0)
    omega
  | succ n ih =>
    intro t hn v hv
    cases t with
    | node p ks =>
    rw [RT.euler_node] at hv hn
    rcases List.mem_cons.mp hv with e | e
    · exact ⟨RT.node p ks, RT.Sub.refl _, by rw [(Prod.mk.inj e).1]; rfl⟩
    · rcases List.mem_append.mp e with e | e
      · -- inside some kid's tour
        have key : ∀ (L : List (RT W)), (RT.eulerL L).length ≤ n → (v, false) ∈ RT.eulerL L →
            ∃ k ∈ L, ∃ s, RT.Sub s k ∧ s.lab = v := by
          intro L
          induction L with
          | nil => intro _ h; rw [RT.eulerL_nil] at h; simp at h
          | cons k L ihL =>
            intro hl h
            rw [RT.eulerL_cons] at h hl
            rw [List.length_append] at hl
            rcases List.mem_append.mp h with h | h
            · obtain ⟨s, hs, hsl⟩ := ih k (by omega) v h
              exact ⟨k, List.mem_cons_self, s, hs, hsl⟩
            · obtain ⟨k', hk', s, hs, hsl⟩ := ihL (by omega) h
              exact ⟨k', List.mem_cons_of_mem _ hk', s, hs, hsl⟩
        simp only [List.length_cons, List.length_append] at hn
        obtain ⟨k, hk, s, hs, hsl⟩ := key ks (by simp at hn; omega) e
        exact ⟨s, RT.Sub.child s p ks k hk hs, hsl⟩
      · simp at e

/-- a proper subtree hangs under some node -/
theorem RT.sub_parent {s t : RT W} (h : RT.Sub s t) (hne : s ≠ t) :
    ∃ s', RT.Sub s' t ∧ s ∈ s'.kids := by
  induction h with
  | refl => exact absurd rfl hne
  | child v ks k hk hsk ih =>
    by_cases e : s = k
    · subst e; exact ⟨RT.node v ks, RT.Sub.refl _, hk⟩
    · obtain ⟨s', hs', hm⟩ := ih e
      exact ⟨s', RT.Sub.child s' v ks k hk hs', hm⟩

end LNF.Reducible.DfsDel
