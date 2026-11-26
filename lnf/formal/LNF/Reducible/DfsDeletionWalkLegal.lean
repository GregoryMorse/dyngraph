module

public import LNF.Reducible.DfsDeletionWalkSep
public import LNF.Reducible.DfsDeletionRoseJungle

public section

/-! Theorem A of `DFS_DELETION_PROOF.md`: the oracle walk's result `J_W` is a legal DFS state of the new
    graph `G'`.  The walk's call tree (`walkTree`) has the walk's event list as its Euler tour, so it gives
    a `StructuredTree` (L1-L3) with stamps `a root + position`.  L4: every parent-child pair of the call
    tree is a graph edge, an old tree edge other than `(x,y)`, or a group edge.  L5 (no forward-cross) by
    the four cases of the proof: `C -> C` and `P -> C` by the exit covers, `C -> P` by the early prefix
    (W1) and F2, `P -> P` by the preserved order of `P`-events.  The result is a `Configuration` of `G'`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

open LNF

universe u

section Generic

variable {W : Type u} [DecidableEq W]

theorem root_notC (c : Cfg W) (I : WIn W) (H : WHyp c I) : inCW I c.root = false := by
  cases h : inCW I c.root with
  | false => rfl
  | true =>
    have hd := (inCW_iff c I H c.root).mp h
    have hr := H.old.rootAll c.y
    have := H.old.ainj c.root c.y (by have := hd.1; omega)
    exact absurd this.symm H.y_root

/-! `Before` as a two-element sublist, and positions. -/

theorem before_sublist {α : Type _} (L : List α) (e1 e2 : α) (h : Before L e1 e2) : [e1, e2].Sublist L := by
  obtain ⟨L1, L2, rfl, hm⟩ := h
  have h1 : [e1].Sublist L1 := List.singleton_sublist.mpr hm
  have h2 : [e2].Sublist (e2 :: L2) := List.singleton_sublist.mpr List.mem_cons_self
  simpa using h1.append h2

theorem sublist_before {α : Type _} (L : List α) (e1 e2 : α) (h : [e1, e2].Sublist L) : Before L e1 e2 := by
  obtain ⟨r1, r2, rfl, h1, h2⟩ := List.cons_sublist_iff.mp h
  have h2' : e2 ∈ r2 := List.singleton_sublist.mp h2
  obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h2'
  exact ⟨r1 ++ s1, s2, by simp, List.mem_append_left _ h1⟩

theorem before_idx {α : Type _} [DecidableEq α] (L : List α) (hnd : L.Nodup) (e1 e2 : α) (h : Before L e1 e2) :
    L.idxOf e1 < L.idxOf e2 := by
  obtain ⟨L1, L2, rfl, hm⟩ := h
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
  exact idxOf_lt_of_split _ hnd e1 e2 A (B ++ e2 :: L2) (by simp) (by simp)

theorem idx_before {α : Type _} [DecidableEq α] : ∀ (L : List α) (e1 e2 : α), e1 ∈ L → e2 ∈ L →
    L.idxOf e1 < L.idxOf e2 → Before L e1 e2 := by
  intro L
  induction L with
  | nil => intro e1 e2 h; simp at h
  | cons x L ih =>
    intro e1 e2 h1 h2 h
    by_cases hx1 : x = e1
    · subst hx1
      have hx2 : x ≠ e2 := by
        intro e; subst e; simp at h
      have h2' : e2 ∈ L := by
        rcases List.mem_cons.mp h2 with e | e
        · exact absurd e.symm hx2
        · exact e
      obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h2'
      exact ⟨x :: s1, s2, by simp, List.mem_cons_self⟩
    · by_cases hx2 : x = e2
      · subst hx2; simp at h
      · have h1' : e1 ∈ L := by
          rcases List.mem_cons.mp h1 with e | e
          · exact absurd e.symm hx1
          · exact e
        have h2' : e2 ∈ L := by
          rcases List.mem_cons.mp h2 with e | e
          · exact absurd e.symm hx2
          · exact e
        simp only [List.idxOf_cons, beq_iff_eq, hx1, hx2, ite_false] at h
        have := ih e1 e2 h1' h2' (by simp at h; omega)
        exact before_left [x] L e1 e2 this

/-- a sublist of a list whose times are consecutive is ordered by time -/
theorem sub_times_lt {α : Type _} (L : List α) (f : α → Nat) (s n : Nat) (hL : L.map f = List.range' s n)
    (e1 e2 : α) (h : [e1, e2].Sublist L) : f e1 < f e2 := by
  have h1 := h.map f
  rw [hL] at h1
  have := (List.pairwise_lt_range' (s := s) (n := n)).sublist h1
  simpa using this

/-- F2: a `C`-vertex's edge out of `C` goes to an early vertex -/
theorem edge_C_P (c : Cfg W) (I : WIn W) (H : WHyp c I) (u v : W) (hv : v ∈ c.gsucc u)
    (huC : inCW I u = true) (hvC : inCW I v = false) : I.a v < I.a c.y := by
  have hu := (inCW_iff c I H u).mp huC
  have h1 := H.nofwd u v hv
  have h2 := H.abne v u
  have := H.old.ab u
  rcases notC_split c I H v hvC with h | h
  · exact h
  · have := hu.2; omega

/-- every vertex is entered by the walk -/
theorem walk_spans (c : Cfg W) (I : WIn W) (H : WHyp c I) (hd : Dense c I.a I.b) (N nb : Nat)
    (hN : I.b c.root - I.a c.root < N) (hnb : I.cl.length ≤ nb) (v : W) : (v, false) ∈ walkEv c I N nb := by
  cases hv : inCW I v with
  | false =>
    have ht := otour_times c I.T0 I.a I.b H.old hd N c.root hN
    have hr := H.old.rootAll v
    have hab := H.old.ab v
    have hm : I.a v ∈ (otour c I.T0 N c.root).map (timeOf I.a I.b) := by
      rw [ht, List.mem_range'_1]; omega
    obtain ⟨e, he, hte⟩ := List.mem_map.mp hm
    have hev : e = (v, false) := by
      obtain ⟨w, bw⟩ := e
      cases bw with
      | false =>
        simp only [timeOf, Bool.false_eq_true, ite_false] at hte
        rw [H.old.ainj w v hte]
      | true =>
        simp only [timeOf, ite_true] at hte
        exact absurd hte (Ne.symm (H.abne v w))
    subst hev
    have h1 : (v, false) ∈ (otour c I.T0 N c.root).filter (notCEv I) :=
      List.mem_filter.mpr ⟨he, by simp [notCEv, hv]⟩
    rw [← walk_filter_eq c I H N nb (root_notC c I H)] at h1
    exact (List.mem_filter.mp h1).1
  | true =>
    have hy : c.y ∈ I.cl := (H.cl_iff c.y).mpr ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hpos := List.length_pos_of_mem hy
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, nb = k + 1 := ⟨nb - 1, by omega⟩
    have hok := walkW_markC c I H (k + 1) (n + 1) c.root [] (root_notC c I H)
    have hm : v ∈ (walkW c I (k + 1) (n + 1) c.root []).2 := by
      simp only [walkW]
      apply seqL_mono _ (walkW_mono c I (k + 1) n)
      apply blkL_marks_all (inCW I) _ (blockW_mono c (inCW I) (k + 1)) (fun v M => blockW_marks c (inCW I) k v M)
      · unfold grpOf; exact List.mem_filter.mpr ⟨(inCW_iff2 I v).mp hv, by simp⟩
      · exact hv
    rcases (hok.marks v).mp hm with h | h
    · simp at h
    · simp only [cpart] at h
      exact (List.mem_filter.mp h).1

/-- L5: no edge of `G'` is forward-cross in the walk's numbering -/
theorem walk_L5 (c : Cfg W) (I : WIn W) (H : WHyp c I) (hd : Dense c I.a I.b) (N nb : Nat)
    (hN : I.b c.root - I.a c.root < N) (hnb : I.cl.length ≤ nb) (u v : W) (hv : v ∈ c.gsucc u) :
    ¬ (walkEv c I N nb).idxOf (u, true) < (walkEv c I N nb).idxOf (v, false) := by
  intro hlt
  have hroot := root_notC c I H
  have hnd := walkEv_nodup c I H hd N nb hN hroot
  have hmv := walk_spans c I H hd N nb hN hnb v
  have hmu : (u, true) ∈ walkEv c I N nb := by
    by_cases hm : (u, true) ∈ walkEv c I N nb
    · exact hm
    · have h1 := List.idxOf_eq_length hm
      have h2 : (walkEv c I N nb).idxOf (v, false) ≤ (walkEv c I N nb).length := List.idxOf_le_length
      omega
  have back : Before (walkEv c I N nb) (v, false) (u, true) → False := by
    intro hb
    have := before_idx _ hnd _ _ hb
    omega
  have hcov := walkW_cover c I H nb hnb N c.root [] [] hroot (fun w hw => by simp at hw)
  cases huC : inCW I u with
  | true =>
    cases hvC : inCW I v with
    | true =>
      have := hcov.1 u hmu huC v hv hvC
      rw [List.nil_append] at this
      exact back this
    | false =>
      have hsep := walkW_sep c I H nb N c.root [] hroot
      have hav := edge_C_P c I H u v hv huC hvC
      apply back
      apply sep_before c I _ hsep (v, false) (u, true) hmv _ hmu _
      · simp [earlyEv, hvC, timeOf, hav]
      · simp [earlyEv, huC]
  | false =>
    cases hvC : inCW I v with
    | true =>
      have hg : v ∈ grpOf c I u := List.mem_filter.mpr ⟨(inCW_iff2 I v).mp hvC, by simp [hv]⟩
      have := hcov.2 u hmu huC v hg
      rw [List.nil_append] at this
      exact back this
    | false =>
      -- `P -> P`: the order of `P`-events is the old one
      have hs := before_sublist _ _ _ (idx_before _ _ _ hmu hmv hlt)
      have hs2 := hs.filter (notCEv I)
      rw [walk_filter_eq c I H N nb hroot] at hs2
      have hfp : [(u, true), (v, false)].filter (notCEv I) = [(u, true), (v, false)] := by
        simp [notCEv, huC, hvC]
      rw [hfp] at hs2
      have := sub_times_lt _ (timeOf I.a I.b) _ _ (otour_times c I.T0 I.a I.b H.old hd N c.root hN) _ _
        (hs2.trans List.filter_sublist)
      simp only [timeOf, ite_true, Bool.false_eq_true, ite_false] at this
      exact H.nofwd u v hv this

/-! L4: the edges of the call tree. -/

/-- the edge kinds of the walk tree: graph edge, old tree edge other than `(x,y)`, or group edge -/
def TE (c : Cfg W) (I : WIn W) (p k : W) : Prop :=
  k ∈ c.gsucc p ∨ (k ∈ kidsOf c I.T0 p ∧ k ≠ c.y) ∨ k ∈ grpOf c I p

/-- every parent-child pair of the tree satisfies `E` -/
def RT.AllE (E : W → W → Prop) (t : RT W) : Prop := ∀ s, RT.Sub s t → ∀ k ∈ s.kids, E s.lab k.lab

omit [DecidableEq W] in
theorem RT.allE_node (E : W → W → Prop) (p : W) (ks : List (RT W)) (h1 : ∀ k ∈ ks, E p k.lab)
    (h2 : ∀ k ∈ ks, RT.AllE E k) : RT.AllE E (RT.node p ks) := by
  intro s hs
  cases hs with
  | refl => exact h1
  | child _ _ k hk hsk => exact h2 k hk s hsk

omit [DecidableEq W] in
theorem seqL_trees (P : W → RT W → Prop) (rec : W → List W → List (RT W) × List W)
    (h : ∀ v M, ∀ t ∈ (rec v M).1, P v t) :
    ∀ (l M : List W), ∀ t ∈ (seqL rec l M).1, ∃ v ∈ l, P v t := by
  intro l
  induction l with
  | nil => intro M t ht; simp [seqL] at ht
  | cons v l ih =>
    intro M t ht
    simp only [seqL] at ht
    rcases List.mem_append.mp ht with h' | h'
    · exact ⟨v, List.mem_cons_self, h v M t h'⟩
    · obtain ⟨w, hw, hp⟩ := ih _ t h'
      exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩

theorem blkL_trees (P : W → RT W → Prop) (inC : W → Bool) (rec : W → List W → List (RT W) × List W)
    (h : ∀ v M, ∀ t ∈ (rec v M).1, P v t) :
    ∀ (l M : List W), ∀ t ∈ (blkL inC rec l M).1, ∃ v ∈ l, P v t := by
  intro l
  induction l with
  | nil => intro M t ht; simp [blkL] at ht
  | cons v l ih =>
    intro M t ht
    unfold blkL at ht
    split at ht
    · rcases List.mem_append.mp ht with h' | h'
      · exact ⟨v, List.mem_cons_self, h v M t h'⟩
      · obtain ⟨w, hw, hp⟩ := ih _ t h'
        exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩
    · obtain ⟨w, hw, hp⟩ := ih _ t ht
      exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩

theorem blockT_good (c : Cfg W) (I : WIn W) :
    ∀ (n : Nat) (z : W) (M : List W), ∀ t ∈ (blockT c (inCW I) n z M).1, t.lab = z ∧ RT.AllE (TE c I) t := by
  intro n
  induction n with
  | zero => intro z M t ht; simp [blockT] at ht
  | succ n ih =>
    intro z M t ht
    simp only [blockT, List.mem_singleton] at ht
    subst ht
    have hk := blkL_trees (fun v t => t.lab = v ∧ RT.AllE (TE c I) t) (inCW I) _ ih (c.gsucc z) (z :: M)
    refine ⟨rfl, RT.allE_node _ _ _ ?_ ?_⟩
    · intro k hkm
      obtain ⟨v, hv, hp⟩ := hk k hkm
      left; rw [hp.1]; exact hv
    · intro k hkm
      obtain ⟨v, _, hp⟩ := hk k hkm
      exact hp.2

theorem walkT_good (c : Cfg W) (I : WIn W) (nb : Nat) :
    ∀ (n : Nat) (q : W) (M : List W), ∀ t ∈ (walkT c I nb n q M).1, t.lab = q ∧ RT.AllE (TE c I) t := by
  intro n
  induction n with
  | zero => intro q M t ht; simp [walkT] at ht
  | succ n ih =>
    intro q M t ht
    simp only [walkT, List.mem_singleton] at ht
    subst ht
    have hb := blockT_good c I nb
    have key : ∀ k ∈ (seqL (walkT c I nb n) (kidsBefore c I q) M).1 ++
        (blkL (inCW I) (blockT c (inCW I) nb) (grpOf c I q) (seqL (walkT c I nb n) (kidsBefore c I q) M).2).1 ++
        (seqL (walkT c I nb n) (kidsAfter c I q) (blkL (inCW I) (blockT c (inCW I) nb) (grpOf c I q)
          (seqL (walkT c I nb n) (kidsBefore c I q) M).2).2).1,
        TE c I q k.lab ∧ RT.AllE (TE c I) k := by
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨v, hv, hp⟩ := seqL_trees (fun v t => t.lab = v ∧ RT.AllE (TE c I) t) _ ih _ _ k hk
          have := kid_before_mem c I q v hv
          refine ⟨?_, hp.2⟩
          right; left; rw [hp.1]; exact ⟨this.1, this.2.1⟩
        · obtain ⟨v, hv, hp⟩ := blkL_trees (fun v t => t.lab = v ∧ RT.AllE (TE c I) t) (inCW I) _ hb _ _ k hk
          refine ⟨?_, hp.2⟩
          right; right; rw [hp.1]; exact hv
      · obtain ⟨v, hv, hp⟩ := seqL_trees (fun v t => t.lab = v ∧ RT.AllE (TE c I) t) _ ih _ _ k hk
        have := kid_after_mem c I q v hv
        refine ⟨?_, hp.2⟩
        right; left; rw [hp.1]; exact ⟨this.1, this.2.1⟩
    exact ⟨rfl, RT.allE_node _ _ _ (fun k hk => (key k hk).1) (fun k hk => (key k hk).2)⟩

theorem walkTree_mem (c : Cfg W) (I : WIn W) (n nb : Nat) :
    walkTree c I (n + 1) nb ∈ (walkT c I nb (n + 1) c.root []).1 := by
  simp [walkTree, walkT]

theorem walkTree_lab (c : Cfg W) (I : WIn W) (n nb : Nat) : (walkTree c I n nb).lab = c.root := rfl

theorem walkTree_good (c : Cfg W) (I : WIn W) (n nb : Nat) : RT.AllE (TE c I) (walkTree c I (n + 1) nb) :=
  (walkT_good c I nb (n + 1) c.root [] _ (walkTree_mem c I n nb)).2

/-- L4: a non-root parent in the call tree has the child among its successors in `G'` -/
theorem walk_L4 (c : Cfg W) (I : WIn W) (H : WHyp c I) (n nb : Nat) (p k : W)
    (h : (walkTree c I (n + 1) nb).ParentRel p k) (hp : p ≠ c.root) : k ∈ c.gsucc p := by
  obtain ⟨s, kt, hs, hsl, hk, hkl⟩ := h
  have := walkTree_good c I n nb s hs kt hk
  rw [hsl, hkl] at this
  rcases this with h1 | h1 | h1
  · exact h1
  · exact H.tree_edges p k h1.1 hp h1.2
  · unfold grpOf at h1
    have := (List.mem_filter.mp h1).2
    simp only [decide_eq_true_eq] at this
    rcases this with e | e
    · exact absurd e hp
    · exact e

/-- every vertex other than the root has a parent in the call tree -/
theorem walk_parent_exists (c : Cfg W) (I : WIn W) (H : WHyp c I) (hd : Dense c I.a I.b) (n nb : Nat)
    (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb) (v : W) (hv : v ≠ c.root) :
    ∃ p, (walkTree c I (n + 1) nb).ParentRel p v := by
  have hm := walk_spans c I H hd (n + 1) nb hN hnb v
  rw [← walkTree_euler] at hm
  obtain ⟨s, hs, hl⟩ := RT.sub_of_mem _ (walkTree c I (n + 1) nb) (Nat.le_refl _) v hm
  have hne : s ≠ walkTree c I (n + 1) nb := by
    intro e; rw [e, walkTree_lab] at hl; exact hv hl.symm
  obtain ⟨s', hs', hmem⟩ := RT.sub_parent hs hne
  exact ⟨s'.lab, s', s, hs', rfl, hmem, hl⟩

end Generic

/-! The configuration of `G'` (vertices `V`, virtual root `none`). -/

section Config

variable {V : Type u} [DecidableEq V]

/-- the walk's structured tree: parents `par`, stamps `a root + position in W` -/
@[expose] def walkStructured (c : Cfg (Option V)) (I : WIn (Option V)) (H : WHyp c I) (hd : Dense c I.a I.b)
    (hr : c.root = none) (n nb : Nat) (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb)
    (par : V → Option V) (hpar : ∀ v, (walkTree c I (n + 1) nb).ParentRel (par v) (some v)) :
    StructuredTree V :=
  RT.toStructured (walkTree c I (n + 1) nb) (I.a c.root) par hr
    (by rw [walkTree_euler]; exact walkEv_nodup c I H hd (n + 1) nb hN (root_notC c I H))
    (by
      intro x
      have hm := walk_spans c I H hd (n + 1) nb hN hnb x
      rw [← walkTree_euler] at hm
      exact RT.sub_of_mem _ _ (Nat.le_refl _) x hm)
    hpar

theorem walkStructured_pre (c : Cfg (Option V)) (I : WIn (Option V)) (H : WHyp c I) (hd : Dense c I.a I.b)
    (hr : c.root = none) (n nb : Nat) (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb)
    (par : V → Option V) (hpar : ∀ v, (walkTree c I (n + 1) nb).ParentRel (par v) (some v)) (x : Option V) :
    (walkStructured c I H hd hr n nb hN hnb par hpar).pre x = wTime c I (n + 1) nb (x, false) := by
  unfold walkStructured wTime
  simp only [RT.toStructured, RT.pos]
  rw [walkTree_euler]

theorem walkStructured_post (c : Cfg (Option V)) (I : WIn (Option V)) (H : WHyp c I) (hd : Dense c I.a I.b)
    (hr : c.root = none) (n nb : Nat) (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb)
    (par : V → Option V) (hpar : ∀ v, (walkTree c I (n + 1) nb).ParentRel (par v) (some v)) (x : Option V) :
    (walkStructured c I H hd hr n nb hN hnb par hpar).post x = wTime c I (n + 1) nb (x, true) := by
  unfold walkStructured wTime
  simp only [RT.toStructured, RT.pos]
  rw [walkTree_euler]

/-- Theorem A: the walk's result is a DFS configuration of the new graph `G'` (edges `c.gsucc`) -/
def walkConfig (c : Cfg (Option V)) (I : WIn (Option V)) (H : WHyp c I) (hd : Dense c I.a I.b)
    (hr : c.root = none) (n nb : Nat) (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb)
    (par : V → Option V) (hpar : ∀ v, (walkTree c I (n + 1) nb).ParentRel (par v) (some v)) :
    Configuration V where
  edge := fun x y => some y ∈ c.gsucc (some x)
  jungle := (walkStructured c I H hd hr n nb hN hnb par hpar).toJungle
  real_tree_edges := by
    intro x y h
    have h' : par y = some x := h
    have hp := hpar y
    rw [h'] at hp
    exact walk_L4 c I H n nb (some x) (some y) hp (by rw [hr]; exact Option.some_ne_none x)
  dfs_valid := by
    intro a b hab
    let J := (walkStructured c I H hd hr n nb hN hnb par hpar).toJungle
    rcases hab with ⟨x, y, rfl, rfl, hxy⟩ | ⟨rfl, y, rfl, _⟩
    · rcases J.interval_laminar (some x) (some y) with h | h | h | h
      · exact Or.inl ((J.ancestry_intervals _ _).mpr h)
      · exact Or.inr (Or.inl ((J.ancestry_intervals _ _).mpr h))
      · exfalso
        have e1 := walkStructured_post c I H hd hr n nb hN hnb par hpar (some x)
        have e2 := walkStructured_pre c I H hd hr n nb hN hnb par hpar (some y)
        have h' : (walkStructured c I H hd hr n nb hN hnb par hpar).post (some x) <
            (walkStructured c I H hd hr n nb hN hnb par hpar).pre (some y) := h
        rw [e1, e2] at h'
        unfold wTime at h'
        exact walk_L5 c I H hd (n + 1) nb hN hnb (some x) (some y) hxy (by omega)
      · exact Or.inr (Or.inr h)
    · exact Or.inl (J.spans y)

/-- a parent function read off the call tree -/
@[expose] noncomputable def walkPar (t : RT (Option V)) (v : V) : Option V :=
  open Classical in if h : ∃ p, t.ParentRel p (some v) then Classical.choose h else none

theorem walkPar_spec (c : Cfg (Option V)) (I : WIn (Option V)) (H : WHyp c I) (hd : Dense c I.a I.b)
    (hr : c.root = none) (n nb : Nat) (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb) (v : V) :
    (walkTree c I (n + 1) nb).ParentRel (walkPar (walkTree c I (n + 1) nb) v) (some v) := by
  have h := walk_parent_exists c I H hd n nb hN hnb (some v) (by rw [hr]; exact Option.some_ne_none v)
  unfold walkPar
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- Theorem A, packaged: `J_W` (stamps `wTime`, parents from the call tree) is a legal DFS configuration
    of `G'` -/
theorem walk_legal (c : Cfg (Option V)) (I : WIn (Option V)) (H : WHyp c I) (hd : Dense c I.a I.b)
    (hr : c.root = none) (n nb : Nat) (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb) :
    ∃ C : Configuration V, (∀ x y, C.edge x y ↔ some y ∈ c.gsucc (some x)) ∧
      (∀ v, (walkTree c I (n + 1) nb).ParentRel (C.jungle.parent v) (some v)) ∧
      (∀ x, C.jungle.pre x = wTime c I (n + 1) nb (x, false)) ∧
      (∀ x, C.jungle.post x = wTime c I (n + 1) nb (x, true)) :=
  ⟨walkConfig c I H hd hr n nb hN hnb _ (walkPar_spec c I H hd hr n nb hN hnb),
    fun _ _ => Iff.rfl, walkPar_spec c I H hd hr n nb hN hnb,
    walkStructured_pre c I H hd hr n nb hN hnb _ (walkPar_spec c I H hd hr n nb hN hnb),
    walkStructured_post c I H hd hr n nb hN hnb _ (walkPar_spec c I H hd hr n nb hN hnb)⟩

end Config

end LNF.Reducible.DfsDel
