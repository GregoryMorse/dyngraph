module

public import SccReach.Complexity.DeleteUpper
public import SccReach.Complexity.Halves

/-! The deletion lower bound (R37; E05). On the layered DAG with `k` ancestors `a_i`, `k` middle vertices `b_j` and `k` sinks
`c_l` (`n = 3k + 2`, `m = Theta(k^2)`), plus the vertices `x` and `y`, every run of the corrected `RemoveEdgeReachSCC` deleting
`(x, y)` forms, at line 23, for each of the `k` ancestors the union of the `k` reach sets of the `b_j` plus the `b_j`
themselves: at least `k * (k + 1) * k` set elements, whatever the choices. So the cost is not `O(m + n^2)`; together with R36
the bound `O(n m + n^2)` is tight for this evaluation of line 23. -/

namespace SccReach

public section

open Classical

namespace Complexity

namespace Layered

variable (k : Nat)

/-- Numbering: `x = 0`, `y = 1`, `a_i = 2 + i`, `b_j = k + 2 + j`, `c_l = 2k + 2 + l`. Edges: `x -> y`, `a_i -> x`,
`a_i -> b_j`, `b_j -> c_l`. -/
@[expose] def edge (u w : Nat) : Prop :=
  (u = 0 ∧ w = 1) ∨ ((2 ≤ u ∧ u < k + 2) ∧ (w = 0 ∨ (k + 2 ≤ w ∧ w < 2 * k + 2))) ∨
    ((k + 2 ≤ u ∧ u < 2 * k + 2) ∧ (2 * k + 2 ≤ w ∧ w < 3 * k + 2))

@[expose] def graph : Digraph (3 * k + 2) := fun u => VSet.ofPred fun w => edge k u.val w.val

@[expose] def xv : Fin (3 * k + 2) := ⟨0, by omega⟩
@[expose] def yv : Fin (3 * k + 2) := ⟨1, by omega⟩

@[expose] def lvl (u : Nat) : Nat :=
  if 2 ≤ u ∧ u < k + 2 then 0 else if u = 0 ∨ (k + 2 ≤ u ∧ u < 2 * k + 2) then 1 else 2

theorem lvl_A {u : Nat} (h : 2 ≤ u ∧ u < k + 2) : lvl k u = 0 := by
  unfold lvl
  rw [if_pos h]

theorem lvl_B {u : Nat} (h : u = 0 ∨ (k + 2 ≤ u ∧ u < 2 * k + 2)) : lvl k u = 1 := by
  unfold lvl
  rw [if_neg (by omega), if_pos h]

theorem lvl_C {u : Nat} (h : u = 1 ∨ (2 * k + 2 ≤ u ∧ u < 3 * k + 2)) : lvl k u = 2 := by
  unfold lvl
  rw [if_neg (by omega), if_neg (by omega)]

theorem edge_lvl {u w : Nat} (h : edge k u w) : lvl k u < lvl k w := by
  unfold edge at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := lvl_B k (Or.inl h1)
    have := lvl_C k (Or.inl h2)
    omega
  · have := lvl_A k h1
    rcases h2 with h2 | h2
    · have := lvl_B k (Or.inl h2)
      omega
    · have := lvl_B k (Or.inr h2)
      omega
  · have := lvl_B k (Or.inr h1)
    have := lvl_C k (Or.inr h2)
    omega

theorem reaches_lvl {G : Digraph (3 * k + 2)} (hle : ∀ a b, G.Edge a b → edge k a.val b.val) {u w : Fin (3 * k + 2)}
    (p : G.Reaches u w) : lvl k u.val < lvl k w.val := by
  induction p with
  | edge e => exact edge_lvl k (hle _ _ e)
  | tail _ e ih =>
    have := edge_lvl k (hle _ _ e)
    omega

theorem graph_le : ∀ a b, (graph k).Edge a b → edge k a.val b.val := fun _ _ e => e

theorem sameSCC_eq {G : Digraph (3 * k + 2)} (hle : ∀ a b, G.Edge a b → edge k a.val b.val) {u w : Fin (3 * k + 2)}
    (h : G.SameSCC u w) : u = w := by
  rcases h with e | ⟨p, q⟩
  · exact e
  · have := reaches_lvl k hle p
    have := reaches_lvl k hle q
    omega

/-- In the layered DAG every vertex is its own root. -/
theorem find_id {st : State (3 * k + 2)} (hI : Inv (graph k) st) (u : Fin (3 * k + 2)) : st.find u = u :=
  (sameSCC_eq k (graph_le k) (hI.find_sameSCC u)).symm

/-- Vertices reachable from a middle vertex are the sinks. -/
theorem reaches_from_B {u t : Fin (3 * k + 2)} (hu : k + 2 ≤ u.val ∧ u.val < 2 * k + 2) (p : (graph k).Reaches u t) :
    2 * k + 2 ≤ t.val ∧ t.val < 3 * k + 2 := by
  induction p with
  | edge e =>
    have e' : edge k _ _ := e
    unfold edge at e'
    omega
  | tail _ e ih =>
    have e' : edge k _ _ := e
    unfold edge at e'
    omega

/-- The reach set of a middle vertex in a valid state: exactly the sinks. -/
theorem reach_B {st : State (3 * k + 2)} (hI : Inv (graph k) st) {b : Fin (3 * k + 2)}
    (hb : k + 2 ≤ b.val ∧ b.val < 2 * k + 2) (t : Fin (3 * k + 2)) :
    t ∈ st.reach b ↔ 2 * k + 2 ≤ t.val ∧ t.val < 3 * k + 2 := by
  have hd : b ∈ st.dom := (hI.dom_iff b).2 (find_id k hI b)
  rw [hI.reach_eq b hd t]
  constructor
  · rintro ⟨v, hv, p⟩
    rw [find_id k hI v] at hv
    subst hv
    exact reaches_from_B k hb p
  · intro ht
    refine ⟨b, find_id k hI b, ?_⟩
    apply Digraph.Reaches.edge
    show edge k b.val t.val
    unfold edge
    omega

theorem card_reach_B {st : State (3 * k + 2)} (hI : Inv (graph k) st) {b : Fin (3 * k + 2)}
    (hb : k + 2 ≤ b.val ∧ b.val < 2 * k + 2) : (st.reach b).card = k := by
  have e : st.reach b = VSet.ofPred (fun v : Fin (3 * k + 2) => 2 * k + 2 ≤ v.val ∧ v.val < 3 * k + 2) :=
    VSet.ext fun t => reach_B k hI hb t
  rw [e, Halves.card_interval]
  omega

/-! ### Run-level lower bound -/

theorem sumOver_subset {m : Nat} (A B : VSet m) (f : Fin m → Nat) (h : B ⊆ A) : sumOver B f ≤ sumOver A f := by
  unfold sumOver
  apply Digraph.sum_le
  intro v _
  by_cases hv : v ∈ B
  · rw [if_pos hv, if_pos (show v ∈ A from h v hv)]; exact Nat.le_refl _
  · rw [if_neg hv]; exact Nat.zero_le _

theorem sumOver_ge_card_mul {m : Nat} (A : VSet m) (f : Fin m → Nat) (B : Nat) (h : ∀ v, v ∈ A → B ≤ f v) :
    B * A.card ≤ sumOver A f := by
  unfold sumOver
  calc B * A.card = ((List.finRange m).map fun c => if c ∈ A then B else 0).sum := by
        rw [sum_ite_mul', Digraph.card_eq_sum]
    _ ≤ _ := by
        apply Digraph.sum_le
        intro v _
        by_cases hv : v ∈ A
        · rw [if_pos hv, if_pos hv]; exact h v hv
        · rw [if_neg hv, if_neg hv]; exact Nat.le_refl _

theorem le_sumOver_mem {m : Nat} (A : VSet m) (f : Fin m → Nat) {v : Fin m} (hv : v ∈ A) : f v ≤ sumOver A f := by
  unfold sumOver
  have := le_sum_of_mem (List.finRange m) (fun c => if c ∈ A then f c else 0) (List.mem_finRange v)
  simpa [hv] using this

/-- The visited components contribute at least `L` each, whenever `L v` is a lower bound for the line-23 union of every
state of the loop in which `v` is pending. -/
theorem SubRun.union_lower {n : Nat} {G0 G : Digraph n} {x y : Fin n} {s0 : State n} {R Z P0 : VSet n}
    (E : PropEnv G0 G x y s0 R Z P0) (L : Fin n → Nat)
    (hL : ∀ s' P' V' v, SI E s' P' V' → v ∈ P' → L v ≤ succUnion G s' v)
    {s s2 : State n} {P V : VSet n} {c : Cost} (h : SubRun RVariant.fixed G R s P V s2 c) (I : SI E s P V) :
    ∃ P2 V2, (∀ v, v ∉ P2) ∧ SI E s2 P2 V2 ∧ V ⊆ V2 ∧ sumOver (V2 \ V) L ≤ c.union := by
  revert I
  induction h with
  | @done st P V hP =>
    intro I
    refine ⟨P, V, hP, I, fun _ h => h, ?_⟩
    have : V \ V = (∅ : VSet n) := VSet.ext fun w => ⟨fun h => absurd (VSet.mem_sdiff.1 h).1 (VSet.mem_sdiff.1 h).2,
      fun h => h.elim⟩
    rw [this]
    unfold sumOver
    have z : ∀ c ∈ List.finRange n, (if c ∈ (∅ : VSet n) then L c else 0) = 0 := fun c _ => by
      rw [if_neg (fun h => VSet.mem_empty.1 h)]
    rw [List.map_congr_left z, Digraph.sum_const, Nat.mul_zero]
    exact Nat.zero_le _
  | @step s' s2' P' V' v c' hv hsel _ ih =>
    intro I
    obtain ⟨P2, V2, hP2, I2, hsub, hsum⟩ := ih (I.step hv hsel)
    have hvV : v ∉ V' := I.disj v hv
    have hv2 : v ∈ V2 := hsub v (VSet.mem_union.2 (Or.inr (VSet.mem_singleton.2 rfl)))
    refine ⟨P2, V2, hP2, I2, fun w hw => hsub w (VSet.mem_union.2 (Or.inl hw)), ?_⟩
    have r := sumOver_remove (V2 \ V') v (VSet.mem_sdiff.2 ⟨hv2, hvV⟩) L
    have e : (V2 \ V') \ {v} = V2 \ (V' ∪ {v}) := by
      apply VSet.ext
      intro w
      simp only [VSet.mem_sdiff, VSet.mem_union, VSet.mem_singleton]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun h => h.elim b c⟩, fun ⟨a, b⟩ => ⟨⟨a, fun h => b (Or.inl h)⟩, fun h => b (Or.inr h)⟩⟩
    rw [e] at r
    have hl := hL s' P' V' v I hv
    simp only [Cost.add_union]
    omega

theorem hE_edge : (graph k).Edge (xv k) (yv k) := by
  show edge k 0 1
  exact Or.inl ⟨rfl, rfl⟩

theorem G_le {G : Digraph (3 * k + 2)} (hG : G = (graph k).deleteEdge (xv k) (yv k)) :
    ∀ a b, G.Edge a b → edge k a.val b.val := by
  intro a b e
  rw [hG, Digraph.edge_deleteEdge] at e
  exact e.1

/-- Every ancestor `a_i` pending in a state of the loop forms, at line 23, the union over the `k` middle vertices. -/
theorem visit_lower {st : State (3 * k + 2)} (hI : Inv (graph k) st) {G : Digraph (3 * k + 2)}
    (hG : G = (graph k).deleteEdge (xv k) (yv k)) {R Z P0 : VSet (3 * k + 2)}
    (E : PropEnv (graph k) G (xv k) (yv k) st R Z P0) {s : State (3 * k + 2)} {P V : VSet (3 * k + 2)}
    (I : SI E s P V) {v : Fin (3 * k + 2)} (hv : 2 ≤ v.val ∧ v.val < k + 2) :
    k * (k + 1) ≤ succUnion G s v := by
  let B : VSet (3 * k + 2) := VSet.ofPred fun b => k + 2 ≤ b.val ∧ b.val < 2 * k + 2
  have hB : B.card = k := by
    show (VSet.ofPred fun b : Fin (3 * k + 2) => k + 2 ≤ b.val ∧ b.val < 2 * k + 2).card = k
    rw [Halves.card_interval]
    omega
  have hsc : s.scc = st.scc := I.scc_eq'
  have hvmem : v ∈ s.scc v := by
    rw [hsc]
    exact (hI.scc_eq v ((hI.dom_iff v).2 (find_id k hI v)) v).2 (find_id k hI v)
  have hfs : ∀ u, s.find u = u := fun u => by rw [congrFun I.find_eq u]; exact find_id k hI u
  have hbV : ∀ b : Fin (3 * k + 2), b ∈ B → b ∉ V := by
    intro b hb hbv
    have hb' : k + 2 ≤ b.val ∧ b.val < 2 * k + 2 := hb
    have haff := (I.V_ok b hbv).2.1
    have hb1 := lvl_B k (u := b.val) (Or.inr hb')
    have hx1 := lvl_B k (u := (xv k).val) (Or.inl rfl)
    rcases haff with e | p
    · have := congrArg Fin.val e
      have h0 : (xv k).val = 0 := rfl
      omega
    · have := reaches_lvl k (G_le k hG) p
      omega
  have step1 : (k + 1) * B.card ≤ sumOver B (fun z => if s.find z ≠ v then (s.reach (s.find z)).card + 1 else 0) := by
    apply sumOver_ge_card_mul
    intro b hb
    have hb' : k + 2 ≤ b.val ∧ b.val < 2 * k + 2 := hb
    have hne : s.find b ≠ v := by
      rw [hfs b]
      intro e
      have := congrArg Fin.val e
      omega
    rw [if_pos hne, hfs b, I.unmod b (find_id k hI b) (hbV b hb), card_reach_B k hI hb']
    exact Nat.le_refl _
  have hsub : B ⊆ G.succ v := by
    intro b hb
    have hb' : k + 2 ≤ b.val ∧ b.val < 2 * k + 2 := hb
    refine (Digraph.mem_succ G v b).2 ?_
    rw [hG, Digraph.edge_deleteEdge]
    refine ⟨?_, ?_⟩
    · show edge k v.val b.val
      unfold edge
      omega
    · intro h
      have := congrArg Fin.val h.1
      have h0 : (xv k).val = 0 := rfl
      omega
  have step2 := sumOver_subset (G.succ v) B (fun z => if s.find z ≠ v then (s.reach (s.find z)).card + 1 else 0) hsub
  have step3 := le_sumOver_mem (s.scc v)
    (fun w => sumOver (G.succ w) fun z => if s.find z ≠ v then (s.reach (s.find z)).card + 1 else 0) hvmem
  unfold succUnion
  have e : k * (k + 1) = (k + 1) * B.card := by rw [hB, Nat.mul_comm]
  omega

/-- **E05 (lower bound).** Every run of the corrected `RemoveEdgeReachSCC` that deletes `(x, y)` from the layered DAG
spends at least `k (k + 1) k` set elements on the unions of line 23, whatever the oracle and whatever the choices. -/
theorem removeEdgeFix_cost_lower {O : Oracle (3 * k + 2)} {st st2 : State (3 * k + 2)} {c : Cost}
    (hI : Inv (graph k) st) (h : RemoveRunFix ((graph k).deleteEdge (xv k) (yv k)) O (xv k) (yv k) st st2 c) :
    k * (k + 1) * k ≤ c.union := by
  have h0 : (xv k).val = 0 := rfl
  have h1 : (yv k).val = 1 := rfl
  cases h with
  | loopTrivial hxy => have := congrArg Fin.val hxy; omega
  | loopOther hxy => have := congrArg Fin.val hxy; omega
  | intact hne hf =>
    rw [find_id k hI, find_id k hI] at hf
    have := congrArg Fin.val hf; omega
  | split hne hf =>
    rw [find_id k hI, find_id k hI] at hf
    have := congrArg Fin.val hf; omega
  | nosplit hne hf hsub =>
    have E := PropEnv.nosplit hI rfl (hE_edge k) hf
    let L : Fin (3 * k + 2) → Nat := fun v => if 2 ≤ v.val ∧ v.val < k + 2 then k * (k + 1) else 0
    have hL : ∀ s' P' V' v, SI E s' P' V' → v ∈ P' → L v ≤ succUnion ((graph k).deleteEdge (xv k) (yv k)) s' v := by
      intro s' P' V' v I _
      by_cases hA : 2 ≤ v.val ∧ v.val < k + 2
      · show (if 2 ≤ v.val ∧ v.val < k + 2 then k * (k + 1) else 0) ≤ _
        rw [if_pos hA]
        exact visit_lower k hI rfl E I hA
      · show (if 2 ≤ v.val ∧ v.val < k + 2 then k * (k + 1) else 0) ≤ _
        rw [if_neg hA]
        exact Nat.zero_le _
    obtain ⟨P2, V2, hP2, I2, _, hsum⟩ := SubRun.union_lower E L hL hsub (SI.init E)
    let A : VSet (3 * k + 2) := VSet.ofPred fun a => 2 ≤ a.val ∧ a.val < k + 2
    have hA : A.card = k := by
      show (VSet.ofPred fun a : Fin (3 * k + 2) => 2 ≤ a.val ∧ a.val < k + 2).card = k
      rw [Halves.card_interval]
      omega
    have hxdom : (xv k) ∈ st.dom := (hI.dom_iff _).2 (find_id k hI _)
    have hxV : xv k ∈ V2 := by
      have := I2.P0_sub (st.find (xv k)) (VSet.mem_singleton.2 rfl)
      rw [find_id k hI] at this
      rcases this with hp | hv
      · exact absurd hp (hP2 _)
      · exact hv
    have hAV : A ⊆ V2 \ (∅ : VSet (3 * k + 2)) := by
      intro a ha
      have ha' : 2 ≤ a.val ∧ a.val < k + 2 := ha
      refine VSet.mem_sdiff.2 ⟨?_, fun hh => VSet.mem_empty.1 hh⟩
      have hedge : (((graph k).deleteEdge (xv k) (yv k))).Edge a (xv k) := by
        rw [Digraph.edge_deleteEdge]
        refine ⟨?_, ?_⟩
        · show edge k a.val (xv k).val
          unfold edge
          omega
        · intro hh
          have := congrArg Fin.val hh.1
          omega
      have hxs : xv k ∈ st.scc (xv k) := (hI.scc_eq _ hxdom _).2 (find_id k hI _)
      have hxn : a ∉ st.scc (xv k) := by
        intro hh
        have := (hI.scc_eq _ hxdom _).1 hh
        rw [find_id k hI] at this
        have := congrArg Fin.val this
        omega
      have := I2.closure (xv k) hxV a (xv k) hedge hxs hxn
      rw [find_id k hI] at this
      rcases this with hv | hp
      · exact hv
      · exact absurd hp (hP2 _)
    have s1 := sumOver_subset (V2 \ (∅ : VSet (3 * k + 2))) A L hAV
    have s2 := sumOver_ge_card_mul A L (k * (k + 1)) (fun a ha => by
      have ha' : 2 ≤ a.val ∧ a.val < k + 2 := ha
      show k * (k + 1) ≤ if 2 ≤ a.val ∧ a.val < k + 2 then k * (k + 1) else 0
      rw [if_pos ha']
      exact Nat.le_refl _)
    rw [sdiff_empty_eq] at s1 hsum
    simp only [Cost.add_union]
    rw [hA] at s2
    omega

theorem edgeCount_le_sq {m : Nat} (G : Digraph m) : G.edgeCount ≤ m * m := by
  unfold Digraph.edgeCount
  calc _ ≤ ((List.finRange m).map fun _ => m).sum := by
        apply Digraph.sum_le
        intro v _
        exact VSet.card_le _
    _ = m * m := by rw [Digraph.sum_const, List.length_finRange]

/-- **E05.** No bound `C (m + n^2)` holds for the deletion step: for every `C` some layered instance (with a valid state, and
a run for every oracle) costs more, in every run. -/
theorem deletion_not_linear (C : Nat) : ∃ k, 1 ≤ k ∧
    C * (((graph k).deleteEdge (xv k) (yv k)).edgeCount + (3 * k + 2) * (3 * k + 2)) < k * (k + 1) * k ∧
    (∀ O : Oracle (3 * k + 2), O.Good → ∃ st, Inv (graph k) st ∧ ∃ st2 c,
      RemoveRunFix ((graph k).deleteEdge (xv k) (yv k)) O (xv k) (yv k) st st2 c) ∧
    (∀ (O : Oracle (3 * k + 2)) (st st2 : State (3 * k + 2)) (c : Cost), Inv (graph k) st →
      RemoveRunFix ((graph k).deleteEdge (xv k) (yv k)) O (xv k) (yv k) st st2 c → k * (k + 1) * k ≤ c.total) := by
  refine ⟨50 * C + 1, by omega, ?_, ?_, ?_⟩
  · have hm := edgeCount_le_sq ((graph (50 * C + 1)).deleteEdge (xv (50 * C + 1)) (yv (50 * C + 1)))
    have hN : 3 * (50 * C + 1) + 2 ≤ 5 * (50 * C + 1) := by omega
    have hNN := Nat.mul_le_mul hN hN
    have e1 : 5 * (50 * C + 1) * (5 * (50 * C + 1)) = 5 * 5 * ((50 * C + 1) * (50 * C + 1)) :=
      Nat.mul_mul_mul_comm 5 (50 * C + 1) 5 (50 * C + 1)
    have hsum : ((graph (50 * C + 1)).deleteEdge (xv (50 * C + 1)) (yv (50 * C + 1))).edgeCount +
        (3 * (50 * C + 1) + 2) * (3 * (50 * C + 1) + 2) ≤ 50 * ((50 * C + 1) * (50 * C + 1)) := by omega
    have h2 := Nat.mul_le_mul_left C hsum
    have h3 : C * (50 * ((50 * C + 1) * (50 * C + 1))) = (50 * C) * ((50 * C + 1) * (50 * C + 1)) := by ac_rfl
    have h4 : (50 * C) * ((50 * C + 1) * (50 * C + 1)) < (50 * C + 1 + 1) * ((50 * C + 1) * (50 * C + 1)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
    have h5 : (50 * C + 1) * (50 * C + 1 + 1) * (50 * C + 1) =
        (50 * C + 1 + 1) * ((50 * C + 1) * (50 * C + 1)) := by ac_rfl
    omega
  · intro O hO
    obtain ⟨st, hst⟩ := exists_inv (graph (50 * C + 1))
    obtain ⟨st2, c, hrun⟩ := removeEdgeFix_exists hO hst rfl (hE_edge _)
    exact ⟨st, hst, st2, c, hrun⟩
  · intro O st st2 c hI hrun
    have := removeEdgeFix_cost_lower _ hI hrun
    have h : c.union ≤ c.total := by simp only [Cost.total]; omega
    omega

end Layered

end Complexity

end

end SccReach
