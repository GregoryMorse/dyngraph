module

public import SccReach.Proof.DecImpl
public import SccReach.Spec.Offline

/-! X06: a split deletion forces the transitive closure of an arbitrary DAG (the reduction behind erratum E05(b)).

For a digraph `D` on `Fin k` let `hub D` be the digraph on `Fin (k + 2)` with the vertices of `D`, a hub exit `x = k` and a
hub entry `y = k + 1`, the edges of `D`, the hub edge `x -> y`, an edge `y -> u` and an edge `u -> x` for every vertex `u`
of `D`. It has `k + 2` vertices and `|E(D)| + 2k + 1` edges, so it is built in linear time. Every cycle of `hub D` uses the
edge `x -> y` when `D` is acyclic. Deleting that edge splits the single component of `hub D` into singletons, and the
exact `reach` set of every vertex `u` of `D` is then `{x}` together with the transitive closure of `D` at `u`
(`cut_closure`). Hence every state that satisfies the invariant after the split deletion, in particular every state
produced by the corrected Algorithm 2 or by the released `do_dec_reach_scc`, spells out the transitive closure of the
acyclic `D`; the cost of the deletion is at least the cost of the closure of `D` (which is `Theta(n m)` for the
combinatorial algorithms on the layered family of `DeleteLower.lean`). -/

namespace SccReach

public section

open Classical

namespace Closure

variable {k : Nat}

/-- `D` has no cycle. -/
@[expose] def Acyclic (D : Digraph k) : Prop := ∀ u, ¬ D.Reaches u u

@[expose] def emb (u : Fin k) : Fin (k + 2) := ⟨u.val, by omega⟩
@[expose] def xv (k : Nat) : Fin (k + 2) := ⟨k, by omega⟩
@[expose] def yv (k : Nat) : Fin (k + 2) := ⟨k + 1, by omega⟩

/-- The edges of `hub D`: those of `D`, the hub edge `x -> y`, `y -> u` and `u -> x` for `u` in `D`. -/
@[expose] def hubEdge (D : Digraph k) (u w : Fin (k + 2)) : Prop :=
  (∃ a b : Fin k, u.val = a.val ∧ w.val = b.val ∧ D.Edge a b) ∨ (u.val = k ∧ w.val = k + 1) ∨
    (u.val = k + 1 ∧ w.val < k) ∨ (u.val < k ∧ w.val = k)

@[expose] def hub (D : Digraph k) : Digraph (k + 2) := fun u => VSet.ofPred fun w => hubEdge D u w

theorem hub_edge_iff (D : Digraph k) (u w : Fin (k + 2)) : (hub D).Edge u w ↔ hubEdge D u w := Iff.rfl

/-- The graph after the deletion of the hub edge. -/
@[expose] def cut (D : Digraph k) : Digraph (k + 2) := (hub D).deleteEdge (xv k) (yv k)

theorem hub_hubEdge (D : Digraph k) : (hub D).Edge (xv k) (yv k) := Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem cut_edge_iff (D : Digraph k) (u w : Fin (k + 2)) :
    (cut D).Edge u w ↔ (∃ a b : Fin k, u.val = a.val ∧ w.val = b.val ∧ D.Edge a b) ∨ (u.val = k + 1 ∧ w.val < k) ∨
      (u.val < k ∧ w.val = k) := by
  unfold cut
  rw [Digraph.edge_deleteEdge, hub_edge_iff]
  unfold hubEdge
  simp only [xv, yv, Fin.ext_iff]
  constructor
  · rintro ⟨h | h | h | h, hn⟩
    · exact Or.inl h
    · exact absurd h hn
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · refine ⟨Or.inl h, ?_⟩
      rintro ⟨h1, _⟩
      obtain ⟨a, b, h2, _, _⟩ := h
      have := a.isLt
      omega
    · refine ⟨Or.inr (Or.inr (Or.inl h)), ?_⟩
      rintro ⟨h1, _⟩
      omega
    · refine ⟨Or.inr (Or.inr (Or.inr h)), ?_⟩
      rintro ⟨h1, _⟩
      omega

theorem cut_no_out_x (D : Digraph k) {u w : Fin (k + 2)} (e : (cut D).Edge u w) : u.val ≠ k := by
  rcases (cut_edge_iff D u w).1 e with ⟨a, b, h, _⟩ | h | h
  · have := a.isLt; omega
  · omega
  · omega

theorem cut_no_in_y (D : Digraph k) {u w : Fin (k + 2)} (e : (cut D).Edge u w) : w.val ≠ k + 1 := by
  rcases (cut_edge_iff D u w).1 e with ⟨a, b, _, h, _⟩ | h | h
  · have := b.isLt; omega
  · omega
  · omega

/-- From a vertex of `D` the graph `cut D` reaches only the hub exit and, through `D`, vertices of `D`. -/
theorem reach_cut_D (D : Digraph k) {a b : Fin (k + 2)} (p : (cut D).Reaches a b) (ha : a.val < k) :
    b.val = k ∨ ∃ s t : Fin k, a.val = s.val ∧ b.val = t.val ∧ D.Reaches s t := by
  induction p with
  | @edge b' e =>
    rcases (cut_edge_iff D _ _).1 e with ⟨s, t, h1, h2, h3⟩ | h | h
    · exact Or.inr ⟨s, t, h1, h2, Digraph.Reaches.edge h3⟩
    · omega
    · exact Or.inl h.2
  | @tail m b' pr e ih =>
    rcases ih with hm | ⟨s, t, h1, h2, h3⟩
    · exact absurd hm (cut_no_out_x D e)
    · rcases (cut_edge_iff D _ _).1 e with ⟨s', t', h4, h5, h6⟩ | h | h
      · have hts : t = s' := Fin.ext (by omega)
        subst hts
        exact Or.inr ⟨s, t', h1, h5, h3.tail h6⟩
      · have := t.isLt; omega
      · exact Or.inl h.2

theorem emb_reaches (D : Digraph k) {s t : Fin k} (p : D.Reaches s t) : (cut D).Reaches (emb s) (emb t) := by
  induction p with
  | @edge t' e => exact Digraph.Reaches.edge ((cut_edge_iff D _ _).2 (Or.inl ⟨_, _, rfl, rfl, e⟩))
  | @tail m t' _ e ih => exact ih.tail ((cut_edge_iff D _ _).2 (Or.inl ⟨_, _, rfl, rfl, e⟩))

theorem reaches_edge_out {m : Nat} {G : Digraph m} {a b : Fin m} (p : G.Reaches a b) : ∃ w, G.Edge a w := by
  induction p with
  | @edge b' e => exact ⟨b', e⟩
  | tail _ _ ih => exact ih

theorem reaches_edge_in {m : Nat} {G : Digraph m} {a b : Fin m} (p : G.Reaches a b) : ∃ w, G.Edge w b := by
  cases p with
  | edge e => exact ⟨_, e⟩
  | tail _ e => exact ⟨_, e⟩

/-- Without the hub edge there is no cycle (when `D` is acyclic). -/
theorem cut_no_cycle {D : Digraph k} (hD : Acyclic D) (a : Fin (k + 2)) : ¬ (cut D).Reaches a a := by
  intro p
  by_cases h1 : a.val = k
  · obtain ⟨w, e⟩ := reaches_edge_out p
    exact cut_no_out_x D e h1
  · by_cases h2 : a.val = k + 1
    · obtain ⟨w, e⟩ := reaches_edge_in p
      exact cut_no_in_y D e h2
    · have hlt : a.val < k := by have := a.isLt; omega
      rcases reach_cut_D D p hlt with h | ⟨s, t, hs, ht, hr⟩
      · exact h1 h
      · have : s = t := Fin.ext (by omega)
        subst this
        exact hD s hr

theorem cut_sameSCC_eq {D : Digraph k} (hD : Acyclic D) {a b : Fin (k + 2)} (h : (cut D).SameSCC a b) : a = b := by
  rcases h with rfl | ⟨p, q⟩
  · rfl
  · exact absurd (p.trans q) (cut_no_cycle hD a)

/-- Before the deletion, `x` and `y` lie in one component (as soon as `D` has a vertex): the deletion is a split. -/
theorem hub_sameSCC (D : Digraph k) (hk : 0 < k) : (hub D).SameSCC (xv k) (yv k) := by
  have exy : (hub D).Edge (xv k) (yv k) := hub_hubEdge D
  have eyu : (hub D).Edge (yv k) (emb ⟨0, hk⟩) := Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩))
  have eux : (hub D).Edge (emb ⟨0, hk⟩) (xv k) := Or.inr (Or.inr (Or.inr ⟨hk, rfl⟩))
  exact Or.inr ⟨Digraph.Reaches.edge exy, (Digraph.Reaches.edge eyu).tail eux⟩

/-- Every state valid for `hub D` puts `x` and `y` in one component, so the deletion of `x -> y` is a split. -/
theorem hub_find_eq (D : Digraph k) (hk : 0 < k) {st0 : State (k + 2)} (hI : Inv (hub D) st0) :
    st0.find (xv k) = st0.find (yv k) :=
  (hI.find_same _ _).2 (hub_sameSCC D hk)

/-- **The closure is read off the state after the split.** -/
theorem cut_closure {D : Digraph k} (hD : Acyclic D) {st2 : State (k + 2)} (h : Inv (cut D) st2) (u t : Fin k) :
    emb t ∈ st2.reach (emb u) ↔ D.Reaches u t := by
  have hfu : st2.find (emb u) = emb u :=
    cut_sameSCC_eq hD ((h.find_same (st2.find (emb u)) (emb u)).1 (h.root_idem _))
  have hr := h.reach_correct (emb u) (emb t)
  rw [hfu] at hr
  rw [hr]
  constructor
  · intro p
    rcases reach_cut_D D p u.isLt with h1 | ⟨s, t', hs, ht, hr'⟩
    · have := t.isLt
      have h2 : (emb t).val = t.val := rfl
      omega
    · have e1 : s = u := Fin.ext (by have : (emb u).val = u.val := rfl; omega)
      have e2 : t' = t := Fin.ext (by have : (emb t).val = t.val := rfl; omega)
      subst e1
      subst e2
      exact hr'
  · exact emb_reaches D

/-- Every run of the corrected Algorithm 2 deleting the hub edge leaves the closure of `D` in the state. -/
theorem removeEdgeFix_closure {D : Digraph k} (hD : Acyclic D) {O : Oracle (k + 2)} (hO : O.Good)
    {st0 st2 : State (k + 2)} {c : Cost} (hI : Inv (hub D) st0)
    (h : RemoveRunFix (cut D) O (xv k) (yv k) st0 st2 c) (u t : Fin k) :
    emb t ∈ st2.reach (emb u) ↔ D.Reaches u t :=
  cut_closure hD (removeEdgeFix_correct hO hI rfl (hub_hubEdge D) h) u t

/-- The same for every run of the released `do_dec_reach_scc`. -/
theorem decRun_closure {D : Digraph k} (hD : Acyclic D) {O : Oracle (k + 2)} (hO : O.Good)
    {st0 st2 : State (k + 2)} (hI : Inv (hub D) st0) (h : DecRun (cut D) O (xv k) (yv k) st0 st2) (u t : Fin k) :
    emb t ∈ st2.reach (emb u) ↔ D.Reaches u t :=
  cut_closure hD (DecRun.correct hO hI rfl (hub_hubEdge D) h) u t

/-- **The reduction.** For every acyclic `D` (with a vertex) and every oracle meeting the contract there are a valid state
for `hub D` and a run of the corrected Algorithm 2 deleting `x -> y` that takes the split branch, and every such run ends
in a state whose `reach` sets are the transitive closure of `D`. -/
theorem closure_reduction {D : Digraph k} (hD : Acyclic D) (hk : 0 < k) {O : Oracle (k + 2)} (hO : O.Good) :
    ∃ (st0 st2 : State (k + 2)) (c : Cost), Inv (hub D) st0 ∧ st0.find (xv k) = st0.find (yv k) ∧
      RemoveRunFix (cut D) O (xv k) (yv k) st0 st2 c ∧ ∀ u t : Fin k, emb t ∈ st2.reach (emb u) ↔ D.Reaches u t := by
  obtain ⟨st0, hI⟩ := exists_inv (hub D)
  obtain ⟨st2, c, hrun⟩ := removeEdgeFix_exists hO hI (rfl : cut D = (hub D).deleteEdge (xv k) (yv k)) (hub_hubEdge D)
  exact ⟨st0, st2, c, hI, hub_find_eq D hk hI, hrun, removeEdgeFix_closure hD hO hI hrun⟩

end Closure

end

end SccReach
