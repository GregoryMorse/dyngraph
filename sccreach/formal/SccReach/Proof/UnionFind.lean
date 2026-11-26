module

public import SccReach.Defs
public import SccReach.Spec.State

/-! The union-find refinement (R31, ALG-1, ALG-21): a parent array with path compression, `union x y` linking the root of
`y` under the root of `x` (the order of the arguments decides the new root, no ranks), and `unmerge S` resetting the
parents of the entries of `S` to themselves. The abstract root map of `State` (`find`) is the root function of the
forest; every operation of the algorithms is shown to commute with the abstraction:

* `find` with path compression changes the parent array but not any root;
* `link` is `State.union` on the root map;
* `reset S` is `State.unmerge S` on the root map, provided `S` is a complete set of classes (the precondition stated
  in the paper, which is necessary: `reset_incomplete`). -/

namespace SccReach

public section

open Classical

namespace UnionFind

variable {n : Nat}

/-- The parent function iterated `k` times. -/
@[expose] def iter (p : Fin n → Fin n) : Nat → Fin n → Fin n
  | 0, v => v
  | k + 1, v => iter p k (p v)

theorem iter_zero (p : Fin n → Fin n) (v : Fin n) : iter p 0 v = v := rfl

theorem iter_succ (p : Fin n → Fin n) (k : Nat) (v : Fin n) : iter p (k + 1) v = iter p k (p v) := rfl

theorem iter_add (p : Fin n → Fin n) (a b : Nat) (v : Fin n) : iter p (a + b) v = iter p b (iter p a v) := by
  induction a generalizing v with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, iter_succ, ih, iter_succ]

theorem iter_fix {p : Fin n → Fin n} {c : Fin n} (hc : p c = c) (j : Nat) : iter p j c = c := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter_succ, hc]; exact ih

/-- `r` is reached from `v` by following parents. -/
@[expose] def Reach (p : Fin n → Fin n) (v r : Fin n) : Prop := ∃ k, iter p k v = r

/-- The parent array is a forest: every vertex reaches a root (a vertex that is its own parent). -/
@[expose] def WF (p : Fin n → Fin n) : Prop := ∀ v, ∃ r, Reach p v r ∧ p r = r

/-- The root of the tree of `v`. -/
@[expose] noncomputable def root (p : Fin n → Fin n) (v : Fin n) : Fin n :=
  if h : ∃ r, Reach p v r ∧ p r = r then h.choose else v

theorem Reach.trans {p : Fin n → Fin n} {a b c : Fin n} (h1 : Reach p a b) (h2 : Reach p b c) : Reach p a c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨k + j, by rw [iter_add, hk, hj]⟩

theorem Reach.refl (p : Fin n → Fin n) (v : Fin n) : Reach p v v := ⟨0, rfl⟩

theorem Reach.step (p : Fin n → Fin n) (v : Fin n) : Reach p v (p v) := ⟨1, rfl⟩

theorem root_unique {p : Fin n → Fin n} {v r r' : Fin n} (h1 : Reach p v r) (h2 : p r = r) (h3 : Reach p v r')
    (h4 : p r' = r') : r = r' := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k', hk'⟩ := h3
  rcases Nat.le_total k k' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [iter_add, hk, iter_fix h2] at hk'
    exact hk'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [iter_add, hk', iter_fix h4] at hk
    exact hk.symm

theorem root_spec {p : Fin n → Fin n} {v : Fin n} (h : ∃ r, Reach p v r ∧ p r = r) :
    Reach p v (root p v) ∧ p (root p v) = root p v := by
  unfold root
  rw [dif_pos h]
  exact h.choose_spec

theorem root_eq {p : Fin n → Fin n} {v r : Fin n} (h1 : Reach p v r) (h2 : p r = r) : root p v = r := by
  obtain ⟨s1, s2⟩ := root_spec ⟨r, h1, h2⟩
  exact root_unique s1 s2 h1 h2

theorem WF.root_spec {p : Fin n → Fin n} (hwf : WF p) (v : Fin n) :
    Reach p v (root p v) ∧ p (root p v) = root p v := UnionFind.root_spec (hwf v)

theorem WF.root_fix {p : Fin n → Fin n} (hwf : WF p) (v : Fin n) : p (root p v) = root p v :=
  (hwf.root_spec v).2

theorem WF.root_root {p : Fin n → Fin n} (hwf : WF p) (v : Fin n) : root p (root p v) = root p v :=
  root_eq (Reach.refl p _) (hwf.root_fix v)

theorem WF.root_step {p : Fin n → Fin n} (hwf : WF p) (v : Fin n) : root p (p v) = root p v := by
  obtain ⟨⟨k, hk⟩, hfix⟩ := hwf.root_spec v
  cases k with
  | zero =>
    have : p v = v := by
      have h0 : v = root p v := hk
      rw [h0]; exact hfix
    rw [this]
  | succ k => exact root_eq ⟨k, hk⟩ hfix

/-! ### Link (`union`) -/

/-- `union a b`: the root of `b` is linked under the root of `a`. -/
@[expose] noncomputable def link (p : Fin n → Fin n) (a b : Fin n) : Fin n → Fin n :=
  fun w => if w = root p b then root p a else p w

theorem link_spec {p : Fin n → Fin n} (hwf : WF p) (a b : Fin n) :
    WF (link p a b) ∧ ∀ w, root (link p a b) w = if root p w = root p b then root p a else root p w := by
  by_cases hab : root p a = root p b
  · have hl : link p a b = p := by
      funext w
      unfold link
      by_cases hw : w = root p b
      · rw [if_pos hw, hab, hw]; exact (hwf.root_fix b).symm
      · rw [if_neg hw]
    rw [hl]
    refine ⟨hwf, fun w => ?_⟩
    by_cases hw : root p w = root p b
    · rw [if_pos hw, hab, hw]
    · rw [if_neg hw]
  · have hfa : link p a b (root p a) = root p a := by
      unfold link; rw [if_neg hab]; exact hwf.root_fix a
    have hfb : link p a b (root p b) = root p a := by
      unfold link; rw [if_pos rfl]
    have key : ∀ k u, iter p k u = root p u →
        Reach (link p a b) u (if root p u = root p b then root p a else root p u) := by
      intro k
      induction k with
      | zero =>
        intro u hu
        have hu' : u = root p u := hu
        by_cases hr : root p u = root p b
        · rw [if_pos hr]
          refine ⟨1, ?_⟩
          rw [iter_succ]
          show iter (link p a b) 0 (link p a b u) = _
          have : u = root p b := hu'.trans hr
          rw [this]; exact hfb
        · rw [if_neg hr]
          exact ⟨0, hu'⟩
      | succ k ih =>
        intro u hu
        by_cases hub : u = root p b
        · refine ⟨1, ?_⟩
          have : root p u = root p b := by rw [hub, hwf.root_root]
          rw [if_pos this, iter_succ]
          show iter (link p a b) 0 (link p a b u) = _
          rw [hub]; exact hfb
        · have hstep : link p a b u = p u := by unfold link; rw [if_neg hub]
          have hu2 : iter p k (p u) = root p (p u) := by
            rw [hwf.root_step]
            have : iter p k (p u) = iter p (k + 1) u := rfl
            rw [this, hu]
          obtain ⟨j, hj⟩ := ih (p u) hu2
          rw [hwf.root_step] at hj
          refine ⟨j + 1, ?_⟩
          rw [iter_succ, hstep]
          exact hj
    have hrt : ∀ w, Reach (link p a b) w (if root p w = root p b then root p a else root p w) ∧
        link p a b (if root p w = root p b then root p a else root p w) =
          (if root p w = root p b then root p a else root p w) := by
      intro w
      refine ⟨?_, ?_⟩
      · obtain ⟨⟨k, hk⟩, _⟩ := hwf.root_spec w
        exact key k w hk
      · by_cases hr : root p w = root p b
        · rw [if_pos hr]; exact hfa
        · rw [if_neg hr]
          show (if root p w = root p b then root p a else p (root p w)) = root p w
          rw [if_neg hr]
          exact hwf.root_fix w
    exact ⟨fun w => ⟨_, (hrt w).1, (hrt w).2⟩, fun w => root_eq (hrt w).1 (hrt w).2⟩


/-! ### Path compression -/

/-- `find v` with path compression: every vertex on the path from `v` to its root now points at the root. -/
@[expose] noncomputable def compress (p : Fin n → Fin n) (v : Fin n) : Fin n → Fin n :=
  fun w => if Reach p v w then root p v else p w

theorem compress_spec {p : Fin n → Fin n} (hwf : WF p) (v : Fin n) :
    WF (compress p v) ∧ ∀ w, root (compress p v) w = root p w := by
  have key : ∀ k u, iter p k u = root p u → Reach (compress p v) u (root p u) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      exact ⟨0, hu⟩
    | succ k ih =>
      intro u hu
      have hu2 : iter p k (p u) = root p (p u) := by
        rw [hwf.root_step]
        have : iter p k (p u) = iter p (k + 1) u := rfl
        rw [this, hu]
      obtain ⟨j, hj⟩ := ih (p u) hu2
      rw [hwf.root_step] at hj
      by_cases hon : Reach p v u
      · have hru : root p v = root p u :=
          root_eq (hon.trans (hwf.root_spec u).1) (hwf.root_fix u)
        refine ⟨1, ?_⟩
        rw [iter_succ]
        show compress p v u = _
        unfold compress
        rw [if_pos hon, hru]
      · have hstep : compress p v u = p u := by unfold compress; rw [if_neg hon]
        refine ⟨j + 1, ?_⟩
        rw [iter_succ, hstep]
        exact hj
  have hfix : ∀ w, compress p v (root p w) = root p w := by
    intro w
    unfold compress
    by_cases hon : Reach p v (root p w)
    · rw [if_pos hon]
      exact root_eq hon (hwf.root_fix w)
    · rw [if_neg hon]
      exact hwf.root_fix w
  have hrt : ∀ w, Reach (compress p v) w (root p w) := by
    intro w
    obtain ⟨⟨k, hk⟩, _⟩ := hwf.root_spec w
    exact key k w hk
  exact ⟨fun w => ⟨_, hrt w, hfix w⟩, fun w => root_eq (hrt w) (hfix w)⟩

/-! ### Reset (`unmerge`) -/

/-- `unmerge S`: every entry of `S` becomes its own root. -/
@[expose] noncomputable def reset (p : Fin n → Fin n) (S : VSet n) : Fin n → Fin n :=
  fun w => if w ∈ S then w else p w

/-- `S` is a union of whole classes of the forest (the precondition of `unmerge`, ALG-21). -/
@[expose] def Complete (p : Fin n → Fin n) (S : VSet n) : Prop := ∀ u, u ∈ S ↔ root p u ∈ S

theorem reset_spec {p : Fin n → Fin n} (hwf : WF p) {S : VSet n} (hS : Complete p S) :
    WF (reset p S) ∧ ∀ w, root (reset p S) w = if w ∈ S then w else root p w := by
  have key : ∀ k u, root p u ∉ S → iter p k u = root p u → Reach (reset p S) u (root p u) := by
    intro k
    induction k with
    | zero =>
      intro u _ hu
      exact ⟨0, hu⟩
    | succ k ih =>
      intro u hnS hu
      have hu2 : iter p k (p u) = root p (p u) := by
        rw [hwf.root_step]
        have : iter p k (p u) = iter p (k + 1) u := rfl
        rw [this, hu]
      have hnS2 : root p (p u) ∉ S := by rw [hwf.root_step]; exact hnS
      obtain ⟨j, hj⟩ := ih (p u) hnS2 hu2
      rw [hwf.root_step] at hj
      have huS : u ∉ S := fun h => hnS ((hS u).1 h)
      have hstep : reset p S u = p u := by unfold reset; rw [if_neg huS]
      refine ⟨j + 1, ?_⟩
      rw [iter_succ, hstep]
      exact hj
  have hin : ∀ w, w ∈ S → Reach (reset p S) w w ∧ reset p S w = w := by
    intro w hw
    exact ⟨⟨0, rfl⟩, by unfold reset; rw [if_pos hw]⟩
  have hout : ∀ w, w ∉ S → Reach (reset p S) w (root p w) ∧ reset p S (root p w) = root p w := by
    intro w hw
    have hnS : root p w ∉ S := fun h => hw ((hS w).2 h)
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨k, hk⟩, _⟩ := hwf.root_spec w
      exact key k w hnS hk
    · unfold reset
      rw [if_neg hnS]
      exact hwf.root_fix w
  refine ⟨fun w => ?_, fun w => ?_⟩
  · by_cases hw : w ∈ S
    · exact ⟨w, hin w hw⟩
    · exact ⟨root p w, hout w hw⟩
  · by_cases hw : w ∈ S
    · rw [if_pos hw]
      exact root_eq (hin w hw).1 (hin w hw).2
    · rw [if_neg hw]
      exact root_eq (hout w hw).1 (hout w hw).2

/-! ### Concrete states and the abstraction -/

/-- The state of the paper with the union-find structure made concrete as a parent array. -/
structure CState (n : Nat) where
  uf : Fin n → Fin n
  dom : VSet n
  scc : Fin n → VSet n
  reach : Fin n → VSet n

namespace CState

/-- The abstract state: `find` is the root of the forest. -/
@[expose] noncomputable def abs (c : CState n) : State n :=
  { find := root c.uf, dom := c.dom, scc := c.scc, reach := c.reach }

@[expose] noncomputable def union (c : CState n) (a b : Fin n) : CState n := { c with uf := link c.uf a b }

@[expose] noncomputable def unmerge (c : CState n) (S : VSet n) : CState n := { c with uf := reset c.uf S }

/-- `find v` with path compression: the answer and the compressed structure. -/
@[expose] noncomputable def findC (c : CState n) (v : Fin n) : Fin n × CState n :=
  (root c.uf v, { c with uf := compress c.uf v })


/-- Line 15 on the concrete structure. -/
@[expose] noncomputable def unionComp (c : CState n) (v : Fin n) (C : VSet n) : CState n :=
  ((List.finRange n).filter fun w => decide (w ∈ C ∧ w ≠ v)).foldl (fun s w => s.union v w) c

theorem abs_union {c : CState n} (hwf : WF c.uf) (a b : Fin n) : (c.union a b).abs = c.abs.union a b := by
  have h := (link_spec hwf a b).2
  have : root (link c.uf a b) = fun w => if root c.uf w = root c.uf b then root c.uf a else root c.uf w :=
    funext h
  show State.mk (root (link c.uf a b)) _ _ _ = State.mk _ _ _ _
  rw [this]
  rfl

theorem wf_union {c : CState n} (hwf : WF c.uf) (a b : Fin n) : WF (c.union a b).uf :=
  (link_spec hwf a b).1

theorem abs_unionComp {c : CState n} (hwf : WF c.uf) (v : Fin n) (C : VSet n) :
    WF (c.unionComp v C).uf ∧ (c.unionComp v C).abs = SccReach.unionComp c.abs v C := by
  unfold CState.unionComp SccReach.unionComp
  generalize ((List.finRange n).filter fun w => decide (w ∈ C ∧ w ≠ v)) = l
  induction l generalizing c with
  | nil => exact ⟨hwf, rfl⟩
  | cons w l ih =>
    have h1 := ih (c := c.union v w) (wf_union hwf v w)
    rw [abs_union hwf] at h1
    exact h1

theorem abs_unmerge {c : CState n} (hwf : WF c.uf) {S : VSet n} (hS : Complete c.uf S) :
    WF (c.unmerge S).uf ∧ (c.unmerge S).abs = c.abs.unmerge S := by
  obtain ⟨h1, h2⟩ := reset_spec hwf hS
  refine ⟨h1, ?_⟩
  have : root (reset c.uf S) = fun w => if w ∈ S then w else root c.uf w := funext h2
  show State.mk (root (reset c.uf S)) _ _ _ = State.mk _ _ _ _
  rw [this]
  rfl

theorem abs_findC {c : CState n} (hwf : WF c.uf) (v : Fin n) :
    (c.findC v).1 = c.abs.find v ∧ WF (c.findC v).2.uf ∧ (c.findC v).2.abs = c.abs := by
  obtain ⟨h1, h2⟩ := compress_spec hwf v
  refine ⟨rfl, h1, ?_⟩
  have : root (compress c.uf v) = root c.uf := funext h2
  show State.mk (root (compress c.uf v)) _ _ _ = State.mk _ _ _ _
  rw [this]
  rfl

end CState

/-- The classes unmerged by Algorithm 2 (line 10) form a complete set: `scc[find x]` is a whole class. -/
theorem scc_complete {G : Digraph n} {st : State n} (h : Inv G st) (x : Fin n) :
    ∀ u, u ∈ st.scc (st.find x) ↔ st.find u ∈ st.scc (st.find x) := by
  intro u
  have hm := h.find_mem_dom x
  rw [h.scc_eq _ hm, h.scc_eq _ hm, h.root_idem]

/-- The precondition cannot be dropped: resetting an incomplete set changes the roots of vertices outside the set, which the
abstract `unmerge` does not do. -/
theorem reset_incomplete :
    ∃ (p : Fin 3 → Fin 3) (S : VSet 3), WF p ∧ ¬ Complete p S ∧
      root (reset p S) 2 ≠ (if (2 : Fin 3) ∈ S then 2 else root p 2) := by
  let p : Fin 3 → Fin 3 := fun i => if i.val = 2 then 1 else 0
  have hp : WF p := by
    intro v
    refine ⟨0, ?_, rfl⟩
    rcases v with ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact ⟨0, rfl⟩
    | 1, _ => exact ⟨1, rfl⟩
    | 2, _ => exact ⟨2, rfl⟩
    | k + 3, h => exact absurd h (by omega)
  have hroot2 : root p 2 = 0 := root_eq ⟨2, rfl⟩ rfl
  have hr1 : root p 1 = 0 := root_eq ⟨1, rfl⟩ rfl
  let S : VSet 3 := {1}
  have h1S : (1 : Fin 3) ∈ S := VSet.mem_singleton.2 rfl
  have h2S : (2 : Fin 3) ∉ S := fun h => absurd (VSet.mem_singleton.1 h) (by decide)
  have h0S : (0 : Fin 3) ∉ S := fun h => absurd (VSet.mem_singleton.1 h) (by decide)
  refine ⟨p, S, hp, ?_, ?_⟩
  · intro hc
    have := (hc 1).1 h1S
    rw [hr1] at this
    exact h0S this
  · have hr : root (reset p S) 2 = 1 := by
      refine root_eq ⟨1, ?_⟩ ?_
      · show reset p S 2 = 1
        unfold reset
        rw [if_neg h2S]
        rfl
      · show reset p S 1 = 1
        unfold reset
        rw [if_pos h1S]
    rw [hr, if_neg h2S, hroot2]
    decide

end UnionFind

end

end SccReach
