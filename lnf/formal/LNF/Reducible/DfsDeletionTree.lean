module

public import LNF.Reducible.DfsDeletionSemantics

public section

/-! Well-formedness of the python `graph.Tree` model used by the deletion backend: every child
    list is duplicate-free, a vertex sits in at most one list, and a listed child has the list's
    owner as `pred`.  The four mutators preserve it when applied as the algorithm applies them
    (`remove_edge` of a listed child, `add_edge*` of a detached vertex). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

structure TWF (c : Cfg W) (T : TreeS W) : Prop where
  nodup : ∀ p, (kidsOf c T p).Nodup
  disj : ∀ p q v, v ∈ kidsOf c T p → v ∈ kidsOf c T q → p = q
  pred : ∀ p v, v ∈ kidsOf c T p → T.pred v = some p
  /-- every non-root vertex has a parent -/
  tot : ∀ v, v ≠ c.root → ∃ q, T.pred v = some q
  /-- a non-root parent lists its children (a root child may be detached: not in `root_succ`) -/
  listed : ∀ v q, T.pred v = some q → q ≠ c.root → v ∈ kidsOf c T q

/-- `y` is in no child list -/
def Detached (c : Cfg W) (T : TreeS W) (y : W) : Prop := ∀ p, y ∉ kidsOf c T p

theorem insAfter_mem (l : List W) (v y z : W) : z ∈ insAfter l v y ↔ z ∈ l ∨ z = y := by
  induction l with
  | nil => simp [insAfter]
  | cons a l ih =>
    unfold insAfter
    by_cases h : a = v
    · simp only [h, ite_true, List.mem_cons]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1
        · exact Or.inl (Or.inr h1)
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h1)
    · simp only [h, ite_false, List.mem_cons]
      rw [ih]
      exact (or_assoc).symm

theorem insAfter_nodup (l : List W) (v y : W) (hl : l.Nodup) (hy : y ∉ l) :
    (insAfter l v y).Nodup := by
  induction l with
  | nil => simp [insAfter]
  | cons a l ih =>
    unfold insAfter
    have hl' := List.nodup_cons.mp hl
    have hy' : y ≠ a ∧ y ∉ l := by
      constructor
      · intro e; exact hy (by simp [e])
      · intro m; exact hy (List.mem_cons_of_mem _ m)
    by_cases h : a = v
    · simp only [h, ite_true]
      subst h
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hl'.2⟩⟩
      · intro m
        rcases List.mem_cons.mp m with m | m
        · exact hy'.1 m.symm
        · exact hl'.1 m
      · exact hy'.2
    · simp only [h, ite_false]
      refine List.nodup_cons.mpr ⟨?_, ih hl'.2 hy'.2⟩
      intro m
      rcases (insAfter_mem l v y a).mp m with m | m
      · exact hl'.1 m
      · exact hy'.1 m.symm

theorem kidsOf_removeEdge (c : Cfg W) (T : TreeS W) (x y p : W) :
    kidsOf c (removeEdge c T x y) p = if p = x then (kidsOf c T p).erase y else kidsOf c T p := by
  unfold removeEdge kidsOf upd
  by_cases hx : x = c.root
  · subst hx
    by_cases hp : p = c.root <;> simp [hp]
  · by_cases hp : p = x
    · subst hp
      simp [hx]
    · by_cases hr : p = c.root
      · simp [hr, hx, hp, Ne.symm hx]
      · simp [hr, hx, hp]

theorem kidsOf_addEdge (c : Cfg W) (T : TreeS W) (x y p : W) :
    kidsOf c (addEdge c T x y) p = if p = x then kidsOf c T p ++ [y] else kidsOf c T p := by
  unfold addEdge kidsOf upd
  by_cases hx : x = c.root
  · subst hx
    by_cases hp : p = c.root <;> simp [hp]
  · by_cases hp : p = x
    · subst hp
      simp [hx]
    · by_cases hr : p = c.root
      · simp [hr, hx, hp, Ne.symm hx]
      · simp [hr, hx, hp]

theorem kidsOf_addEdgeFirst (c : Cfg W) (T : TreeS W) (x y p : W) :
    kidsOf c (addEdgeFirst c T x y) p = if p = x then y :: kidsOf c T p else kidsOf c T p := by
  unfold addEdgeFirst kidsOf upd
  by_cases hx : x = c.root
  · subst hx
    by_cases hp : p = c.root <;> simp [hp]
  · by_cases hp : p = x
    · subst hp
      simp [hx]
    · by_cases hr : p = c.root
      · simp [hr, hx, hp, Ne.symm hx]
      · simp [hr, hx, hp]

theorem kidsOf_addEdgeAfter (c : Cfg W) (T : TreeS W) (x y v p : W) :
    kidsOf c (addEdgeAfter c T x y v) p =
      if p = x then insAfter (kidsOf c T p) v y else kidsOf c T p := by
  unfold addEdgeAfter kidsOf upd
  by_cases hx : x = c.root
  · subst hx
    by_cases hp : p = c.root <;> simp [hp]
  · by_cases hp : p = x
    · subst hp
      simp [hx]
    · by_cases hr : p = c.root
      · simp [hr, hx, hp, Ne.symm hx]
      · simp [hr, hx, hp]

theorem pred_removeEdge (c : Cfg W) (T : TreeS W) (x y v : W) :
    (removeEdge c T x y).pred v = if x ≠ c.root ∧ v = y then some c.root else T.pred v := by
  unfold removeEdge upd
  by_cases hx : x = c.root <;> by_cases hv : v = y <;> simp [hx, hv]

theorem pred_addEdge (c : Cfg W) (T : TreeS W) (x y v : W) :
    (addEdge c T x y).pred v = if x ≠ c.root ∧ v = y then some x else T.pred v := by
  unfold addEdge upd
  by_cases hx : x = c.root <;> by_cases hv : v = y <;> simp [hx, hv]

theorem pred_addEdgeFirst (c : Cfg W) (T : TreeS W) (x y v : W) :
    (addEdgeFirst c T x y).pred v = if x ≠ c.root ∧ v = y then some x else T.pred v := by
  unfold addEdgeFirst upd
  by_cases hx : x = c.root <;> by_cases hv : v = y <;> simp [hx, hv]

theorem pred_addEdgeAfter (c : Cfg W) (T : TreeS W) (x y w v : W) :
    (addEdgeAfter c T x y w).pred v = if x ≠ c.root ∧ v = y then some x else T.pred v := by
  unfold addEdgeAfter upd
  by_cases hx : x = c.root <;> by_cases hv : v = y <;> simp [hx, hv]

theorem removeEdge_wf (c : Cfg W) (T : TreeS W) (h : TWF c T) (x y : W) (hy : y ∈ kidsOf c T x) :
    TWF c (removeEdge c T x y) := by
  have back : ∀ p v, v ∈ kidsOf c (removeEdge c T x y) p → v ∈ kidsOf c T p ∧ (p = x → v ≠ y) := by
    intro p v hv
    rw [kidsOf_removeEdge] at hv
    by_cases hp : p = x
    · rw [if_pos hp] at hv
      have := (List.Nodup.mem_erase_iff (h.nodup p)).mp hv
      exact ⟨this.2, fun _ => this.1⟩
    · rw [if_neg hp] at hv
      exact ⟨hv, fun e => absurd e hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [kidsOf_removeEdge]
    by_cases hp : p = x
    · rw [if_pos hp]; exact (h.nodup p).erase y
    · rw [if_neg hp]; exact h.nodup p
  · intro p q v hp hq
    exact h.disj p q v (back p v hp).1 (back q v hq).1
  · intro p v hv
    obtain ⟨h0, h1⟩ := back p v hv
    rw [pred_removeEdge]
    by_cases hc : x ≠ c.root ∧ v = y
    · exfalso
      have : p = x := h.disj p x v h0 (hc.2 ▸ hy)
      exact h1 this hc.2
    · rw [if_neg hc]; exact h.pred p v h0
  · intro v hv
    rw [pred_removeEdge]
    by_cases hc : x ≠ c.root ∧ v = y
    · rw [if_pos hc]; exact ⟨_, rfl⟩
    · rw [if_neg hc]; exact h.tot v hv
  · intro v q hq hqr
    rw [pred_removeEdge] at hq
    by_cases hc : x ≠ c.root ∧ v = y
    · rw [if_pos hc] at hq
      exact absurd (Option.some.inj hq).symm hqr
    · rw [if_neg hc] at hq
      have m := h.listed v q hq hqr
      rw [kidsOf_removeEdge]
      by_cases hqx : q = x
      · rw [if_pos hqx]
        have hvy : v ≠ y := fun e => hc ⟨hqx ▸ hqr, e⟩
        exact (List.Nodup.mem_erase_iff (h.nodup q)).mpr ⟨hvy, m⟩
      · rw [if_neg hqx]; exact m

/-- common core of the three `add_edge*` mutators -/
theorem add_wf (c : Cfg W) (T T' : TreeS W) (h : TWF c T) (x y : W) (hd : Detached c T y)
    (hr : x = c.root → T.pred y = some c.root) (L : List W)
    (hL : ∀ z, z ∈ L ↔ z ∈ kidsOf c T x ∨ z = y) (hn : L.Nodup)
    (hk : ∀ p, kidsOf c T' p = if p = x then L else kidsOf c T p)
    (hp : ∀ v, T'.pred v = if x ≠ c.root ∧ v = y then some x else T.pred v) : TWF c T' := by
  have back : ∀ p v, v ∈ kidsOf c T' p → (v ∈ kidsOf c T p) ∨ (p = x ∧ v = y) := by
    intro p v hv
    rw [hk] at hv
    by_cases hpx : p = x
    · rw [if_pos hpx] at hv
      rcases (hL v).mp hv with m | m
      · exact Or.inl (hpx ▸ m)
      · exact Or.inr ⟨hpx, m⟩
    · rw [if_neg hpx] at hv; exact Or.inl hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [hk]
    by_cases hpx : p = x
    · rw [if_pos hpx]; exact hn
    · rw [if_neg hpx]; exact h.nodup p
  · intro p q v hp' hq
    rcases back p v hp' with m1 | ⟨e1, e2⟩ <;> rcases back q v hq with m2 | ⟨e3, e4⟩
    · exact h.disj p q v m1 m2
    · exact absurd (e4 ▸ m1) (hd p)
    · exact absurd (e2 ▸ m2) (hd q)
    · rw [e1, e3]
  · intro p v hv
    rw [hp]
    rcases back p v hv with m | ⟨e1, e2⟩
    · by_cases hc : x ≠ c.root ∧ v = y
      · exact absurd (hc.2 ▸ m) (hd p)
      · rw [if_neg hc]; exact h.pred p v m
    · by_cases hc : x ≠ c.root ∧ v = y
      · rw [if_pos hc, e1]
      · rw [if_neg hc]
        have hx : x = c.root := by
          by_cases hx : x = c.root
          · exact hx
          · exact absurd ⟨hx, e2⟩ hc
        rw [e2, e1, hx]
        exact hr hx
  · intro v hv
    rw [hp]
    by_cases hc : x ≠ c.root ∧ v = y
    · rw [if_pos hc]; exact ⟨_, rfl⟩
    · rw [if_neg hc]; exact h.tot v hv
  · intro v q hq hqr
    rw [hp] at hq
    by_cases hc : x ≠ c.root ∧ v = y
    · rw [if_pos hc] at hq
      have hqx : q = x := (Option.some.inj hq).symm
      rw [hk, if_pos hqx, hL]
      exact Or.inr hc.2
    · rw [if_neg hc] at hq
      have m := h.listed v q hq hqr
      rw [hk]
      by_cases hqx : q = x
      · rw [if_pos hqx, hL]; exact Or.inl (hqx ▸ m)
      · rw [if_neg hqx]; exact m

theorem addEdge_wf (c : Cfg W) (T : TreeS W) (h : TWF c T) (x y : W) (hd : Detached c T y)
    (hr : x = c.root → T.pred y = some c.root) : TWF c (addEdge c T x y) :=
  add_wf c T _ h x y hd hr (kidsOf c T x ++ [y])
    (fun z => by simp)
    (List.nodup_append.mpr ⟨h.nodup x, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, by
      intro a ha b hb e
      rw [List.mem_singleton.mp hb] at e
      exact hd x (e ▸ ha)⟩)
    (fun p => by rw [kidsOf_addEdge]; by_cases hp : p = x <;> simp [hp])
    (pred_addEdge c T x y)

theorem addEdgeFirst_wf (c : Cfg W) (T : TreeS W) (h : TWF c T) (x y : W) (hd : Detached c T y)
    (hr : x = c.root → T.pred y = some c.root) : TWF c (addEdgeFirst c T x y) :=
  add_wf c T _ h x y hd hr (y :: kidsOf c T x)
    (fun z => by simp [or_comm])
    (List.nodup_cons.mpr ⟨hd x, h.nodup x⟩)
    (fun p => by rw [kidsOf_addEdgeFirst]; by_cases hp : p = x <;> simp [hp])
    (pred_addEdgeFirst c T x y)

theorem addEdgeAfter_wf (c : Cfg W) (T : TreeS W) (h : TWF c T) (x y w : W) (hd : Detached c T y)
    (hr : x = c.root → T.pred y = some c.root) : TWF c (addEdgeAfter c T x y w) :=
  add_wf c T _ h x y hd hr (insAfter (kidsOf c T x) w y)
    (fun z => insAfter_mem _ _ _ _)
    (insAfter_nodup _ _ _ (h.nodup x) (hd x))
    (fun p => by rw [kidsOf_addEdgeAfter]; by_cases hp : p = x <;> simp [hp])
    (pred_addEdgeAfter c T x y w)

/-- `remove_edge(pred[v], v)`: if `v` is not listed its parent is the root (detached) and nothing
    changes -/
theorem removePred_wf (c : Cfg W) (T : TreeS W) (h : TWF c T) (q v : W) (hq : T.pred v = some q) :
    TWF c (removeEdge c T q v) := by
  by_cases hm : v ∈ kidsOf c T q
  · exact removeEdge_wf c T h q v hm
  · have hqr : q = c.root := by
      by_cases e : q = c.root
      · exact e
      · exact absurd (h.listed v q hq e) hm
    subst hqr
    have : removeEdge c T c.root v = T := by
      unfold removeEdge
      have hm' : v ∉ T.rsucc := by simpa [kidsOf] using hm
      simp [List.erase_of_not_mem hm']
    rw [this]; exact h

theorem removePred_pred (c : Cfg W) (T : TreeS W) (q v : W) (hq : T.pred v = some q) :
    (removeEdge c T q v).pred v = some c.root := by
  rw [pred_removeEdge]
  by_cases hc : q ≠ c.root ∧ v = v
  · rw [if_pos hc]
  · rw [if_neg hc]
    have : q = c.root := by
      by_cases e : q = c.root
      · exact e
      · exact absurd ⟨e, rfl⟩ hc
    rw [hq, this]

theorem removePred_detached (c : Cfg W) (T : TreeS W) (h : TWF c T) (q v : W)
    (hq : T.pred v = some q) : Detached c (removeEdge c T q v) v := by
  intro p hp
  rw [kidsOf_removeEdge] at hp
  by_cases hpq : p = q
  · rw [if_pos hpq] at hp
    by_cases hm : v ∈ kidsOf c T p
    · exact ((List.Nodup.mem_erase_iff (h.nodup p)).mp hp).1 rfl
    · exact hm (List.mem_of_mem_erase hp)
  · rw [if_neg hpq] at hp
    have := h.pred p v hp
    rw [hq] at this
    exact hpq (Option.some.inj this).symm

theorem clearLoop_wf (c : Cfg W) (u : W) (hu : u ≠ c.root) :
    ∀ (k i : Nat) (T : TreeS W), TWF c T → TWF c (clearLoop c u k i T) := by
  intro k
  induction k with
  | zero => intro i T h; exact h
  | succ k ih =>
    intro i T h
    unfold clearLoop
    cases hg : (T.succ u)[i]? with
    | none => exact h
    | some x =>
      have hm : x ∈ kidsOf c T u := by
        have := List.mem_of_getElem? hg
        simpa [kidsOf, hu] using this
      exact ih (i + 1) _ (removeEdge_wf c T h u x hm)

/-- the re-hanging of the next trigger: remove it from its parent, then insert it first or after -/
theorem relocate_wf (c : Cfg W) (T : TreeS W) (h : TWF c T) (q t p v : W) (hq : T.pred t = some q) :
    TWF c (if v = p then addEdgeFirst c (removeEdge c T q t) p t
           else addEdgeAfter c (removeEdge c T q t) p t v) := by
  have h1 := removePred_wf c T h q t hq
  have hd := removePred_detached c T h q t hq
  have hr : p = c.root → (removeEdge c T q t).pred t = some c.root :=
    fun _ => removePred_pred c T q t hq
  by_cases hvp : v = p
  · rw [if_pos hvp]; exact addEdgeFirst_wf c _ h1 p t hd hr
  · rw [if_neg hvp]; exact addEdgeAfter_wf c _ h1 p t v hd hr

theorem pullD_wf (c : Cfg W) (u v q : W) (s : DS W) (h : TWF c s.tr) (hq : s.tr.pred v = some q) :
    TWF c (pullD c u v s).tr := by
  unfold pullD
  rw [hq]
  exact addEdge_wf c _ (removePred_wf c s.tr h q v hq) u v (removePred_detached c s.tr h q v hq)
    (fun _ => removePred_pred c s.tr q v hq)

end LNF.Reducible.DfsDel
