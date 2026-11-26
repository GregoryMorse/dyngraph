module

public import SccReach.Update.Order

/-! Depth-first search and reverse postorder (R18b, COR-4): the processing order of the propagation loops.

`adj u` lists the traversal neighbours of `u` (for the propagation these are the predecessor components). The search is the
usual recursive DFS with a fuel bound `n + 1`; the finishing list `order` is built by consing, so it is the reverse postorder.
Theorem `dfs_reverse_postorder`: on an acyclic graph, every node reachable from the start appears in `order`, exactly once,
and before all of its neighbours. -/

namespace SccReach

public section

namespace Dfs

variable {n : Nat}

/-- Visited nodes (all that were entered) and finished nodes (newest first = reverse postorder). -/
structure St (n : Nat) where
  vis : List (Fin n)
  order : List (Fin n)

/-- Recursive DFS with a fuel bound. -/
@[expose] def visit (adj : Fin n → List (Fin n)) : Nat → Fin n → St n → St n
  | 0, _, st => st
  | f + 1, u, st =>
    if u ∈ st.vis then st
    else
      let st1 : St n := { st with vis := u :: st.vis }
      let st2 := (adj u).foldl (fun s v => visit adj f v s) st1
      { st2 with order := u :: st2.order }

/-- DFS from `s0`. -/
@[expose] def run (adj : Fin n → List (Fin n)) (s0 : Fin n) : St n :=
  visit adj (n + 1) s0 ⟨[], []⟩

/-- `x` is finished before `y` in the reverse postorder list `l`, i.e. `x` appears before `y`. -/
@[expose] def Before (l : List (Fin n)) (x y : Fin n) : Prop := ∃ l1 l2, l = l1 ++ x :: l2 ∧ y ∈ l2

/-- Reflexive-transitive closure of the neighbour relation. -/
@[expose] def Rtc (adj : Fin n → List (Fin n)) (a b : Fin n) : Prop := a = b ∨ Relation.TransGen (fun u v => v ∈ adj u) a b

theorem Rtc.tail {adj : Fin n → List (Fin n)} {a b c : Fin n} (h : Rtc adj a b) (e : c ∈ adj b) : Relation.TransGen (fun u v => v ∈ adj u) a c := by
  rcases h with rfl | h
  · exact Relation.TransGen.single e
  · exact Relation.TransGen.tail h e

theorem Rtc.refl (adj : Fin n → List (Fin n)) (a : Fin n) : Rtc adj a a := Or.inl rfl

theorem Rtc.step {adj : Fin n → List (Fin n)} {a b c : Fin n} (h : Rtc adj a b) (e : c ∈ adj b) : Rtc adj a c :=
  Or.inr (h.tail e)

/-- Invariant of a search state relative to the current stack `path` and root `r`. -/
structure Wf (adj : Fin n → List (Fin n)) (r : Fin n) (path : List (Fin n)) (st : St n) : Prop where
  vis_nodup : st.vis.Nodup
  order_nodup : st.order.Nodup
  vis_iff : ∀ x, x ∈ st.vis ↔ x ∈ st.order ∨ x ∈ path
  path_disj : ∀ x, x ∈ path → x ∉ st.order
  closed : ∀ x, x ∈ st.order → ∀ y, y ∈ adj x → y ∈ st.order ∧ Before st.order x y
  sound : ∀ x, x ∈ st.order → Rtc adj r x

theorem Before.cons {l : List (Fin n)} {x y : Fin n} (h : Before l x y) (a : Fin n) : Before (a :: l) x y := by
  obtain ⟨l1, l2, e, hy⟩ := h
  exact ⟨a :: l1, l2, by simp [e], hy⟩

theorem length_le_of_nodup {l : List (Fin n)} (h : l.Nodup) : l.length ≤ n := by
  have := h.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  simpa using this

/-- Postcondition of a visit. -/
structure Post (adj : Fin n → List (Fin n)) (r : Fin n) (path : List (Fin n)) (u : Fin n) (st st' : St n) : Prop where
  wf : Wf adj r path st'
  fin : u ∈ st'.order
  vis_ext : ∃ nv, st'.vis = nv ++ st.vis
  order_ext : ∃ no, st'.order = no ++ st.order

/-- One visit preserves the invariant and finishes the node. -/
theorem visit_spec (adj : Fin n → List (Fin n))
    (acyc : ∀ x, ¬ Relation.TransGen (fun u v => v ∈ adj u) x x) (r : Fin n) :
    ∀ (f : Nat) (u : Fin n) (path : List (Fin n)) (st : St n),
      Wf adj r path st → u ∉ path → (∀ g, g ∈ path → Rtc adj g u) → Rtc adj r u →
      n < f + st.vis.length → Post adj r path u st (visit adj f u st) := by
  intro f
  induction f with
  | zero =>
    intro u path st wf _ _ _ hf
    have := length_le_of_nodup wf.vis_nodup
    omega
  | succ f ih =>
    intro u path st wf hup hpath hru hf
    unfold visit
    by_cases hv : u ∈ st.vis
    · rw [if_pos hv]
      rcases (wf.vis_iff u).1 hv with ho | hp
      · exact ⟨wf, ho, ⟨[], rfl⟩, ⟨[], rfl⟩⟩
      · exact absurd hp hup
    · rw [if_neg hv]
      have hu_ord : u ∉ st.order := fun h => hv ((wf.vis_iff u).2 (Or.inl h))
      have wf1 : Wf adj r (u :: path) ({ st with vis := u :: st.vis } : St n) := by
        refine ⟨?_, wf.order_nodup, ?_, ?_, wf.closed, wf.sound⟩
        · exact List.nodup_cons.2 ⟨hv, wf.vis_nodup⟩
        · intro x
          show x ∈ u :: st.vis ↔ x ∈ st.order ∨ x ∈ u :: path
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact Or.inr (Or.inl rfl)
            · rcases (wf.vis_iff x).1 h with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
          · rintro (h | rfl | h)
            · exact Or.inr ((wf.vis_iff x).2 (Or.inl h))
            · exact Or.inl rfl
            · exact Or.inr ((wf.vis_iff x).2 (Or.inr h))
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hu_ord
          · exact wf.path_disj x hx
      have loop : ∀ (l : List (Fin n)) (s : St n), (∀ v, v ∈ l → v ∈ adj u) →
          Wf adj r (u :: path) s → (∃ nv, s.vis = nv ++ (u :: st.vis)) → (∃ no, s.order = no ++ st.order) →
          Wf adj r (u :: path) (l.foldl (fun s v => visit adj f v s) s) ∧
          (∀ v, v ∈ l → v ∈ (l.foldl (fun s v => visit adj f v s) s).order) ∧
          (∀ x, x ∈ s.order → x ∈ (l.foldl (fun s v => visit adj f v s) s).order) ∧
          (∃ nv, (l.foldl (fun s v => visit adj f v s) s).vis = nv ++ (u :: st.vis)) ∧
          (∃ no, (l.foldl (fun s v => visit adj f v s) s).order = no ++ st.order) := by
        intro l
        induction l with
        | nil =>
          intro s _ hw hv' ho'
          exact ⟨hw, fun v hvv => absurd hvv (by simp), fun x hx => hx, hv', ho'⟩
        | cons v l ihl =>
          intro s hl hw hv' ho'
          have hvu : v ∈ adj u := hl v (List.mem_cons_self ..)
          have hnotpath : v ∉ u :: path := by
            intro hmem
            rcases List.mem_cons.1 hmem with rfl | hmem
            · exact acyc v (Relation.TransGen.single hvu)
            · exact acyc v ((hpath v hmem).tail hvu)
          have hpath' : ∀ g, g ∈ u :: path → Rtc adj g v := by
            intro g hg
            rcases List.mem_cons.1 hg with rfl | hg
            · exact Or.inr (Relation.TransGen.single hvu)
            · exact (hpath g hg).step hvu
          have hfuel : n < f + s.vis.length := by
            obtain ⟨nv, hnv⟩ := hv'
            rw [hnv]; simp only [List.length_append, List.length_cons]; omega
          have post := ih v (u :: path) s hw hnotpath hpath' (hru.step hvu) hfuel
          have res := ihl (visit adj f v s) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) post.wf
            (by obtain ⟨nv, h1⟩ := hv'; obtain ⟨nv2, h2⟩ := post.vis_ext; exact ⟨nv2 ++ nv, by simp [h2, h1]⟩)
            (by obtain ⟨no, h1⟩ := ho'; obtain ⟨no2, h2⟩ := post.order_ext; exact ⟨no2 ++ no, by simp [h2, h1]⟩)
          obtain ⟨hw', hall, hmono, hvx, hox⟩ := res
          refine ⟨hw', fun x hx => ?_, fun x hx => ?_, hvx, hox⟩
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact hmono _ post.fin
            · exact hall x hx
          · obtain ⟨no2, h2⟩ := post.order_ext
            exact hmono x (by rw [h2]; exact List.mem_append_right _ hx)
      obtain ⟨hwl, hall, _, hvx, hox⟩ := loop (adj u) _ (fun v hv => hv) wf1 ⟨[], rfl⟩ ⟨[], rfl⟩
      dsimp only
      generalize (adj u).foldl (fun s v => visit adj f v s) ({ st with vis := u :: st.vis } : St n) = s2 at hwl hall hvx hox ⊢
      have hu_ord2 : u ∉ s2.order := hwl.path_disj u (List.mem_cons_self ..)
      have wf2 : Wf adj r path ({ s2 with order := u :: s2.order } : St n) := by
        refine ⟨hwl.vis_nodup, List.nodup_cons.2 ⟨hu_ord2, hwl.order_nodup⟩, ?_, ?_, ?_, ?_⟩
        · intro x
          show x ∈ s2.vis ↔ x ∈ u :: s2.order ∨ x ∈ path
          rw [hwl.vis_iff x]
          simp only [List.mem_cons]
          grind
        · intro x hx hxo
          rcases List.mem_cons.1 hxo with rfl | hxo
          · exact hup hx
          · exact hwl.path_disj x (List.mem_cons_of_mem _ hx) hxo
        · intro x hx y hy
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨List.mem_cons_of_mem _ (hall y hy), ⟨[], s2.order, rfl, hall y hy⟩⟩
          · obtain ⟨h1, h2⟩ := hwl.closed x hx y hy
            exact ⟨List.mem_cons_of_mem _ h1, h2.cons u⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hru
          · exact hwl.sound x hx
      refine ⟨wf2, List.mem_cons_self .., ?_, ?_⟩
      · obtain ⟨nv, h⟩ := hvx
        exact ⟨nv ++ [u], by simp [h]⟩
      · obtain ⟨no, h⟩ := hox
        exact ⟨u :: no, by simp [h]⟩

theorem decomp_unique {α : Type} {x : α} {l1 l2 m1 m2 : List α} (h : l1 ++ x :: l2 = m1 ++ x :: m2)
    (hn : (l1 ++ x :: l2).Nodup) : l1 = m1 ∧ l2 = m2 := by
  induction l1 generalizing m1 with
  | nil =>
    cases m1 with
    | nil => simp at h; simp [h]
    | cons b t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have := (List.nodup_cons.1 hn).1
      exact absurd (h2 ▸ List.mem_append_right t (List.mem_cons_self ..)) this
  | cons a t ih =>
    cases m1 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have := (List.nodup_cons.1 hn).1
      exact absurd (List.mem_append_right t (List.mem_cons_self ..)) this
    | cons b u =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have := ih h2 (List.nodup_cons.1 hn).2
      exact ⟨by rw [this.1], this.2⟩

/-- Every neighbour of a node appears after it, whatever decomposition of the list is used. -/
@[expose] def Topo (adj : Fin n → List (Fin n)) (L : List (Fin n)) : Prop :=
  ∀ l1 x l2, L = l1 ++ x :: l2 → ∀ y, y ∈ adj x → y ∈ l2

theorem topo_of_wf {adj : Fin n → List (Fin n)} {r : Fin n} {st : St n} (wf : Wf adj r [] st) : Topo adj st.order := by
  intro l1 x l2 h y hy
  have hx : x ∈ st.order := by rw [h]; simp
  obtain ⟨_, m1, m2, hm, hym⟩ := wf.closed x hx y hy
  have := decomp_unique (h.symm.trans hm) (h ▸ wf.order_nodup)
  rw [this.2]; exact hym

/-- Along a chain of neighbours the later nodes stay later. -/
theorem topo_chain {adj : Fin n → List (Fin n)} {L : List (Fin n)} (t : Topo adj L) {l1 : List (Fin n)} {x : Fin n}
    {l2 : List (Fin n)} (h : L = l1 ++ x :: l2) {y : Fin n}
    (c : Relation.TransGen (fun u v => v ∈ adj u) x y) : y ∈ l2 := by
  induction c with
  | single e => exact t l1 x l2 h _ e
  | @tail z y' _ e ih =>
    obtain ⟨m1, m2, hm⟩ : ∃ m1 m2, l2 = m1 ++ z :: m2 := List.append_of_mem ih
    have hL : L = (l1 ++ x :: m1) ++ z :: m2 := by rw [h, hm]; simp
    have := t _ z m2 hL y' e
    rw [hm]; exact List.mem_append_right _ (List.mem_cons_of_mem _ this)

/-- Main theorem (COR-4, ALG-14): on an acyclic graph the DFS from `s0` lists exactly the nodes reachable from `s0`, once each,
every node before all of its neighbours. -/
theorem dfs_reverse_postorder (adj : Fin n → List (Fin n))
    (acyc : ∀ x, ¬ Relation.TransGen (fun u v => v ∈ adj u) x x) (s0 : Fin n) :
    (run adj s0).order.Nodup ∧ s0 ∈ (run adj s0).order ∧ (∀ x, x ∈ (run adj s0).order ↔ Rtc adj s0 x) ∧
      Topo adj (run adj s0).order := by
  have init : Wf adj s0 [] (⟨[], []⟩ : St n) :=
    ⟨List.nodup_nil, List.nodup_nil, fun x => by simp, fun x hx => by simp at hx,
     fun x hx => by simp at hx, fun x hx => by simp at hx⟩
  have post := visit_spec adj acyc s0 (n + 1) s0 [] ⟨[], []⟩ init (by simp) (by simp) (Rtc.refl adj s0) (by simp)
  have wf : Wf adj s0 [] (run adj s0) := post.wf
  refine ⟨wf.order_nodup, post.fin, fun x => ⟨wf.sound x, fun hx => ?_⟩, topo_of_wf wf⟩
  rcases hx with rfl | hx
  · exact post.fin
  · induction hx with
    | single e => exact (wf.closed s0 post.fin _ e).1
    | tail _ e ih => exact (wf.closed _ ih _ e).1

/-- The reverse postorder satisfies the selection rule at every step: when a node `v` is processed, no node still to be
processed (`l2`) reaches `v` along neighbours, so the unprocessed nodes never contain a successor-side node of `v`. -/
theorem dfs_order_rule (adj : Fin n → List (Fin n))
    (acyc : ∀ x, ¬ Relation.TransGen (fun u v => v ∈ adj u) x x) (s0 : Fin n) {l1 : List (Fin n)} {v : Fin n}
    {l2 : List (Fin n)} (h : (run adj s0).order = l1 ++ v :: l2) :
    ∀ q, q ∈ l2 → ¬ Relation.TransGen (fun u w => w ∈ adj u) q v := by
  obtain ⟨hnd, _, _, topo⟩ := dfs_reverse_postorder adj acyc s0
  intro q hq c
  obtain ⟨m1, m2, hm⟩ : ∃ m1 m2, l2 = m1 ++ q :: m2 := List.append_of_mem hq
  have hL : (run adj s0).order = (l1 ++ v :: m1) ++ q :: m2 := by rw [h, hm]; simp
  have hv2 : v ∈ m2 := topo_chain topo hL c
  rw [h] at hnd
  have := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rw [hm] at this
  exact this (List.mem_append_right _ (List.mem_cons_of_mem _ hv2))

end Dfs

end

end SccReach
