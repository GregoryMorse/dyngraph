module

public import SccReach.Proof.UnionFind

/-! X05: union by rank with names, the repaired union-find of erratum E07, and its worst-case `O(log n)` find.

The released `DisjointSet.union(x, y, True)` links the root of `y` under the root of `x` whatever the ranks, so a chain of
`n - 1` such unions has depth `n - 1` (`unionFind_find_worst_linear`). The repair of E07 is to link by rank and to store the
key that the algorithms use (the representative of the strongly connected component) in a `name` array at the roots, so
that the abstract `find` map stays `v |-> name[root v]` and `union(a, b)` still keeps the key of `a`.

`RUF` is the parent array with ranks and names; `Good` is the invariant:
* the parents form a forest (`WF`);
* the rank strictly increases along every parent link;
* a root of rank `k` has a class of at least `2 ^ k` elements;
* the name of a root lies in its class.
`union`, `compress` (find with path compression) and `reset` (the `unmerge` of a union of whole classes) preserve it
(`union_good`, `compress_good`, `reset_good`), implement `State.union`/`State.unmerge` on the abstract map
(`abs_union`, `abs_reset`; `abs_compress`: compression changes nothing) and every find walks at most `k` parents with
`2 ^ k <= n` (`find_depth`), i.e. at most `log2 n`.

Not formalized: the amortized inverse-Ackermann bound of union by rank with path compression (Tarjan 1975); it is a theorem
of the literature that this development does not reprove. -/

namespace SccReach

public section

open Classical

namespace UnionFind

variable {n : Nat}

theorem cnt_union_disj {A B : VSet n} (hd : ∀ v, v ∈ A → v ∉ B) :
    ∀ l : List (Fin n), VSet.cnt (A ∪ B) l = VSet.cnt A l + VSet.cnt B l := by
  intro l
  induction l with
  | nil => simp [VSet.cnt]
  | cons a l ih =>
    rw [VSet.cnt_cons, VSet.cnt_cons, VSet.cnt_cons, ih]
    by_cases ha : a ∈ A
    · have hb : a ∉ B := hd a ha
      simp [ha, hb]
      omega
    · by_cases hb : a ∈ B
      · simp [ha, hb]
        omega
      · simp [ha, hb]

theorem card_union_disj {A B : VSet n} (hd : ∀ v, v ∈ A → v ∉ B) : (A ∪ B).card = A.card + B.card :=
  cnt_union_disj hd _

/-- The class of the root `ρ`. -/
@[expose] def cls (p : Fin n → Fin n) (ρ : Fin n) : VSet n := VSet.ofPred fun v => root p v = ρ

/-- The union-find with ranks and names. -/
structure RUF (n : Nat) where
  p : Fin n → Fin n
  rk : Fin n → Nat
  nm : Fin n → Fin n

namespace RUF

/-- The abstract `find` map: the name stored at the root. -/
@[expose] noncomputable def abs (u : RUF n) (v : Fin n) : Fin n := u.nm (root u.p v)

structure Good (u : RUF n) : Prop where
  wf : WF u.p
  rank_lt : ∀ v, u.p v ≠ v → u.rk v < u.rk (u.p v)
  size : ∀ ρ, u.p ρ = ρ → 2 ^ u.rk ρ ≤ (cls u.p ρ).card
  nm_mem : ∀ ρ, u.p ρ = ρ → root u.p (u.nm ρ) = ρ

/-- Singletons, rank `0`, every vertex its own name. -/
@[expose] def init (n : Nat) : RUF n := ⟨fun v => v, fun _ => 0, fun v => v⟩

theorem card_pos' {A : VSet n} {v : Fin n} (hv : v ∈ A) : 0 < A.card :=
  Nat.lt_of_le_of_lt (Nat.zero_le _)
    (VSet.card_lt_of_ssubset (A := (∅ : VSet n)) (B := A) (fun w (hw : w ∈ (∅ : VSet n)) => (VSet.mem_empty.1 hw).elim) hv
      (fun (hh : v ∈ (∅ : VSet n)) => VSet.mem_empty.1 hh))

theorem init_good (n : Nat) : Good (init n) := by
  have hroot : ∀ v : Fin n, root (fun w : Fin n => w) v = v := fun v =>
    root_eq (Reach.refl _ v) rfl
  refine ⟨fun v => ⟨v, Reach.refl _ v, rfl⟩, fun v h => absurd rfl h, ?_, ?_⟩
  · intro ρ _
    show 2 ^ 0 ≤ (cls (fun w : Fin n => w) ρ).card
    exact card_pos' (A := cls (fun w : Fin n => w) ρ) (v := ρ) (hroot ρ)
  · intro ρ _
    exact hroot ρ

namespace Good

variable {u : RUF n}

/-- The rank does not decrease along the parent links. -/
theorem rank_reach_le (h : Good u) {w r : Fin n} (hr : Reach u.p w r) : u.rk w ≤ u.rk r := by
  obtain ⟨k, hk⟩ := hr
  induction k generalizing w with
  | zero => rw [iter_zero] at hk; rw [hk]; exact Nat.le_refl _
  | succ k ih =>
    rw [iter_succ] at hk
    have h1 := ih (w := u.p w) hk
    by_cases hw : u.p w = w
    · rw [← hw] at hk ⊢
      exact h1
    · exact Nat.le_trans (Nat.le_of_lt (h.rank_lt w hw)) h1

theorem rank_reach_lt (h : Good u) {w r : Fin n} (hr : Reach u.p w r) (hne : w ≠ r) : u.rk w < u.rk r := by
  obtain ⟨k, hk⟩ := hr
  cases k with
  | zero => rw [iter_zero] at hk; exact absurd hk hne
  | succ k =>
    rw [iter_succ] at hk
    have h1 := h.rank_reach_le ⟨k, hk⟩
    by_cases hw : u.p w = w
    · rw [hw] at hk
      exact absurd ((iter_fix hw k).symm.trans hk) hne
    · exact Nat.lt_of_lt_of_le (h.rank_lt w hw) h1

/-- Every vertex reaches its root in at most `rank root - rank v` parent steps. -/
theorem depth_aux (h : Good u) : ∀ (m : Nat) (v : Fin n), u.rk (root u.p v) - u.rk v ≤ m →
    ∃ k, k ≤ u.rk (root u.p v) - u.rk v ∧ iter u.p k v = root u.p v := by
  intro m
  induction m with
  | zero =>
    intro v hv
    by_cases hp : u.p v = v
    · refine ⟨0, Nat.zero_le _, ?_⟩
      exact (root_eq (Reach.refl u.p v) hp).symm
    · exfalso
      have hrs := h.wf.root_spec v
      have hne : v ≠ root u.p v := by
        intro e
        apply hp
        have := hrs.2
        rw [← e] at this
        exact this
      have := h.rank_reach_lt hrs.1 hne
      omega
  | succ m ih =>
    intro v hv
    by_cases hp : u.p v = v
    · refine ⟨0, Nat.zero_le _, ?_⟩
      exact (root_eq (Reach.refl u.p v) hp).symm
    · have hrs := h.wf.root_spec v
      have hroot : root u.p (u.p v) = root u.p v := h.wf.root_step v
      have hlt := h.rank_lt v hp
      have hle : u.rk (u.p v) ≤ u.rk (root u.p v) := by
        have := h.rank_reach_le (w := u.p v) (r := root u.p v) (by
          rw [← hroot]
          exact (h.wf.root_spec (u.p v)).1)
        exact this
      obtain ⟨k, hk, hit⟩ := ih (u.p v) (by rw [hroot]; omega)
      rw [hroot] at hk hit
      refine ⟨k + 1, by omega, ?_⟩
      rw [iter_succ]
      exact hit

/-- **Union by rank bounds the find path**: every vertex reaches its root in at most `k` parent steps, `2 ^ k <= n`. -/
theorem find_depth (h : Good u) (v : Fin n) : ∃ k, 2 ^ k ≤ n ∧ iter u.p k v = root u.p v := by
  obtain ⟨k, hk, hit⟩ := h.depth_aux _ v (Nat.le_refl _)
  refine ⟨k, ?_, hit⟩
  have hroot := (h.wf.root_spec v).2
  have h1 : 2 ^ u.rk (root u.p v) ≤ (cls u.p (root u.p v)).card := h.size _ hroot
  have h2 : (cls u.p (root u.p v)).card ≤ n := VSet.card_le _
  have h3 : 2 ^ k ≤ 2 ^ u.rk (root u.p v) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Good

/-! ### Operations -/

/-- Find with path compression. -/
@[expose] noncomputable def compress (u : RUF n) (v : Fin n) : RUF n := { u with p := UnionFind.compress u.p v }

/-- `unmerge S`: the entries of `S` become singletons with rank `0` and their own name. -/
@[expose] noncomputable def reset (u : RUF n) (S : VSet n) : RUF n :=
  { p := UnionFind.reset u.p S, rk := fun w => if w ∈ S then 0 else u.rk w, nm := fun w => if w ∈ S then w else u.nm w }

/-- `union a b` by rank: the class of `b` joins the class of `a`, which keeps its name. -/
@[expose] noncomputable def union (u : RUF n) (a b : Fin n) : RUF n :=
  if root u.p a = root u.p b then u
  else if u.rk (root u.p a) < u.rk (root u.p b) then
    { p := link u.p b a, rk := u.rk, nm := fun w => if w = root u.p b then u.nm (root u.p a) else u.nm w }
  else if u.rk (root u.p b) < u.rk (root u.p a) then { p := link u.p a b, rk := u.rk, nm := u.nm }
  else { p := link u.p a b, rk := fun w => if w = root u.p a then u.rk (root u.p a) + 1 else u.rk w, nm := u.nm }

/-! ### Path compression -/

theorem compress_good {u : RUF n} (h : Good u) (v : Fin n) : Good (u.compress v) := by
  obtain ⟨hwf, hroot⟩ := UnionFind.compress_spec h.wf v
  have hdef : ∀ w, UnionFind.compress u.p v w = if Reach u.p v w then root u.p v else u.p w := fun _ => rfl
  have hfix : ∀ ρ, UnionFind.compress u.p v ρ = ρ → u.p ρ = ρ := by
    intro ρ hρ
    rw [hdef] at hρ
    by_cases hr : Reach u.p v ρ
    · rw [if_pos hr] at hρ
      rw [← hρ]
      exact (h.wf.root_spec v).2
    · rw [if_neg hr] at hρ
      exact hρ
  refine ⟨hwf, ?_, ?_, ?_⟩
  · intro w hw0
    have hw : UnionFind.compress u.p v w ≠ w := hw0
    show u.rk w < u.rk (UnionFind.compress u.p v w)
    rw [hdef]
    by_cases hr : Reach u.p v w
    · rw [if_pos hr]
      rw [hdef, if_pos hr] at hw
      have hrw : Reach u.p w (root u.p v) := by
        have h1 : root u.p v = root u.p w := root_eq (hr.trans (h.wf.root_spec w).1) (h.wf.root_spec w).2
        rw [h1]
        exact (h.wf.root_spec w).1
      exact h.rank_reach_lt hrw (fun e => hw e.symm)
    · rw [if_neg hr]
      rw [hdef, if_neg hr] at hw
      exact h.rank_lt w hw
  · intro ρ hρ
    have := h.size ρ (hfix ρ hρ)
    have hc : cls (UnionFind.compress u.p v) ρ = cls u.p ρ := by
      apply VSet.ext
      intro w
      show root (UnionFind.compress u.p v) w = ρ ↔ root u.p w = ρ
      rw [hroot]
    show 2 ^ u.rk ρ ≤ (cls (UnionFind.compress u.p v) ρ).card
    rw [hc]
    exact this
  · intro ρ hρ
    show root (UnionFind.compress u.p v) (u.nm ρ) = ρ
    rw [hroot]
    exact h.nm_mem ρ (hfix ρ hρ)

theorem abs_compress {u : RUF n} (h : Good u) (v w : Fin n) : (u.compress v).abs w = u.abs w := by
  obtain ⟨_, hroot⟩ := UnionFind.compress_spec h.wf v
  show u.nm (root (UnionFind.compress u.p v) w) = u.nm (root u.p w)
  rw [hroot]

/-! ### Reset (`unmerge`) -/

theorem reset_good {u : RUF n} (h : Good u) {S : VSet n} (hS : Complete u.p S) : Good (u.reset S) := by
  obtain ⟨hwf, hroot⟩ := UnionFind.reset_spec h.wf hS
  have hdef : ∀ w, UnionFind.reset u.p S w = if w ∈ S then w else u.p w := fun _ => rfl
  have hnS : ∀ w, w ∉ S → root u.p w ∉ S := fun w hw hr => hw ((hS w).2 hr)
  refine ⟨hwf, ?_, ?_, ?_⟩
  · intro w hw0
    have hw : UnionFind.reset u.p S w ≠ w := hw0
    rw [hdef] at hw
    by_cases hwS : w ∈ S
    · rw [if_pos hwS] at hw
      exact absurd rfl hw
    · rw [if_neg hwS] at hw
      have hpS : u.p w ∉ S := by
        intro hp
        apply hnS w hwS
        rw [← h.wf.root_step w]
        exact (hS (u.p w)).1 hp
      show (if w ∈ S then 0 else u.rk w) < (if UnionFind.reset u.p S w ∈ S then 0 else u.rk (UnionFind.reset u.p S w))
      rw [hdef, if_neg hwS, if_neg hwS, if_neg hpS]
      exact h.rank_lt w hw
  · intro ρ hρ0
    have hρ : UnionFind.reset u.p S ρ = ρ := hρ0
    by_cases hρS : ρ ∈ S
    · show 2 ^ (if ρ ∈ S then 0 else u.rk ρ) ≤ (cls (UnionFind.reset u.p S) ρ).card
      rw [if_pos hρS]
      have : root (UnionFind.reset u.p S) ρ = ρ := by rw [hroot, if_pos hρS]
      exact card_pos' (A := cls (UnionFind.reset u.p S) ρ) (v := ρ) this
    · rw [hdef, if_neg hρS] at hρ
      have hc : cls (UnionFind.reset u.p S) ρ = cls u.p ρ := by
        apply VSet.ext
        intro w
        show root (UnionFind.reset u.p S) w = ρ ↔ root u.p w = ρ
        rw [hroot]
        by_cases hwS : w ∈ S
        · rw [if_pos hwS]
          have : root u.p w ∈ S := (hS w).1 hwS
          constructor
          · intro e; exact absurd (e ▸ hwS) hρS
          · intro e; exact absurd (e ▸ this) hρS
        · rw [if_neg hwS]
      show 2 ^ (if ρ ∈ S then 0 else u.rk ρ) ≤ (cls (UnionFind.reset u.p S) ρ).card
      rw [if_neg hρS, hc]
      exact h.size ρ hρ
  · intro ρ hρ0
    have hρ : UnionFind.reset u.p S ρ = ρ := hρ0
    by_cases hρS : ρ ∈ S
    · show root (UnionFind.reset u.p S) (if ρ ∈ S then ρ else u.nm ρ) = ρ
      rw [if_pos hρS, hroot, if_pos hρS]
    · rw [hdef, if_neg hρS] at hρ
      have h1 := h.nm_mem ρ hρ
      have hnm : u.nm ρ ∉ S := by
        intro hh
        apply hρS
        rw [← h1]
        exact (hS _).1 hh
      show root (UnionFind.reset u.p S) (if ρ ∈ S then ρ else u.nm ρ) = ρ
      rw [if_neg hρS, hroot, if_neg hnm]
      exact h1

theorem abs_reset {u : RUF n} (h : Good u) {S : VSet n} (hS : Complete u.p S) (w : Fin n) :
    (u.reset S).abs w = if w ∈ S then w else u.abs w := by
  obtain ⟨_, hroot⟩ := UnionFind.reset_spec h.wf hS
  show (if root (UnionFind.reset u.p S) w ∈ S then root (UnionFind.reset u.p S) w else u.nm (root (UnionFind.reset u.p S) w))
    = _
  rw [hroot]
  by_cases hw : w ∈ S
  · simp [hw]
  · have : root u.p w ∉ S := fun hh => hw ((hS w).2 hh)
    simp [hw, this, RUF.abs]

/-! ### Union by rank -/

/-- The common core of the three cases of `union`: the root `A` is linked under the root `R`. -/
theorem merge_good {u : RUF n} (h : Good u) {R A : Fin n} (hR : u.p R = R) (hA : u.p A = A) (hne : R ≠ A)
    {p' : Fin n → Fin n} {rk' : Fin n → Nat} {nm' : Fin n → Fin n}
    (hp' : ∀ w, p' w = if w = A then R else u.p w) (hwf' : WF p')
    (hroot' : ∀ w, root p' w = if root u.p w = A then R else root u.p w)
    (hrk : (∀ w, w ≠ R → rk' w = u.rk w) ∧ u.rk R ≤ rk' R ∧ u.rk A < rk' R)
    (hsz : 2 ^ rk' R ≤ (cls u.p R).card + (cls u.p A).card)
    (hnm : (∀ ρ, ρ ≠ R → nm' ρ = u.nm ρ) ∧ (root u.p (nm' R) = R ∨ root u.p (nm' R) = A)) :
    Good (⟨p', rk', nm'⟩ : RUF n) := by
  obtain ⟨hrk1, hrk2, hrk3⟩ := hrk
  obtain ⟨hnm1, hnm2⟩ := hnm
  have hrk_ge : ∀ w, u.rk w ≤ rk' w := by
    intro w
    by_cases hw : w = R
    · subst hw; exact hrk2
    · rw [hrk1 w hw]; exact Nat.le_refl _
  have hnA : ∀ ρ, p' ρ = ρ → ρ ≠ A := by
    intro ρ hρ hρA
    subst hρA
    rw [hp', if_pos rfl] at hρ
    exact hne hρ
  have hpfix : ∀ ρ, p' ρ = ρ → u.p ρ = ρ := by
    intro ρ hρ
    have := hnA ρ hρ
    rw [hp', if_neg this] at hρ
    exact hρ
  refine ⟨hwf', ?_, ?_, ?_⟩
  · intro w hw0
    have hw : p' w ≠ w := hw0
    show rk' w < rk' (p' w)
    by_cases hwA : w = A
    · subst hwA
      rw [hp', if_pos rfl, hrk1 w (Ne.symm hne)]
      exact hrk3
    · rw [hp', if_neg hwA]
      rw [hp', if_neg hwA] at hw
      have hwR : w ≠ R := by
        intro e
        subst e
        exact hw hR
      rw [hrk1 w hwR]
      exact Nat.lt_of_lt_of_le (h.rank_lt w hw) (hrk_ge _)
  · intro ρ hρ
    have hρp := hpfix ρ hρ
    by_cases hρR : ρ = R
    · subst hρR
      have hdis : ∀ v, v ∈ cls u.p ρ → v ∉ cls u.p A := by
        intro v h1 h2
        have e1 : root u.p v = ρ := h1
        have e2 : root u.p v = A := h2
        exact hne (e1.symm.trans e2)
      have hsub : (cls u.p ρ ∪ cls u.p A) ⊆ cls p' ρ := by
        intro w hw
        show root p' w = ρ
        rw [hroot']
        rcases hw with hw | hw
        · have e : root u.p w = ρ := hw
          rw [if_neg (by rw [e]; exact hne), e]
        · have e : root u.p w = A := hw
          rw [if_pos e]
      have := VSet.card_mono hsub
      rw [card_union_disj hdis] at this
      show 2 ^ rk' ρ ≤ (cls p' ρ).card
      omega
    · have hsub : cls u.p ρ ⊆ cls p' ρ := by
        intro w hw
        show root p' w = ρ
        have e : root u.p w = ρ := hw
        rw [hroot', if_neg (by rw [e]; exact hnA ρ hρ), e]
      have := VSet.card_mono hsub
      have h2 := h.size ρ hρp
      show 2 ^ rk' ρ ≤ (cls p' ρ).card
      rw [hrk1 ρ hρR]
      omega
  · intro ρ hρ
    have hρp := hpfix ρ hρ
    show root p' (nm' ρ) = ρ
    rw [hroot']
    by_cases hρR : ρ = R
    · subst hρR
      rcases hnm2 with e | e
      · rw [if_neg (by rw [e]; exact hne), e]
      · rw [if_pos e]
    · rw [hnm1 ρ hρR, h.nm_mem ρ hρp, if_neg (hnA ρ hρ)]

theorem union_good {u : RUF n} (h : Good u) (a b : Fin n) : Good (u.union a b) := by
  have hra := (h.wf.root_spec a).2
  have hrb := (h.wf.root_spec b).2
  unfold union
  by_cases e : root u.p a = root u.p b
  · rw [if_pos e]; exact h
  · rw [if_neg e]
    by_cases h1 : u.rk (root u.p a) < u.rk (root u.p b)
    · rw [if_pos h1]
      obtain ⟨hwf', hroot'⟩ := link_spec h.wf b a
      refine merge_good h (R := root u.p b) (A := root u.p a) hrb hra (Ne.symm e) (fun w => rfl) hwf' hroot'
        ⟨fun w _ => rfl, Nat.le_refl _, h1⟩ ?_ ⟨fun ρ hρ => if_neg hρ, ?_⟩
      · have := h.size _ hrb
        omega
      · refine Or.inr ?_
        show root u.p (if root u.p b = root u.p b then u.nm (root u.p a) else u.nm (root u.p b)) = root u.p a
        rw [if_pos rfl]
        exact h.nm_mem _ hra
    · rw [if_neg h1]
      obtain ⟨hwf', hroot'⟩ := link_spec h.wf a b
      by_cases h2 : u.rk (root u.p b) < u.rk (root u.p a)
      · rw [if_pos h2]
        refine merge_good h (R := root u.p a) (A := root u.p b) hra hrb e (fun w => rfl) hwf' hroot'
          ⟨fun w _ => rfl, Nat.le_refl _, h2⟩ ?_ ⟨fun ρ hρ => rfl, Or.inl (h.nm_mem _ hra)⟩
        have := h.size _ hra
        omega
      · rw [if_neg h2]
        have heq : u.rk (root u.p a) = u.rk (root u.p b) := by omega
        refine merge_good h (R := root u.p a) (A := root u.p b) hra hrb e (fun w => rfl) hwf' hroot'
          ⟨fun w hw => if_neg hw, ?_, ?_⟩ ?_ ⟨fun ρ hρ => rfl, Or.inl (h.nm_mem _ hra)⟩
        · show u.rk (root u.p a) ≤ if root u.p a = root u.p a then u.rk (root u.p a) + 1 else _
          rw [if_pos rfl]; omega
        · show u.rk (root u.p b) < if root u.p a = root u.p a then u.rk (root u.p a) + 1 else _
          rw [if_pos rfl]; omega
        · show 2 ^ (if root u.p a = root u.p a then u.rk (root u.p a) + 1 else _) ≤ _
          rw [if_pos rfl, Nat.pow_succ]
          have s1 := h.size _ hra
          have s2 := h.size _ hrb
          rw [← heq] at s2
          omega

theorem abs_eq_iff {u : RUF n} (h : Good u) (v w : Fin n) : u.abs v = u.abs w ↔ root u.p v = root u.p w := by
  constructor
  · intro e
    have h1 := h.nm_mem _ (h.wf.root_spec v).2
    have h2 := h.nm_mem _ (h.wf.root_spec w).2
    have e' : u.nm (root u.p v) = u.nm (root u.p w) := e
    rw [← h1, ← h2, e']
  · intro e
    show u.nm (root u.p v) = u.nm (root u.p w)
    rw [e]

/-- `union` implements `State.union` on the abstract map. -/
theorem abs_union {u : RUF n} (h : Good u) (a b w : Fin n) :
    (u.union a b).abs w = if u.abs w = u.abs b then u.abs a else u.abs w := by
  have hc : (u.abs w = u.abs b) ↔ root u.p w = root u.p b := abs_eq_iff h w b
  simp only [hc]
  have hra := (h.wf.root_spec a).2
  have hrb := (h.wf.root_spec b).2
  unfold union
  by_cases e : root u.p a = root u.p b
  · rw [if_pos e]
    by_cases hw : root u.p w = root u.p b
    · rw [if_pos hw]
      show u.nm (root u.p w) = u.nm (root u.p a)
      rw [hw, e]
    · rw [if_neg hw]
  · rw [if_neg e]
    by_cases h1 : u.rk (root u.p a) < u.rk (root u.p b)
    · rw [if_pos h1]
      obtain ⟨_, hroot'⟩ := link_spec h.wf b a
      show (fun x => if x = root u.p b then u.nm (root u.p a) else u.nm x) (root (link u.p b a) w) = _
      rw [hroot' w]
      by_cases hwa : root u.p w = root u.p a
      · have hwb : ¬ root u.p w = root u.p b := fun hh => e (hwa.symm.trans hh)
        simp [hwa, hwb, RUF.abs]
      · by_cases hwb : root u.p w = root u.p b
        · simp [hwa, hwb, RUF.abs]
        · simp [hwa, hwb, RUF.abs]
    · rw [if_neg h1]
      obtain ⟨_, hroot'⟩ := link_spec h.wf a b
      by_cases h2 : u.rk (root u.p b) < u.rk (root u.p a)
      · rw [if_pos h2]
        show u.nm (root (link u.p a b) w) = _
        rw [hroot' w]
        by_cases hwb : root u.p w = root u.p b
        · simp [hwb, RUF.abs]
        · simp [hwb, RUF.abs]
      · rw [if_neg h2]
        show u.nm (root (link u.p a b) w) = _
        rw [hroot' w]
        by_cases hwb : root u.p w = root u.p b
        · simp [hwb, RUF.abs]
        · simp [hwb, RUF.abs]

/-! ### Refinement of the abstract state and the worst-case find -/

/-- `union` by rank refines `State.union`. -/
theorem abs_union_state {u : RUF n} (h : Good u) (st : State n) (hst : ∀ w, st.find w = u.abs w) (a b w : Fin n) :
    (st.union a b).find w = (u.union a b).abs w := by
  rw [abs_union h]
  show (if st.find w = st.find b then st.find a else st.find w) = _
  rw [hst, hst, hst]

/-- `reset` refines `State.unmerge`. -/
theorem abs_reset_state {u : RUF n} (h : Good u) {S : VSet n} (hS : Complete u.p S) (st : State n)
    (hst : ∀ w, st.find w = u.abs w) (w : Fin n) : (st.unmerge S).find w = (u.reset S).abs w := by
  rw [abs_reset h hS]
  show (if w ∈ S then w else st.find w) = _
  rw [hst]

/-- The structures reachable by the operations of the algorithms (`unmerge` only on whole classes). -/
inductive Reachable : RUF n → Prop
  | init : Reachable (RUF.init n)
  | union {u : RUF n} (a b : Fin n) : Reachable u → Reachable (u.union a b)
  | compress {u : RUF n} (v : Fin n) : Reachable u → Reachable (u.compress v)
  | reset {u : RUF n} {S : VSet n} : Reachable u → Complete u.p S → Reachable (u.reset S)

theorem Reachable.good {u : RUF n} (h : Reachable u) : Good u := by
  induction h with
  | init => exact init_good n
  | union a b _ ih => exact union_good ih a b
  | compress v _ ih => exact compress_good ih v
  | reset _ hS ih => exact reset_good ih hS

/-- **The worst-case find of the repaired union-find** (E07, E23): in every reachable structure, whatever the history of
unions, compressions and unmerges, a find follows at most `k` parents, `2 ^ k <= n`, i.e. `k <= log2 n`. -/
theorem Reachable.find_depth {u : RUF n} (h : Reachable u) (v : Fin n) :
    ∃ k, 2 ^ k ≤ n ∧ iter u.p k v = root u.p v :=
  h.good.find_depth v

end RUF

end UnionFind

end

end SccReach
