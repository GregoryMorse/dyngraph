module

public import LNF.Irreducible.SglConvM

public section

/-! The Steensgaard-to-SGL converter (round M04, part 11): **a rank for the Steensgaard forest, the
parent-first order, and `memo_sweep_cost`**.

Claim: `irred:inline:sgl_conversion` (cost half), FIXES I19.  The region sizes give a rank `rk` that strictly
decreases along every Steensgaard parent link (`steen_rank`): within a region the header is the parent of the
other owned vertices, and the header's parent is the header of the strictly larger enclosing region.  Hence

* the parent links form a forest, and a climb of `findLoopParent`/`checkx` has at most `rk + 1` steps
  (`climbTo_le_rank`, the depth `D ≤ 2n + 1`);
* sorting the vertices by rank gives a parent-first order (`memoOrder_of_sorted`), so the memoized pass of
  `SglConvM` fills the whole `checkx` table (`memo_sweep_cost`): exactly `n` steps, every entry the climb end.
  This is the revision of the paper's "`O(n)` sweep" for the memoized climb (the coded re-climbing sweep is
  quadratic, `chain_total`). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx)

/-- `z` is owned by a region of `k` vertices and is its header (`b = 0`) or not (`b = 1`). -/
@[expose] def Own (z k b : Nat) : Prop :=
  ∃ S0 A S ph q, g.TopReg S0 ∧ g.RegH S0 A S ph ∧ g.IsMin S q ∧ g.Owned A S z ∧
    k = countP S g.verts ∧ b = (if z = q then 0 else 1)

/-- The rank: larger regions first, headers before the other owned vertices. -/
@[expose] noncomputable def rk (z : Nat) : Nat :=
  if h : ∃ p : Nat × Nat, g.Own z p.1 p.2 then 2 * (g.verts.length - (Classical.choose h).1) + (Classical.choose h).2
  else 0

variable {g}

theorem own_unique {z k b k' b' : Nat} (h : g.Own z k b) (h' : g.Own z k' b') : k = k' ∧ b = b' := by
  obtain ⟨S0, A, S, ph, q, hT, D, hq, ho, hk, hb⟩ := h
  obtain ⟨S0', A', S', ph', q', hT', D', hq', ho', hk', hb'⟩ := h'
  obtain ⟨e0, eA, eS⟩ := owned_unique hT hT' D D' ho ho'
  subst e0
  subst eA
  subst eS
  have qq : q = q' := g.isMin_unique hq hq'
  subst qq
  exact ⟨hk.trans hk'.symm, hb.trans hb'.symm⟩

theorem rk_eq {z k b : Nat} (h : g.Own z k b) : g.rk z = 2 * (g.verts.length - k) + b := by
  have ex : ∃ p : Nat × Nat, g.Own z p.1 p.2 := ⟨(k, b), h⟩
  unfold rk
  rw [dif_pos ex]
  obtain ⟨e1, e2⟩ := own_unique (Classical.choose_spec ex) h
  rw [e1, e2]

theorem steenPar_mem {z p : Nat} (h : g.SteenPar z (some p)) : p ∈ g.verts := by
  rcases h with ⟨S0, A, S, ph, q, hT, D, hq, ho, c⟩ | ⟨_, e⟩
  · rcases c with ⟨_, e⟩ | ⟨_, e⟩
    · have pq : p = q := Option.some.inj e
      rw [pq]
      exact (D.inv hT).vs q hq.1
    · subst e
      obtain ⟨A0, P, ph0, D', hqP, _, _⟩ := D.parent_data
      exact (D'.inv hT).vs p hqP.1
  · exact absurd e (by simp)

/-- **The rank strictly decreases along every Steensgaard parent link.** -/
theorem steen_rank {z p : Nat} (h : g.SteenPar z (some p)) : g.rk p < g.rk z := by
  rcases h with ⟨S0, A, S, ph, q, hT, D, hq, ho, c⟩ | ⟨_, e⟩
  · rcases c with ⟨nz, e⟩ | ⟨zq, e⟩
    · have pq : p = q := Option.some.inj e
      have o1 : g.Own z (countP S g.verts) 1 := ⟨S0, A, S, ph, q, hT, D, hq, ho, rfl, (if_neg nz).symm⟩
      have o2 : g.Own q (countP S g.verts) 0 :=
        ⟨S0, A, S, ph, q, hT, D, hq, hdr_owned hT D hq, rfl, (if_pos rfl).symm⟩
      rw [pq, rk_eq o1, rk_eq o2]
      omega
    · subst e
      obtain ⟨A0, P, ph0, D', hqP, hch, _⟩ := D.parent_data
      have o1 : g.Own z (countP S g.verts) 0 := ⟨S0, A, S, some p, q, hT, D, hq, ho, rfl, (if_pos zq).symm⟩
      have o2 : g.Own p (countP P g.verts) 0 :=
        ⟨S0, A0, P, ph0, p, hT, D', hqP, hdr_owned hT D' hqP, rfl, (if_pos rfl).symm⟩
      have l1 := (D'.inv hT).child_count_lt hch
      have l2 := countP_le_len P g.verts
      rw [rk_eq o1, rk_eq o2]
      omega
  · exact absurd e (by simp)

/-- The rank is at most `2n + 1`. -/
theorem rk_le (z : Nat) : g.rk z ≤ 2 * g.verts.length + 1 := by
  unfold rk
  by_cases ex : ∃ p : Nat × Nat, g.Own z p.1 p.2
  · rw [dif_pos ex]
    have b1 : (Classical.choose ex).2 ≤ 1 := by
      obtain ⟨S0, A, S, ph, q, hT, D, hq, ho, hk, hb⟩ := Classical.choose_spec ex
      rw [hb]
      by_cases e : z = q
      · simp [e]
      · simp [e]
    omega
  · rw [dif_neg ex]
    omega

end SglCtx

/-! ### A parent-first order from a rank -/

theorem memoOrder_of_sorted (I : ConvIn) (ρ : Nat → Nat) :
    ∀ (l : List Nat) (D : Nat → Prop), l.Pairwise (fun a b => ρ a ≤ ρ b) →
      (∀ c ∈ l, I.climbOk c → D (I.par c) ∨ (I.par c ∈ l ∧ ρ (I.par c) < ρ c)) → MemoOrder I D l := by
  intro l
  induction l with
  | nil => intro D _ _; exact MemoOrder.nil
  | cons c rest ih =>
    intro D pw hyp
    have pw' := List.pairwise_cons.1 pw
    refine MemoOrder.cons ?_ (ih _ pw'.2 ?_)
    · intro ok
      rcases hyp c List.mem_cons_self ok with d | ⟨m, lt⟩
      · exact d
      · exfalso
        rcases List.mem_cons.mp m with e | e
        · rw [e] at lt; exact Nat.lt_irrefl _ lt
        · have := pw'.1 _ e
          omega
    · intro b hb ok
      rcases hyp b (List.mem_cons_of_mem _ hb) ok with d | ⟨m, lt⟩
      · exact Or.inl (Or.inr d)
      · rcases List.mem_cons.mp m with e | e
        · exact Or.inl (Or.inl e)
        · exact Or.inr ⟨e, lt⟩

theorem memo_run_exists (I : ConvIn) : ∀ (l : List Nat) (t : Nat → Nat), ∃ t' n, MemoRun I t l t' n := by
  intro l
  induction l with
  | nil => intro t; exact ⟨t, 0, MemoRun.nil⟩
  | cons c l ih =>
    intro t
    obtain ⟨t', n, r⟩ := ih (fun v => if v = c then (if I.climbOk c then t (I.par c) else c) else t v)
    exact ⟨t', n + 1, MemoRun.cons r⟩

/-- **`memo_pass_exists`: a ranked forest has a parent-first order, and the memoized pass over it takes one step
per vertex and fills every entry with the climb end.** -/
theorem memo_pass_exists (I : ConvIn) (l : List Nat) (ρ : Nat → Nat) (nd : l.Nodup)
    (hrank : ∀ c ∈ l, I.climbOk c → I.par c = 0 ∨ (I.par c ∈ l ∧ ρ (I.par c) < ρ c)) :
    ∃ ord : List Nat, (∀ v, v ∈ ord ↔ v ∈ l) ∧ ord.Nodup ∧
      ∃ (t' : Nat → Nat) (n : Nat), MemoRun I (fun _ => 0) ord t' n ∧ n = l.length ∧
        ∀ d ∈ l, ∃ s, ClimbTo I d (t' d) s := by
  let le : Nat → Nat → Bool := fun a b => decide (ρ a ≤ ρ b)
  have sorted : (l.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le)
      (fun a b c h1 h2 => by
        simp only [le, decide_eq_true_eq] at h1 h2 ⊢
        exact Nat.le_trans h1 h2)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        omega) l
  have sorted' : (l.mergeSort le).Pairwise (fun a b => ρ a ≤ ρ b) :=
    sorted.imp (fun h => by simpa [le] using h)
  have mem : ∀ v, v ∈ l.mergeSort le ↔ v ∈ l := fun v => List.mem_mergeSort
  have mo : MemoOrder I (fun v => v = 0) (l.mergeSort le) := by
    refine memoOrder_of_sorted I ρ _ _ sorted' ?_
    intro c hc ok
    have hcl : c ∈ l := (mem c).1 hc
    rcases hrank c hcl ok with z | ⟨m, lt⟩
    · exact Or.inl z
    · exact Or.inr ⟨(mem _).2 m, lt⟩
  obtain ⟨t', n, run⟩ := memo_run_exists I (l.mergeSort le) (fun _ => 0)
  refine ⟨l.mergeSort le, mem, (List.mergeSort_perm l le).nodup_iff.2 nd, t', n, run, ?_, ?_⟩
  · rw [memoRun_steps run]
    exact List.length_mergeSort l
  · intro d hd
    refine memoRun_correct mo run ?_ d (Or.inr ((mem d).2 hd))
    intro d' hd'
    refine ⟨0, ?_⟩
    rw [hd']
    exact ClimbTo.stop (fun h => h.1 rfl)

namespace SglCtx
variable {g : SglCtx} {par0 : Nat → Option Nat} {styp : Nat → Nat}

/-- **`memo_sweep_cost`.** One pass of the memoized `checkx` climb over a parent-first order of the vertices takes
exactly `n` steps and fills every entry with the climb end.  Revision note for FIXES I19: the paper's "`O(n)`
dominator-level sweep" holds for the memoized climb, not for the sweep as coded (`chain_total`). -/
theorem memo_sweep_cost (hP : ∀ z p, g.SteenPar z p → par0 z = p) :
    ∃ ord : List Nat, (∀ v, v ∈ ord ↔ v ∈ g.verts) ∧ ord.Nodup ∧
      ∃ (t' : Nat → Nat) (n : Nat), MemoRun (g.cIs par0 styp) (fun _ => 0) ord t' n ∧ n = g.verts.length ∧
        ∀ d ∈ g.verts, ∃ s, ClimbTo (g.cIs par0 styp) d (t' d) s := by
  refine memo_pass_exists (g.cIs par0 styp) g.verts g.rk g.nodup ?_
  intro c hc ok
  obtain ⟨p', hp'⟩ := steenPar_exists (g := g) c
  have e := hP c p' hp'
  show (par0 c).getD 0 = 0 ∨ ((par0 c).getD 0 ∈ g.verts ∧ g.rk ((par0 c).getD 0) < g.rk c)
  rw [e]
  cases p' with
  | none => exact Or.inl rfl
  | some p =>
    by_cases p0 : p = 0
    · left
      exact p0
    · right
      exact ⟨steenPar_mem hp', steen_rank hp'⟩

end SglCtx

end LNF.Irreducible
